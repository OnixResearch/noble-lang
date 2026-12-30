#![forbid(unsafe_code)]
//! Content-addressed proof, silicon-fuzz, and pure-test receipt cache (`NPC1`, `ucm_proof_cache`).
//!
//! Strictly `#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`, zero lint suppressions,
//! zero inline test blocks, zero struct wildcards, zero `Deserialize`.
//!
//! Honest trust boundary: `NPC1` entries are offline verification/acceleration receipts ONLY
//! (`execution_admitted` is structurally pinned to `false`). Executable RX sealing remains
//! strictly gated by typed Gate 17 `.npkg` v3 admission.

use alloc::collections::BTreeSet;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec::Vec;
use core::fmt;

use noble_verify_core::binary_delta_export::{
    decode_binary_delta_export_with_limit, MAX_DELTA_WIRE_BYTES,
};
use noble_verify_core::npkg_core::NpkgCoreIsaProfile;
use noble_verify_core::npkg_v3_core::verify_npkg_v3_structural_bytes;

use crate::core::Blake3Hex32;
use crate::merkle_world::{
    decode_nmd1_any, hamt_get, hamt_insert, WorldNodeKind, MAX_HAMT_DEPTH, MAX_HAMT_REACHABLE_BLOBS,
};
use crate::storage_port::{verify_blob_digest, SlotStoragePort, StoreError};

/// Canonical 8-byte wire magic + version prefix for `NPC1` proof-cache entries
/// (`b"NPC1"` + `1u32` little-endian). Strictly metadata/receipts — NEVER executable.
pub const NPC1_MAGIC: [u8; 8] = *b"NPC1\x01\x00\x00\x00";

/// Domain separator for canonical `NPC1` proof-cache HAMT keys.
pub const PROOF_CACHE_KEY_DOMAIN: &[u8] = b"noble-ucm-proof-cache-key/v1\0";

/// Maximum serialized byte size of a single `NPC1` metadata receipt entry (`16 KiB`).
pub const MAX_NPC1_ENTRY_BYTES: usize = 16 * 1024;

/// Maximum UTF-8/ASCII byte length of a canonical `checker_id`.
pub const MAX_CHECKER_ID_BYTES: usize = 128;

/// Maximum UTF-8/ASCII byte length of a canonical `isa_tag`.
pub const MAX_CACHE_ISA_TAG_BYTES: usize = 64;

/// Exact mandatory `nanoda_bin` strict stack budget (`8 MiB`, Never-Regress #6).
pub const NANODA_STRICT_STACK_BYTES: u64 = 8_388_608;

/// Minimum required live AMD Zen 5 `PROT_NONE` silicon fuzzing calls (`AGENTS.md §4.3`).
pub const MIN_SILICON_FUZZ_CALLS: u64 = 5_000;

/// Fail-closed error code: `NPC1` wire magic or version mismatch.
pub const E_NPC1_WIRE_MAGIC: &str = "E_NPC1_WIRE_MAGIC";
/// Fail-closed error code: truncated `NPC1` binary payload.
pub const E_NPC1_WIRE_TRUNCATED: &str = "E_NPC1_WIRE_TRUNCATED";
/// Fail-closed error code: trailing unparsed bytes after `NPC1` payload.
pub const E_NPC1_WIRE_TRAILING_BYTES: &str = "E_NPC1_WIRE_TRAILING_BYTES";
/// Fail-closed error code: serialized `NPC1` entry exceeds [`MAX_NPC1_ENTRY_BYTES`].
pub const E_NPC1_WIRE_TOO_LARGE: &str = "E_NPC1_WIRE_TOO_LARGE";
/// Fail-closed error code: invalid wire discriminant, boolean tag, or UTF-8 field.
pub const E_NPC1_WIRE_INVALID: &str = "E_NPC1_WIRE_INVALID";
/// Fail-closed error code: malformed `ProofCacheKey` (`checker_id` or `isa_tag`).
pub const E_NPC1_INVALID_KEY: &str = "E_NPC1_INVALID_KEY";
/// Fail-closed error code: decoded `ProofCacheEntry` key disagrees with lookup key or kind.
pub const E_NPC1_KEY_MISMATCH: &str = "E_NPC1_KEY_MISMATCH";
/// Fail-closed error code: `OptionBProof` `nanoda_stack_bytes != 8_388_608` (Never-Regress #6).
pub const E_NPC1_INVALID_NANODA_STACK: &str = "E_NPC1_INVALID_NANODA_STACK";
/// Fail-closed error code: `OptionBProof` missing `con_ron_verified` or `leanchecker_verified`.
pub const E_NPC1_INCOMPLETE_KERNEL_CHECK: &str = "E_NPC1_INCOMPLETE_KERNEL_CHECK";
/// Fail-closed error code: `OptionBProof` has invalid metrics (e.g. `proven_step_bound == 0`).
pub const E_NPC1_INVALID_PROOF_METRICS: &str = "E_NPC1_INVALID_PROOF_METRICS";
/// Fail-closed error code: `SiliconFuzz` receipt failed safety/coverage thresholds.
pub const E_NPC1_FUZZ_FAILED: &str = "E_NPC1_FUZZ_FAILED";
/// Fail-closed error code: `PureTest` receipt has invalid metrics (`step_count == 0`).
pub const E_NPC1_INVALID_TEST_METRICS: &str = "E_NPC1_INVALID_TEST_METRICS";
/// Fail-closed error code: referenced CAS blob missing from storage.
pub const E_NPC1_BLOB_MISSING: &str = "E_NPC1_BLOB_MISSING";
/// Fail-closed error code: referenced `.npkg` v3 blob failed structural or key-binding check.
pub const E_NPC1_INVALID_NPKG: &str = "E_NPC1_INVALID_NPKG";
/// Fail-closed error code: referenced `proof_nld1_blob` failed `NLD1` wire decoding.
pub const E_NPC1_INVALID_NLD1: &str = "E_NPC1_INVALID_NLD1";
/// Fail-closed error code: `NPC1` wire blob attempted to assert `execution_admitted = true`.
pub const E_NPC1_EXECUTION_ADMITTED_FORBIDDEN: &str = "E_NPC1_EXECUTION_ADMITTED_FORBIDDEN";

fn npc1_err(code: &'static str, detail: impl fmt::Display) -> StoreError {
    StoreError::Storage(format!("{code}: {detail}"))
}

/// Closed enumeration of cached verification/test receipt kinds stored in `NPC1`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum ProofCacheKind {
    OptionBProof = 0x01,
    SiliconFuzz = 0x02,
    PureTest = 0x03,
}

impl ProofCacheKind {
    /// Canonical single-byte wire tag.
    #[must_use]
    pub const fn tag(self) -> u8 {
        self as u8
    }

    /// Decode a canonical single-byte wire tag fail-closed.
    #[must_use]
    pub const fn from_tag(tag: u8) -> Option<Self> {
        match tag {
            0x01 => Some(Self::OptionBProof),
            0x02 => Some(Self::SiliconFuzz),
            0x03 => Some(Self::PureTest),
            _ => None,
        }
    }

    /// Canonical CLI/JSON label (`"proof"`, `"fuzz"`, `"test"`).
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::OptionBProof => "proof",
            Self::SiliconFuzz => "fuzz",
            Self::PureTest => "test",
        }
    }

    /// Parse a canonical CLI kind string (`"proof"`, `"fuzz"`, `"test"`) fail-closed.
    pub fn parse_str(raw: &str) -> Result<Self, StoreError> {
        match raw {
            "proof" => Ok(Self::OptionBProof),
            "fuzz" => Ok(Self::SiliconFuzz),
            "test" => Ok(Self::PureTest),
            other => Err(npc1_err(
                E_NPC1_INVALID_KEY,
                format!("unknown proof cache kind `{other}` (expected proof|fuzz|test)"),
            )),
        }
    }
}

/// Canonical content-addressed lookup key for an `NPC1` verification/test receipt.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ProofCacheKey {
    pub dag_root: Blake3Hex32,
    pub spec_id: Blake3Hex32,
    pub abi_id: Blake3Hex32,
    pub checker_id: String,
    pub isa_tag: String,
    pub kind: ProofCacheKind,
}

/// Validate a canonical `checker_id` (`1..=128` printable non-whitespace ASCII bytes).
pub fn validate_checker_id(checker_id: &str) -> Result<(), StoreError> {
    if checker_id.is_empty() || checker_id.len() > MAX_CHECKER_ID_BYTES {
        return Err(npc1_err(
            E_NPC1_INVALID_KEY,
            format!(
                "checker_id length {} outside 1..={MAX_CHECKER_ID_BYTES}",
                checker_id.len()
            ),
        ));
    }
    if !checker_id.bytes().all(|b| b.is_ascii_graphic()) {
        return Err(npc1_err(
            E_NPC1_INVALID_KEY,
            format!("checker_id `{checker_id}` must contain only printable non-whitespace ASCII"),
        ));
    }
    Ok(())
}

/// Validate a canonical `isa_tag` strictly against `NpkgCoreIsaProfile::as_str()` values.
pub fn validate_cache_isa_tag(isa_tag: &str) -> Result<(), StoreError> {
    let canonical = [
        NpkgCoreIsaProfile::X86_64Baseline.as_str(),
        NpkgCoreIsaProfile::X86_64Avx2.as_str(),
        NpkgCoreIsaProfile::X86_64Avx512Vl.as_str(),
        NpkgCoreIsaProfile::Aarch64Neon.as_str(),
        NpkgCoreIsaProfile::Wasm32.as_str(),
        NpkgCoreIsaProfile::Riscv64.as_str(),
    ];
    if !canonical.contains(&isa_tag) {
        return Err(npc1_err(
            E_NPC1_INVALID_KEY,
            format!(
                "isa_tag `{isa_tag}` is not a canonical NpkgCoreIsaProfile tag \
                 (expected x86_64-baseline|x86_64-avx2|x86_64-avx512vl|aarch64-neon|wasm32|riscv64)"
            ),
        ));
    }
    Ok(())
}

/// Validate a [`ProofCacheKey`] fail-closed.
pub fn validate_proof_cache_key(key: &ProofCacheKey) -> Result<(), StoreError> {
    let ProofCacheKey {
        dag_root: _,
        spec_id: _,
        abi_id: _,
        checker_id,
        isa_tag,
        kind: _,
    } = key;
    validate_checker_id(checker_id)?;
    validate_cache_isa_tag(isa_tag)?;
    Ok(())
}

/// Compute the canonical domain-separated BLAKE3 HAMT key for `key`.
///
/// Key derivation: `BLAKE3("noble-ucm-proof-cache-key/v1\0", canon{kind, dag_root, spec_id,
/// abi_id, checker_id, isa_tag})`.
pub fn cache_hamt_key(key: &ProofCacheKey) -> Result<Blake3Hex32, StoreError> {
    validate_proof_cache_key(key)?;
    let ProofCacheKey {
        dag_root,
        spec_id,
        abi_id,
        checker_id,
        isa_tag,
        kind,
    } = key;
    let mut h = blake3::Hasher::new();
    h.update(PROOF_CACHE_KEY_DOMAIN);
    h.update(&[kind.tag()]);
    h.update(dag_root.as_bytes());
    h.update(spec_id.as_bytes());
    h.update(abi_id.as_bytes());
    h.update(&(checker_id.len() as u64).to_le_bytes());
    h.update(checker_id.as_bytes());
    h.update(&(isa_tag.len() as u64).to_le_bytes());
    h.update(isa_tag.as_bytes());
    Ok(Blake3Hex32::from_bytes(*h.finalize().as_bytes()))
}

/// Closed enumeration of cached verification, silicon-fuzz, and pure-test receipt payloads.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProofCachePayload {
    OptionBProof {
        npkg_v3_blob: Blake3Hex32,
        proof_nld1_blob: Blake3Hex32,
        semantics_blake3: Blake3Hex32,
        nanoda_stack_bytes: u64,
        con_ron_verified: bool,
        leanchecker_verified: bool,
        proven_step_bound: u64,
        proven_stack_bytes: u64,
    },
    SiliconFuzz {
        calls_executed: u64,
        guard_page_prot_none: bool,
        stack_poison_pattern: u64,
        mismatches: u64,
    },
    PureTest {
        input_digest: Blake3Hex32,
        output_digest: Blake3Hex32,
        passed: bool,
        step_count: u64,
    },
}

impl ProofCachePayload {
    /// Return the [`ProofCacheKind`] corresponding to this payload variant.
    #[must_use]
    pub const fn kind(&self) -> ProofCacheKind {
        match self {
            Self::OptionBProof {
                npkg_v3_blob: _,
                proof_nld1_blob: _,
                semantics_blake3: _,
                nanoda_stack_bytes: _,
                con_ron_verified: _,
                leanchecker_verified: _,
                proven_step_bound: _,
                proven_stack_bytes: _,
            } => ProofCacheKind::OptionBProof,
            Self::SiliconFuzz {
                calls_executed: _,
                guard_page_prot_none: _,
                stack_poison_pattern: _,
                mismatches: _,
            } => ProofCacheKind::SiliconFuzz,
            Self::PureTest {
                input_digest: _,
                output_digest: _,
                passed: _,
                step_count: _,
            } => ProofCacheKind::PureTest,
        }
    }

    /// Enforce all Noble verification/fuzz/test fail-closed invariants on this payload.
    pub fn validate(&self) -> Result<(), StoreError> {
        match self {
            Self::OptionBProof {
                npkg_v3_blob: _,
                proof_nld1_blob: _,
                semantics_blake3: _,
                nanoda_stack_bytes,
                con_ron_verified,
                leanchecker_verified,
                proven_step_bound,
                proven_stack_bytes: _,
            } => validate_option_b_proof(
                *nanoda_stack_bytes,
                *con_ron_verified,
                *leanchecker_verified,
                *proven_step_bound,
            ),
            Self::SiliconFuzz {
                calls_executed,
                guard_page_prot_none,
                stack_poison_pattern,
                mismatches,
            } => validate_silicon_fuzz(
                *calls_executed,
                *guard_page_prot_none,
                *stack_poison_pattern,
                *mismatches,
            ),
            Self::PureTest {
                input_digest: _,
                output_digest: _,
                passed: _,
                step_count,
            } => validate_pure_test(*step_count),
        }
    }
}

fn validate_option_b_proof(
    nanoda_stack_bytes: u64,
    con_ron_verified: bool,
    leanchecker_verified: bool,
    proven_step_bound: u64,
) -> Result<(), StoreError> {
    if nanoda_stack_bytes != NANODA_STRICT_STACK_BYTES {
        return Err(npc1_err(
            E_NPC1_INVALID_NANODA_STACK,
            format!(
                "OptionBProof nanoda_stack_bytes ({nanoda_stack_bytes}) must equal \
                 strict 8 MiB ({NANODA_STRICT_STACK_BYTES})"
            ),
        ));
    }
    if !(con_ron_verified && leanchecker_verified) {
        return Err(npc1_err(
            E_NPC1_INCOMPLETE_KERNEL_CHECK,
            format!(
                "OptionBProof requires con_ron_verified=true and leanchecker_verified=true \
                 (got con_ron={con_ron_verified}, leanchecker={leanchecker_verified})"
            ),
        ));
    }
    if proven_step_bound == 0 {
        return Err(npc1_err(
            E_NPC1_INVALID_PROOF_METRICS,
            "OptionBProof proven_step_bound must be > 0",
        ));
    }
    Ok(())
}

fn validate_silicon_fuzz(
    calls_executed: u64,
    guard_page_prot_none: bool,
    stack_poison_pattern: u64,
    mismatches: u64,
) -> Result<(), StoreError> {
    if calls_executed < MIN_SILICON_FUZZ_CALLS {
        return Err(npc1_err(
            E_NPC1_FUZZ_FAILED,
            format!(
                "SiliconFuzz calls_executed ({calls_executed}) below required minimum \
                 {MIN_SILICON_FUZZ_CALLS}"
            ),
        ));
    }
    if !guard_page_prot_none {
        return Err(npc1_err(
            E_NPC1_FUZZ_FAILED,
            "SiliconFuzz requires guard_page_prot_none=true",
        ));
    }
    if mismatches != 0 {
        return Err(npc1_err(
            E_NPC1_FUZZ_FAILED,
            format!("SiliconFuzz recorded {mismatches} mismatches (must be 0)"),
        ));
    }
    if stack_poison_pattern == 0 {
        return Err(npc1_err(
            E_NPC1_FUZZ_FAILED,
            "SiliconFuzz stack_poison_pattern must be non-zero",
        ));
    }
    Ok(())
}

fn validate_pure_test(step_count: u64) -> Result<(), StoreError> {
    if step_count == 0 {
        return Err(npc1_err(
            E_NPC1_INVALID_TEST_METRICS,
            "PureTest step_count must be > 0",
        ));
    }
    Ok(())
}

/// Validated, canonical `NPC1` proof/fuzz/test cache receipt entry.
///
/// Private fields prevent forging `execution_admitted: true` or bypassing validation (`E0451`):
/// ```compile_fail,E0451
/// use noble_store_core::core::Blake3Hex32;
/// use noble_store_core::ucm_proof_cache::{
///     ProofCacheEntry, ProofCacheKey, ProofCacheKind, ProofCachePayload,
/// };
///
/// fn forge(h: Blake3Hex32) -> ProofCacheEntry {
///     let key = ProofCacheKey {
///         dag_root: h.clone(),
///         spec_id: h.clone(),
///         abi_id: h.clone(),
///         checker_id: String::from("noble-pcc/v1"),
///         isa_tag: String::from("x86_64-baseline"),
///         kind: ProofCacheKind::PureTest,
///     };
///     let payload = ProofCachePayload::PureTest {
///         input_digest: h.clone(),
///         output_digest: h,
///         passed: true,
///         step_count: 1,
///     };
///     ProofCacheEntry {
///         key,
///         payload,
///         execution_admitted: true,
///     }
/// }
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProofCacheEntry {
    key: ProofCacheKey,
    payload: ProofCachePayload,
    execution_admitted: bool,
}

impl ProofCacheEntry {
    /// Construct and validate a canonical [`ProofCacheEntry`] with `execution_admitted = false`.
    pub fn new(key: ProofCacheKey, payload: ProofCachePayload) -> Result<Self, StoreError> {
        validate_proof_cache_key(&key)?;
        payload.validate()?;
        if key.kind != payload.kind() {
            return Err(npc1_err(
                E_NPC1_KEY_MISMATCH,
                format!(
                    "ProofCacheKey kind `{}` disagrees with payload kind `{}`",
                    key.kind.as_str(),
                    payload.kind().as_str()
                ),
            ));
        }
        Ok(Self {
            key,
            payload,
            execution_admitted: false,
        })
    }

    /// Borrow the validated [`ProofCacheKey`].
    #[must_use]
    pub const fn key(&self) -> &ProofCacheKey {
        &self.key
    }

    /// Borrow the validated [`ProofCachePayload`].
    #[must_use]
    pub const fn payload(&self) -> &ProofCachePayload {
        &self.payload
    }

    /// Honest boundary witness: always `false` (`NPC1` receipts NEVER admit RX execution).
    #[must_use]
    pub const fn execution_admitted(&self) -> bool {
        self.execution_admitted
    }

    /// Re-validate all structural and domain invariants on this entry.
    pub fn validate(&self) -> Result<(), StoreError> {
        let Self {
            key,
            payload,
            execution_admitted,
        } = self;
        if *execution_admitted {
            return Err(npc1_err(
                E_NPC1_EXECUTION_ADMITTED_FORBIDDEN,
                "NPC1 proof cache entries can never assert execution_admitted=true",
            ));
        }
        validate_proof_cache_key(key)?;
        payload.validate()?;
        if key.kind != payload.kind() {
            return Err(npc1_err(
                E_NPC1_KEY_MISMATCH,
                format!(
                    "ProofCacheKey kind `{}` disagrees with payload kind `{}`",
                    key.kind.as_str(),
                    payload.kind().as_str()
                ),
            ));
        }
        Ok(())
    }

    /// Validate raw `.npkg` v3 and `NLD1` proof bytes against this entry's key and digests.
    ///
    /// For `OptionBProof`, enforces:
    /// 1. Exact BLAKE3 digest match on both `npkg_v3_blob` and `proof_nld1_blob`.
    /// 2. Verus structural `.npkg` v3 verification (`verify_npkg_v3_structural_bytes`), binding
    ///    `spec_id`, `abi_id`, and at least one symbol matching `key.isa_tag`.
    /// 3. Full `NLD1` binary delta wire decode (`decode_binary_delta_export_with_limit`).
    /// 4. At least one `.npkg` v3 proof entry jointly binds `(key.isa_tag, key.spec_id,
    ///    key.abi_id, proof_nld1_blob)` with `proven_stack_bytes >= entry.stack_bound_bytes()`.
    pub fn verify_option_b_blob_bytes(
        &self,
        npkg_bytes: &[u8],
        proof_bytes: &[u8],
    ) -> Result<(), StoreError> {
        self.validate()?;
        let ProofCachePayload::OptionBProof {
            npkg_v3_blob,
            proof_nld1_blob,
            semantics_blake3: _,
            nanoda_stack_bytes: _,
            con_ron_verified: _,
            leanchecker_verified: _,
            proven_step_bound: _,
            proven_stack_bytes,
        } = &self.payload
        else {
            return Ok(());
        };
        verify_option_b_npkg_and_nld1(
            &self.key,
            npkg_v3_blob,
            npkg_bytes,
            proof_nld1_blob,
            proof_bytes,
            *proven_stack_bytes,
        )
    }

    /// Verify all external CAS blobs referenced by this entry exist in `storage` and satisfy
    /// structural + cryptographic key-binding invariants.
    pub fn verify_blobs_present<S: SlotStoragePort + ?Sized>(
        &self,
        storage: &S,
    ) -> Result<(), StoreError> {
        self.validate()?;
        match &self.payload {
            ProofCachePayload::OptionBProof {
                npkg_v3_blob,
                proof_nld1_blob,
                semantics_blake3: _,
                nanoda_stack_bytes: _,
                con_ron_verified: _,
                leanchecker_verified: _,
                proven_step_bound: _,
                proven_stack_bytes: _,
            } => {
                let npkg_bytes = storage.get_blob(npkg_v3_blob)?.ok_or_else(|| {
                    npc1_err(
                        E_NPC1_BLOB_MISSING,
                        format!(
                            "OptionBProof npkg_v3_blob `{}` missing from CAS",
                            npkg_v3_blob.to_hex()
                        ),
                    )
                })?;
                let proof_bytes = storage.get_blob(proof_nld1_blob)?.ok_or_else(|| {
                    npc1_err(
                        E_NPC1_BLOB_MISSING,
                        format!(
                            "OptionBProof proof_nld1_blob `{}` missing from CAS",
                            proof_nld1_blob.to_hex()
                        ),
                    )
                })?;
                self.verify_option_b_blob_bytes(&npkg_bytes, &proof_bytes)
            }
            ProofCachePayload::SiliconFuzz {
                calls_executed: _,
                guard_page_prot_none: _,
                stack_poison_pattern: _,
                mismatches: _,
            }
            | ProofCachePayload::PureTest {
                input_digest: _,
                output_digest: _,
                passed: _,
                step_count: _,
            } => Ok(()),
        }
    }

    /// Encode this entry into the canonical `NPC1` binary metadata format.
    pub fn encode_npc1(&self) -> Result<Vec<u8>, StoreError> {
        self.validate()?;
        let Self {
            key,
            payload,
            execution_admitted,
        } = self;
        let ProofCacheKey {
            dag_root,
            spec_id,
            abi_id,
            checker_id,
            isa_tag,
            kind,
        } = key;

        let mut out: Vec<u8> = Vec::with_capacity(256);
        out.extend_from_slice(&NPC1_MAGIC);
        out.push(if *execution_admitted { 0x01 } else { 0x00 });
        out.push(kind.tag());
        out.extend_from_slice(dag_root.as_bytes());
        out.extend_from_slice(spec_id.as_bytes());
        out.extend_from_slice(abi_id.as_bytes());
        write_len_prefixed_str(&mut out, checker_id)?;
        write_len_prefixed_str(&mut out, isa_tag)?;
        out.push(payload.kind().tag());
        encode_payload(&mut out, payload);

        if out.len() > MAX_NPC1_ENTRY_BYTES {
            return Err(npc1_err(
                E_NPC1_WIRE_TOO_LARGE,
                format!(
                    "encoded NPC1 entry {} bytes exceeds MAX_NPC1_ENTRY_BYTES ({MAX_NPC1_ENTRY_BYTES})",
                    out.len()
                ),
            ));
        }
        Ok(out)
    }

    /// Decode a canonical `NPC1` binary metadata entry fail-closed.
    pub fn decode_npc1(raw: &[u8]) -> Result<Self, StoreError> {
        if raw.len() > MAX_NPC1_ENTRY_BYTES {
            return Err(npc1_err(
                E_NPC1_WIRE_TOO_LARGE,
                format!(
                    "NPC1 blob {} bytes exceeds MAX_NPC1_ENTRY_BYTES ({MAX_NPC1_ENTRY_BYTES})",
                    raw.len()
                ),
            ));
        }
        if raw.len() < NPC1_MAGIC.len() {
            return Err(npc1_err(
                E_NPC1_WIRE_TRUNCATED,
                format!("NPC1 blob shorter than {} magic bytes", NPC1_MAGIC.len()),
            ));
        }
        if raw[..8] != NPC1_MAGIC {
            return Err(npc1_err(E_NPC1_WIRE_MAGIC, "invalid NPC1 magic prefix"));
        }

        let mut rd = Npc1Reader::new(&raw[8..]);
        let admitted_byte = rd.read_u8()?;
        if admitted_byte != 0x00 {
            return Err(npc1_err(
                E_NPC1_EXECUTION_ADMITTED_FORBIDDEN,
                format!("NPC1 execution_admitted byte must be 0x00, got 0x{admitted_byte:02x}"),
            ));
        }
        let kind_tag = rd.read_u8()?;
        let kind = ProofCacheKind::from_tag(kind_tag).ok_or_else(|| {
            npc1_err(
                E_NPC1_WIRE_INVALID,
                format!("unknown NPC1 key kind tag 0x{kind_tag:02x}"),
            )
        })?;
        let dag_root = rd.read_digest()?;
        let spec_id = rd.read_digest()?;
        let abi_id = rd.read_digest()?;
        let checker_id = rd.read_len_prefixed_str(MAX_CHECKER_ID_BYTES)?;
        let isa_tag = rd.read_len_prefixed_str(MAX_CACHE_ISA_TAG_BYTES)?;
        let payload_tag = rd.read_u8()?;
        let payload_kind = ProofCacheKind::from_tag(payload_tag).ok_or_else(|| {
            npc1_err(
                E_NPC1_WIRE_INVALID,
                format!("unknown NPC1 payload kind tag 0x{payload_tag:02x}"),
            )
        })?;
        if payload_kind != kind {
            return Err(npc1_err(
                E_NPC1_KEY_MISMATCH,
                format!(
                    "NPC1 wire key kind `{}` disagrees with payload kind `{}`",
                    kind.as_str(),
                    payload_kind.as_str()
                ),
            ));
        }
        let payload = decode_payload(&mut rd, payload_kind)?;
        rd.ensure_eof()?;

        let key = ProofCacheKey {
            dag_root,
            spec_id,
            abi_id,
            checker_id,
            isa_tag,
            kind,
        };
        Self::new(key, payload)
    }
}

fn verify_option_b_npkg_key_binding(
    key: &ProofCacheKey,
    npkg_v3_blob: &Blake3Hex32,
    npkg_view: &noble_verify_core::npkg_v3_core::NpkgV3StructuralView<'_>,
) -> Result<(), StoreError> {
    if npkg_view.spec_id() != key.spec_id.as_bytes() {
        return Err(npc1_err(
            E_NPC1_INVALID_NPKG,
            format!(
                "OptionBProof npkg_v3_blob `{}` spec_id disagrees with cache key spec_id `{}`",
                npkg_v3_blob.to_hex(),
                key.spec_id.to_hex()
            ),
        ));
    }
    if npkg_view.abi_id() != key.abi_id.as_bytes() {
        return Err(npc1_err(
            E_NPC1_INVALID_NPKG,
            format!(
                "OptionBProof npkg_v3_blob `{}` abi_id disagrees with cache key abi_id `{}`",
                npkg_v3_blob.to_hex(),
                key.abi_id.to_hex()
            ),
        ));
    }
    if !npkg_view.symbols().iter().any(|s| s.isa() == key.isa_tag) {
        return Err(npc1_err(
            E_NPC1_INVALID_NPKG,
            format!(
                "OptionBProof npkg_v3_blob `{}` contains no symbol matching key isa_tag `{}`",
                npkg_v3_blob.to_hex(),
                key.isa_tag
            ),
        ));
    }
    Ok(())
}

fn verify_option_b_npkg_and_nld1(
    key: &ProofCacheKey,
    npkg_v3_blob: &Blake3Hex32,
    npkg_bytes: &[u8],
    proof_nld1_blob: &Blake3Hex32,
    proof_bytes: &[u8],
    proven_stack_bytes: u64,
) -> Result<(), StoreError> {
    verify_blob_digest(npkg_v3_blob, npkg_bytes)?;
    let npkg_view = verify_npkg_v3_structural_bytes(npkg_bytes).map_err(|e| {
        npc1_err(
            E_NPC1_INVALID_NPKG,
            format!(
                "OptionBProof npkg_v3_blob `{}` failed .npkg v3 verification: {e}",
                npkg_v3_blob.to_hex()
            ),
        )
    })?;
    verify_option_b_npkg_key_binding(key, npkg_v3_blob, &npkg_view)?;
    verify_blob_digest(proof_nld1_blob, proof_bytes)?;
    let _decoded_nld1 = decode_binary_delta_export_with_limit(proof_bytes, MAX_DELTA_WIRE_BYTES)
        .map_err(|e| {
            npc1_err(
                E_NPC1_INVALID_NLD1,
                format!(
                    "OptionBProof proof_nld1_blob `{}` failed NLD1 wire decode: {e}",
                    proof_nld1_blob.to_hex()
                ),
            )
        })?;
    let has_bound_entry = npkg_view.proof_entries().iter().any(|pe| {
        pe.isa_profile().as_str() == key.isa_tag
            && pe.spec_id() == key.spec_id.as_bytes()
            && pe.abi_id() == key.abi_id.as_bytes()
            && pe.nld1_blake3() == proof_nld1_blob.as_bytes()
            && proven_stack_bytes >= u64::from(pe.stack_bound_bytes())
    });
    if !has_bound_entry {
        return Err(npc1_err(
            E_NPC1_INVALID_NPKG,
            format!(
                "OptionBProof npkg_v3_blob `{}` has no single proof entry binding \
                 (isa_tag=`{}`, spec_id=`{}`, abi_id=`{}`, proof_nld1_blob=`{}`, \
                 proven_stack_bytes={proven_stack_bytes} >= entry stack_bound_bytes)",
                npkg_v3_blob.to_hex(),
                key.isa_tag,
                key.spec_id.to_hex(),
                key.abi_id.to_hex(),
                proof_nld1_blob.to_hex()
            ),
        ));
    }
    Ok(())
}

fn write_len_prefixed_str(out: &mut Vec<u8>, s: &str) -> Result<(), StoreError> {
    let len_u32 = u32::try_from(s.len()).map_err(|_| {
        npc1_err(
            E_NPC1_WIRE_TOO_LARGE,
            format!("string length {} overflows u32", s.len()),
        )
    })?;
    out.extend_from_slice(&len_u32.to_le_bytes());
    out.extend_from_slice(s.as_bytes());
    Ok(())
}

fn encode_payload(out: &mut Vec<u8>, payload: &ProofCachePayload) {
    match payload {
        ProofCachePayload::OptionBProof {
            npkg_v3_blob,
            proof_nld1_blob,
            semantics_blake3,
            nanoda_stack_bytes,
            con_ron_verified,
            leanchecker_verified,
            proven_step_bound,
            proven_stack_bytes,
        } => {
            out.extend_from_slice(npkg_v3_blob.as_bytes());
            out.extend_from_slice(proof_nld1_blob.as_bytes());
            out.extend_from_slice(semantics_blake3.as_bytes());
            out.extend_from_slice(&nanoda_stack_bytes.to_le_bytes());
            out.push(if *con_ron_verified { 0x01 } else { 0x00 });
            out.push(if *leanchecker_verified { 0x01 } else { 0x00 });
            out.extend_from_slice(&proven_step_bound.to_le_bytes());
            out.extend_from_slice(&proven_stack_bytes.to_le_bytes());
        }
        ProofCachePayload::SiliconFuzz {
            calls_executed,
            guard_page_prot_none,
            stack_poison_pattern,
            mismatches,
        } => {
            out.extend_from_slice(&calls_executed.to_le_bytes());
            out.push(if *guard_page_prot_none { 0x01 } else { 0x00 });
            out.extend_from_slice(&stack_poison_pattern.to_le_bytes());
            out.extend_from_slice(&mismatches.to_le_bytes());
        }
        ProofCachePayload::PureTest {
            input_digest,
            output_digest,
            passed,
            step_count,
        } => {
            out.extend_from_slice(input_digest.as_bytes());
            out.extend_from_slice(output_digest.as_bytes());
            out.push(if *passed { 0x01 } else { 0x00 });
            out.extend_from_slice(&step_count.to_le_bytes());
        }
    }
}

fn decode_payload(
    rd: &mut Npc1Reader<'_>,
    kind: ProofCacheKind,
) -> Result<ProofCachePayload, StoreError> {
    match kind {
        ProofCacheKind::OptionBProof => {
            let npkg_v3_blob = rd.read_digest()?;
            let proof_nld1_blob = rd.read_digest()?;
            let semantics_blake3 = rd.read_digest()?;
            let nanoda_stack_bytes = rd.read_u64()?;
            let con_ron_verified = rd.read_bool()?;
            let leanchecker_verified = rd.read_bool()?;
            let proven_step_bound = rd.read_u64()?;
            let proven_stack_bytes = rd.read_u64()?;
            Ok(ProofCachePayload::OptionBProof {
                npkg_v3_blob,
                proof_nld1_blob,
                semantics_blake3,
                nanoda_stack_bytes,
                con_ron_verified,
                leanchecker_verified,
                proven_step_bound,
                proven_stack_bytes,
            })
        }
        ProofCacheKind::SiliconFuzz => {
            let calls_executed = rd.read_u64()?;
            let guard_page_prot_none = rd.read_bool()?;
            let stack_poison_pattern = rd.read_u64()?;
            let mismatches = rd.read_u64()?;
            Ok(ProofCachePayload::SiliconFuzz {
                calls_executed,
                guard_page_prot_none,
                stack_poison_pattern,
                mismatches,
            })
        }
        ProofCacheKind::PureTest => {
            let input_digest = rd.read_digest()?;
            let output_digest = rd.read_digest()?;
            let passed = rd.read_bool()?;
            let step_count = rd.read_u64()?;
            Ok(ProofCachePayload::PureTest {
                input_digest,
                output_digest,
                passed,
                step_count,
            })
        }
    }
}

struct Npc1Reader<'a> {
    buf: &'a [u8],
    pos: usize,
}

impl<'a> Npc1Reader<'a> {
    const fn new(buf: &'a [u8]) -> Self {
        Self { buf, pos: 0 }
    }

    fn take(&mut self, n: usize) -> Result<&'a [u8], StoreError> {
        let end = self
            .pos
            .checked_add(n)
            .ok_or_else(|| npc1_err(E_NPC1_WIRE_TRUNCATED, "wire cursor overflow"))?;
        if end > self.buf.len() {
            return Err(npc1_err(
                E_NPC1_WIRE_TRUNCATED,
                format!(
                    "need {n} bytes at offset {}, only {} remain",
                    self.pos,
                    self.buf.len().saturating_sub(self.pos)
                ),
            ));
        }
        let slice = &self.buf[self.pos..end];
        self.pos = end;
        Ok(slice)
    }

    fn read_u8(&mut self) -> Result<u8, StoreError> {
        Ok(self.take(1)?[0])
    }

    fn read_bool(&mut self) -> Result<bool, StoreError> {
        match self.read_u8()? {
            0x00 => Ok(false),
            0x01 => Ok(true),
            other => Err(npc1_err(
                E_NPC1_WIRE_INVALID,
                format!("invalid NPC1 boolean tag 0x{other:02x}"),
            )),
        }
    }

    fn read_u32(&mut self) -> Result<u32, StoreError> {
        let mut arr = [0u8; 4];
        arr.copy_from_slice(self.take(4)?);
        Ok(u32::from_le_bytes(arr))
    }

    fn read_u64(&mut self) -> Result<u64, StoreError> {
        let mut arr = [0u8; 8];
        arr.copy_from_slice(self.take(8)?);
        Ok(u64::from_le_bytes(arr))
    }

    fn read_digest(&mut self) -> Result<Blake3Hex32, StoreError> {
        let mut arr = [0u8; 32];
        arr.copy_from_slice(self.take(32)?);
        Ok(Blake3Hex32::from_bytes(arr))
    }

    fn read_len_prefixed_str(&mut self, max_len: usize) -> Result<String, StoreError> {
        let len_u32 = self.read_u32()?;
        let len = usize::try_from(len_u32).map_err(|_| {
            npc1_err(
                E_NPC1_WIRE_TOO_LARGE,
                format!("string length {len_u32} overflows usize"),
            )
        })?;
        if len > max_len {
            return Err(npc1_err(
                E_NPC1_INVALID_KEY,
                format!("wire string length {len} exceeds max {max_len}"),
            ));
        }
        let raw = self.take(len)?;
        let s = core::str::from_utf8(raw)
            .map_err(|e| npc1_err(E_NPC1_WIRE_INVALID, format!("invalid UTF-8: {e}")))?;
        Ok(s.to_string())
    }

    fn ensure_eof(&self) -> Result<(), StoreError> {
        if self.pos != self.buf.len() {
            return Err(npc1_err(
                E_NPC1_WIRE_TRAILING_BYTES,
                format!(
                    "NPC1 payload has {} trailing bytes",
                    self.buf.len().saturating_sub(self.pos)
                ),
            ));
        }
        Ok(())
    }
}

/// Sealed receipt returned by [`put_proof_cache_entry`] after storing an `NPC1` blob and updating
/// the persistent 16-way Merkle-HAMT cache root.
///
/// Private fields prevent external forgery (`E0451`):
/// ```compile_fail,E0451
/// use noble_store_core::core::Blake3Hex32;
/// use noble_store_core::ucm_proof_cache::{ProofCacheKind, ProofCachePutReceipt};
///
/// fn forge(h: Blake3Hex32) -> ProofCachePutReceipt {
///     ProofCachePutReceipt {
///         new_cache_root: h.clone(),
///         entry_blob_blake3: h.clone(),
///         hamt_key: h,
///         kind: ProofCacheKind::OptionBProof,
///         execution_admitted: true,
///     }
/// }
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProofCachePutReceipt {
    new_cache_root: Blake3Hex32,
    entry_blob_blake3: Blake3Hex32,
    hamt_key: Blake3Hex32,
    kind: ProofCacheKind,
    execution_admitted: bool,
}

impl ProofCachePutReceipt {
    #[must_use]
    pub const fn new_cache_root(&self) -> &Blake3Hex32 {
        &self.new_cache_root
    }

    #[must_use]
    pub const fn entry_blob_blake3(&self) -> &Blake3Hex32 {
        &self.entry_blob_blake3
    }

    #[must_use]
    pub const fn hamt_key(&self) -> &Blake3Hex32 {
        &self.hamt_key
    }

    #[must_use]
    pub const fn kind(&self) -> ProofCacheKind {
        self.kind
    }

    /// Always `false` (`NPC1` proof-cache writes NEVER admit RX execution).
    #[must_use]
    pub const fn execution_admitted(&self) -> bool {
        self.execution_admitted
    }
}

/// Aggregate entry counts collected from a content-addressed `NPC1` proof-cache HAMT.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProofCacheStats {
    pub total_entries: usize,
    pub option_b_proofs: usize,
    pub silicon_fuzz: usize,
    pub pure_tests: usize,
    pub hamt_blobs: usize,
    pub execution_admitted: bool,
}

/// Validate `entry`, verify any referenced CAS blobs (`OptionBProof`), store the canonical `NPC1`
/// receipt blob in `storage`, and insert `(hamt_key, entry_blob_blake3)` into the Merkle-HAMT.
pub fn put_proof_cache_entry<S: SlotStoragePort>(
    storage: &mut S,
    cache_root: Option<&Blake3Hex32>,
    entry: &ProofCacheEntry,
) -> Result<ProofCachePutReceipt, StoreError> {
    entry.validate()?;
    entry.verify_blobs_present(storage)?;
    let hamt_key = cache_hamt_key(entry.key())?;
    let wire = entry.encode_npc1()?;
    let entry_blob_blake3 = Blake3Hex32::of_bytes(&wire);
    storage.put_blob_verified(&entry_blob_blake3, &wire)?;
    let new_cache_root = hamt_insert(storage, cache_root, &hamt_key, &entry_blob_blake3)?;
    Ok(ProofCachePutReceipt {
        new_cache_root,
        entry_blob_blake3,
        hamt_key,
        kind: entry.key().kind,
        execution_admitted: false,
    })
}

/// O(depth <= 16) HAMT lookup for a [`ProofCacheEntry`], verifying exact BLAKE3 integrity,
/// canonical `NPC1` decoding, and exact [`ProofCacheKey`] equality fail-closed.
pub fn get_proof_cache_entry<S: SlotStoragePort>(
    storage: &S,
    cache_root: Option<&Blake3Hex32>,
    key: &ProofCacheKey,
) -> Result<Option<ProofCacheEntry>, StoreError> {
    let hamt_key = cache_hamt_key(key)?;
    let Some(entry_blob) = hamt_get(storage, cache_root, &hamt_key)? else {
        return Ok(None);
    };
    let raw = storage.get_blob(&entry_blob)?.ok_or_else(|| {
        npc1_err(
            E_NPC1_BLOB_MISSING,
            format!("NPC1 entry blob `{}` missing from CAS", entry_blob.to_hex()),
        )
    })?;
    verify_blob_digest(&entry_blob, &raw)?;
    let entry = ProofCacheEntry::decode_npc1(&raw)?;
    if entry.key() != key {
        return Err(npc1_err(
            E_NPC1_KEY_MISMATCH,
            format!(
                "decoded NPC1 entry key disagrees with lookup key `{}`",
                hamt_key.to_hex()
            ),
        ));
    }
    entry.verify_blobs_present(storage)?;
    Ok(Some(entry))
}

/// Decoded `NMD1` Merkle-HAMT node for proof-cache structural walks.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProofCacheHamtNode {
    Leaf {
        key: Blake3Hex32,
        val: Blake3Hex32,
    },
    Internal {
        bitmap: u16,
        children: Vec<Blake3Hex32>,
    },
}

/// Extract the 4-bit HAMT routing nibble at `depth` from a 32-byte key digest.
///
/// Returns `None` if `depth >= 64` (the 64 nibbles of a 32-byte digest).
#[must_use]
pub fn hamt_nibble_at(key: &Blake3Hex32, depth: usize) -> Option<u8> {
    let &byte = key.as_bytes().get(depth / 2)?;
    if depth.is_multiple_of(2) {
        Some((byte >> 4) & 0x0f)
    } else {
        Some(byte & 0x0f)
    }
}

/// Verify that `key` matches every routing nibble along `path_nibbles`.
pub fn validate_hamt_leaf_path_prefix(
    key: &Blake3Hex32,
    path_nibbles: &[u8],
) -> Result<(), StoreError> {
    if path_nibbles.len() > MAX_HAMT_DEPTH {
        return Err(npc1_err(
            E_NPC1_WIRE_INVALID,
            format!(
                "HAMT leaf path length {} exceeds MAX_HAMT_DEPTH ({MAX_HAMT_DEPTH})",
                path_nibbles.len()
            ),
        ));
    }
    for (depth, &expected_nib) in path_nibbles.iter().enumerate() {
        let Some(actual_nib) = hamt_nibble_at(key, depth) else {
            return Err(npc1_err(
                E_NPC1_WIRE_INVALID,
                format!("HAMT leaf depth {depth} exceeds MAX_HAMT_DEPTH ({MAX_HAMT_DEPTH})"),
            ));
        };
        if actual_nib != expected_nib {
            return Err(npc1_err(
                E_NPC1_WIRE_INVALID,
                format!(
                    "HAMT leaf key `{}` nibble 0x{actual_nib:x} at depth {depth} disagrees with \
                     path nibble 0x{expected_nib:x}",
                    key.to_hex()
                ),
            ));
        }
    }
    Ok(())
}

/// Decode a raw `NMD1` blob strictly as a HAMT leaf or internal node fail-closed.
pub fn decode_proof_cache_hamt_node(raw: &[u8]) -> Result<ProofCacheHamtNode, StoreError> {
    let (kind, payload) = decode_nmd1_any(raw)?;
    let mut rd = Npc1Reader::new(payload);
    match kind {
        WorldNodeKind::HamtLeaf => {
            let key = rd.read_digest()?;
            let val = rd.read_digest()?;
            rd.ensure_eof()?;
            Ok(ProofCacheHamtNode::Leaf { key, val })
        }
        WorldNodeKind::HamtInternal => {
            let lo = rd.read_u8()?;
            let hi = rd.read_u8()?;
            let bitmap = u16::from_le_bytes([lo, hi]);
            if bitmap == 0 {
                return Err(npc1_err(
                    E_NPC1_WIRE_INVALID,
                    "empty HAMT internal node is forbidden in proof cache",
                ));
            }
            let count = bitmap.count_ones() as usize;
            let mut children = Vec::with_capacity(count);
            for _ in 0..count {
                children.push(rd.read_digest()?);
            }
            rd.ensure_eof()?;
            for (i, child) in children.iter().enumerate() {
                for other in &children[i.saturating_add(1)..] {
                    if child == other {
                        return Err(npc1_err(
                            E_NPC1_WIRE_INVALID,
                            "HAMT internal node contains duplicate child digest",
                        ));
                    }
                }
            }
            Ok(ProofCacheHamtNode::Internal { bitmap, children })
        }
        WorldNodeKind::SpecNfd1
        | WorldNodeKind::ProofNld1
        | WorldNodeKind::CodeNpkgV3
        | WorldNodeKind::EquivEdge
        | WorldNodeKind::WorldRoot => Err(npc1_err(
            E_NPC1_WIRE_INVALID,
            format!("unexpected NMD1 node kind `{}` in proof cache", kind.as_str()),
        )),
    }
}

fn load_verified_cache_leaf<S: SlotStoragePort + ?Sized>(
    storage: &S,
    leaf_key: &Blake3Hex32,
    leaf_val: &Blake3Hex32,
) -> Result<ProofCacheEntry, StoreError> {
    let leaf_raw = storage.get_blob(leaf_val)?.ok_or_else(|| {
        npc1_err(
            E_NPC1_BLOB_MISSING,
            format!(
                "proof-cache leaf value blob `{}` missing from CAS",
                leaf_val.to_hex()
            ),
        )
    })?;
    verify_blob_digest(leaf_val, &leaf_raw)?;
    let entry = ProofCacheEntry::decode_npc1(&leaf_raw)?;
    let expected_key = cache_hamt_key(entry.key())?;
    if &expected_key != leaf_key {
        return Err(npc1_err(
            E_NPC1_KEY_MISMATCH,
            format!(
                "HAMT leaf key `{}` disagrees with decoded NPC1 key `{}`",
                leaf_key.to_hex(),
                expected_key.to_hex()
            ),
        ));
    }
    Ok(entry)
}

fn walk_verified_proof_cache_hamt<S: SlotStoragePort + ?Sized, A>(
    storage: &S,
    root: &Blake3Hex32,
    acc: &mut A,
    mut on_hamt_node: impl FnMut(&mut A, &Blake3Hex32),
    mut on_leaf: impl FnMut(&mut A, &Blake3Hex32, &ProofCacheEntry) -> Result<(), StoreError>,
) -> Result<(), StoreError> {
    let mut visited_nodes: BTreeSet<Blake3Hex32> = BTreeSet::new();
    let mut stack: Vec<(Blake3Hex32, [u8; MAX_HAMT_DEPTH], usize)> =
        alloc::vec![(root.clone(), [0u8; MAX_HAMT_DEPTH], 0)];
    while let Some((node_digest, path, depth)) = stack.pop() {
        if depth > MAX_HAMT_DEPTH {
            return Err(npc1_err(
                E_NPC1_WIRE_INVALID,
                format!("proof-cache HAMT exceeded MAX_HAMT_DEPTH ({MAX_HAMT_DEPTH})"),
            ));
        }
        if !visited_nodes.insert(node_digest.clone()) {
            return Err(npc1_err(
                E_NPC1_WIRE_INVALID,
                format!(
                    "proof-cache HAMT diamond-DAG shared node `{}` is forbidden",
                    node_digest.to_hex()
                ),
            ));
        }
        if visited_nodes.len() > MAX_HAMT_REACHABLE_BLOBS {
            return Err(StoreError::CapacityExceeded {
                kind: "proof_cache_hamt_nodes",
                max: MAX_HAMT_REACHABLE_BLOBS,
            });
        }
        let raw = storage.get_blob(&node_digest)?.ok_or_else(|| {
            npc1_err(
                E_NPC1_BLOB_MISSING,
                format!(
                    "proof-cache HAMT node blob `{}` missing from CAS",
                    node_digest.to_hex()
                ),
            )
        })?;
        verify_blob_digest(&node_digest, &raw)?;
        let node = decode_proof_cache_hamt_node(&raw)?;
        on_hamt_node(acc, &node_digest);
        match node {
            ProofCacheHamtNode::Leaf { key, val } => {
                validate_hamt_leaf_path_prefix(&key, &path[..depth])?;
                let entry = load_verified_cache_leaf(storage, &key, &val)?;
                on_leaf(acc, &val, &entry)?;
            }
            ProofCacheHamtNode::Internal { bitmap, children } => {
                push_stats_internal_children(bitmap, &children, path, depth, &mut stack)?;
            }
        }
    }
    Ok(())
}

fn push_stats_internal_children(
    bitmap: u16,
    children: &[Blake3Hex32],
    path: [u8; MAX_HAMT_DEPTH],
    depth: usize,
    stack: &mut Vec<(Blake3Hex32, [u8; MAX_HAMT_DEPTH], usize)>,
) -> Result<(), StoreError> {
    if depth >= MAX_HAMT_DEPTH {
        return Err(npc1_err(
            E_NPC1_WIRE_INVALID,
            format!("proof-cache HAMT internal node at MAX_HAMT_DEPTH ({MAX_HAMT_DEPTH})"),
        ));
    }
    let mut child_idx = 0usize;
    let mut pairs: Vec<(u8, Blake3Hex32)> = Vec::with_capacity(children.len());
    for nib in 0u8..16u8 {
        let bit = 1u16 << u32::from(nib);
        if (bitmap & bit) != 0 {
            pairs.push((nib, children[child_idx].clone()));
            child_idx = child_idx.saturating_add(1);
        }
    }
    for (nib, child) in pairs.into_iter().rev() {
        let mut next_path = path;
        next_path[depth] = nib;
        stack.push((child, next_path, depth.saturating_add(1)));
    }
    Ok(())
}

/// Directly walk HAMT internal and leaf nodes under `cache_root`, verifying every HAMT node,
/// nibble path prefix, strict `NPC1` leaf value (rejecting `NMD1` or arbitrary blobs in leaf
/// positions), and `cache_hamt_key(entry.key()) == leaf_key` binding fail-closed.
pub fn collect_proof_cache_stats<S: SlotStoragePort>(
    storage: &S,
    cache_root: Option<&Blake3Hex32>,
) -> Result<ProofCacheStats, StoreError> {
    let mut stats = ProofCacheStats {
        total_entries: 0,
        option_b_proofs: 0,
        silicon_fuzz: 0,
        pure_tests: 0,
        hamt_blobs: 0,
        execution_admitted: false,
    };
    let Some(root) = cache_root else {
        return Ok(stats);
    };
    walk_verified_proof_cache_hamt(
        storage,
        root,
        &mut stats,
        |st, _node_digest| {
            st.hamt_blobs = st.hamt_blobs.saturating_add(1);
        },
        |st, _leaf_val, entry| {
            st.total_entries = st.total_entries.saturating_add(1);
            match entry.payload().kind() {
                ProofCacheKind::OptionBProof => {
                    st.option_b_proofs = st.option_b_proofs.saturating_add(1);
                }
                ProofCacheKind::SiliconFuzz => {
                    st.silicon_fuzz = st.silicon_fuzz.saturating_add(1);
                }
                ProofCacheKind::PureTest => {
                    st.pure_tests = st.pure_tests.saturating_add(1);
                }
            }
            Ok(())
        },
    )?;
    Ok(stats)
}

/// Collect EVERY CAS blob digest reachable from an `NPC1` proof-cache HAMT `root` fail-closed:
/// every HAMT internal/leaf node, every `NPC1` leaf blob, AND every `OptionBProof`'s referenced
/// `npkg_v3_blob` and `proof_nld1_blob`.
pub fn collect_proof_cache_gc_roots<S: SlotStoragePort + ?Sized>(
    storage: &S,
    root: &Blake3Hex32,
    out: &mut BTreeSet<Blake3Hex32>,
) -> Result<(), StoreError> {
    walk_verified_proof_cache_hamt(
        storage,
        root,
        out,
        |set, node_digest| {
            set.insert(node_digest.clone());
        },
        |set, leaf_val, entry| {
            set.insert(leaf_val.clone());
            match entry.payload() {
                ProofCachePayload::OptionBProof {
                    npkg_v3_blob,
                    proof_nld1_blob,
                    semantics_blake3: _,
                    nanoda_stack_bytes: _,
                    con_ron_verified: _,
                    leanchecker_verified: _,
                    proven_step_bound: _,
                    proven_stack_bytes: _,
                } => {
                    entry.verify_blobs_present(storage)?;
                    set.insert(npkg_v3_blob.clone());
                    set.insert(proof_nld1_blob.clone());
                }
                ProofCachePayload::SiliconFuzz {
                    calls_executed: _,
                    guard_page_prot_none: _,
                    stack_poison_pattern: _,
                    mismatches: _,
                }
                | ProofCachePayload::PureTest {
                    input_digest: _,
                    output_digest: _,
                    passed: _,
                    step_count: _,
                } => {}
            }
            Ok(())
        },
    )
}
