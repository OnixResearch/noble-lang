#![forbid(unsafe_code)]
//! NSSA-1.5B Core Linked-ELF Primitives (`noble-pcc`).
//!
//! Sealed `VerifiedOleanBytes`, `CanonicalCalleeIdentifiers`, `AdmittedCalleeOlean`,
//! `VerifiedCallSiteInfo`, `parse_linked_witness_data_only`, `compute_linked_module_name`,
//! `all_callees_support_inclusive_resource_sound`, and consumer-owned
//! `render_linked_pcc_lean_and_canonical_stmt`. The legacy `verify-linked-pcc` / `list-contracts`
//! CLI runner, callee-binding reader, and store publishing live in `noble-pcc-legacy::pcc_linked`.

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};

use serde::{Deserialize, Serialize};

use noble_ssa::ir::blake3_domain;
use noble_ssa::nssa_call_ir::{
    BuiltinCalleeKind, CalleeMemoryEffect, CalleeOrigin, CalleeRecord, CalleeRegistry,
    CodeBodySubrange, EntryExtentPre, IsaRequirement, LinkedCallWitness, ParsedScalarCallFn,
    ResolvedCallee, ScalarCallStmt, LINKED_CALL_WITNESS_SCHEMA,
};
use noble_ssa::nssa_store_world_ir::validate_code_body_subranges;
use noble_ssa::pcc_ssa::PccElfError;

use crate::pcc_elf::{validate_carrier_fn_name, LeanTrustOptions};
use crate::release::custody::{LEGACY_DUAL_KERNEL_TRUST_MODEL, RELEASE_TRUST_MODEL};

/// Schema tag for `verify-linked-pcc` verification receipts.
pub const PCC_LINKED_RECEIPT_SCHEMA: &str = "noble-pcc-linked-verify/v1";

/// Schema tag for persisted `.olean` callee cryptographic binding sidecars.
pub const CALLEE_OLEAN_BINDING_SCHEMA: &str = "noble-pcc-callee-olean-binding/v1";

/// Domain tag for hashing consumer-generated Lean statement text (`stmt_blake3`).
pub const PCC_LINKED_STMT_DOMAIN: &str = "noble-pcc-linked-stmt/v1";

/// Domain tag for hashing the `X86_64CallLinkSem` Lean source closure.
pub const PCC_LINKED_SEMANTICS_DOMAIN: &str = "noble-pcc-linked-semantics/v1";

/// Compiled-in cryptographic BLAKE3 pin of the `X86_64CallLinkSem` + `X86_64ContractSwapSem`
/// Lean 4.35 semantics source closure (`CALL_LINK_LEAN_MODULES` under
/// `verification/gpu-lower/proofs/`).
///
/// Update this single constant whenever any module in `CALL_LINK_LEAN_MODULES` is updated on
/// `main`. Any `--proof-dir` whose semantics closure hash disagrees is rejected fail-closed with
/// `E_PCC_SEMANTICS_PIN_MISMATCH` unless `--allow-unpinned-semantics` is explicitly passed (which
/// marks `trust_model = "unpinned-dev"`).
pub const PINNED_CALL_LINK_SEMANTICS_BLAKE3: &str =
    "9033c506efb2a2a2a736514f16280397f973ae221ac722a5d9d9fbed31b53497";

/// Schema tag for the base `.olean` cache sidecar manifest written by `ensure_call_link_oleans`.
pub const BASE_OLEANS_MANIFEST_SCHEMA: &str = "noble-pcc-calllink-base-oleans/v1";

/// Filename of the cryptographic sidecar manifest stored inside the base `.olean` cache dir.
pub const BASE_OLEANS_MANIFEST_FILENAME: &str = "base-oleans-manifest.json";

/// Domain tag for authenticating `BaseOleansManifest`.
pub const BASE_OLEANS_MANIFEST_DOMAIN: &str = "noble-pcc-calllink-base-oleans-manifest/v1";

/// Domain tag for hashing a certified callee's exported contract digest.
pub const PCC_CALLEE_CONTRACT_DOMAIN: &str = "noble-pcc-callee-contract/v1";

/// Domain tag for binding a persisted callee `.olean` to `(ssa_blake3, text_blake3, contract_digest, semantics_closure_blake3)`.
pub const PCC_CALLEE_OLEAN_BINDING_DOMAIN: &str = "noble-pcc-linked-olean-binding/v1";

/// Maximum feasible stack headroom ceiling used by `validate_entry_extent_pre_non_vacuous` (64 MiB).
pub const DEFAULT_MAX_FEASIBLE_STACK_BYTES: usize = 64 * 1024 * 1024;

/// Strict 8 MB stack size enforced for `nanoda_bin` (`AGENTS.md §5.1`).
pub const NANODA_STRICT_STACK_BYTES: u64 = 8_388_608;

/// Chunk size (in bytes) for Lean `List (List UInt8)` byte literals (ensures `O(N)` `nanoda_bin` 8 MB stack).
pub const LEAN_CODE_CHUNK_BYTES: usize = 32;

/// Default Lean timeout (ms) for linked-binary verification.
pub const DEFAULT_LINKED_LEAN_TIMEOUT_MS: u64 = 120_000;

/// Strict topological order of Lean modules required by `X86_64CallLinkSem` + `X86_64ContractSwapSem`.
pub const CALL_LINK_LEAN_MODULES: &[&str] = &[
    "NobleMemSem",
    "X86_64MemSem",
    "X86_64LoopInv",
    "X86_64Avx2Sem",
    "X86_64Fnv1aSem",
    "X86_64MemEqSem",
    "X86_64CksumSem",
    "X86_64RespIndexSem",
    "X86_64CallLinkSem",
    "X86_64ContractSwapSem",
];

const ALLOWED_WITNESS_KEYS: &[&str] = &[
    "schema",
    "fn_name",
    "caller_len",
    "linked_text_len",
    "frame_bytes",
    "static_stack_bound_bytes",
    "callees",
];

const ALLOWED_WITNESS_CALLEE_KEYS: &[&str] = &[
    "callee_idx",
    "name",
    "ssa_blake3",
    "raw_text_blake3",
    "text_blake3",
    "target_offset",
    "byte_len",
    "arity",
    "static_stack_bytes",
    "contract_blake3",
];

/// Verifier-emitted canonical call-site-to-callee binding in deterministic source order
/// (`site_0`, `site_1`, ...) for exact 1-to-1 site-level linkset depgraph closure (R23 P1 #1).
///
/// Two genuine call sites invoking the same callee emit two distinct entries (`site_0`, `site_1`)
/// pointing to that callee's index and hashes.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct VerifiedCallSiteInfo {
    pub site_id: String,
    pub callee_index: usize,
    pub callee_fn: String,
    pub callee_code_blake3: String,
    pub callee_ssa_blake3: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub callee_contract_blake3: Option<String>,
}

/// Parse an untrusted `LinkedCallWitness` JSON payload fail-closed.
/// Rejects any forbidden tactic/Lean fields or unknown keys with `E_PCC_UNTRUSTED_TACTIC_FORBIDDEN`.
pub fn parse_linked_witness_data_only(raw_json: &str) -> Result<LinkedCallWitness, PccElfError> {
    let val: serde_json::Value = serde_json::from_str(raw_json).map_err(|e| {
        PccElfError::new(
            "E_PCC_INVALID_WITNESS",
            format!("invalid JSON in linked call witness: {e}"),
        )
    })?;
    let obj = val.as_object().ok_or_else(|| {
        PccElfError::new(
            "E_PCC_INVALID_WITNESS",
            "linked call witness JSON must be an object",
        )
    })?;
    for forbidden in ["lean_proof_tactic", "lean_stub", "lean_source", "proof_script"] {
        if obj.contains_key(forbidden) {
            return Err(PccElfError::new(
                "E_PCC_UNTRUSTED_TACTIC_FORBIDDEN",
                format!("witness carries forbidden field `{forbidden}`; witness must be strictly data-only"),
            ));
        }
    }
    let schema = obj.get("schema").and_then(|v| v.as_str());
    if schema != Some(LINKED_CALL_WITNESS_SCHEMA) {
        return Err(PccElfError::new(
            "E_PCC_UNTRUSTED_TACTIC_FORBIDDEN",
            format!(
                "unsupported witness schema {schema:?} (expected `{LINKED_CALL_WITNESS_SCHEMA}`)"
            ),
        ));
    }
    for key in obj.keys() {
        if !ALLOWED_WITNESS_KEYS.contains(&key.as_str()) {
            return Err(PccElfError::new(
                "E_PCC_UNTRUSTED_TACTIC_FORBIDDEN",
                format!("witness carries forbidden unknown key `{key}`"),
            ));
        }
    }
    if let Some(arr) = obj.get("callees").and_then(|v| v.as_array()) {
        for (i, item) in arr.iter().enumerate() {
            let Some(cobj) = item.as_object() else {
                return Err(PccElfError::new(
                    "E_PCC_INVALID_WITNESS",
                    format!("witness callees[{i}] must be a JSON object"),
                ));
            };
            for key in cobj.keys() {
                if !ALLOWED_WITNESS_CALLEE_KEYS.contains(&key.as_str()) {
                    return Err(PccElfError::new(
                        "E_PCC_UNTRUSTED_TACTIC_FORBIDDEN",
                        format!("witness callees[{i}] carries forbidden unknown key `{key}`"),
                    ));
                }
            }
        }
    }
    serde_json::from_value(val).map_err(|e| {
        PccElfError::new(
            "E_PCC_INVALID_WITNESS",
            format!("invalid LinkedCallWitness structure: {e}"),
        )
    })
}

// ============================================================================
// Round-9 TCB Hygiene: Hardened `.olean` Callee Binding, Non-Vacuous `EntryExtentPre`,
// and Witness Stack-Bound Verification
// ============================================================================

/// Authenticated in-memory `.olean` bytes with a private constructor so staging and
/// `--register-store` publication can ONLY consume bytes that were either freshly compiled in a
/// private sandbox or authenticated against a cryptographic BLAKE3 pin (making destination re-read
/// a Rust compile error).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedOleanBytes {
    bytes: Vec<u8>,
    blake3: String,
}

impl VerifiedOleanBytes {
    /// Read and hash an `.olean` produced inside a private sandbox directory.
    pub(crate) fn from_private_sandbox_build(path: &Path) -> Result<Self, PccElfError> {
        let bytes = fs::read(path).map_err(|e| {
            PccElfError::new(
                "E_PCC_TEMP_IO",
                format!(
                    "failed reading private sandbox olean `{}`: {e}",
                    path.display()
                ),
            )
        })?;
        let blake3 = blake3::hash(&bytes).to_hex().to_string();
        Ok(Self { bytes, blake3 })
    }

    /// Authenticate `.olean` bytes against an expected BLAKE3 digest fail-closed.
    pub(crate) fn from_authenticated_bytes(
        bytes: Vec<u8>,
        expected_blake3: &str,
        err_code: &'static str,
        context: &str,
    ) -> Result<Self, PccElfError> {
        let actual = blake3::hash(&bytes).to_hex().to_string();
        if actual != expected_blake3 {
            return Err(PccElfError::new(
                err_code,
                format!(
                    "{context}: expected BLAKE3 {expected_blake3}, actual BLAKE3 is {actual}"
                ),
            ));
        }
        Ok(Self {
            bytes,
            blake3: actual,
        })
    }

    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes
    }

    pub fn blake3(&self) -> &str {
        &self.blake3
    }
}

/// Consumer-derived canonical Lean identifiers for a `CalleeOrigin::CertifiedCaller`.
///
/// Constructible ONLY from a validated `lean_module` (and checked against disk records via
/// `derive_and_validate`), NEVER directly from untrusted disk strings. The Lean renderer accepts
/// `&CanonicalCalleeIdentifiers` so unvalidated/swapped `lean_linked_callee_fn`,
/// `lean_frame_theorem`, or `lean_resource_theorem` identifiers are a Rust compile error.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CanonicalCalleeIdentifiers {
    lean_module: String,
    lean_linked_callee_fn: String,
    lean_frame_theorem: String,
    lean_resource_theorem: String,
}

impl CanonicalCalleeIdentifiers {
    /// Derive canonical lifted Lean identifiers strictly from a validated `lean_module`.
    pub fn from_validated_module(lean_module: &str) -> Result<Self, PccElfError> {
        validate_carrier_fn_name(lean_module)?;
        Ok(Self {
            lean_module: lean_module.to_string(),
            lean_linked_callee_fn: format!("{lean_module}_as_linked_callee"),
            lean_frame_theorem: format!("{lean_module}_lifted_frame_preserving"),
            lean_resource_theorem: format!("{lean_module}_lifted_resource_sound"),
        })
    }

    /// Derive canonical identifiers from `lean_module` and fail-closed with
    /// `E_PCC_CALLEE_BINDING_MISMATCH` if any persisted record field deviates or omits
    /// `lean_resource_theorem`.
    pub fn derive_and_validate(
        lean_module: &str,
        record_linked_callee_fn: &str,
        record_frame_theorem: &str,
        record_resource_theorem: Option<&str>,
    ) -> Result<Self, PccElfError> {
        let canon = Self::from_validated_module(lean_module).map_err(|e| {
            PccElfError::new(
                "E_PCC_CALLEE_BINDING_MISMATCH",
                format!("invalid certified callee lean_module `{lean_module}`: {}", e.message),
            )
        })?;
        if record_linked_callee_fn != canon.lean_linked_callee_fn {
            return Err(PccElfError::new(
                "E_PCC_CALLEE_BINDING_MISMATCH",
                format!(
                    "certified callee `{lean_module}` lean_linked_callee_fn `{record_linked_callee_fn}` disagrees with canonical `{}`",
                    canon.lean_linked_callee_fn
                ),
            ));
        }
        if record_frame_theorem != canon.lean_frame_theorem {
            return Err(PccElfError::new(
                "E_PCC_CALLEE_BINDING_MISMATCH",
                format!(
                    "certified callee `{lean_module}` lean_frame_theorem `{record_frame_theorem}` disagrees with canonical `{}`",
                    canon.lean_frame_theorem
                ),
            ));
        }
        match record_resource_theorem {
            Some(res) if res == canon.lean_resource_theorem => Ok(canon),
            Some(res) => Err(PccElfError::new(
                "E_PCC_CALLEE_BINDING_MISMATCH",
                format!(
                    "certified callee `{lean_module}` lean_resource_theorem `{res}` disagrees with canonical `{}`",
                    canon.lean_resource_theorem
                ),
            )),
            None => Err(PccElfError::new(
                "E_PCC_CALLEE_BINDING_MISMATCH",
                format!(
                    "certified callee `{lean_module}` missing required lean_resource_theorem `{}`",
                    canon.lean_resource_theorem
                ),
            )),
        }
    }

    pub fn lean_module(&self) -> &str {
        &self.lean_module
    }

    pub fn lean_linked_callee_fn(&self) -> &str {
        &self.lean_linked_callee_fn
    }

    pub fn lean_frame_theorem(&self) -> &str {
        &self.lean_frame_theorem
    }

    pub fn lean_resource_theorem(&self) -> &str {
        &self.lean_resource_theorem
    }
}

/// Domain tag for non-colliding linked `.olean` module identity (`NoblePccLinked_<16hex>`).
/// Commits to the full semantic contract + linked text digest + semantics closure digest so
/// two distinct contracts for identical machine bytes NEVER share a `.olean` filename!
pub const PCC_LINKED_MODULE_IDENTITY_DOMAIN: &str = "noble-linked-module/v1";

/// Exhaustively append every field of `ParsedScalarCallFn` (ZERO `..` wildcard) into `buf`
/// so adding any field to `ParsedScalarCallFn` is an immediate Rust compile error.
pub fn append_parsed_scalar_call_fn_canonical(
    buf: &mut Vec<u8>,
    parsed_fn: &ParsedScalarCallFn,
) -> Result<(), PccElfError> {
    let ParsedScalarCallFn {
        fn_name,
        params,
        entry_pre,
        prog,
        callees,
        depth,
        canonical_ssa_blake3,
    } = parsed_fn;

    buf.extend_from_slice(fn_name.as_bytes());
    buf.push(0);
    buf.extend_from_slice(&(*depth as u64).to_le_bytes());
    buf.extend_from_slice(canonical_ssa_blake3.as_bytes());
    buf.push(0);

    for (label, bytes) in [
        (
            "params",
            serde_json::to_vec(params).map_err(|e| {
                PccElfError::new(
                    "E_PCC_LINKED_OLEAN_HASH_MISMATCH",
                    format!("failed serializing callee params for contract digest: {e}"),
                )
            })?,
        ),
        (
            "entry_pre",
            serde_json::to_vec(entry_pre).map_err(|e| {
                PccElfError::new(
                    "E_PCC_LINKED_OLEAN_HASH_MISMATCH",
                    format!("failed serializing callee entry_pre for contract digest: {e}"),
                )
            })?,
        ),
        (
            "prog",
            serde_json::to_vec(prog).map_err(|e| {
                PccElfError::new(
                    "E_PCC_LINKED_OLEAN_HASH_MISMATCH",
                    format!("failed serializing callee prog for contract digest: {e}"),
                )
            })?,
        ),
        (
            "callees",
            serde_json::to_vec(callees).map_err(|e| {
                PccElfError::new(
                    "E_PCC_LINKED_OLEAN_HASH_MISMATCH",
                    format!("failed serializing callee dependency graph for contract digest: {e}"),
                )
            })?,
        ),
    ] {
        buf.extend_from_slice(label.as_bytes());
        buf.push(0);
        buf.extend_from_slice(&(bytes.len() as u64).to_le_bytes());
        buf.extend_from_slice(&bytes);
        buf.push(0);
    }
    Ok(())
}

/// Compute the deterministic, non-colliding Lean module name `NoblePccLinked_<16hex>` keyed on
/// `blake3("noble-linked-module/v1", semantic_contract_digest || linked_text_blake3 || semantics_blake3)[..16]`.
///
/// Never keys on `blake3(linked_bytes)[..16]` alone: two distinct contracts (e.g. different
/// `entry_pre` bounds, stack ceilings, or callees) for identical machine bytes produce distinct
/// module names and coexist cleanly in the same callee store without overwriting each other.
pub fn compute_linked_module_name(
    parsed_fn: &ParsedScalarCallFn,
    arity: usize,
    static_stack_bytes: usize,
    memory_effect: CalleeMemoryEffect,
    isa_required: IsaRequirement,
    linked_text_blake3: &str,
    semantics_blake3: &str,
) -> Result<String, PccElfError> {
    let mut sem_buf = Vec::new();
    sem_buf.extend_from_slice(&(arity as u64).to_le_bytes());
    sem_buf.extend_from_slice(&(static_stack_bytes as u64).to_le_bytes());
    sem_buf.push(memory_effect.canonical_tag());
    sem_buf.push(0);
    sem_buf.extend_from_slice(isa_required.as_str().as_bytes());
    sem_buf.push(0);
    append_parsed_scalar_call_fn_canonical(&mut sem_buf, parsed_fn)?;
    let semantic_contract_digest = blake3_domain(PCC_CALLEE_CONTRACT_DOMAIN, &sem_buf);

    let mut mod_buf = Vec::new();
    mod_buf.extend_from_slice(semantic_contract_digest.as_bytes());
    mod_buf.push(0);
    mod_buf.extend_from_slice(linked_text_blake3.as_bytes());
    mod_buf.push(0);
    mod_buf.extend_from_slice(semantics_blake3.as_bytes());
    let mod_hash = blake3_domain(PCC_LINKED_MODULE_IDENTITY_DOMAIN, &mod_buf);
    Ok(format!("NoblePccLinked_{}", &mod_hash[..16]))
}

/// Authenticated in-memory `.olean` payload for an explicitly admitted `CertifiedCaller`
/// ready to be staged into the private read-only sandbox `staged_base/` directory (zero TOCTOU).
///
/// Strictly private fields — constructible ONLY via sealed sidecar/trust-model/store
/// authentication inside `noble-pcc::pcc_linked` (`verify_and_read_certified_callee_olean_binding_with_trust`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdmittedCalleeOlean {
    lean_module: String,
    olean: VerifiedOleanBytes,
}

impl AdmittedCalleeOlean {
    pub(crate) fn from_verified(
        canon_ids: &CanonicalCalleeIdentifiers,
        olean: VerifiedOleanBytes,
    ) -> Self {
        Self {
            lean_module: canon_ids.lean_module().to_string(),
            olean,
        }
    }

    pub fn lean_module(&self) -> &str {
        &self.lean_module
    }

    pub fn olean(&self) -> &VerifiedOleanBytes {
        &self.olean
    }

    pub fn olean_blake3(&self) -> &str {
        self.olean.blake3()
    }

    pub fn olean_bytes(&self) -> &[u8] {
        self.olean.as_bytes()
    }
}

/// Persisted consumer-owned cryptographic binding sidecar (`<lean_module>.olean.binding.json`)
/// pinning a certified caller's `.olean` to `(ssa_blake3, text_blake3, contract_digest,
/// semantics_closure_blake3)`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CalleeOleanBinding {
    pub schema: String,
    pub lean_module: String,
    pub olean_blake3: String,
    pub ssa_blake3: String,
    pub text_blake3: String,
    pub raw_text_blake3: String,
    pub contract_digest: String,
    pub semantics_closure_blake3: String,
    #[serde(default)]
    pub independent_kernel_verified: bool,
    #[serde(default)]
    pub trust_model: String,
    pub binding_blake3: String,
}

fn combine_callee_memory_effects(
    a: CalleeMemoryEffect,
    b: CalleeMemoryEffect,
) -> CalleeMemoryEffect {
    match (a, b) {
        (CalleeMemoryEffect::ReadOnly, other) | (other, CalleeMemoryEffect::ReadOnly) => other,
        (CalleeMemoryEffect::WritesOutOffsetsU64, _)
        | (_, CalleeMemoryEffect::WritesOutOffsetsU64) => CalleeMemoryEffect::WritesOutOffsetsU64,
        (CalleeMemoryEffect::WritesOutStatsU64, CalleeMemoryEffect::WritesOutStatsU64) => {
            CalleeMemoryEffect::WritesOutStatsU64
        }
    }
}

fn derive_resolved_callee_memory_effect_opt(
    callee: &ResolvedCallee,
    registry: Option<&CalleeRegistry>,
) -> CalleeMemoryEffect {
    if let Some(reg) = registry {
        if let Some(rec) = reg.all().iter().find(|r| {
            r.ssa_blake3 == callee.ssa_blake3 && r.raw_text_blake3 == callee.raw_text_blake3
        }) {
            return rec.memory_effect;
        }
    }
    match &callee.origin {
        CalleeOrigin::Builtin { kind } => match kind {
            BuiltinCalleeKind::Fnv1aHashU8
            | BuiltinCalleeKind::BytesEqAvx512
            | BuiltinCalleeKind::Rfc1071CksumU8 => CalleeMemoryEffect::ReadOnly,
            BuiltinCalleeKind::RespIndexLfAvx512 => CalleeMemoryEffect::WritesOutOffsetsU64,
            BuiltinCalleeKind::K1BaseScalar
            | BuiltinCalleeKind::K1FastBitmask
            | BuiltinCalleeKind::K1Avx2Lut => CalleeMemoryEffect::WritesOutStatsU64,
        },
        CalleeOrigin::CertifiedCaller {
            depth: _,
            lean_module: _,
            lean_linked_callee_fn: _,
            lean_frame_theorem: _,
            lean_resource_theorem: _,
            olean_dir: _,
            olean_blake3: _,
            parsed_fn,
        } => derive_caller_memory_effect_opt(parsed_fn, registry),
    }
}

pub fn derive_caller_memory_effect_opt(
    parsed: &ParsedScalarCallFn,
    registry: Option<&CalleeRegistry>,
) -> CalleeMemoryEffect {
    parsed.callees.iter().fold(CalleeMemoryEffect::ReadOnly, |acc, c| {
        combine_callee_memory_effects(acc, derive_resolved_callee_memory_effect_opt(c, registry))
    })
}

/// Recompute the expected non-colliding `NoblePccLinked_<16hex>` module name for a persisted
/// `CalleeOrigin::CertifiedCaller` record under `semantics_blake3`.
pub fn compute_linked_module_name_for_record(
    rec: &CalleeRecord,
    semantics_blake3: &str,
) -> Result<String, PccElfError> {
    let CalleeOrigin::CertifiedCaller {
        depth: _,
        lean_module: _,
        lean_linked_callee_fn: _,
        lean_frame_theorem: _,
        lean_resource_theorem: _,
        olean_dir: _,
        olean_blake3: _,
        parsed_fn,
    } = &rec.origin
    else {
        return Err(PccElfError::new(
            "E_PCC_LINKED_OLEAN_HASH_MISMATCH",
            "compute_linked_module_name_for_record called on non-CertifiedCaller",
        ));
    };
    compute_linked_module_name(
        parsed_fn,
        rec.arity,
        rec.static_stack_bytes,
        rec.memory_effect,
        rec.isa_required,
        &rec.text_blake3,
        semantics_blake3,
    )
}

/// Compute a canonical domain-separated BLAKE3 digest of a certified callee's exported contract.
/// Exhaustively destructures EVERY field (ZERO `..` wildcards).
pub fn compute_callee_contract_digest(rec: &CalleeRecord) -> Result<String, PccElfError> {
    let CalleeRecord {
        origin,
        canonical_name,
        depth,
        ssa_blake3,
        stmt_blake3,
        semantics_blake3,
        raw_text_blake3,
        lean_contract_ident,
        lean_theorem,
        canonical_ssa_source,
        text_bytes,
        text_hex,
        text_blake3,
        body_subranges,
        arity,
        static_stack_bytes,
        memory_effect,
        precond_summary,
        isa_required,
        independent_kernel_verified,
        trust_model,
        export_blake3,
    } = rec;
    let _ = (canonical_ssa_source, text_bytes, text_hex, precond_summary);

    let mut buf = Vec::new();
    buf.extend_from_slice(canonical_name.as_bytes());
    buf.push(0);
    buf.extend_from_slice(&(*depth as u64).to_le_bytes());
    buf.extend_from_slice(&(*arity as u64).to_le_bytes());
    buf.extend_from_slice(&(*static_stack_bytes as u64).to_le_bytes());
    buf.push(memory_effect.canonical_tag());
    buf.push(0);
    for s in [
        isa_required.as_str(),
        ssa_blake3.as_str(),
        stmt_blake3.as_str(),
        semantics_blake3.as_str(),
        raw_text_blake3.as_str(),
        text_blake3.as_str(),
    ] {
        buf.extend_from_slice(s.as_bytes());
        buf.push(0);
    }
    buf.extend_from_slice(&(body_subranges.len() as u64).to_le_bytes());
    for sub in body_subranges {
        let CodeBodySubrange { start_offset, end_offset } = *sub;
        buf.extend_from_slice(&start_offset.to_le_bytes());
        buf.extend_from_slice(&end_offset.to_le_bytes());
    }
    buf.extend_from_slice(lean_contract_ident.as_bytes());
    buf.push(0);
    buf.extend_from_slice(lean_theorem.as_bytes());
    buf.push(0);
    buf.push(u8::from(*independent_kernel_verified));
    buf.extend_from_slice(trust_model.as_bytes());
    buf.push(0);
    match export_blake3 {
        Some(exp) => { buf.push(1); buf.extend_from_slice(exp.as_bytes()); }
        None => buf.push(0),
    }
    buf.push(0);
    match origin {
        CalleeOrigin::Builtin { kind } => {
            buf.push(0);
            buf.extend_from_slice(format!("{kind:?}").as_bytes());
        }
        CalleeOrigin::CertifiedCaller {
            depth: origin_depth,
            lean_module,
            lean_linked_callee_fn,
            lean_frame_theorem,
            lean_resource_theorem,
            olean_dir,
            olean_blake3,
            parsed_fn,
        } => {
            buf.push(1);
            buf.extend_from_slice(&(*origin_depth as u64).to_le_bytes());
            for s in [lean_module.as_str(), lean_linked_callee_fn.as_str(), lean_frame_theorem.as_str()] {
                buf.extend_from_slice(s.as_bytes());
                buf.push(0);
            }
            match lean_resource_theorem {
                Some(res_thm) => { buf.push(1); buf.extend_from_slice(res_thm.as_bytes()); }
                None => buf.push(0),
            }
            buf.push(0);
            let _ = (olean_dir, olean_blake3);
            append_parsed_scalar_call_fn_canonical(&mut buf, parsed_fn)?;
        }
    }
    Ok(blake3_domain(PCC_CALLEE_CONTRACT_DOMAIN, &buf))
}

/// Inputs for `compute_callee_olean_binding_blake3`.
pub struct CalleeOleanBindingDigestInput<'a> {
    pub olean_blake3: &'a str,
    pub ssa_blake3: &'a str,
    pub text_blake3: &'a str,
    pub contract_digest: &'a str,
    pub semantics_closure_blake3: &'a str,
    pub lean_module: &'a str,
    pub independent_kernel_verified: bool,
    pub trust_model: &'a str,
}

pub fn compute_callee_olean_binding_blake3(input: CalleeOleanBindingDigestInput<'_>) -> String {
    let CalleeOleanBindingDigestInput {
        olean_blake3,
        ssa_blake3,
        text_blake3,
        contract_digest,
        semantics_closure_blake3,
        lean_module,
        independent_kernel_verified,
        trust_model,
    } = input;
    let ind_flag = if independent_kernel_verified { "1" } else { "0" };
    let mut buf = Vec::new();
    for part in [
        olean_blake3, ssa_blake3, text_blake3, contract_digest,
        semantics_closure_blake3, lean_module, ind_flag, trust_model,
    ] {
        buf.extend_from_slice(part.as_bytes());
        buf.push(0);
    }
    blake3_domain(PCC_CALLEE_OLEAN_BINDING_DOMAIN, &buf)
}

fn linked_hash_err(msg: impl Into<String>) -> PccElfError {
    PccElfError::new("E_PCC_LINKED_OLEAN_HASH_MISMATCH", msg)
}

fn read_regular_callee_file(path: &Path, label: &str) -> Result<Vec<u8>, PccElfError> {
    let meta = fs::symlink_metadata(path).map_err(|e| linked_hash_err(format!("missing {label} {}: {e}", path.display())))?;
    if meta.file_type().is_symlink() || !meta.is_file() {
        return Err(linked_hash_err(format!("{label} {} must be a regular non-symlink file", path.display())));
    }
    fs::read(path).map_err(|e| linked_hash_err(format!("failed reading {label} {}: {e}", path.display())))
}

/// Sealed `noble-pcc` authenticator verifying a persisted `CertifiedCaller`'s `.olean` file,
/// regular-file status, `CanonicalCalleeIdentifiers` (`validate_carrier_fn_name`), record
/// integrity, trust model, and cryptographic `.olean.binding.json` sidecar BEFORE returning
/// [`AdmittedCalleeOlean`] (closes Wave-5 audit `P1-1`).
pub fn verify_and_read_certified_callee_olean_binding_with_trust(
    rec: &CalleeRecord,
    expected_semantics_blake3: &str,
    trust: &LeanTrustOptions,
) -> Result<(PathBuf, AdmittedCalleeOlean), PccElfError> {
    let CalleeOrigin::CertifiedCaller {
        depth: _, lean_module, lean_linked_callee_fn, lean_frame_theorem,
        lean_resource_theorem, olean_dir, olean_blake3, parsed_fn,
    } = &rec.origin else {
        return Err(linked_hash_err("verify_certified_callee_olean_binding called on non-CertifiedCaller"));
    };

    // Enforces validate_carrier_fn_name(lean_module) + canonical theorem/callee names.
    let canon_ids = CanonicalCalleeIdentifiers::derive_and_validate(
        lean_module, lean_linked_callee_fn, lean_frame_theorem, lean_resource_theorem.as_deref(),
    )?;
    if rec.body_subranges.is_empty() {
        return Err(PccElfError::new("E_PCC_LINKED_MISSING_BODY_SUBRANGES", format!("certified callee `{}` has empty body_subranges", rec.canonical_name)));
    }
    validate_code_body_subranges(&rec.body_subranges, rec.text_bytes.len() as u64, &format!("certified callee `{}`", rec.canonical_name))
        .map_err(|e| PccElfError::new("E_PCC_LINKED_MISSING_BODY_SUBRANGES", e.message))?;
    CalleeRegistry::verify_record_integrity(rec)
        .map_err(|e| linked_hash_err(format!("certified callee `{}` record integrity failed: {e}", rec.canonical_name)))?;
    if rec.semantics_blake3 != expected_semantics_blake3 {
        return Err(linked_hash_err(format!("certified callee `{}` semantics_blake3 disagrees with expected", rec.canonical_name)));
    }
    if parsed_fn.canonical_ssa_blake3 != rec.ssa_blake3 {
        return Err(linked_hash_err(format!("certified callee `{}` parsed_fn SSA hash disagrees with record", rec.canonical_name)));
    }
    let expected_isa = parsed_fn.callees.iter().map(|c| c.isa_required).max().unwrap_or(IsaRequirement::BaselineX86_64);
    if rec.isa_required != expected_isa {
        return Err(linked_hash_err(format!("certified callee `{}` isa_required disagrees with derived", rec.canonical_name)));
    }
    if rec.memory_effect != derive_caller_memory_effect_opt(parsed_fn, None) {
        return Err(linked_hash_err(format!("certified callee `{}` memory_effect disagrees with derived", rec.canonical_name)));
    }
    if rec.raw_text_blake3.len() < 16 || canon_ids.lean_module() != compute_linked_module_name_for_record(rec, expected_semantics_blake3)? {
        return Err(linked_hash_err(format!("certified callee `{}` lean_module disagrees with hash-bound module", rec.canonical_name)));
    }
    let (Some(dir), Some(expected_olean_hash)) = (olean_dir.as_deref(), olean_blake3.as_deref()) else {
        return Err(linked_hash_err(format!("certified callee `{}` missing required olean_dir or olean_blake3 pin", rec.canonical_name)));
    };
    let expected_norm = crate::pcc_elf::normalize_hash_64_hex(expected_olean_hash, "certified callee olean_blake3")
        .map_err(|e| linked_hash_err(e.message))?;
    let olean_path = Path::new(dir).join(format!("{}.olean", canon_ids.lean_module()));
    let olean_bytes = read_regular_callee_file(&olean_path, "certified callee olean")?;
    let verified_olean = VerifiedOleanBytes::from_authenticated_bytes(
        olean_bytes, &expected_norm, "E_PCC_LINKED_OLEAN_HASH_MISMATCH", &format!("certified callee `{}` olean", rec.canonical_name),
    )?;
    if trust.expected_olean_blake3.get(canon_ids.lean_module()).is_some_and(|p| p != verified_olean.blake3()) {
        return Err(linked_hash_err(format!("certified callee `{}` olean hash disagrees with --expected-olean-blake3", canon_ids.lean_module())));
    }
    let binding_path = Path::new(dir).join(format!("{}.olean.binding.json", canon_ids.lean_module()));
    let binding_raw = String::from_utf8(read_regular_callee_file(&binding_path, "callee olean binding sidecar")?)
        .map_err(|e| linked_hash_err(format!("non-UTF8 sidecar {}: {e}", binding_path.display())))?;
    let binding: CalleeOleanBinding = serde_json::from_str(&binding_raw)
        .map_err(|e| linked_hash_err(format!("malformed sidecar {}: {e}", binding_path.display())))?;
    if !rec.independent_kernel_verified || !binding.independent_kernel_verified {
        return Err(PccElfError::new(
            "E_PCC_REGISTER_REQUIRES_INDEPENDENT_KERNEL",
            format!("certified callee `{}` lacks independent_kernel_verified=true provenance", rec.canonical_name),
        ));
    }
    if rec.trust_model.is_empty() || binding.trust_model != rec.trust_model {
        return Err(linked_hash_err(format!("certified callee `{}` trust_model mismatch", rec.canonical_name)));
    }
    if !(trust.allow_unpinned_semantics || trust.allow_unpinned_lean)
        && rec.trust_model != RELEASE_TRUST_MODEL
        && rec.trust_model != LEGACY_DUAL_KERNEL_TRUST_MODEL
    {
        return Err(PccElfError::new(
            "E_PCC_UNPINNED_CALLEE_STORE_ENTRY",
            format!("certified callee `{}` has non-pinned trust_model `{}`", rec.canonical_name, rec.trust_model),
        ));
    }
    let expected_contract_digest = compute_callee_contract_digest(rec)?;
    let expected_binding_blake3 = compute_callee_olean_binding_blake3(CalleeOleanBindingDigestInput {
        olean_blake3: verified_olean.blake3(), ssa_blake3: &rec.ssa_blake3, text_blake3: &rec.text_blake3,
        contract_digest: &expected_contract_digest, semantics_closure_blake3: expected_semantics_blake3,
        lean_module: canon_ids.lean_module(), independent_kernel_verified: rec.independent_kernel_verified, trust_model: &rec.trust_model,
    });
    if binding.schema != CALLEE_OLEAN_BINDING_SCHEMA || binding.lean_module != canon_ids.lean_module()
        || binding.olean_blake3 != verified_olean.blake3() || binding.ssa_blake3 != rec.ssa_blake3
        || binding.text_blake3 != rec.text_blake3 || binding.raw_text_blake3 != rec.raw_text_blake3
        || binding.contract_digest != expected_contract_digest || binding.semantics_closure_blake3 != expected_semantics_blake3
        || !binding.independent_kernel_verified || binding.trust_model != rec.trust_model
        || binding.binding_blake3 != expected_binding_blake3
    {
        return Err(linked_hash_err(format!("callee olean `{}.olean` cryptographic binding mismatch", canon_ids.lean_module())));
    }
    if let Some(rest) = rec.precond_summary.split("binding=").nth(1) {
        if rest.split([')', ';', ' ']).next().unwrap_or("") != expected_binding_blake3 {
            return Err(linked_hash_err(format!("callee `{}` precond_summary binding pin mismatch", rec.canonical_name)));
        }
    }
    Ok((PathBuf::from(dir), AdmittedCalleeOlean::from_verified(&canon_ids, verified_olean)))
}

fn fmt_lean_stmt(stmt: &ScalarCallStmt, out: &mut String, indent: usize) {
    match stmt {
        ScalarCallStmt::Nop => out.push_str(".nop"),
        ScalarCallStmt::SetConst { dst, imm } => out.push_str(&format!(".setConst {dst} (0x{imm:016x}#64)")),
        ScalarCallStmt::Copy { dst, src } => out.push_str(&format!(".copy {dst} {src}")),
        ScalarCallStmt::BinOp { op, dst, lhs, rhs } => out.push_str(&format!(".binOp {} {dst} {lhs} {rhs}", op.lean_ctor())),
        ScalarCallStmt::Load { width, dst, base, idx } => out.push_str(&format!(".load {} {dst} {base} {idx}", width.lean_ctor())),
        ScalarCallStmt::Call { dst, callee_idx, callee_hash, args } => {
            let joined = args.iter().map(usize::to_string).collect::<Vec<_>>().join(", ");
            out.push_str(&format!(".call {dst} {callee_idx} \"{callee_hash}\" [{joined}]"));
        }
        ScalarCallStmt::IfNz { cond, then_body, else_body } => {
            let pad = " ".repeat(indent);
            out.push_str(&format!(".ifNz {cond}\n{pad}("));
            fmt_lean_stmt(then_body, out, indent + 2);
            out.push_str(&format!(")\n{pad}("));
            fmt_lean_stmt(else_body, out, indent + 2);
            out.push(')');
        }
        ScalarCallStmt::ForLoop { count_slot, iter_slot, body } => {
            let pad = " ".repeat(indent);
            out.push_str(&format!(".forLoop {count_slot} {iter_slot}\n{pad}("));
            fmt_lean_stmt(body, out, indent + 2);
            out.push(')');
        }
        ScalarCallStmt::Pair(a, b) => {
            let pad = " ".repeat(indent);
            out.push_str(&format!(".pair\n{pad}("));
            fmt_lean_stmt(a, out, indent + 2);
            out.push_str(&format!(")\n{pad}("));
            fmt_lean_stmt(b, out, indent + 2);
            out.push(')');
        }
    }
}

fn fmt_lean_entry_pre(pre: &EntryExtentPre, out: &mut String) {
    let join_pairs = |xs: &[(usize, u64)]| xs.iter().map(|(a, n)| format!("({a}, {n})")).collect::<Vec<_>>().join(", ");
    let slices = pre.readable_slices.iter().map(|(p, l, m)| format!("({p}, {l}, {m})")).collect::<Vec<_>>().join(", ");
    let opt = |v: Option<u64>| v.map_or_else(|| "none".to_string(), |x| format!("some {x}"));
    let tables = pre.readable_tables.iter().map(|t| format!(
        "{{ baseArgIdx := {}, maskArgIdx := {}, strideShift := {}, maxMask := {}, indirPtrOff := {}, indirLenOff := {} }}",
        t.base_arg_idx, t.mask_arg_idx, t.stride_shift, t.max_mask, opt(t.indir_ptr_off), opt(t.indir_len_off)
    )).collect::<Vec<_>>().join(", ");
    let bounds = pre.arg_bounds.iter().map(|(a, lo, hi)| format!("({a}, {lo}, {hi})")).collect::<Vec<_>>().join(", ");
    out.push_str(&format!(
        "  {{ readableConst := [{}],\n    writableConst := [{}],\n    readableSlices := [{slices}],\n    readableTables := [{tables}],\n    argBounds := [{bounds}] }}\n",
        join_pairs(&pre.readable_const),
        join_pairs(&pre.writable_const),
    ));
}

fn fmt_lean_chunks(def_name: &str, bytes: &[u8], out: &mut String) {
    out.push_str(&format!("def {def_name} : List (List UInt8) := [\n"));
    let chunks: Vec<&[u8]> = bytes.chunks(LEAN_CODE_CHUNK_BYTES).collect();
    for (ci, chunk) in chunks.iter().enumerate() {
        let vals = chunk.iter().map(|b| format!("0x{b:02x}")).collect::<Vec<_>>().join(", ");
        let comma = if ci + 1 < chunks.len() { "," } else { "" };
        out.push_str(&format!("  [{vals}]{comma}\n"));
    }
    out.push_str("]\n\n");
}

/// Returns `true` when every callee in `parsed.callees` carries a proved `CalleeResourceSound`
/// theorem (either a built-in proved leaf kernel or a lifted `CertifiedCaller` exporting
/// `caller_to_callee_contract_resource_sound`), allowing consumer statement generation to emit
/// the companion `_inclusive_resource_sound` theorem invoking `validateLinkedBinary_inclusive_sound`
/// (`totalSteps ≤ inclusiveStepBound`, unit: modeled x86-64 machine instructions / abstract steps, never OoO cycles).
pub fn all_callees_support_inclusive_resource_sound(parsed: &ParsedScalarCallFn) -> bool {
    parsed.callees.iter().all(|c| {
        matches!(
            &c.origin,
            CalleeOrigin::Builtin {
                kind: BuiltinCalleeKind::Fnv1aHashU8
                    | BuiltinCalleeKind::BytesEqAvx512
                    | BuiltinCalleeKind::Rfc1071CksumU8
                    | BuiltinCalleeKind::K1BaseScalar
                    | BuiltinCalleeKind::K1FastBitmask
                    | BuiltinCalleeKind::K1Avx2Lut
            } | CalleeOrigin::CertifiedCaller {
                lean_resource_theorem: Some(_),
                ..
            }
        )
    })
}

/// Emit a single lifted `CertifiedCaller` entry strictly from consumer-derived
/// `&CanonicalCalleeIdentifiers` (NEVER raw untrusted disk strings).
fn render_certified_callee_lean_entry(
    canon: &CanonicalCalleeIdentifiers,
    target_off: usize,
    comma: &str,
    out: &mut String,
    frame_proofs: &mut Vec<String>,
    resource_proofs: &mut Option<Vec<String>>,
) {
    out.push_str(&format!(
        "  {} {target_off} ymmInit zmmHiInit kInit{comma}\n",
        canon.lean_linked_callee_fn()
    ));
    frame_proofs.push(format!(
        "{} ymmInit zmmHiInit kInit",
        canon.lean_frame_theorem()
    ));
    if let Some(ref mut rp) = resource_proofs {
        rp.push(format!(
            "{} {target_off} ymmInit zmmHiInit kInit",
            canon.lean_resource_theorem()
        ));
    }
}

/// Consumer-owned Lean 4.35 verification module renderer (EXCLUSIVE to `noble-pcc`!).
///
/// Binds the consumer-parsed `ScalarCallProg` + `EntryExtentPre` directly against the
/// loader-view `PT_LOAD` bytes extracted from the ELF64 binary, proving:
/// - `validateLinkedBinary_sound` (`ExecLinkedBinary` on the real extracted linked image!)
/// - Companion `validateLinkedBinary_inclusive_sound` (`ExecLinkedBinaryResource` +
///   `totalSteps ≤ inclusiveStepBound`) whenever every callee is a built-in proved leaf kernel
/// - `checkProgSafe_sound` (`EntryPreSat → ProgSafe`)
/// - Exact `staticStackBound`
/// - When `export_lifted_callee == true`, ALSO exports `caller_to_callee_contract` so
///   Depth-3+ callers can import this module's `.olean` without re-checking it!
pub fn render_consumer_linked_pcc_lean(
    mod_prefix: &str,
    parsed: &ParsedScalarCallFn,
    resolved_offsets: &[usize],
    caller_bytes: &[u8],
    linked_image_bytes: &[u8],
    raw_linked_blake3: &str,
    export_lifted_callee: bool,
) -> Result<(String, usize), PccElfError> {
    validate_carrier_fn_name(mod_prefix)?;
    if parsed.callees.len() != resolved_offsets.len() {
        return Err(PccElfError::new(
            "E_PCC_LINKED_WITNESS_MISMATCH",
            format!(
                "callee count mismatch: parsed {} vs witness offsets {}",
                parsed.callees.len(),
                resolved_offsets.len()
            ),
        ));
    }

    let mut extra_imports: BTreeSet<String> = BTreeSet::new();
    for c in &parsed.callees {
        match &c.origin {
            CalleeOrigin::Builtin {
                kind:
                    BuiltinCalleeKind::K1BaseScalar
                    | BuiltinCalleeKind::K1FastBitmask
                    | BuiltinCalleeKind::K1Avx2Lut,
            } => {
                extra_imports.insert("X86_64ContractSwapSem".to_string());
            }
            CalleeOrigin::Builtin { .. } => {}
            CalleeOrigin::CertifiedCaller { lean_module, .. } => {
                validate_carrier_fn_name(lean_module)?;
                extra_imports.insert(lean_module.clone());
            }
        }
    }

    let mut out = String::with_capacity(linked_image_bytes.len() * 6 + 4096);
    out.push_str("import X86_64CallLinkSem\n");
    for imp in &extra_imports {
        out.push_str(&format!("import {imp}\n"));
    }
    out.push_str("\n/-!\n");
    out.push_str(&format!(
        "  Consumer-owned hash-pinned NSSA-1.5 PCC verification module `{mod_prefix}`.\n"
    ));
    out.push_str("  Generated EXCLUSIVELY by trusted `crates/noble-pcc` from:\n");
    out.push_str("  - Consumer-parsed `.nssa` AST + `EntryExtentPre`\n");
    out.push_str("  - Loader-view ELF64 `PT_LOAD` executable bytes\n");
    out.push_str("  - Trusted BLAKE3 callee contracts (leaf or lifted depth>=2 `.olean`s)\n");
    out.push_str("-/\n\n");
    out.push_str("open NobleMemSem X86_64MemSem X86_64Avx2Sem X86_64CallLinkSem\n\n");
    out.push_str("set_option maxRecDepth 4096\n\n");

    // 1. Program AST
    out.push_str(&format!("def {mod_prefix}Prog : ScalarCallProg :=\n"));
    out.push_str(&format!("  {{ numSlots := {},\n", parsed.prog.num_slots));
    out.push_str(&format!("    frameBytes := {},\n", parsed.prog.frame_bytes));
    out.push_str(&format!("    retSlot := {},\n", parsed.prog.ret_slot));
    out.push_str("    body := ");
    fmt_lean_stmt(&parsed.prog.body, &mut out, 6);
    out.push_str(" }\n\n");

    // 2. EntryExtentPre
    out.push_str(&format!("def {mod_prefix}EntryPre : EntryExtentPre :=\n"));
    fmt_lean_entry_pre(&parsed.entry_pre, &mut out);
    out.push('\n');

    // 3. Extracted loader-view caller & full linked-image byte chunks
    fmt_lean_chunks(&format!("{mod_prefix}CallerChunks"), caller_bytes, &mut out);
    fmt_lean_chunks(
        &format!("{mod_prefix}LinkedImageChunks"),
        linked_image_bytes,
        &mut out,
    );

    // 4. LinkedCallees (parameterized universally over arbitrary incoming SIMD/opmask state
    //    `(ymmInit, zmmHiInit, kInit)`, bound strictly to trusted leaf proofs or imported
    //    certified caller `.olean`s!)
    let mut frame_proofs: Vec<String> = Vec::with_capacity(parsed.callees.len());
    let mut resource_proofs: Option<Vec<String>> = Some(Vec::with_capacity(parsed.callees.len()));
    out.push_str(&format!(
        "noncomputable def {mod_prefix}LinkedCallees\n\
         \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
         \x20\x20List LinkedCallee := [\n"
    ));
    for (idx, (callee, &target_off)) in parsed
        .callees
        .iter()
        .zip(resolved_offsets.iter())
        .enumerate()
    {
        let comma = if idx + 1 < parsed.callees.len() { "," } else { "" };
        match &callee.origin {
            CalleeOrigin::Builtin { kind } => {
                let link_hash = callee.expected_call_hash();
                match kind {
                    BuiltinCalleeKind::K1BaseScalar
                    | BuiltinCalleeKind::K1FastBitmask
                    | BuiltinCalleeKind::K1Avx2Lut => {
                        let (entry_expr, res_proof) = match kind {
                            BuiltinCalleeKind::K1BaseScalar => (
                                format!(
                                    "X86_64ContractSwapSem.k1BaseLinkedCallee {target_off} \"{link_hash}\""
                                ),
                                format!(
                                    "X86_64ContractSwapSem.k1_base_resource_sound \"{link_hash}\""
                                ),
                            ),
                            BuiltinCalleeKind::K1FastBitmask => (
                                format!(
                                    "X86_64ContractSwapSem.k1FastLinkedCallee {target_off} \"{link_hash}\""
                                ),
                                format!(
                                    "X86_64ContractSwapSem.k1_fast_resource_sound \"{link_hash}\""
                                ),
                            ),
                            BuiltinCalleeKind::K1Avx2Lut => (
                                format!(
                                    "X86_64ContractSwapSem.k1Avx2LinkedCallee {target_off} \"{link_hash}\" ymmInit zmmHiInit kInit"
                                ),
                                format!(
                                    "X86_64ContractSwapSem.k1_avx2_resource_sound \"{link_hash}\" ymmInit zmmHiInit kInit"
                                ),
                            ),
                            _ => unreachable!(),
                        };
                        out.push_str(&format!("  {entry_expr}{comma}\n"));
                        frame_proofs.push(format!(
                            "X86_64ContractSwapSem.byteClassScanner_frame_preserving \"{link_hash}\""
                        ));
                        if let Some(ref mut rp) = resource_proofs {
                            rp.push(res_proof);
                        }
                    }
                    BuiltinCalleeKind::BytesEqAvx512 => {
                        out.push_str(&format!(
                            "  {{ targetOff := {target_off},\n    contract := bytesEqAvx512Contract (fnHash := \"{link_hash}\"),\n    calleeBytes := X86_64MemEqSem.bytesEqAvx512Bytes,\n    execFn := execBytesEqCalleeWithVec ymmInit zmmHiInit kInit,\n    peakStackFn := execBytesEqPeakStackWithVec ymmInit zmmHiInit kInit,\n    sound := bytes_eq_avx512_callee_sound_any_vec \"{link_hash}\" ymmInit zmmHiInit kInit }}{comma}\n"
                        ));
                        frame_proofs.push(format!("bytesEq_frame_preserving \"{link_hash}\""));
                        if let Some(ref mut rp) = resource_proofs {
                            rp.push(format!(
                                "bytes_eq_avx512_resource_sound_any_vec \"{link_hash}\" ymmInit zmmHiInit kInit"
                            ));
                        }
                    }
                    _ => {
                        let (contract_fn, bytes_ident, exec_ident, peak_ident, sound_fn, frame_fn, res_fn) =
                            match kind {
                                BuiltinCalleeKind::Fnv1aHashU8 => (
                                    "fnv1aHashU8Contract",
                                    "X86_64Fnv1aSem.fnv1aHashU8Bytes",
                                    "execFnv1aCallee",
                                    "execFnv1aPeakStack",
                                    "fnv1a_hash_u8_callee_sound",
                                    "fnv1a_frame_preserving",
                                    "fnv1a_hash_u8_resource_sound",
                                ),
                                BuiltinCalleeKind::Rfc1071CksumU8 => (
                                    "rfc1071CksumU8Contract",
                                    "X86_64CksumSem.rfc1071CksumBytes",
                                    "execCksumCallee",
                                    "execCksumPeakStack",
                                    "rfc1071_cksum_u8_callee_sound",
                                    "rfc1071_frame_preserving",
                                    "rfc1071_cksum_u8_resource_sound",
                                ),
                                BuiltinCalleeKind::RespIndexLfAvx512 => {
                                    return Err(PccElfError::new(
                                        "E_PCC_LINKED_UNSUPPORTED_CALLEE",
                                        "resp_index_lf_avx512 writes memory and requires explicit writable-frame lifting",
                                    ));
                                }
                                BuiltinCalleeKind::BytesEqAvx512
                                | BuiltinCalleeKind::K1BaseScalar
                                | BuiltinCalleeKind::K1FastBitmask
                                | BuiltinCalleeKind::K1Avx2Lut => unreachable!(),
                            };
                        out.push_str(&format!(
                            "  {{ targetOff := {target_off},\n    contract := {contract_fn} (fnHash := \"{link_hash}\"),\n    calleeBytes := {bytes_ident},\n    execFn := {exec_ident},\n    peakStackFn := {peak_ident},\n    sound := {sound_fn} (fnHash := \"{link_hash}\") }}{comma}\n"
                        ));
                        frame_proofs.push(format!("{frame_fn} \"{link_hash}\""));
                        if let Some(ref mut rp) = resource_proofs {
                            rp.push(format!("{res_fn} \"{link_hash}\""));
                        }
                    }
                }
            }
            CalleeOrigin::CertifiedCaller {
                depth: _,
                lean_module,
                lean_linked_callee_fn,
                lean_frame_theorem,
                lean_resource_theorem,
                olean_dir: _,
                olean_blake3: _,
                parsed_fn: _,
            } => {
                let canon_ids = CanonicalCalleeIdentifiers::derive_and_validate(
                    lean_module,
                    lean_linked_callee_fn,
                    lean_frame_theorem,
                    lean_resource_theorem.as_deref(),
                )?;
                render_certified_callee_lean_entry(
                    &canon_ids,
                    target_off,
                    comma,
                    &mut out,
                    &mut frame_proofs,
                    &mut resource_proofs,
                );
            }
        }
    }
    out.push_str("]\n\n");

    let max_callee_stack = parsed
        .callees
        .iter()
        .map(|c| 8 + c.effective_stack_bytes())
        .max()
        .unwrap_or(0);
    let static_stack = 8 + parsed.prog.frame_bytes + max_callee_stack;

    // 5. Reflective validations via closed-term `rfl` + O(1) congruence over `(ymmInit, zmmHiInit, kInit)`
    //    (ZERO per-function tactics; stays strictly O(N) for arbitrary-size callers under 8 MB `nanoda_bin`!)
    out.push_str(&format!(
        "theorem {mod_prefix}_link_table_eq\n\
         \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
         \x20\x20({mod_prefix}LinkedCallees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry =\n\
         \x20\x20({mod_prefix}LinkedCallees (fun _ => 0#256) (fun _ => 0#256) (fun _ => 0#64)).map LinkedCallee.toLinkEntry := rfl\n\n"
    ));
    out.push_str(&format!(
        "theorem {mod_prefix}_callees_stream_eq\n\
         \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64)\n\
         \x20\x20(cur : List UInt8) (rest : List (List UInt8)) (pc : Nat) :\n\
         \x20\x20validateCalleesStream ({mod_prefix}LinkedCallees ymmInit zmmHiInit kInit) cur rest pc =\n\
         \x20\x20validateCalleesStream ({mod_prefix}LinkedCallees (fun _ => 0#256) (fun _ => 0#256) (fun _ => 0#64)) cur rest pc := rfl\n\n"
    ));
    out.push_str(&format!(
        "theorem {mod_prefix}_linked_validated_closed :\n\
         \x20\x20validateLinkedBinary {mod_prefix}Prog ({mod_prefix}LinkedCallees (fun _ => 0#256) (fun _ => 0#256) (fun _ => 0#64)) {mod_prefix}CallerChunks {mod_prefix}LinkedImageChunks = true := rfl\n\n"
    ));
    out.push_str(&format!(
        "private theorem {mod_prefix}_validate_congr\n\
         \x20\x20(prog : ScalarCallProg) (c1 c2 : List LinkedCallee)\n\
         \x20\x20(callerChunks linkedImageChunks : List (List UInt8))\n\
         \x20\x20(hmap : c1.map LinkedCallee.toLinkEntry = c2.map LinkedCallee.toLinkEntry)\n\
         \x20\x20(hstream : ∀ cur rest pc, validateCalleesStream c1 cur rest pc = validateCalleesStream c2 cur rest pc) :\n\
         \x20\x20validateLinkedBinary prog c1 callerChunks linkedImageChunks =\n\
         \x20\x20validateLinkedBinary prog c2 callerChunks linkedImageChunks := by\n\
         \x20\x20unfold validateLinkedBinary\n\
         \x20\x20dsimp only\n\
         \x20\x20rw [hmap]\n\
         \x20\x20cases validateScalarCallProg prog (c2.map LinkedCallee.toLinkEntry) callerChunks with\n\
         \x20\x20| false => rfl\n\
         \x20\x20| true =>\n\
         \x20\x20\x20\x20cases validateCallerPrefix prog (c2.map LinkedCallee.toLinkEntry) linkedImageChunks with\n\
         \x20\x20\x20\x20| err => rfl\n\
         \x20\x20\x20\x20| ok cur3 rest3 pc3 => exact hstream cur3 rest3 pc3\n\n"
    ));
    out.push_str(&format!(
        "theorem {mod_prefix}_linked_validated\n\
         \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
         \x20\x20validateLinkedBinary {mod_prefix}Prog ({mod_prefix}LinkedCallees ymmInit zmmHiInit kInit) {mod_prefix}CallerChunks {mod_prefix}LinkedImageChunks = true :=\n\
         \x20\x20({mod_prefix}_validate_congr {mod_prefix}Prog ({mod_prefix}LinkedCallees ymmInit zmmHiInit kInit) ({mod_prefix}LinkedCallees (fun _ => 0#256) (fun _ => 0#256) (fun _ => 0#64)) {mod_prefix}CallerChunks {mod_prefix}LinkedImageChunks ({mod_prefix}_link_table_eq ymmInit zmmHiInit kInit) ({mod_prefix}_callees_stream_eq ymmInit zmmHiInit kInit)).trans {mod_prefix}_linked_validated_closed\n\n"
    ));
    out.push_str(&format!(
        "theorem {mod_prefix}_prog_safe\n\
         \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
         \x20\x20checkProgSafe {mod_prefix}Prog (({mod_prefix}LinkedCallees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry) {mod_prefix}EntryPre = true := by\n\
         \x20\x20rw [{mod_prefix}_link_table_eq ymmInit zmmHiInit kInit]\n\
         \x20\x20rfl\n\n"
    ));
    out.push_str(&format!(
        "theorem {mod_prefix}_static_stack_bound\n\
         \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
         \x20\x20staticStackBound {mod_prefix}Prog (({mod_prefix}LinkedCallees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry) = {static_stack} := by\n\
         \x20\x20rw [{mod_prefix}_link_table_eq ymmInit zmmHiInit kInit]\n\
         \x20\x20rfl\n\n"
    ));

    // 6. Callee frame-preservation discharge
    out.push_str(&format!(
        "theorem {mod_prefix}_callees_frame_preserving\n\
         \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
         \x20\x20∀ lc ∈ {mod_prefix}LinkedCallees ymmInit zmmHiInit kInit, CalleeFramePreserving lc.contract := by\n"
    ));
    crate::pcc_store_world::emit_lean_list_mem_proof(&mut out, "lc", "hlc", &format!("{mod_prefix}LinkedCallees"), &frame_proofs, "  ", true);

    // 7. Top-level ExecLinkedBinary + EntryPre->ProgSafe + stepBound + StackMemDisjoint theorem
    //    quantified UNIVERSALLY over arbitrary incoming vector & opmask state `(ymmInit, zmmHiInit, kInit)`!
    out.push_str(&format!(
        "theorem {mod_prefix}_linked_binary_sound\n\
         \x20\x20(ymmInit : YmmReg → Ymm)\n\
         \x20\x20(zmmHiInit : YmmReg → BitVec 256)\n\
         \x20\x20(kInit : KReg → BitVec 64)\n\
         \x20\x20(init : MemAbiInitState)\n\
         \x20\x20(writable : List MemRange)\n\
         \x20\x20(stackLimit : Nat)\n\
         \x20\x20(stackMem0 : Mem)\n\
         \x20\x20(halign : init.rsp0.toNat % 16 = 8)\n\
         \x20\x20(hstack : {static_stack} ≤ stackLimit)\n\
         \x20\x20(hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)\n\
         \x20\x20(hpre : EntryPreSat {mod_prefix}EntryPre init writable) :\n\
         \x20\x20let linkTable := ({mod_prefix}LinkedCallees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry\n\
         \x20\x20let spec := evalScalarCallProg {mod_prefix}Prog linkTable init.rdi init.rsi init.rdx init.rcx init.mem0\n\
         \x20\x20∀ (havoc : Nat → CallerSavedHavoc),\n\
         \x20\x20\x20\x20∃ (steps : Nat) (post : CallLinkState),\n\
         \x20\x20\x20\x20\x20\x20ExecLinkedBinary {mod_prefix}LinkedImageChunks.flatten ({mod_prefix}LinkedCallees ymmInit zmmHiInit kInit) havoc steps\n\
         \x20\x20\x20\x20\x20\x20\x20\x20(initCallLinkState init writable stackLimit stackMem0) post ∧\n\
         \x20\x20\x20\x20\x20\x20steps ≤ stepBound {mod_prefix}Prog linkTable init ∧\n\
         \x20\x20\x20\x20\x20\x20post.halted = true ∧\n\
         \x20\x20\x20\x20\x20\x20post.rax = spec.1 ∧\n\
         \x20\x20\x20\x20\x20\x20(∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧\n\
         \x20\x20\x20\x20\x20\x20memFramePreserved init.mem0 post.mem writable ∧\n\
         \x20\x20\x20\x20\x20\x20post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧\n\
         \x20\x20\x20\x20\x20\x20post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧\n\
         \x20\x20\x20\x20\x20\x20post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧\n\
         \x20\x20\x20\x20\x20\x20post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧\n\
         \x20\x20\x20\x20\x20\x20post.maxStackUsed ≤ {static_stack} := by\n\
         \x20\x20have hstack' : staticStackBound {mod_prefix}Prog (({mod_prefix}LinkedCallees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry) ≤ stackLimit := by\n\
         \x20\x20\x20\x20rw [{mod_prefix}_static_stack_bound ymmInit zmmHiInit kInit]; exact hstack\n\
         \x20\x20have hsafe := checkProgSafe_sound {mod_prefix}Prog (({mod_prefix}LinkedCallees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry) {mod_prefix}EntryPre\n\
         \x20\x20\x20\x20({mod_prefix}_prog_safe ymmInit zmmHiInit kInit) init writable hpre\n\
         \x20\x20have hres := validateLinkedBinary_sound {mod_prefix}Prog ({mod_prefix}LinkedCallees ymmInit zmmHiInit kInit) {mod_prefix}CallerChunks {mod_prefix}LinkedImageChunks\n\
         \x20\x20\x20\x20({mod_prefix}_linked_validated ymmInit zmmHiInit kInit) ({mod_prefix}_callees_frame_preserving ymmInit zmmHiInit kInit) init writable stackLimit stackMem0 halign hstack' hdisj hsafe\n\
         \x20\x20dsimp only at hres\n\
         \x20\x20rw [{mod_prefix}_static_stack_bound ymmInit zmmHiInit kInit] at hres\n\
         \x20\x20exact hres\n\n"
    ));

    // 7B. Companion inclusive resource-soundness theorem (`validateLinkedBinary_inclusive_sound`,
    //     concrete `lc.peakStackFn`, Depth-3+ nested fuel; unit: modeled x86-64 instructions / abstract steps, never OoO cycles)
    if let Some(ref res_proofs) = resource_proofs {
        out.push_str(&format!(
            "theorem {mod_prefix}_callees_resource_sound\n\
             \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
             \x20\x20∀ lc ∈ {mod_prefix}LinkedCallees ymmInit zmmHiInit kInit, CalleeResourceSound lc.execFn lc.peakStackFn lc.calleeBytes lc.contract := by\n"
        ));
        crate::pcc_store_world::emit_lean_list_mem_proof(&mut out, "lc", "hlc", &format!("{mod_prefix}LinkedCallees"), res_proofs, "  ", true);

        out.push_str(&format!(
            "theorem {mod_prefix}_inclusive_resource_sound\n\
             \x20\x20(ymmInit : YmmReg → Ymm)\n\
             \x20\x20(zmmHiInit : YmmReg → BitVec 256)\n\
             \x20\x20(kInit : KReg → BitVec 64)\n\
             \x20\x20(init : MemAbiInitState)\n\
             \x20\x20(writable : List MemRange)\n\
             \x20\x20(stackLimit : Nat)\n\
             \x20\x20(stackMem0 : Mem)\n\
             \x20\x20(halign : init.rsp0.toNat % 16 = 8)\n\
             \x20\x20(hstack : {static_stack} ≤ stackLimit)\n\
             \x20\x20(hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)\n\
             \x20\x20(hpre : EntryPreSat {mod_prefix}EntryPre init writable) :\n\
             \x20\x20let linkTable := ({mod_prefix}LinkedCallees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry\n\
             \x20\x20let spec := evalScalarCallProg {mod_prefix}Prog linkTable init.rdi init.rsi init.rdx init.rcx init.mem0\n\
             \x20\x20∀ (havoc : Nat → CallerSavedHavoc),\n\
             \x20\x20\x20\x20∃ (steps totalSteps : Nat) (post : CallLinkState),\n\
             \x20\x20\x20\x20\x20\x20ExecLinkedBinaryResource {mod_prefix}LinkedImageChunks.flatten ({mod_prefix}LinkedCallees ymmInit zmmHiInit kInit) havoc steps totalSteps\n\
             \x20\x20\x20\x20\x20\x20\x20\x20(initCallLinkState init writable stackLimit stackMem0) post ∧\n\
             \x20\x20\x20\x20\x20\x20steps ≤ callerStepBound {mod_prefix}Prog linkTable init ∧\n\
             \x20\x20\x20\x20\x20\x20totalSteps ≤ inclusiveStepBound {mod_prefix}Prog ({mod_prefix}LinkedCallees ymmInit zmmHiInit kInit) init ∧\n\
             \x20\x20\x20\x20\x20\x20post.halted = true ∧\n\
             \x20\x20\x20\x20\x20\x20post.rax = spec.1 ∧\n\
             \x20\x20\x20\x20\x20\x20(∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧\n\
             \x20\x20\x20\x20\x20\x20memFramePreserved init.mem0 post.mem writable ∧\n\
             \x20\x20\x20\x20\x20\x20post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧\n\
             \x20\x20\x20\x20\x20\x20post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧\n\
             \x20\x20\x20\x20\x20\x20post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧\n\
             \x20\x20\x20\x20\x20\x20post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧\n\
             \x20\x20\x20\x20\x20\x20post.maxStackUsed ≤ {static_stack} := by\n\
             \x20\x20have hstack' : staticStackBound {mod_prefix}Prog (({mod_prefix}LinkedCallees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry) ≤ stackLimit := by\n\
             \x20\x20\x20\x20rw [{mod_prefix}_static_stack_bound ymmInit zmmHiInit kInit]; exact hstack\n\
             \x20\x20have hsafe := checkProgSafe_sound {mod_prefix}Prog (({mod_prefix}LinkedCallees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry) {mod_prefix}EntryPre\n\
             \x20\x20\x20\x20({mod_prefix}_prog_safe ymmInit zmmHiInit kInit) init writable hpre\n\
             \x20\x20have hres := validateLinkedBinary_inclusive_sound {mod_prefix}Prog ({mod_prefix}LinkedCallees ymmInit zmmHiInit kInit) {mod_prefix}CallerChunks {mod_prefix}LinkedImageChunks\n\
             \x20\x20\x20\x20({mod_prefix}_linked_validated ymmInit zmmHiInit kInit) ({mod_prefix}_callees_frame_preserving ymmInit zmmHiInit kInit) ({mod_prefix}_callees_resource_sound ymmInit zmmHiInit kInit) init writable stackLimit stackMem0 halign hstack' hdisj hsafe\n\
             \x20\x20dsimp only at hres\n\
             \x20\x20rw [{mod_prefix}_static_stack_bound ymmInit zmmHiInit kInit] at hres\n\
             \x20\x20exact hres\n\n"
        ));
    }

    // 8. Optional multi-level lifting (`caller_to_callee_inclusive_contract`) for Depth-3+ composition!
    if export_lifted_callee {
        if resource_proofs.is_none() {
            return Err(PccElfError::new(
                "E_PCC_CALLEE_BINDING_MISMATCH",
                "exporting a lifted callee requires all callees to provide inclusive CalleeResourceSound",
            ));
        }
        let arity = parsed.params.len();
        out.push_str(&format!(
            "theorem {mod_prefix}_arity_ok :\n  arityOkB {arity} {mod_prefix}Prog {mod_prefix}EntryPre = true := rfl\n\n"
        ));
        out.push_str(&format!(
            "theorem {mod_prefix}_lifted_frame_preserving\n\
             \x20\x20(ymmInit : YmmReg → Ymm := fun _ => 0#256)\n\
             \x20\x20(zmmHiInit : YmmReg → BitVec 256 := fun _ => 0#256)\n\
             \x20\x20(kInit : KReg → BitVec 64 := fun _ => 0#64) :\n\
             \x20\x20CalleeFramePreserving\n\
             \x20\x20\x20\x20(callerToCalleeContract \"{raw_linked_blake3}\" {arity} {mod_prefix}Prog\n\
             \x20\x20\x20\x20\x20\x20(({mod_prefix}LinkedCallees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry) {mod_prefix}EntryPre {mod_prefix}_arity_ok) :=\n\
             \x20\x20callerToCalleeContract_frame_preserving \"{raw_linked_blake3}\" {arity} {mod_prefix}Prog\n\
             \x20\x20\x20\x20({mod_prefix}LinkedCallees ymmInit zmmHiInit kInit) {mod_prefix}EntryPre {mod_prefix}_arity_ok ({mod_prefix}_prog_safe ymmInit zmmHiInit kInit) ({mod_prefix}_callees_frame_preserving ymmInit zmmHiInit kInit)\n\n"
        ));
        out.push_str(&format!(
            "noncomputable def {mod_prefix}_as_linked_callee (targetOff : Nat)\n\
             \x20\x20(ymmInit : YmmReg → Ymm := fun _ => 0#256)\n\
             \x20\x20(zmmHiInit : YmmReg → BitVec 256 := fun _ => 0#256)\n\
             \x20\x20(kInit : KReg → BitVec 64 := fun _ => 0#64) : LinkedCallee :=\n\
             \x20\x20caller_to_callee_inclusive_contract \"{raw_linked_blake3}\" {arity} targetOff\n\
             \x20\x20\x20\x20{mod_prefix}Prog ({mod_prefix}LinkedCallees ymmInit zmmHiInit kInit) {mod_prefix}CallerChunks {mod_prefix}LinkedImageChunks {mod_prefix}EntryPre\n\
             \x20\x20\x20\x20{mod_prefix}_arity_ok ({mod_prefix}_linked_validated ymmInit zmmHiInit kInit) ({mod_prefix}_prog_safe ymmInit zmmHiInit kInit) ({mod_prefix}_callees_frame_preserving ymmInit zmmHiInit kInit) ({mod_prefix}_callees_resource_sound ymmInit zmmHiInit kInit)\n\n"
        ));
        out.push_str(&format!(
            "theorem {mod_prefix}_lifted_resource_sound (targetOff : Nat)\n\
             \x20\x20(ymmInit : YmmReg → Ymm := fun _ => 0#256)\n\
             \x20\x20(zmmHiInit : YmmReg → BitVec 256 := fun _ => 0#256)\n\
             \x20\x20(kInit : KReg → BitVec 64 := fun _ => 0#64) :\n\
             \x20\x20CalleeResourceSound\n\
             \x20\x20\x20\x20(({mod_prefix}_as_linked_callee targetOff ymmInit zmmHiInit kInit).execFn)\n\
             \x20\x20\x20\x20(({mod_prefix}_as_linked_callee targetOff ymmInit zmmHiInit kInit).peakStackFn)\n\
             \x20\x20\x20\x20(({mod_prefix}_as_linked_callee targetOff ymmInit zmmHiInit kInit).calleeBytes)\n\
             \x20\x20\x20\x20(({mod_prefix}_as_linked_callee targetOff ymmInit zmmHiInit kInit).contract) :=\n\
             \x20\x20caller_to_callee_inclusive_contract_resource_sound \"{raw_linked_blake3}\" {arity} targetOff\n\
             \x20\x20\x20\x20{mod_prefix}Prog ({mod_prefix}LinkedCallees ymmInit zmmHiInit kInit) {mod_prefix}CallerChunks {mod_prefix}LinkedImageChunks {mod_prefix}EntryPre\n\
             \x20\x20\x20\x20{mod_prefix}_arity_ok ({mod_prefix}_linked_validated ymmInit zmmHiInit kInit) ({mod_prefix}_prog_safe ymmInit zmmHiInit kInit) ({mod_prefix}_callees_frame_preserving ymmInit zmmHiInit kInit) ({mod_prefix}_callees_resource_sound ymmInit zmmHiInit kInit)\n\n"
        ));
    }

    // 9. Constructive non-vacuity witness: proves `EntryPreSat` + stack alignment/disjointness
    //    is actually inhabited (`∃ init writable, ...`) so the soundness theorem cannot hold vacuously!
    out.push_str(&format!(
        "theorem {mod_prefix}_entry_pre_nonvacuous :\n\
         \x20\x20∃ (init : MemAbiInitState) (writable : List MemRange),\n\
         \x20\x20\x20\x20init.rsp0.toNat % 16 = 8 ∧\n\
         \x20\x20\x20\x20StackMemDisjoint init.rsp0 {static_stack} init.readable writable ∧\n\
         \x20\x20\x20\x20EntryPreSat {mod_prefix}EntryPre init writable :=\n\
         \x20\x20checkEntryExtentPreSat_sound_full {mod_prefix}EntryPre {static_stack} (by decide) rfl\n\n"
    ));

    out.push_str(&format!("#print axioms {mod_prefix}_linked_binary_sound\n"));
    out.push_str(&format!("#print axioms {mod_prefix}_entry_pre_nonvacuous\n"));
    if resource_proofs.is_some() {
        out.push_str(&format!(
            "#print axioms {mod_prefix}_inclusive_resource_sound\n"
        ));
    }
    if export_lifted_callee {
        out.push_str(&format!(
            "#print axioms {mod_prefix}_lifted_frame_preserving\n"
        ));
        out.push_str(&format!(
            "#print axioms {mod_prefix}_lifted_resource_sound\n"
        ));
    }
    Ok((out, static_stack))
}

/// Render the consumer-owned Lean verification module AND compute the canonical `stmt_blake3`
/// strictly over the base proposition (`export_lifted = false`, `R34 P2-5`) so an ordinary
/// `verify-linked-pcc` receipt and a `--register-store` `CalleeRecord` for the exact same source
/// and bytes ALWAYS share the exact same `stmt_blake3`.
pub fn render_linked_pcc_lean_and_canonical_stmt(
    mod_prefix: &str,
    parsed: &ParsedScalarCallFn,
    callee_offsets: &[usize],
    caller_bytes: &[u8],
    linked_image_bytes: &[u8],
    raw_linked_blake3: &str,
    export_lifted_callee: bool,
) -> Result<(String, String, usize), PccElfError> {
    let (base_stmt, base_stack) = render_consumer_linked_pcc_lean(
        mod_prefix,
        parsed,
        callee_offsets,
        caller_bytes,
        linked_image_bytes,
        raw_linked_blake3,
        false,
    )?;
    let stmt_blake3 = blake3_domain(PCC_LINKED_STMT_DOMAIN, base_stmt.as_bytes());
    let (lean_stmt, static_stack) = if export_lifted_callee {
        render_consumer_linked_pcc_lean(
            mod_prefix,
            parsed,
            callee_offsets,
            caller_bytes,
            linked_image_bytes,
            raw_linked_blake3,
            true,
        )?
    } else {
        (base_stmt, base_stack)
    };
    Ok((lean_stmt, stmt_blake3, static_stack))
}

// ============================================================================
// Subprocess Sandbox, Olean Cache, Axiom Audit & Strict 8 MB `nanoda_bin` Runner
// ============================================================================

#[cfg(test)]
mod p1_1_tests {
    use super::*;
    use noble_ssa::nssa_call_ir::parse_nssa_call_fn;
    use noble_ssa::pcc_ssa::{bytes_to_hex, hash_pcc_text_bytes};

    #[test]
    fn w5_p1_1_sealed_callee_olean_authenticator_enforces_module_name_sidecar_and_trust() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let src = "\
@pre readable_const 0 16
@pre readable_slice 0 1 1024
fn sealed_callee_p1_1(buf.u8 %buf, %n: i64, %salt: i64) -> i64 {
  %h = call @fnv1a_hash_u8#4aff7e77c88a4e97(%buf, %n)
  %b0 = buf.load.u8 %buf, 0
  %x = i64.xor %h, %salt
  %y = i64.add %x, %b0
  ret %y
}
";
        let parsed = parse_nssa_call_fn(src, &reg).expect("parse callee");
        let text_bytes = vec![0x90u8; 64];
        let raw_text_blake3 = blake3::hash(&text_bytes).to_hex().to_string();
        let text_blake3 = hash_pcc_text_bytes(&text_bytes);
        let sem_hash = "22".repeat(32);
        let mod_name = compute_linked_module_name(
            &parsed,
            parsed.params.len(),
            8 + parsed.prog.frame_bytes + 8,
            CalleeMemoryEffect::ReadOnly,
            IsaRequirement::BaselineX86_64,
            &text_blake3,
            &sem_hash,
        )
        .expect("compute mod name");

        let tmp = std::env::temp_dir().join(format!("noble-pcc-p1-1-test-{}", std::process::id()));
        let _ = fs::remove_dir_all(&tmp);
        fs::create_dir_all(&tmp).expect("mkdir tmp");
        let olean_bytes = b"SEALED_CALLEE_OLEAN_V1";
        let olean_hash = blake3::hash(olean_bytes).to_hex().to_string();
        fs::write(tmp.join(format!("{mod_name}.olean")), olean_bytes).expect("write olean");

        let mut rec = CalleeRecord {
            origin: CalleeOrigin::CertifiedCaller {
                depth: parsed.depth,
                lean_module: mod_name.clone(),
                lean_linked_callee_fn: format!("{mod_name}_as_linked_callee"),
                lean_frame_theorem: format!("{mod_name}_lifted_frame_preserving"),
                lean_resource_theorem: Some(format!("{mod_name}_lifted_resource_sound")),
                olean_dir: Some(tmp.display().to_string()),
                olean_blake3: Some(olean_hash.clone()),
                parsed_fn: Box::new(parsed.clone()),
            },
            canonical_name: parsed.fn_name.clone(),
            depth: parsed.depth,
            ssa_blake3: parsed.canonical_ssa_blake3.clone(),
            stmt_blake3: blake3::hash(b"p1-1-stmt").to_hex().to_string(),
            semantics_blake3: sem_hash.clone(),
            raw_text_blake3: raw_text_blake3.clone(),
            lean_contract_ident: format!("{mod_name}.{mod_name}_as_linked_callee"),
            lean_theorem: format!("{mod_name}.{mod_name}_linked_binary_sound"),
            canonical_ssa_source: src.to_string(),
            body_subranges: vec![CodeBodySubrange { start_offset: 0, end_offset: 64 }],
            text_hex: bytes_to_hex(&text_bytes),
            text_bytes,
            text_blake3: text_blake3.clone(),
            arity: parsed.params.len(),
            static_stack_bytes: 8 + parsed.prog.frame_bytes + 8,
            memory_effect: CalleeMemoryEffect::ReadOnly,
            precond_summary: format!("EntryExtentPre(depth={})", parsed.depth),
            isa_required: IsaRequirement::BaselineX86_64,
            independent_kernel_verified: true,
            trust_model: RELEASE_TRUST_MODEL.to_string(),
            export_blake3: Some(blake3::hash(b"p1-1-exp").to_hex().to_string()),
        };
        let contract_digest = compute_callee_contract_digest(&rec).expect("contract digest");
        let binding_b3 = compute_callee_olean_binding_blake3(CalleeOleanBindingDigestInput {
            olean_blake3: &olean_hash,
            ssa_blake3: &rec.ssa_blake3,
            text_blake3: &text_blake3,
            contract_digest: &contract_digest,
            semantics_closure_blake3: &sem_hash,
            lean_module: &mod_name,
            independent_kernel_verified: true,
            trust_model: RELEASE_TRUST_MODEL,
        });
        let sidecar = CalleeOleanBinding {
            schema: CALLEE_OLEAN_BINDING_SCHEMA.to_string(),
            lean_module: mod_name.clone(),
            olean_blake3: olean_hash,
            ssa_blake3: rec.ssa_blake3.clone(),
            text_blake3,
            raw_text_blake3,
            contract_digest,
            semantics_closure_blake3: sem_hash.clone(),
            independent_kernel_verified: true,
            trust_model: RELEASE_TRUST_MODEL.to_string(),
            binding_blake3: binding_b3.clone(),
        };
        fs::write(
            tmp.join(format!("{mod_name}.olean.binding.json")),
            serde_json::to_string_pretty(&sidecar).unwrap(),
        )
        .expect("write sidecar");
        rec.precond_summary = format!("EntryExtentPre(depth={};binding={binding_b3})", parsed.depth);

        // 1. Valid sealed authentication returns AdmittedCalleeOlean with read-only lean_module() getter
        let (_dir, admitted) = verify_and_read_certified_callee_olean_binding_with_trust(
            &rec,
            &sem_hash,
            &LeanTrustOptions::default(),
        )
        .expect("valid callee must authenticate");
        assert_eq!(admitted.lean_module(), mod_name);
        assert_eq!(admitted.olean_bytes(), olean_bytes);

        // 2. Path-traversal lean_module fails closed via validate_carrier_fn_name
        let mut bad_mod = rec.clone();
        if let CalleeOrigin::CertifiedCaller {
            depth: _,
            ref mut lean_module,
            lean_linked_callee_fn: _,
            lean_frame_theorem: _,
            lean_resource_theorem: _,
            olean_dir: _,
            olean_blake3: _,
            parsed_fn: _,
        } = bad_mod.origin
        {
            *lean_module = "../evil".to_string();
        }
        let err_mod = verify_and_read_certified_callee_olean_binding_with_trust(
            &bad_mod,
            &sem_hash,
            &LeanTrustOptions::default(),
        )
        .expect_err("path-traversal lean_module must fail closed");
        assert_eq!(err_mod.code, "E_PCC_CALLEE_BINDING_MISMATCH");

        // 3. Tampered sidecar fails closed
        let mut bad_sidecar = sidecar;
        bad_sidecar.binding_blake3 = "00".repeat(32);
        fs::write(
            tmp.join(format!("{mod_name}.olean.binding.json")),
            serde_json::to_string_pretty(&bad_sidecar).unwrap(),
        )
        .expect("write tampered sidecar");
        let err_sc = verify_and_read_certified_callee_olean_binding_with_trust(
            &rec,
            &sem_hash,
            &LeanTrustOptions::default(),
        )
        .expect_err("tampered sidecar must fail closed");
        assert_eq!(err_sc.code, "E_PCC_LINKED_OLEAN_HASH_MISMATCH");

        let _ = fs::remove_dir_all(&tmp);
    }
}


