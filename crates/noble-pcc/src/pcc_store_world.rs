#![forbid(unsafe_code)]
//! NSSA-2A: TRUSTED Consumer-Owned `StoreWorld` Linked-ELF Proof-Carrying Code Binder (`noble-pcc`).
//!
//! **Strict TCB Architecture (`AGENTS.md §3`):**
//! - `crates/noble-pcc` has **EXCLUSIVE** ownership of Lean theorem statement generation and
//!   linked-ELF acceptance (`noble-lower` NEVER emits Lean source or proof tactics, and
//!   `noble-pcc` NEVER depends on or invokes `noble-lower`).
//! - Verification flow (`verify-store-world-pcc`):
//!   1. Resolves the consumer-requested canonical `StoreWorld` specification (`wire_echo_be` or
//!      `kv_wire_tx`) and trusted builtin callees from `noble-ssa`'s `CalleeRegistry`.
//!   2. Independently extracts the **loader-view executable `PT_LOAD` bytes** from `--elf`
//!      via `extract_elf_symbol_text_with_max_bytes` (rejecting W+X, `DT_NEEDED`, `PT_TLS`,
//!      exec `PT_GNU_STACK`, `DT_INIT`/`DT_FINI`, relocations overlapping code, etc.).
//!   3. Parses `--witness <witness.json>` strictly as **data-only** untrusted layout hints
//!      (`#[serde(deny_unknown_fields)]`, rejecting smuggled tactics or unknown fields with
//!      `E_PCC_UNTRUSTED_TACTIC_FORBIDDEN`), checking `frame_bytes`, `static_stack_bound_bytes`,
//!      `caller_len`, `linked_text_len`, and every callee's cryptographic BLAKE3 hash against
//!      `noble-pcc`'s own trusted registry.
//!   4. Generates its own consumer-owned hash-pinned Lean 4.35 verification module binding
//!      `X86_64StoreWorldSem.validateStoreWorldLinked_sound` AND
//!      `X86_64StoreWorldSem.checkStoreWorldSafe_sound` directly on the **ACTUAL extracted
//!      loader-view ELF bytes** (`<= 32 B` chunks for strict `O(N)` 8 MB `nanoda_bin` stack!).
//!   5. Compiles with SHA-256-pinned Lean 4.35 + pure-kernel axiom audit
//!      (`⊆ ["propext", "Classical.choice", "Quot.sound"]`, `0 sorryAx`, `0` native axioms).
//!   6. When `--independent-kernel` is passed, runs BOTH:
//!      - Independent Rust Lean kernel **`nanoda_bin` (strict 8 MB stack, `unpermitted_axiom_hard_error: true`)** via `leanexport`, AND
//!      - **`leanchecker-paranoid --fresh`** replaying the compiled `.olean` from scratch!
//!
//!      When omitted, reports honest `trust_model = "lean4.35-only"`.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use serde::{Deserialize, Serialize};

use noble_ssa::ir::blake3_domain;
use noble_ssa::nssa_call_ir::{Blake3Hex, BuiltinCalleeKind};
pub use noble_ssa::nssa_store_world_ir::CodeBodySubrange;
use noble_ssa::nssa_store_world_ir::{
    canonical_sw_program_kind, resolve_and_validate_builtin_callee, validate_code_body_subranges,
    ResolvedStoreWorldCallee, StoreWorldCalleeOrigin, StoreWorldCalleeRecord,
    StoreWorldCalleeStore, StoreWorldEntryPre, StoreWorldSsaProgram, StoreWorldStmt,
    UnifiedStoreWorldCallee,
};
use noble_ssa::pcc_ssa::PccElfError;

use crate::pcc_elf::LeanTrustOptions;
use crate::pcc_linked::{VerifiedCallSiteInfo, VerifiedOleanBytes};
use crate::release::custody::{LEGACY_DUAL_KERNEL_TRUST_MODEL, RELEASE_TRUST_MODEL};
use crate::release::receipt::ReleaseReceipt;

/// Schema tag for `verify-store-world-pcc` verification receipts.
pub const PCC_STORE_WORLD_RECEIPT_SCHEMA: &str = "noble-pcc-store-world-verify/v1";

/// Schema tag for strictly data-only `StoreWorld` layout witnesses.
pub const STORE_WORLD_WITNESS_SCHEMA: &str = "noble-store-world-witness/v1";

/// Domain tag for hashing consumer-generated Lean statement text (`stmt_blake3`).
pub const PCC_STORE_WORLD_STMT_DOMAIN: &str = "noble-pcc-store-world-stmt/v1";

/// Domain tag for hashing the `X86_64StoreWorldSem` Lean source closure.
pub const PCC_STORE_WORLD_SEMANTICS_DOMAIN: &str = "noble-pcc-store-world-semantics/v1";

/// Compiled-in cryptographic BLAKE3 pin of the `X86_64StoreWorldSem` Lean 4.35 semantics source
/// closure (`STORE_WORLD_LEAN_MODULES` under `verification/gpu-lower/proofs/`).
///
/// Update this single constant whenever any module in `STORE_WORLD_LEAN_MODULES` is updated on
/// `main`. Any `--proof-dir` whose semantics closure hash disagrees is rejected fail-closed with
/// `E_PCC_SEMANTICS_PIN_MISMATCH` unless `--allow-unpinned-semantics` is explicitly passed (which
/// marks `trust_model = "unpinned-dev"`).
pub const PINNED_STORE_WORLD_SEMANTICS_BLAKE3: &str =
    "9b7e67f231118699755558010cd9a4bffdb8722c2a3f60205ca23e481e6bd28e";
pub const PCC_SW_MODULE_ID_DOMAIN: &str = "noble-sw-module/v1";

/// Domain tag for core `StoreWorld` contract+impl identity digest (before Lean module derivation).
pub const PCC_SW_CONTRACT_CORE_DOMAIN: &str = "noble-sw-contract-core/v1";

/// Domain tag for exhaustive `StoreWorldCalleeRecord` contract digest (ZERO `..` wildcards).
pub const PCC_SW_CONTRACT_DIGEST_DOMAIN: &str = "noble-sw-callee-contract/v1";

/// Schema tag for persisted `StoreWorld` callee `.olean.binding.json` sidecars.
pub const SW_OLEAN_BINDING_SCHEMA: &str = "noble-pcc-sw-olean-binding/v1";

/// Domain tag for authenticating `StoreWorldOleanBinding` sidecars.
pub const PCC_SW_OLEAN_BINDING_DOMAIN: &str = "noble-sw-olean-binding/v1";
pub const STORE_WORLD_LEAN_CHUNK_BYTES: usize = 32;
pub const DEFAULT_STORE_WORLD_INDEPENDENT_KERNEL_TIMEOUT_MS: u64 = 600_000;

/// Strict topological order of Lean modules required by `X86_64StoreWorldSem`.
pub const STORE_WORLD_LEAN_MODULES: &[&str] = &[
    "NobleMemSem",
    "X86_64MemSem",
    "X86_64LoopInv",
    "X86_64Avx2Sem",
    "X86_64Fnv1aSem",
    "X86_64MemEqSem",
    "X86_64CksumSem",
    "X86_64RespIndexSem",
    "X86_64CallLinkSem",
    "X86_64StoreWorldSem",
];

/// Consumer-owned canonical `StoreWorld` program selector.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum StoreWorldProgram {
    WireEchoBe,
    KvWireTx,
}

impl StoreWorldProgram {
    pub fn parse_cli(raw: &str) -> Result<Self, PccElfError> {
        match raw.trim() {
            "wire_echo_be" | "wire-echo-be" | "wireEchoBE" => Ok(Self::WireEchoBe),
            "kv_wire_tx" | "kv-wire-tx" | "kvWireTx" => Ok(Self::KvWireTx),
            other => Err(PccElfError::new(
                "E_PCC_STORE_WORLD_UNKNOWN_PROGRAM",
                format!(
                    "unknown StoreWorld program `{other}` (expected `wire_echo_be` or `kv_wire_tx`)"
                ),
            )),
        }
    }

    pub const fn canonical_name(self) -> &'static str {
        match self {
            Self::WireEchoBe => "wire_echo_be",
            Self::KvWireTx => "kv_wire_tx",
        }
    }

    pub const fn expected_frame_bytes(self) -> usize {
        match self {
            Self::WireEchoBe => 96,
            Self::KvWireTx => 352,
        }
    }

    pub const fn expected_static_stack_bound_bytes(self) -> usize {
        match self {
            Self::WireEchoBe => 104,
            Self::KvWireTx => 368,
        }
    }

    pub const fn lean_prog_ident(self) -> &'static str {
        match self {
            Self::WireEchoBe => "wireEchoBEProg",
            Self::KvWireTx => "kvWireTxProg",
        }
    }

    pub const fn lean_entry_pre_ident(self) -> &'static str {
        match self {
            Self::WireEchoBe => "wireEchoBEEntryPre",
            Self::KvWireTx => "kvWireTxEntryPre",
        }
    }

    pub const fn expected_callee_names(self) -> &'static [&'static str] {
        match self {
            Self::WireEchoBe => &[],
            Self::KvWireTx => &["fnv1a_hash_u8", "bytes_eq_avx512"],
        }
    }

    /// Deterministic source-order callee indices for each static call site in a built-in
    /// `StoreWorldProgram` (`wireEchoBEProg`: 0 sites; `kvWireTxProg`: `site_0` -> `fnv1a_hash_u8`,
    /// `site_1` -> `bytes_eq_avx512`).
    pub const fn expected_call_site_callee_indices(self) -> &'static [usize] {
        match self {
            Self::WireEchoBe => &[],
            Self::KvWireTx => &[0, 1],
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StoreWorldCalleeWitness {
    pub callee_idx: usize,
    pub name: String,
    pub ssa_blake3: String,
    pub raw_text_blake3: String,
    pub text_blake3: String,
    pub target_offset: usize,
    pub byte_len: usize,
    pub arity: usize,
    pub static_stack_bytes: usize,
}

/// Strictly data-only untrusted layout witness (`#[serde(deny_unknown_fields)]`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StoreWorldWitness {
    pub schema: String,
    pub program: String,
    pub fn_name: String,
    pub caller_len: usize,
    pub linked_text_len: usize,
    pub frame_bytes: usize,
    pub static_stack_bound_bytes: usize,
    pub callees: Vec<StoreWorldCalleeWitness>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub ssa_blake3: Option<String>,
}

/// Consumer-owned specification source for `verify-store-world-pcc`:
/// either a canonical built-in program (`--program wire_echo_be|kv_wire_tx`) or an
/// arbitrary consumer-supplied `.nssa` source file (`--ssa <FILE.nssa>`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct VerifiedStoreWorldCalleeInfo {
    pub callee_idx: usize,
    pub name: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub builtin_kind: Option<BuiltinCalleeKind>,
    pub ssa_blake3: String,
    pub raw_text_blake3: String,
    pub text_blake3: String,
    pub target_offset: usize,
    pub byte_len: usize,
    pub arity: usize,
    pub static_stack_bytes: usize,
    /// Complete sorted deduplicated transitive ISA feature set required by this callee
    /// (populated for BOTH builtin and non-builtin `ssa:...` StoreWorld callees, R19 P1 #2).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub isa_required: Vec<String>,
    /// Exact non-padding verified machine-code subranges `[start_offset, end_offset)` relative to
    /// this callee's base offset `0` (`R27 P1-B`, `R28 P1-B`). Always explicitly required and
    /// non-empty (`[[0, byte_len)]` for atomic leaf callees; recursive non-padding body intervals
    /// for composite nested `StoreWorld` callees).
    pub body_subranges: Vec<CodeBodySubrange>,
}

/// Compute exact sorted, non-overlapping non-padding `CodeBodySubrange`s relative to base `0`
/// for a `StoreWorld` artifact (`[0, caller_len)` PLUS every direct callee's translated
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct StoreWorldIndependentKernelReport {
    pub nanoda_passed: bool,
    pub nanoda_ms: u64,
    pub nanoda_declarations_checked: usize,
    pub nanoda_stack_size_bytes: u64,
    pub leanexport_ms: u64,
    pub exported_bytes: usize,
    /// Exact BLAKE3 digest of the `leanexport` NDJSON payload for this verification run (`R35 P2-3`).
    ///
    /// When `--register-store` is used, `StoreWorldCalleeRecord.export_blake3` pins this exact
    /// lifted registration export digest; strict coverage reports therefore require the matching
    /// registration receipt's `export_blake3` (ordinary unlifted verification runs intentionally
    /// produce a distinct export digest).
    pub export_blake3: String,
    pub export_format_version: String,
    pub axioms: Vec<String>,
    pub leanexport_sha256: String,
    pub nanoda_sha256: String,
    pub leanchecker_paranoid_passed: bool,
    pub leanchecker_paranoid_ms: u64,
    pub leanchecker_paranoid_sha256: String,
    /// Exact named theorem roots passed to `leanexport` and verified present in the exported
    /// closure before `nanoda_bin` 8 MiB recheck (including direct & transitive child obligations).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub exported_theorem_roots: Vec<String>,
}

/// Extraction policy under which `verify-store-world-pcc` extracted verified bytes from `--elf`.
///
/// Modeled as a closed enum (never a raw `String`) so `pcc_store_world` and `pcc_report` enforce
/// exhaustive policy binding at compile time.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum StoreWorldExtractionMode {
    #[serde(rename = "static_pvh_vaddr")]
    StaticPvhVaddr,
    #[serde(rename = "symbol")]
    DynamicSymbol,
}

impl StoreWorldExtractionMode {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::StaticPvhVaddr => "static_pvh_vaddr",
            Self::DynamicSymbol => "symbol",
        }
    }
}

/// Internal verified ELF slice returned by `verify-store-world-pcc`'s loader-view extraction,
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct VerifyStoreWorldPccReceipt {
    pub schema: String,
    pub status: String,
    pub verified: bool,
    pub trust_model: String,
    pub program: String,
    pub fn_name: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub ssa_blake3: Option<String>,
    pub stmt_blake3: String,
    pub semantics_blake3: String,
    /// Full BLAKE3 digest over the verified `--elf` image bytes.
    /// `#[serde(default)]` preserves backwards compat only for legacy non-strict JSON; strict
    /// provenance mode in `pcc_report` requires this to match `blake3(elf_bytes)` fail-closed.
    #[serde(default)]
    pub elf_blake3: String,
    /// Extraction policy (`"static_pvh_vaddr"` when `--vaddr` is set, `"symbol"` otherwise).
    /// Strict provenance mode in `pcc_report` requires this field and re-enforces
    /// `enforce_static_pvh_vaddr_policy(elf_bytes)` whenever `StaticPvhVaddr`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub extraction_mode: Option<StoreWorldExtractionMode>,
    pub caller_len: usize,
    pub linked_text_len: usize,
    pub frame_bytes: usize,
    pub static_stack_bound_bytes: usize,
    pub linked_text_blake3: String,
    pub raw_linked_text_blake3: String,
    pub verified_linked_text_hex: String,
    pub vaddr_start: u64,
    pub vaddr_end: u64,
    pub callees: Vec<VerifiedStoreWorldCalleeInfo>,
    /// Verifier-emitted canonical call-site-to-callee map in deterministic source order
    /// (`site_0`, `site_1`, ...) for exact 1-to-1 site-level linkset closure (R23 P1 #1).
    #[serde(default)]
    pub call_sites: Vec<VerifiedCallSiteInfo>,
    /// Complete sorted deduplicated transitive ISA feature set required by this StoreWorld
    /// function and all of its direct and transitive builtin + `ssa:...` callees (R19 P1 #2).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub transitive_isa_required: Vec<String>,
    pub lean_binary_sha256: String,
    pub lean_ms: u64,
    pub axioms: Vec<String>,
    /// Honest disclosure of whether `sw_inclusive_resource_sound` (`validateStoreWorldLinked_inclusive_sound`)
    /// passed triple-kernel checks (`totalSteps ≤ swInclusiveStepBound`, modeled x86-64 instructions/steps, never OoO cycles).
    #[serde(default)]
    pub inclusive_resource_verified: bool,
    /// Honest disclosure of whether `sw_entry_pre_nonvacuous` (`checkSWEntryPreSat_sound_full`)
    /// was generated, axiom-audited, and dual-kernel verified, proving the program's entry
    /// precondition + stack alignment/disjointness is constructively satisfiable (non-vacuous).
    #[serde(default)]
    pub entry_pre_nonvacuous_verified: bool,
    /// Observed per-module BLAKE3 digests of the base semantics `.olean`s used in this run.
    /// Diagnostic/observed only; for release pinning, consume `authenticated_base_olean_pins`!
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub base_olean_pins: BTreeMap<String, String>,
    /// Authenticated per-module BLAKE3 digests of the base semantics `.olean`s, populated ONLY
    /// when ALL THREE release-pinning conditions hold (R11 P1 #2):
    /// 1. `base_oleans_authenticated == true` (cold build from pinned `src_snapshot/` or warm
    ///    reuse verified against explicit `--require-pinned-oleans --expected-olean-blake3` pins),
    /// 2. `semantics_pinned && !allow_unpinned_semantics`, AND
    /// 3. strict release Lean 4.35 trust (`!allow_unpinned_lean` and exact
    ///    `PINNED_LEAN_435_BINARY_SHA256` / `PINNED_LIBLEANSHARED_435_SHA256`).
    ///
    /// Always `None` on diagnostic/unpinned runs or unauthenticated warm cache reuse.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub authenticated_base_olean_pins: Option<BTreeMap<String, String>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub independent_kernel_recheck: Option<StoreWorldIndependentKernelReport>,
    /// Exact raw BLAKE3 digest of the committed `PinnedBuiltinStoreWorldManifestFile` written
    /// when `--write-builtin-manifest` + `--expected-builtin-sw-manifest-blake3` was supplied
    /// (`R35 P1-1`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub builtin_manifest_blake3: Option<String>,
    /// Exact canonical BLAKE3 digest (`cert_blake3`) of the authenticated `sw-base-cert.json`
    /// when verified against a certified `X86_64StoreWorldSem` base cache (`--certified-base-cache`).
    /// Always `None` on full-paranoid or uncached runs.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub base_cert_blake3: Option<String>,
    /// Canonical `ReleaseReceipt::receipt_blake3()` minted ONLY when `ReleaseChecker::certify`
    /// succeeds under pinned triple-kernel release custody (`None` on dev/unpinned/single-kernel runs).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub release_receipt_blake3: Option<String>,
    /// Full v2 triple-kernel `ReleaseReceipt` minted ONLY when `ReleaseChecker::certify`
    /// succeeds under pinned release custody (`None` on dev/unpinned/single-kernel runs or
    /// when deserialized from untrusted JSON — readers MUST parse `release_receipt` as
    /// `UntrustedReceipt` and revalidate via `UntrustedReceipt::revalidate_against`).
    #[serde(skip_serializing_if = "Option::is_none", skip_deserializing)]
    pub release_receipt: Option<ReleaseReceipt>,
}

/// Metadata emitted when `verify-store-world-pcc --register-store` atomically publishes a
/// dual-kernel-verified `StoreWorld` callee record + authenticated `.olean` sidecar.
/// unvalidated disk strings.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CanonicalStoreWorldCalleeIds {
    lean_module: String,
    lean_callee_fn: String,
    lean_contract_theorem: String,
    lean_frame_theorem: String,
    lean_resource_theorem: String,
}

impl CanonicalStoreWorldCalleeIds {
    /// Derive canonical Lean identifiers from `(contract_core_digest, linked_text_blake3, semantics_blake3)`.
    pub fn from_identity_hashes(
        contract_core_digest: &str,
        linked_text_blake3: &str,
        semantics_blake3: &str,
    ) -> Result<Self, PccElfError> {
        for (label, h) in [
            ("contract_core_digest", contract_core_digest),
            ("linked_text_blake3", linked_text_blake3),
            ("semantics_blake3", semantics_blake3),
        ] {
            if h.len() != 64 || !h.bytes().all(|b| b.is_ascii_hexdigit()) {
                return Err(PccElfError::new(
                    "E_PCC_SW_CALLEE_BINDING_MISMATCH",
                    format!("invalid {label} `{h}` (expected 64 hex chars)"),
                ));
            }
        }
        let mut buf = Vec::with_capacity(200);
        buf.extend_from_slice(contract_core_digest.as_bytes());
        buf.push(0);
        buf.extend_from_slice(linked_text_blake3.as_bytes());
        buf.push(0);
        buf.extend_from_slice(semantics_blake3.as_bytes());
        buf.push(0);
        let id = blake3_domain(PCC_SW_MODULE_ID_DOMAIN, &buf);
        let lean_module = format!("NoblePccSW_{}", &id[..16]);
        Ok(Self {
            lean_callee_fn: format!("{lean_module}_as_sw_callee"),
            lean_contract_theorem: format!("{lean_module}_lifted_contract"),
            lean_frame_theorem: format!("{lean_module}_lifted_frame_preserving"),
            lean_resource_theorem: format!("{lean_module}_lifted_resource_sound"),
            lean_module,
        })
    }
}

pub struct DeriveValidateSwCalleeIdsInput<'a> {
    pub contract_core_digest: &'a str,
    pub linked_text_blake3: &'a str,
    pub semantics_blake3: &'a str,
    pub record_module: &'a str,
    pub record_callee_fn: &'a str,
    pub record_contract_theorem: &'a str,
    pub record_frame_theorem: &'a str,
    pub record_resource_theorem: &'a str,
}

impl CanonicalStoreWorldCalleeIds {
    /// Derive canonical identifiers from the cryptographic identity triple and fail-closed with
    /// `E_PCC_SW_CALLEE_BINDING_MISMATCH` if ANY persisted record field deviates.
    pub fn derive_and_validate(
        input: DeriveValidateSwCalleeIdsInput<'_>,
    ) -> Result<Self, PccElfError> {
        let DeriveValidateSwCalleeIdsInput {
            contract_core_digest,
            linked_text_blake3,
            semantics_blake3,
            record_module,
            record_callee_fn,
            record_contract_theorem,
            record_frame_theorem,
            record_resource_theorem,
        } = input;
        let canon = Self::from_identity_hashes(
            contract_core_digest,
            linked_text_blake3,
            semantics_blake3,
        )?;
        if record_module != canon.lean_module
            || record_callee_fn != canon.lean_callee_fn
            || record_contract_theorem != canon.lean_contract_theorem
            || record_frame_theorem != canon.lean_frame_theorem
            || record_resource_theorem != canon.lean_resource_theorem
        {
            return Err(PccElfError::new(
                "E_PCC_SW_CALLEE_BINDING_MISMATCH",
                format!(
                    "StoreWorld callee Lean identifiers disagree with canonical identity `{}` (got module=`{record_module}`, fn=`{record_callee_fn}`, contract=`{record_contract_theorem}`, frame=`{record_frame_theorem}`, resource=`{record_resource_theorem}`)",
                    canon.lean_module
                ),
            ));
        }
        Ok(canon)
    }

    pub fn lean_module(&self) -> &str {
        &self.lean_module
    }

    pub fn lean_callee_fn(&self) -> &str {
        &self.lean_callee_fn
    }

    pub fn lean_contract_theorem(&self) -> &str {
        &self.lean_contract_theorem
    }

    pub fn lean_frame_theorem(&self) -> &str {
        &self.lean_frame_theorem
    }

    pub fn lean_resource_theorem(&self) -> &str {
        &self.lean_resource_theorem
    }
}

/// Cryptographic sidecar (`<lean_module>.olean.binding.json`) authenticating a registered
/// `StoreWorld` callee's `.olean` against its exact SSA, machine bytes, contract digest,
/// semantics closure, and dual-kernel provenance.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StoreWorldOleanBinding {
    pub schema: String,
    pub lean_module: String,
    pub olean_blake3: String,
    pub ssa_blake3: String,
    pub text_blake3: String,
    pub raw_text_blake3: String,
    pub contract_digest: String,
    pub semantics_closure_blake3: String,
    pub independent_kernel_verified: bool,
    pub trust_model: String,
    pub binding_blake3: String,
}

/// Authenticated in-memory `.olean` + consumer-derived canonical IDs for an explicitly admitted
/// `StoreWorld` callee ready for private `0o400`/`0o500` staging (zero TOCTOU!).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdmittedStoreWorldCalleeOlean {
    canon_ids: CanonicalStoreWorldCalleeIds,
    olean: VerifiedOleanBytes,
}

impl AdmittedStoreWorldCalleeOlean {
    pub fn from_verified(
        canon_ids: CanonicalStoreWorldCalleeIds,
        olean: VerifiedOleanBytes,
    ) -> Self {
        Self { canon_ids, olean }
    }

    pub fn canon_ids(&self) -> &CanonicalStoreWorldCalleeIds {
        &self.canon_ids
    }

    pub fn lean_module(&self) -> &str {
        self.canon_ids.lean_module()
    }

    pub fn olean(&self) -> &VerifiedOleanBytes {
        &self.olean
    }
}

/// Encode `StoreWorldEntryPre` exhaustively (ZERO `..` wildcards!).
fn encode_sw_entry_pre_for_digest(pre: &StoreWorldEntryPre, buf: &mut Vec<u8>) {
    let StoreWorldEntryPre {
        readable_const,
        writable_const,
        readable_slices,
        writable_tables,
        arg_bounds,
        has_world_token,
    } = pre;
    buf.push(u8::from(*has_world_token));
    buf.extend_from_slice(&(readable_const.len() as u64).to_le_bytes());
    for &(a, n) in readable_const {
        buf.extend_from_slice(&(a as u64).to_le_bytes());
        buf.extend_from_slice(&n.to_le_bytes());
    }
    buf.extend_from_slice(&(writable_const.len() as u64).to_le_bytes());
    for &(a, n) in writable_const {
        buf.extend_from_slice(&(a as u64).to_le_bytes());
        buf.extend_from_slice(&n.to_le_bytes());
    }
    buf.extend_from_slice(&(readable_slices.len() as u64).to_le_bytes());
    for &(p, l, m) in readable_slices {
        buf.extend_from_slice(&(p as u64).to_le_bytes());
        buf.extend_from_slice(&(l as u64).to_le_bytes());
        buf.extend_from_slice(&m.to_le_bytes());
    }
    buf.extend_from_slice(&(writable_tables.len() as u64).to_le_bytes());
    for t in writable_tables {
        let noble_ssa::nssa_store_world_ir::WritableTableExtent {
            ptr_arg,
            cap_arg,
            elem_stride,
            max_cap,
        } = t;
        buf.extend_from_slice(&(*ptr_arg as u64).to_le_bytes());
        buf.extend_from_slice(&(*cap_arg as u64).to_le_bytes());
        buf.extend_from_slice(&elem_stride.to_le_bytes());
        buf.extend_from_slice(&max_cap.to_le_bytes());
    }
    buf.extend_from_slice(&(arg_bounds.len() as u64).to_le_bytes());
    for &(a, lo, hi) in arg_bounds {
        buf.extend_from_slice(&(a as u64).to_le_bytes());
        buf.extend_from_slice(&lo.to_le_bytes());
        buf.extend_from_slice(&hi.to_le_bytes());
    }
}

/// Compute the core contract-and-implementation digest BEFORE Lean module ID derivation.
pub fn compute_store_world_contract_core_digest(
    parsed: &StoreWorldSsaProgram,
    raw_text_blake3: &str,
    text_blake3: &str,
) -> String {
    let mut buf = Vec::with_capacity(512);
    buf.extend_from_slice(&(parsed.arity() as u64).to_le_bytes());
    buf.extend_from_slice(&(parsed.frame_bytes() as u64).to_le_bytes());
    buf.extend_from_slice(&(parsed.static_stack_bound_bytes() as u64).to_le_bytes());
    buf.extend_from_slice(&(parsed.depth() as u64).to_le_bytes());
    buf.extend_from_slice(parsed.derived_isa_required().as_str().as_bytes());
    buf.push(0);
    buf.extend_from_slice(parsed.ssa_blake3().as_bytes());
    buf.push(0);
    buf.extend_from_slice(raw_text_blake3.as_bytes());
    buf.push(0);
    buf.extend_from_slice(text_blake3.as_bytes());
    buf.push(0);
    encode_sw_entry_pre_for_digest(parsed.entry_pre(), &mut buf);
    buf.extend_from_slice(&(parsed.sw_callees().len() as u64).to_le_bytes());
    for c in parsed.sw_callees() {
        buf.extend_from_slice(c.ssa_blake3.as_bytes());
        buf.push(0);
        buf.extend_from_slice(c.raw_text_blake3.as_bytes());
        buf.push(0);
    }
    blake3_domain(PCC_SW_CONTRACT_CORE_DOMAIN, &buf)
}

/// Compute the exhaustive domain-separated BLAKE3 contract digest over EVERY field of
/// `StoreWorldCalleeRecord` and `StoreWorldCalleeOrigin` (ZERO `..` wildcards!).
pub fn compute_store_world_callee_contract_digest(
    rec: &StoreWorldCalleeRecord,
) -> Result<String, PccElfError> {
    let StoreWorldCalleeRecord {
        origin,
        program,
        canonical_name,
        depth,
        arity,
        frame_bytes,
        static_stack_bytes,
        isa_required,
        ssa_blake3,
        stmt_blake3,
        raw_text_blake3,
        text_blake3,
        text_bytes,
        text_hex,
        body_subranges,
        entry_pre,
        independent_kernel_verified,
        trust_model,
        export_blake3,
        semantics_closure_blake3,
        dependency_sw_hashes,
    } = rec;

    let mut buf = Vec::with_capacity(512);
    // R8 P1 #2: `canonical_name` is a non-semantic alpha-renamable display label; excluded so
    // module ID, store index key, and sidecar binding digest are 100% alpha-invariant and
    // two alpha-equivalent functions share ONE immutable content-addressed entry.
    // R32 P1-C: bind explicit canonical program kind (`"ssa"` vs built-in `"wire_echo_be"` /
    // `"kv_wire_tx"`) AND consumer-owned Lean `stmt_blake3` directly into the contract digest!
    let _ = canonical_name;
    buf.extend_from_slice(canonical_sw_program_kind(program).as_bytes());
    buf.push(0);
    buf.extend_from_slice(&(*depth as u64).to_le_bytes());
    buf.extend_from_slice(&(*arity as u64).to_le_bytes());
    buf.extend_from_slice(&(*frame_bytes as u64).to_le_bytes());
    buf.extend_from_slice(&(*static_stack_bytes as u64).to_le_bytes());
    buf.extend_from_slice(isa_required.as_str().as_bytes());
    buf.push(0);
    buf.extend_from_slice(ssa_blake3.as_bytes());
    buf.push(0);
    buf.extend_from_slice(stmt_blake3.as_bytes());
    buf.push(0);
    buf.extend_from_slice(raw_text_blake3.as_bytes());
    buf.push(0);
    buf.extend_from_slice(text_blake3.as_bytes());
    buf.push(0);
    buf.extend_from_slice(&(text_bytes.len() as u64).to_le_bytes());
    let _ = text_hex; // cryptographically equivalent to text_bytes (verified by verify_record_integrity)
    buf.extend_from_slice(&(body_subranges.len() as u64).to_le_bytes());
    for sub in body_subranges {
        let CodeBodySubrange {
            start_offset,
            end_offset,
        } = *sub;
        buf.extend_from_slice(&start_offset.to_le_bytes());
        buf.extend_from_slice(&end_offset.to_le_bytes());
    }
    encode_sw_entry_pre_for_digest(entry_pre, &mut buf);
    buf.push(u8::from(*independent_kernel_verified));
    buf.extend_from_slice(trust_model.as_bytes());
    buf.push(0);
    match export_blake3 {
        Some(exp) => {
            buf.push(1);
            buf.extend_from_slice(exp.as_bytes());
        }
        None => {
            buf.push(0);
        }
    }
    buf.push(0);
    buf.extend_from_slice(semantics_closure_blake3.as_bytes());
    buf.push(0);
    buf.extend_from_slice(&(dependency_sw_hashes.len() as u64).to_le_bytes());
    for h in dependency_sw_hashes {
        buf.extend_from_slice(h.as_bytes());
        buf.push(0);
    }

    match origin {
        StoreWorldCalleeOrigin::Builtin { name } => {
            return Err(PccElfError::new(
                "E_SW_STORE_BUILTIN_FORBIDDEN",
                format!("cannot compute contract digest for forbidden Builtin `{name}`"),
            ));
        }
        StoreWorldCalleeOrigin::CertifiedStoreWorld {
            depth: origin_depth,
            lean_module,
            lean_callee_fn,
            lean_contract_theorem,
            lean_frame_theorem,
            lean_resource_theorem,
            olean_dir,
            olean_blake3,
            callee_target_offsets,
            parsed_prog,
        } => {
            buf.push(1);
            buf.extend_from_slice(&(*origin_depth as u64).to_le_bytes());
            buf.extend_from_slice(lean_module.as_bytes());
            buf.push(0);
            buf.extend_from_slice(lean_callee_fn.as_bytes());
            buf.push(0);
            buf.extend_from_slice(lean_contract_theorem.as_bytes());
            buf.push(0);
            buf.extend_from_slice(lean_frame_theorem.as_bytes());
            buf.push(0);
            buf.extend_from_slice(lean_resource_theorem.as_bytes());
            buf.push(0);
            // `olean_dir` is host-local and `olean_blake3` is bound by `StoreWorldOleanBinding`;
            // bind both explicitly with ZERO `..` wildcard.
            let _ = (olean_dir, olean_blake3);
            buf.extend_from_slice(&(callee_target_offsets.len() as u64).to_le_bytes());
            for &(cidx, off) in callee_target_offsets {
                buf.extend_from_slice(&(cidx as u64).to_le_bytes());
                buf.extend_from_slice(&(off as u64).to_le_bytes());
            }
            // Non-semantic `parsed_prog.fn_name()` excluded for alpha-invariance (R8 P1 #2).
            buf.extend_from_slice(&(parsed_prog.arity() as u64).to_le_bytes());
            buf.extend_from_slice(&(parsed_prog.num_slots() as u64).to_le_bytes());
            buf.extend_from_slice(&(parsed_prog.ret_slot() as u64).to_le_bytes());
            buf.extend_from_slice(parsed_prog.ssa_blake3().as_bytes());
            buf.push(0);
        }
    }

    Ok(blake3_domain(PCC_SW_CONTRACT_DIGEST_DOMAIN, &buf))
}

pub struct SwOleanBindingDigestInput<'a> {
    pub olean_blake3: &'a str,
    pub ssa_blake3: &'a str,
    pub text_blake3: &'a str,
    pub raw_text_blake3: &'a str,
    pub contract_digest: &'a str,
    pub semantics_closure_blake3: &'a str,
    pub lean_module: &'a str,
    pub independent_kernel_verified: bool,
    pub trust_model: &'a str,
}

pub fn compute_sw_olean_binding_blake3(input: SwOleanBindingDigestInput<'_>) -> String {
    let SwOleanBindingDigestInput {
        olean_blake3,
        ssa_blake3,
        text_blake3,
        raw_text_blake3,
        contract_digest,
        semantics_closure_blake3,
        lean_module,
        independent_kernel_verified,
        trust_model,
    } = input;
    let ind_flag = if independent_kernel_verified { "1" } else { "0" };
    let mut buf = Vec::with_capacity(512);
    for part in [
        SW_OLEAN_BINDING_SCHEMA,
        olean_blake3,
        ssa_blake3,
        text_blake3,
        raw_text_blake3,
        contract_digest,
        semantics_closure_blake3,
        lean_module,
        ind_flag,
        trust_model,
    ] {
        buf.extend_from_slice(part.as_bytes());
        buf.push(0);
    }
    blake3_domain(PCC_SW_OLEAN_BINDING_DOMAIN, &buf)
}

/// Parsed `--expected-dest-store-blake3 <HEX|absent>` destination store provenance pin (R10 P1-1).
/// origins, unpinned trust, and any digest/identifier mismatch fail-closed).
pub fn validate_callee_store_pin(
    actual_store_blake3: Option<&str>,
    expected_pin: Option<&str>,
    require_pinned_store: bool,
    allow_unpinned_callee_store: bool,
) -> Result<(), PccElfError> {
    if let Some(raw_pin) = expected_pin {
        let pin = raw_pin.trim().to_ascii_lowercase();
        if pin.len() != 64 || !pin.bytes().all(|b| b.is_ascii_hexdigit()) {
            return Err(PccElfError::new(
                "E_PCC_CALLEE_STORE_PIN_MISMATCH",
                format!(
                    "invalid --expected-callee-store-blake3 `{raw_pin}` (expected 64 hex chars)"
                ),
            ));
        }
        let Some(actual) = actual_store_blake3 else {
            return Err(PccElfError::new(
                "E_PCC_CALLEE_STORE_PIN_MISMATCH",
                "--expected-callee-store-blake3 was supplied without --callee-store",
            ));
        };
        if actual != pin {
            return Err(PccElfError::new(
                "E_PCC_CALLEE_STORE_PIN_MISMATCH",
                format!(
                    "callee store index BLAKE3 ({actual}) disagrees with --expected-callee-store-blake3 ({pin})"
                ),
            ));
        }
    } else if actual_store_blake3.is_some()
        && (require_pinned_store || !allow_unpinned_callee_store)
    {
        return Err(PccElfError::new(
            "E_PCC_CALLEE_STORE_PIN_REQUIRED",
            "--callee-store requires --expected-callee-store-blake3 <HEX> before importing any .olean (pass --allow-unpinned-callee-store only for downgraded unpinned-dev diagnostics)",
        ));
    }
    Ok(())
}

fn read_regular_sw_store_file(path: &Path, label: &str) -> Result<Vec<u8>, PccElfError> {
    let err = |msg: String| PccElfError::new("E_PCC_SW_OLEAN_HASH_MISMATCH", msg);
    let meta = fs::symlink_metadata(path).map_err(|e| err(format!("missing {label} {}: {e}", path.display())))?;
    if meta.file_type().is_symlink() || !meta.is_file() {
        return Err(err(format!("{label} {} must be a regular non-symlink file", path.display())));
    }
    fs::read(path).map_err(|e| err(format!("failed reading {label} {}: {e}", path.display())))
}

pub fn verify_and_read_sw_callee_olean_binding_with_trust(
    rec: &StoreWorldCalleeRecord,
    expected_semantics_blake3: &str,
    trust: &LeanTrustOptions,
) -> Result<AdmittedStoreWorldCalleeOlean, PccElfError> {
    let StoreWorldCalleeOrigin::CertifiedStoreWorld {
        depth: _,
        lean_module,
        lean_callee_fn,
        lean_contract_theorem,
        lean_frame_theorem,
        lean_resource_theorem,
        olean_dir,
        olean_blake3,
        callee_target_offsets: _,
        parsed_prog,
    } = &rec.origin
    else {
        return Err(PccElfError::new(
            "E_SW_STORE_BUILTIN_FORBIDDEN",
            format!("StoreWorld callee `{}` has forbidden non-CertifiedStoreWorld origin", rec.canonical_name),
        ));
    };

    if rec.body_subranges.is_empty() {
        return Err(PccElfError::new(
            "E_PCC_SW_MISSING_BODY_SUBRANGES",
            format!("StoreWorld callee `{}` has empty body_subranges", rec.canonical_name),
        ));
    }
    validate_code_body_subranges(
        &rec.body_subranges,
        rec.text_bytes.len() as u64,
        &format!("StoreWorld callee `{}`", rec.canonical_name),
    )
    .map_err(|e| PccElfError::new("E_PCC_SW_MISSING_BODY_SUBRANGES", e.message))?;

    StoreWorldCalleeStore::verify_record_integrity(rec).map_err(|e| {
        PccElfError::new(
            "E_PCC_SW_OLEAN_HASH_MISMATCH",
            format!("StoreWorld callee `{}` integrity check failed: {}", rec.canonical_name, e.message),
        )
    })?;

    if !rec.independent_kernel_verified {
        return Err(PccElfError::new(
            "E_PCC_REGISTER_REQUIRES_INDEPENDENT_KERNEL",
            format!("StoreWorld callee `{}` lacks independent_kernel_verified=true", rec.canonical_name),
        ));
    }
    if !(trust.allow_unpinned_semantics || trust.allow_unpinned_lean)
        && rec.trust_model != RELEASE_TRUST_MODEL
        && rec.trust_model != LEGACY_DUAL_KERNEL_TRUST_MODEL
    {
        return Err(PccElfError::new(
            "E_PCC_UNPINNED_CALLEE_STORE_ENTRY",
            format!(
                "StoreWorld callee `{}` has non-pinned trust_model `{}` (strict mode requires `{RELEASE_TRUST_MODEL}` or historical `{LEGACY_DUAL_KERNEL_TRUST_MODEL}`)",
                rec.canonical_name, rec.trust_model
            ),
        ));
    }
    if rec.semantics_closure_blake3 != expected_semantics_blake3 {
        return Err(PccElfError::new(
            "E_PCC_SW_OLEAN_HASH_MISMATCH",
            format!(
                "StoreWorld callee `{}` semantics_closure_blake3 ({}) disagrees with current closure ({expected_semantics_blake3})",
                rec.canonical_name, rec.semantics_closure_blake3
            ),
        ));
    }

    let core_digest = compute_store_world_contract_core_digest(
        parsed_prog,
        rec.raw_text_blake3.as_str(),
        rec.text_blake3.as_str(),
    );
    let canon_ids = CanonicalStoreWorldCalleeIds::derive_and_validate(DeriveValidateSwCalleeIdsInput {
        contract_core_digest: &core_digest,
        linked_text_blake3: rec.text_blake3.as_str(),
        semantics_blake3: expected_semantics_blake3,
        record_module: lean_module,
        record_callee_fn: lean_callee_fn,
        record_contract_theorem: lean_contract_theorem,
        record_frame_theorem: lean_frame_theorem,
        record_resource_theorem: lean_resource_theorem,
    })?;

    let (Some(dir), Some(expected_olean_hash)) = (olean_dir.as_deref(), olean_blake3.as_deref()) else {
        return Err(PccElfError::new(
            "E_PCC_SW_OLEAN_HASH_MISMATCH",
            format!("StoreWorld callee `{}` missing required olean_dir or olean_blake3 pin", rec.canonical_name),
        ));
    };

    let olean_path = Path::new(dir).join(format!("{}.olean", canon_ids.lean_module()));
    let olean_bytes = read_regular_sw_store_file(&olean_path, "StoreWorld callee olean")?;
    let verified_olean = VerifiedOleanBytes::from_authenticated_bytes(
        olean_bytes,
        expected_olean_hash,
        "E_PCC_SW_OLEAN_HASH_MISMATCH",
        &format!("tampered StoreWorld callee olean `{}.olean`", canon_ids.lean_module()),
    )?;

    let binding_path = Path::new(dir).join(format!("{}.olean.binding.json", canon_ids.lean_module()));
    let binding_bytes = read_regular_sw_store_file(&binding_path, "StoreWorld callee binding sidecar")?;
    let binding_raw = String::from_utf8(binding_bytes).map_err(|e| {
        PccElfError::new(
            "E_PCC_SW_OLEAN_HASH_MISMATCH",
            format!("non-UTF8 StoreWorld callee binding sidecar {}: {e}", binding_path.display()),
        )
    })?;
    let binding: StoreWorldOleanBinding = serde_json::from_str(&binding_raw).map_err(|e| {
        PccElfError::new(
            "E_PCC_SW_OLEAN_HASH_MISMATCH",
            format!("malformed StoreWorld callee binding sidecar {}: {e}", binding_path.display()),
        )
    })?;

    let expected_contract_digest = compute_store_world_callee_contract_digest(rec)?;
    let expected_binding_b3 = compute_sw_olean_binding_blake3(SwOleanBindingDigestInput {
        olean_blake3: verified_olean.blake3(),
        ssa_blake3: rec.ssa_blake3.as_str(),
        text_blake3: rec.text_blake3.as_str(),
        raw_text_blake3: rec.raw_text_blake3.as_str(),
        contract_digest: &expected_contract_digest,
        semantics_closure_blake3: expected_semantics_blake3,
        lean_module: canon_ids.lean_module(),
        independent_kernel_verified: rec.independent_kernel_verified,
        trust_model: &rec.trust_model,
    });
    if binding.schema != SW_OLEAN_BINDING_SCHEMA
        || binding.lean_module != canon_ids.lean_module()
        || binding.olean_blake3 != verified_olean.blake3()
        || binding.ssa_blake3 != rec.ssa_blake3.as_str()
        || binding.text_blake3 != rec.text_blake3.as_str()
        || binding.raw_text_blake3 != rec.raw_text_blake3.as_str()
        || binding.contract_digest != expected_contract_digest
        || binding.semantics_closure_blake3 != expected_semantics_blake3
        || !binding.independent_kernel_verified
        || binding.trust_model != rec.trust_model
        || binding.binding_blake3 != expected_binding_b3
    {
        return Err(PccElfError::new(
            "E_PCC_SW_OLEAN_HASH_MISMATCH",
            format!("StoreWorld callee `{}` cryptographic binding sidecar mismatch", canon_ids.lean_module()),
        ));
    }

    Ok(AdmittedStoreWorldCalleeOlean::from_verified(canon_ids, verified_olean))
}

#[derive(Clone, Debug)]
pub struct AuthenticatedSwCalleeBinding {
    pub canon_ids: CanonicalStoreWorldCalleeIds,
    pub record: StoreWorldCalleeRecord,
}

fn format_lean_byte_chunk_slice(chunks: &[&[u8]]) -> String {
    if chunks.is_empty() {
        return "[]".to_string();
    }
    if chunks.len() > 128 {
        let mid = chunks.len() / 2;
        let left = format_lean_byte_chunk_slice(&chunks[..mid]);
        let right = format_lean_byte_chunk_slice(&chunks[mid..]);
        return format!("({left} ++\n{right})");
    }
    let mut out = String::from("[\n");
    for (ci, chunk) in chunks.iter().enumerate() {
        if ci > 0 {
            out.push_str(",\n");
        }
        out.push_str("  [");
        for (bi, &b) in chunk.iter().enumerate() {
            if bi > 0 {
                out.push_str(", ");
            }
            out.push_str(&format!("0x{b:02x}"));
        }
        out.push(']');
    }
    out.push_str("\n]");
    out
}

pub(crate) fn format_lean_byte_chunks(bytes: &[u8]) -> String {
    if bytes.is_empty() {
        return "[]".to_string();
    }
    let chunks: Vec<&[u8]> = bytes.chunks(STORE_WORLD_LEAN_CHUNK_BYTES).collect();
    format_lean_byte_chunk_slice(&chunks)
}

pub(crate) fn fmt_lean_sw_stmt(stmt: &StoreWorldStmt, out: &mut String, indent: usize) {
    let push_args = |args: &[usize], out: &mut String| {
        for (i, a) in args.iter().enumerate() {
            if i > 0 { out.push_str(", "); }
            out.push_str(&a.to_string());
        }
        out.push(']');
    };
    match stmt {
        StoreWorldStmt::Nop => out.push_str(".nop"),
        StoreWorldStmt::SetConst { dst, imm } => out.push_str(&format!(".setConst {dst} (0x{imm:016x}#64)")),
        StoreWorldStmt::Copy { dst, src } => out.push_str(&format!(".copy {dst} {src}")),
        StoreWorldStmt::BinOp { op, dst, lhs, rhs } => out.push_str(&format!(".binOp {} {dst} {lhs} {rhs}", op.lean_ctor())),
        StoreWorldStmt::Load { rc, width, dst, base, idx } => out.push_str(&format!(".load {} {} {dst} {base} {idx}", rc.lean_ctor(), width.lean_ctor())),
        StoreWorldStmt::LoadBE { rc, width, dst, base, idx } => out.push_str(&format!(".loadBE {} {} {dst} {base} {idx}", rc.lean_ctor(), width.lean_ctor())),
        StoreWorldStmt::Store { rc, width, base, idx, val } => out.push_str(&format!(".store {} {} {base} {idx} {val}", rc.lean_ctor(), width.lean_ctor())),
        StoreWorldStmt::StoreBE { rc, width, base, idx, val } => out.push_str(&format!(".storeBE {} {} {base} {idx} {val}", rc.lean_ctor(), width.lean_ctor())),
        StoreWorldStmt::Call { dst, callee_idx, callee_hash, args } => {
            out.push_str(&format!(".call {dst} {callee_idx} \"{callee_hash}\" ["));
            push_args(args, out);
        }
        StoreWorldStmt::CallSW { dst, callee_idx, callee_hash, args } => {
            out.push_str(&format!(".callSW {dst} {callee_idx} \"{callee_hash}\" ["));
            push_args(args, out);
        }
        StoreWorldStmt::IfNz { cond, then_body, else_body } => {
            let pad = " ".repeat(indent);
            out.push_str(&format!(".ifNz {cond}\n{pad}("));
            fmt_lean_sw_stmt(then_body, out, indent + 2);
            out.push_str(&format!(")\n{pad}("));
            fmt_lean_sw_stmt(else_body, out, indent + 2);
            out.push(')');
        }
        StoreWorldStmt::ForLoop { count_slot, iter_slot, body } => {
            let pad = " ".repeat(indent);
            out.push_str(&format!(".forLoop {count_slot} {iter_slot}\n{pad}("));
            fmt_lean_sw_stmt(body, out, indent + 2);
            out.push(')');
        }
        StoreWorldStmt::Pair(a, b) => {
            let pad = " ".repeat(indent);
            out.push_str(&format!(".pair\n{pad}("));
            fmt_lean_sw_stmt(a, out, indent + 2);
            out.push_str(&format!(")\n{pad}("));
            fmt_lean_sw_stmt(b, out, indent + 2);
            out.push(')');
        }
    }
}

pub(crate) fn fmt_lean_sw_entry_pre(pre: &StoreWorldEntryPre, out: &mut String) -> Result<(), PccElfError> {
    let StoreWorldEntryPre { readable_const, writable_const, readable_slices, writable_tables, arg_bounds, has_world_token } = pre;
    let join_pairs = |xs: &[(usize, u64)]| xs.iter().map(|(a, n)| format!("({a}, {n})")).collect::<Vec<_>>().join(", ");
    let slices = readable_slices.iter().map(|(p, l, m)| format!("({p}, {l}, {m})")).collect::<Vec<_>>().join(", ");
    let mut tables = Vec::with_capacity(writable_tables.len());
    for t in writable_tables {
        let shift = t.stride_shift().map_err(|e| PccElfError::new("E_PCC_STORE_WORLD_INVALID_PRE", e.message))?;
        tables.push(format!("{{ baseArgIdx := {}, maskArgIdx := {}, strideShift := {shift}, maxMask := {} }}", t.ptr_arg, t.cap_arg, t.max_cap));
    }
    let bounds = arg_bounds.iter().map(|(a, lo, hi)| format!("({a}, {lo}, {hi})")).collect::<Vec<_>>().join(", ");
    out.push_str(&format!(
        "  readableConst := [{}]\n  writableConst := [{}]\n  readableSlices := [{slices}]\n  writableTables := [{}]\n  argBounds := [{bounds}]\n  hasWorldToken := {}\n",
        join_pairs(readable_const),
        join_pairs(writable_const),
        tables.join(", "),
        if *has_world_token { "true" } else { "false" }
    ));
    Ok(())
}

/// Emit the repeated Lean `intro <binder> <hyp>; simp only [...]; ...` list-membership proof.
pub(crate) fn emit_lean_list_mem_proof(
    out: &mut String,
    binder: &str,
    hyp: &str,
    simp_items: &str,
    proofs: &[String],
    indent: &str,
    trailing_blank: bool,
) {
    if proofs.is_empty() {
        out.push_str(&format!("{indent}intro {binder} {hyp}\n{indent}cases {hyp}\n"));
    } else if proofs.len() == 1 {
        out.push_str(&format!(
            "{indent}intro {binder} {hyp}\n{indent}simp only [{simp_items}, List.mem_cons, List.not_mem_nil, or_false] at {hyp}\n{indent}subst {hyp}\n{indent}exact {}\n",
            proofs[0]
        ));
    } else {
        let disj = vec!["rfl"; proofs.len()].join(" | ");
        out.push_str(&format!(
            "{indent}intro {binder} {hyp}\n{indent}simp only [{simp_items}, List.mem_cons, List.not_mem_nil, or_false] at {hyp}\n{indent}rcases {hyp} with {disj}\n"
        ));
        for p in proofs {
            out.push_str(&format!("{indent}· exact {p}\n"));
        }
    }
    if trailing_blank {
        out.push('\n');
    }
}

/// Emit one builtin `LinkedCallee` entry and return `(frame_proof, resource_proof)`.
pub(crate) fn emit_builtin_linked_callee_entry(
    out: &mut String,
    kind: BuiltinCalleeKind,
    off: usize,
    raw_hex: &Blake3Hex,
    comma: &str,
    err_ctx: &str,
) -> Result<(String, String), PccElfError> {
    match kind {
        BuiltinCalleeKind::Fnv1aHashU8 => {
            out.push_str(&format!(
                "  {{ targetOff := {off},\n    contract := fnv1aHashU8Contract (fnHash := \"{raw_hex}\"),\n    calleeBytes := X86_64Fnv1aSem.fnv1aHashU8Bytes,\n    execFn := execFnv1aCallee,\n    peakStackFn := execFnv1aPeakStack,\n    sound := fnv1a_hash_u8_callee_sound (fnHash := \"{raw_hex}\") }}{comma}\n"
            ));
            Ok((
                format!("fnv1a_frame_preserving \"{raw_hex}\""),
                format!("fnv1a_hash_u8_resource_sound \"{raw_hex}\""),
            ))
        }
        BuiltinCalleeKind::BytesEqAvx512 => {
            out.push_str(&format!(
                "  {{ targetOff := {off},\n    contract := bytesEqAvx512Contract (fnHash := \"{raw_hex}\"),\n    calleeBytes := X86_64MemEqSem.bytesEqAvx512Bytes,\n    execFn := execBytesEqCalleeWithVec ymmInit zmmHiInit kInit,\n    peakStackFn := execBytesEqPeakStackWithVec ymmInit zmmHiInit kInit,\n    sound := bytes_eq_avx512_callee_sound_any_vec \"{raw_hex}\" ymmInit zmmHiInit kInit }}{comma}\n"
            ));
            Ok((
                format!("bytesEq_frame_preserving \"{raw_hex}\""),
                format!("bytes_eq_avx512_resource_sound_any_vec \"{raw_hex}\" ymmInit zmmHiInit kInit"),
            ))
        }
        BuiltinCalleeKind::Rfc1071CksumU8 => {
            out.push_str(&format!(
                "  {{ targetOff := {off},\n    contract := rfc1071CksumU8Contract (fnHash := \"{raw_hex}\"),\n    calleeBytes := X86_64CksumSem.rfc1071CksumBytes,\n    execFn := execCksumCallee,\n    peakStackFn := execCksumPeakStack,\n    sound := rfc1071_cksum_u8_callee_sound (fnHash := \"{raw_hex}\") }}{comma}\n"
            ));
            Ok((
                format!("rfc1071_frame_preserving \"{raw_hex}\""),
                format!("rfc1071_cksum_u8_resource_sound \"{raw_hex}\""),
            ))
        }
        BuiltinCalleeKind::RespIndexLfAvx512
        | BuiltinCalleeKind::K1BaseScalar
        | BuiltinCalleeKind::K1FastBitmask
        | BuiltinCalleeKind::K1Avx2Lut => Err(PccElfError::new(
            "E_PCC_STORE_WORLD_CALLEE_HASH_MISMATCH",
            format!("unsupported StoreWorld builtin callee kind `{kind:?}`{err_ctx}"),
        )),
    }
}

/// Resolve and canonically validate a transitive `call_sw` grandchild record from `--callee-store`.
pub(crate) fn resolve_sw_grandchild<'a>(
    parent_rec: &StoreWorldCalleeRecord,
    gc: &ResolvedStoreWorldCallee,
    offset_map: &BTreeMap<usize, usize>,
    sw_store: Option<&'a StoreWorldCalleeStore>,
) -> Result<(&'a StoreWorldCalleeRecord, usize, CanonicalStoreWorldCalleeIds), PccElfError> {
    let store = sw_store.ok_or_else(|| {
        PccElfError::new(
            "E_PCC_SW_CALLEE_BINDING_MISMATCH",
            format!("transitive StoreWorld callee `{}` requires --callee-store for binding", gc.canonical_name),
        )
    })?;
    let gc_rec = store
        .find_by_ssa_and_raw_hash(gc.ssa_blake3.as_str(), gc.raw_text_blake3.as_str())
        .ok_or_else(|| {
            PccElfError::new(
                "E_PCC_SW_CALLEE_BINDING_MISMATCH",
                format!("transitive StoreWorld callee `{}` missing from --callee-store", gc.canonical_name),
            )
        })?;
    let gc_target_off = offset_map.get(&gc.callee_idx).copied().ok_or_else(|| {
        PccElfError::new(
            "E_PCC_SW_CALLEE_BINDING_MISMATCH",
            format!("StoreWorld callee `{}` missing callee_target_offsets for grandchild idx {}", parent_rec.canonical_name, gc.callee_idx),
        )
    })?;
    let StoreWorldCalleeOrigin::CertifiedStoreWorld {
        depth: _,
        lean_module,
        lean_callee_fn,
        lean_contract_theorem,
        lean_frame_theorem,
        lean_resource_theorem,
        olean_dir: _,
        olean_blake3: _,
        callee_target_offsets: _,
        parsed_prog: gc_prog,
    } = &gc_rec.origin
    else {
        return Err(PccElfError::new(
            "E_SW_STORE_BUILTIN_FORBIDDEN",
            format!("grandchild `{}` has forbidden Builtin origin", gc.canonical_name),
        ));
    };
    let gc_core = compute_store_world_contract_core_digest(
        gc_prog,
        gc_rec.raw_text_blake3.as_str(),
        gc_rec.text_blake3.as_str(),
    );
    let gc_ids = CanonicalStoreWorldCalleeIds::derive_and_validate(DeriveValidateSwCalleeIdsInput {
        contract_core_digest: &gc_core,
        linked_text_blake3: gc_rec.text_blake3.as_str(),
        semantics_blake3: &gc_rec.semantics_closure_blake3,
        record_module: lean_module,
        record_callee_fn: lean_callee_fn,
        record_contract_theorem: lean_contract_theorem,
        record_frame_theorem: lean_frame_theorem,
        record_resource_theorem: lean_resource_theorem,
    })?;
    Ok((gc_rec, gc_target_off, gc_ids))
}

/// Emit `{prefix}ChildProg_{tag}`, `{prefix}ChildEntryPre_{tag}`, `{prefix}ChildBytesChunks_{tag}`,
/// and the opening header of `{prefix}ChildLinkedCallees_{tag}`.
pub(crate) fn emit_sw_child_prog_pre_bytes(
    out: &mut String,
    comment: &str,
    prefix: &str,
    tag: &str,
    parsed_prog: &StoreWorldSsaProgram,
    text_bytes: &[u8],
    has_child_sw: bool,
) -> Result<(), PccElfError> {
    out.push_str(comment);
    out.push_str(&format!(
        "def {prefix}ChildProg_{tag} : StoreWorldProg where\n  numSlots := {}\n  frameBytes := {}\n  retSlot := {}\n  body :=\n    ",
        parsed_prog.num_slots(),
        parsed_prog.frame_bytes(),
        parsed_prog.ret_slot()
    ));
    fmt_lean_sw_stmt(parsed_prog.body(), out, 6);
    out.push_str(&format!("\n\ndef {prefix}ChildEntryPre_{tag} : StoreWorldEntryPre where\n"));
    fmt_lean_sw_entry_pre(parsed_prog.entry_pre(), out)?;
    out.push_str(&format!("\ndef {prefix}ChildBytesChunks_{tag} : List (List UInt8) :=\n"));
    out.push_str(&format_lean_byte_chunks(text_bytes));
    let child_nc = if has_child_sw { "noncomputable " } else { "" };
    out.push_str(&format!(
        "\n\n{child_nc}def {prefix}ChildLinkedCallees_{tag}\n\
         \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
         \x20\x20List LinkedCallee := [\n"
    ));
    Ok(())
}

/// Emit `{prefix}ChildCalleesResSound_{tag}` and the 6-way definitional binding theorem `binding_thm`.
pub(crate) fn emit_sw_child_res_and_binding(
    out: &mut String,
    labels: (&str, &str, &str),
    target_offset: usize,
    canon_ids: &CanonicalStoreWorldCalleeIds,
    rec: &StoreWorldCalleeRecord,
    child_res_proofs: &[String],
) {
    let (prefix, binding_thm, tag) = labels;
    out.push_str(&format!(
        "theorem {prefix}ChildCalleesResSound_{tag}\n\
         \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
         \x20\x20∀ lc ∈ {prefix}ChildLinkedCallees_{tag} ymmInit zmmHiInit kInit, CalleeResourceSound lc.execFn lc.peakStackFn lc.calleeBytes lc.contract := by\n"
    ));
    emit_lean_list_mem_proof(out, "lc", "hlc", &format!("{prefix}ChildLinkedCallees_{tag}"), child_res_proofs, "  ", true);
    out.push_str(&format!(
        "theorem {binding_thm}\n\
         \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
         \x20\x20let swc := {} {target_offset} ymmInit zmmHiInit kInit\n\
         \x20\x20let childCallees := {prefix}ChildLinkedCallees_{tag} ymmInit zmmHiInit kInit\n\
         \x20\x20let childLinkTable := childCallees.map LinkedCallee.toLinkEntry\n\
         \x20\x20let childStackLim := swStaticStackBound {prefix}ChildProg_{tag} childLinkTable\n\
         \x20\x20swc.swEntryPre = {prefix}ChildEntryPre_{tag} ∧\n\
         \x20\x20swc.linked.targetOff = {target_offset} ∧\n\
         \x20\x20swc.linked.calleeBytes = {prefix}ChildBytesChunks_{tag}.flatten ∧\n\
         \x20\x20swc.linked.contract = storeWorldToCalleeContract \"{}\" {} {prefix}ChildProg_{tag} childLinkTable {prefix}ChildEntryPre_{tag} rfl ∧\n\
         \x20\x20swc.linked.execFn = execSWLinkedCalleeInclusiveFn childCallees ({prefix}ChildCalleesResSound_{tag} ymmInit zmmHiInit kInit) childStackLim ∧\n\
         \x20\x20swc.linked.peakStackFn = peakStackSWLinkedCalleeInclusiveFn childCallees ({prefix}ChildCalleesResSound_{tag} ymmInit zmmHiInit kInit) childStackLim :=\n\
         \x20\x20⟨rfl, rfl, rfl, rfl, rfl, rfl⟩\n\n",
        canon_ids.lean_callee_fn(),
        rec.raw_text_blake3,
        rec.arity,
    ));
}

struct EmitSwCalleeBindingInput<'a> {
    tag: &'a str,
    target_offset: usize,
    canon_ids: &'a CanonicalStoreWorldCalleeIds,
    rec: &'a StoreWorldCalleeRecord,
    sw_store: Option<&'a StoreWorldCalleeStore>,
}

fn emit_consumer_owned_sw_callee_binding(
    input: EmitSwCalleeBindingInput<'_>,
    out: &mut String,
    imported_sw_mods: &mut BTreeSet<String>,
    binding_theorems: &mut Vec<String>,
) -> Result<(), PccElfError> {
    let EmitSwCalleeBindingInput { tag, target_offset, canon_ids, rec, sw_store } = input;
    let StoreWorldCalleeOrigin::CertifiedStoreWorld { depth: _, lean_module: _, lean_callee_fn: _, lean_contract_theorem: _, lean_frame_theorem: _, lean_resource_theorem: _, olean_dir: _, olean_blake3: _, callee_target_offsets, parsed_prog } = &rec.origin else {
        return Err(PccElfError::new("E_SW_STORE_BUILTIN_FORBIDDEN", format!("cannot bind non-CertifiedStoreWorld callee `{}`", rec.canonical_name)));
    };

    let unified = parsed_prog.unified_link_callees();
    let offset_map: BTreeMap<usize, usize> = callee_target_offsets.iter().copied().collect();
    let mut child_sw_entries: BTreeMap<usize, (String, usize, String)> = BTreeMap::new();
    for u in &unified {
        if let UnifiedStoreWorldCallee::StoreWorld(gc) = u {
            let (gc_rec, gc_target_off, gc_ids) = resolve_sw_grandchild(rec, gc, &offset_map, sw_store)?;
            imported_sw_mods.insert(gc_ids.lean_module().to_string());
            let gc_tag = format!("{tag}_{}", gc.callee_idx);
            emit_consumer_owned_sw_callee_binding(
                EmitSwCalleeBindingInput { tag: &gc_tag, target_offset: gc_target_off, canon_ids: &gc_ids, rec: gc_rec, sw_store },
                out,
                imported_sw_mods,
                binding_theorems,
            )?;
            child_sw_entries.insert(gc.callee_idx, (gc_ids.lean_callee_fn().to_string(), gc_target_off, gc_ids.lean_resource_theorem().to_string()));
        }
    }

    emit_sw_child_prog_pre_bytes(
        out,
        &format!("-- Consumer-owned child binding for `{}` (R8 P0 hostile-store closure)\n", canon_ids.lean_module()),
        "sw",
        tag,
        parsed_prog,
        &rec.text_bytes,
        !child_sw_entries.is_empty(),
    )?;
    let mut child_res_proofs: Vec<String> = Vec::with_capacity(unified.len());
    for (i, u) in unified.iter().enumerate() {
        let comma = if i + 1 < unified.len() { "," } else { "" };
        match u {
            UnifiedStoreWorldCallee::StoreWorld(gc) => {
                let (fn_ident, off, res_thm) = &child_sw_entries[&gc.callee_idx];
                out.push_str(&format!("  ({fn_ident} {off} ymmInit zmmHiInit kInit).linked{comma}\n"));
                child_res_proofs.push(format!("{res_thm} {off} ymmInit zmmHiInit kInit"));
            }
            UnifiedStoreWorldCallee::Builtin(b) => {
                let off = offset_map.get(&b.callee_idx).copied().ok_or_else(|| {
                    PccElfError::new(
                        "E_PCC_SW_CALLEE_BINDING_MISMATCH",
                        format!("StoreWorld callee `{}` missing callee_target_offsets for builtin `{}` (idx {})", rec.canonical_name, b.canonical_name, b.callee_idx),
                    )
                })?;
                let (kind, canon_rec) = resolve_and_validate_builtin_callee(b)
                    .map_err(|e| PccElfError::new("E_SW_BUILTIN_METADATA_MISMATCH", e.message))?;
                let raw_hex = Blake3Hex::parse(&canon_rec.raw_text_blake3)
                    .map_err(|e| PccElfError::new("E_SW_BUILTIN_METADATA_MISMATCH", e.message))?;
                let (_, res_prf) = emit_builtin_linked_callee_entry(out, kind, off, &raw_hex, comma, " inside StoreWorld child")?;
                child_res_proofs.push(res_prf);
            }
        }
    }
    out.push_str("]\n\n");

    let binding_thm = format!("sw_callee_binding_{tag}");
    emit_sw_child_res_and_binding(out, ("sw", &binding_thm, tag), target_offset, canon_ids, rec, &child_res_proofs);
    binding_theorems.push(binding_thm);

    let universal_res_thm = format!("sw_callee_universal_res_{tag}");
    out.push_str(&format!(
        "theorem {universal_res_thm}\n\
         \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
         \x20\x20let childCallees := swChildLinkedCallees_{tag} ymmInit zmmHiInit kInit\n\
         \x20\x20let childLinkTable := childCallees.map LinkedCallee.toLinkEntry\n\
         \x20\x20let childContract := storeWorldToCalleeContract \"{}\" {} swChildProg_{tag} childLinkTable swChildEntryPre_{tag} rfl\n\
         \x20\x20let childStackLim := swStaticStackBound swChildProg_{tag} childLinkTable\n\
         \x20\x20let childExec := execSWLinkedCalleeInclusiveFn childCallees (swChildCalleesResSound_{tag} ymmInit zmmHiInit kInit) childStackLim\n\
         \x20\x20let childPeak := peakStackSWLinkedCalleeInclusiveFn childCallees (swChildCalleesResSound_{tag} ymmInit zmmHiInit kInit) childStackLim\n\
         \x20\x20CalleeResourceSound childExec childPeak swChildBytesChunks_{tag}.flatten childContract ∧\n\
         \x20\x20(∀ (init : MemAbiInitState) (writable : List MemRange) (stackMem0 : Mem),\n\
         \x20\x20\x20\x20init.rsp0.toNat % 16 = 8 →\n\
         \x20\x20\x20\x20StackMemDisjoint init.rsp0 childContract.calleeStackBytes init.readable writable →\n\
         \x20\x20\x20\x20childContract.precond init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable →\n\
         \x20\x20\x20\x20∀ (havoc : Nat → CallerSavedHavoc),\n\
         \x20\x20\x20\x20∃ (steps totalSteps : Nat) (post : CallLinkState),\n\
         \x20\x20\x20\x20\x20\x20ExecStoreWorldLinkedWithRes swChildBytesChunks_{tag}.flatten childCallees havoc steps totalSteps\n\
         \x20\x20\x20\x20\x20\x20\x20\x20(initCallLinkState init writable childContract.calleeStackBytes stackMem0) post ∧\n\
         \x20\x20\x20\x20\x20\x20steps ≤ swStepBound swChildProg_{tag} childLinkTable init ∧\n\
         \x20\x20\x20\x20\x20\x20totalSteps ≤ childContract.calleeStepBound init.rdi init.rsi init.rdx init.rcx init.mem0 ∧\n\
         \x20\x20\x20\x20\x20\x20post.halted = true ∧\n\
         \x20\x20\x20\x20\x20\x20post.rax = childContract.specRet init.rdi init.rsi init.rdx init.rcx init.mem0 ∧\n\
         \x20\x20\x20\x20\x20\x20(∀ addr : BitVec 64, post.mem addr = childContract.specMem init.rdi init.rsi init.rdx init.rcx init.mem0 addr) ∧\n\
         \x20\x20\x20\x20\x20\x20memFramePreserved init.mem0 post.mem writable ∧\n\
         \x20\x20\x20\x20\x20\x20post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧\n\
         \x20\x20\x20\x20\x20\x20post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧\n\
         \x20\x20\x20\x20\x20\x20post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧\n\
         \x20\x20\x20\x20\x20\x20post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧\n\
         \x20\x20\x20\x20\x20\x20post.maxStackUsed ≤ childContract.calleeStackBytes) := by\n\
         \x20\x20have hb := sw_callee_binding_{tag} ymmInit zmmHiInit kInit\n\
         \x20\x20have hraw := {} {target_offset} ymmInit zmmHiInit kInit\n\
         \x20\x20have hprog : {}.swParsedProg = swChildProg_{tag} := rfl\n\
         \x20\x20have hcal : {}.swLinkedCallees ymmInit zmmHiInit kInit = swChildLinkedCallees_{tag} ymmInit zmmHiInit kInit := rfl\n\
         \x20\x20dsimp only at hb hraw ⊢\n\
         \x20\x20rw [hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2, hprog, hcal] at hraw\n\
         \x20\x20exact hraw\n\n",
        rec.raw_text_blake3,
        rec.arity,
        canon_ids.lean_contract_theorem(),
        canon_ids.lean_module(),
        canon_ids.lean_module(),
    ));
    binding_theorems.push(universal_res_thm);
    Ok(())
}

struct RenderStoreWorldLeanInnerParams<'a> {
    parsed_defs: Option<&'a StoreWorldSsaProgram>,
    prog_ident: &'a str,
    entry_pre_ident: &'a str,
    static_stack: usize,
    caller_bytes: &'a [u8],
    linked_image_bytes: &'a [u8],
    callees: &'a [VerifiedStoreWorldCalleeInfo],
    sw_callee_bindings: &'a BTreeMap<usize, AuthenticatedSwCalleeBinding>,
    sw_store: Option<&'a StoreWorldCalleeStore>,
    export_lifted: Option<(&'a CanonicalStoreWorldCalleeIds, &'a Blake3Hex, usize)>,
}

fn render_store_world_pcc_lean_module_inner(
    params: RenderStoreWorldLeanInnerParams<'_>,
) -> Result<(String, Vec<String>), PccElfError> {
    let RenderStoreWorldLeanInnerParams {
        parsed_defs,
        prog_ident,
        entry_pre_ident,
        static_stack,
        caller_bytes,
        linked_image_bytes,
        callees,
        sw_callee_bindings,
        sw_store,
        export_lifted,
    } = params;
    let mut imported_sw_mods: BTreeSet<String> = BTreeSet::new();
    for b in sw_callee_bindings.values() {
        imported_sw_mods.insert(b.canon_ids.lean_module().to_string());
    }

    // Pre-render consumer-owned child bindings so any transitive grandchild module imports are
    // discovered before emitting the top-level `import` block.
    let mut child_bindings_src = String::new();
    let mut binding_theorems: Vec<String> = Vec::new();
    for (idx, c) in callees.iter().enumerate() {
        if let Some(binding) = sw_callee_bindings.get(&idx) {
            let tag = idx.to_string();
            emit_consumer_owned_sw_callee_binding(
                EmitSwCalleeBindingInput {
                    tag: &tag,
                    target_offset: c.target_offset,
                    canon_ids: &binding.canon_ids,
                    rec: &binding.record,
                    sw_store,
                },
                &mut child_bindings_src,
                &mut imported_sw_mods,
                &mut binding_theorems,
            )?;
        }
    }

    let mut out = String::with_capacity(linked_image_bytes.len() * 6 + child_bindings_src.len() + 4096);
    out.push_str("/- Consumer-owned hash-pinned Noble PCC verification module (`verify-store-world-pcc`). -/\n");
    out.push_str("import X86_64StoreWorldSem\n");
    for mod_name in &imported_sw_mods {
        out.push_str(&format!("import {mod_name}\n"));
    }
    out.push('\n');
    out.push_str("open NobleMemSem\n");
    out.push_str("open X86_64MemSem\n");
    out.push_str("open X86_64Avx2Sem\n");
    out.push_str("open X86_64CallLinkSem\n");
    out.push_str("open X86_64StoreWorldSem\n\n");
    out.push_str("set_option maxRecDepth 65536\n");
    out.push_str("set_option maxHeartbeats 16000000\n\n");

    // When exporting a reusable `--register-store` callee module, scope all internal helper
    // defs/theorems inside `namespace <lean_module>` so arbitrary multi-layer callers importing
    // one or more certified `StoreWorld` callees NEVER collide on `swParsedProg`/`swLinkedCallees`!
    let internal_ns = export_lifted.map(|(ids, _, _)| ids.lean_module());
    if let Some(ns) = internal_ns {
        out.push_str(&format!("namespace {ns}\n\n"));
    }

    // 0A. Consumer-owned child callee constructor/AST/bytes/execFn/peakStackFn binding theorems
    //     (R8 P0: closes hostile `--callee-store` provenance gap in Lean + `nanoda_bin`!).
    if !child_bindings_src.is_empty() {
        out.push_str(&child_bindings_src);
    }

    // 0B. Optional consumer-parsed `StoreWorldProg` + `StoreWorldEntryPre` (`--ssa` mode)
    if let Some(parsed) = parsed_defs {
        out.push_str(&format!(
            "def {prog_ident} : StoreWorldProg where\n  numSlots := {}\n  frameBytes := {}\n  retSlot := {}\n  body :=\n    ",
            parsed.num_slots(),
            parsed.frame_bytes(),
            parsed.ret_slot()
        ));
        fmt_lean_sw_stmt(parsed.body(), &mut out, 6);
        out.push_str("\n\n");

        out.push_str(&format!("def {entry_pre_ident} : StoreWorldEntryPre where\n"));
        fmt_lean_sw_entry_pre(parsed.entry_pre(), &mut out)?;
        out.push('\n');
    }

    // 1. Actual extracted loader-view ELF caller & linked-image byte chunks
    out.push_str("def swCallerChunks : List (List UInt8) :=\n");
    out.push_str(&format_lean_byte_chunks(caller_bytes));
    out.push_str("\n\n");

    out.push_str("def swLinkedImageChunks : List (List UInt8) :=\n");
    out.push_str(&format_lean_byte_chunks(linked_image_bytes));
    out.push_str("\n\n");

    // 2. Consumer-owned trusted callee contracts at untrusted witness offsets, parameterized
    //    universally over arbitrary incoming SIMD/opmask state `(ymmInit, zmmHiInit, kInit)`!
    let nc_prefix = if sw_callee_bindings.is_empty() {
        ""
    } else {
        "noncomputable "
    };
    out.push_str(&format!(
        "{nc_prefix}def swLinkedCallees\n\
         \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
         \x20\x20List LinkedCallee := [\n"
    ));
    let mut frame_proofs: Vec<String> = Vec::with_capacity(callees.len());
    let mut resource_proofs: Vec<String> = Vec::with_capacity(callees.len());
    let mut sw_pre_map_entries: Vec<(usize, String)> = Vec::new();
    let mut sw_pre_sound_proofs: Vec<(usize, String)> = Vec::new();
    for (idx, c) in callees.iter().enumerate() {
        let comma = if idx + 1 < callees.len() { "," } else { "" };
        if let Some(binding) = sw_callee_bindings.get(&idx) {
            let canon = &binding.canon_ids;
            let swc_expr = format!(
                "({} {} ymmInit zmmHiInit kInit)",
                canon.lean_callee_fn(),
                c.target_offset
            );
            let swc_zero = format!(
                "({} {} (fun _ => 0#256) (fun _ => 0#256) (fun _ => 0#64))",
                canon.lean_callee_fn(),
                c.target_offset
            );
            out.push_str(&format!("  {swc_expr}.linked{comma}\n"));
            frame_proofs.push(format!(
                "{} {} ymmInit zmmHiInit kInit",
                canon.lean_frame_theorem(),
                c.target_offset
            ));
            resource_proofs.push(format!(
                "{} {} ymmInit zmmHiInit kInit",
                canon.lean_resource_theorem(),
                c.target_offset
            ));
            sw_pre_map_entries.push((idx, format!("{swc_zero}.swEntryPre")));
            sw_pre_sound_proofs.push((idx, format!("{swc_expr}.pre_sound")));
            continue;
        }
        let raw_hex = Blake3Hex::parse(&c.raw_text_blake3)
            .map_err(|e| PccElfError::new("E_PCC_STORE_WORLD_CALLEE_HASH_MISMATCH", e.message))?;
        let Some(kind) = c.builtin_kind else {
            return Err(PccElfError::new(
                "E_PCC_STORE_WORLD_CALLEE_HASH_MISMATCH",
                format!("StoreWorld callee `{}` missing typed BuiltinCalleeKind", c.name),
            ));
        };
        let (fp, rp) = emit_builtin_linked_callee_entry(&mut out, kind, c.target_offset, &raw_hex, comma, "")?;
        frame_proofs.push(fp);
        resource_proofs.push(rp);
    }
    out.push_str("]\n\n");

    let use_sw_pre_map = !sw_pre_map_entries.is_empty() || export_lifted.is_some();
    if use_sw_pre_map {
        out.push_str(&format!(
            "{nc_prefix}def swPreMap : List (Nat × StoreWorldEntryPre) := [\n"
        ));
        for (i, (cidx, pre_expr)) in sw_pre_map_entries.iter().enumerate() {
            let comma = if i + 1 < sw_pre_map_entries.len() {
                ","
            } else {
                ""
            };
            out.push_str(&format!("  ({cidx}, {pre_expr}){comma}\n"));
        }
        out.push_str("]\n\n");

        out.push_str(
            "theorem sw_pre_map_sound\n\
             \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
             \x20\x20SWPreMapSound ((swLinkedCallees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry) swPreMap := by\n",
        );
        if sw_pre_sound_proofs.is_empty() {
            out.push_str("  exact SWPreMapSound.nil _\n\n");
        } else {
            out.push_str("  unfold swPreMap\n");
            for (cidx, pre_prf) in &sw_pre_sound_proofs {
                out.push_str(&format!(
                    "  refine SWPreMapSound.cons (idx := {cidx}) (hget := rfl) (hpre := {pre_prf}) ?_\n"
                ));
            }
            out.push_str("  exact SWPreMapSound.nil _\n\n");
        }
    }

    // 3. Reflective validations via `rfl` (ZERO per-function tactics; closed-term `rfl` +
    //    O(1) congruence over `(ymmInit, zmmHiInit, kInit)` so large programs stay O(N) and
    //    well within strict 8 MB `nanoda_bin` stack!)
    out.push_str(
        "theorem sw_link_table_eq\n\
         \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
         \x20\x20(swLinkedCallees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry =\n\
         \x20\x20(swLinkedCallees (fun _ => 0#256) (fun _ => 0#256) (fun _ => 0#64)).map LinkedCallee.toLinkEntry := rfl\n\n",
    );
    out.push_str(
        "theorem sw_callees_stream_eq\n\
         \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64)\n\
         \x20\x20(cur : List UInt8) (rest : List (List UInt8)) (pc : Nat) :\n\
         \x20\x20validateCalleesStream (swLinkedCallees ymmInit zmmHiInit kInit) cur rest pc =\n\
         \x20\x20validateCalleesStream (swLinkedCallees (fun _ => 0#256) (fun _ => 0#256) (fun _ => 0#64)) cur rest pc := rfl\n\n",
    );
    out.push_str(&format!(
        "theorem sw_validate_linked_closed :\n\
         \x20\x20validateStoreWorldLinked {prog_ident} (swLinkedCallees (fun _ => 0#256) (fun _ => 0#256) (fun _ => 0#64)) swCallerChunks swLinkedImageChunks = true := rfl\n\n"
    ));
    out.push_str(
        "private theorem sw_validate_congr\n\
         \x20\x20(prog : StoreWorldProg) (c1 c2 : List LinkedCallee)\n\
         \x20\x20(callerChunks linkedImageChunks : List (List UInt8))\n\
         \x20\x20(hmap : c1.map LinkedCallee.toLinkEntry = c2.map LinkedCallee.toLinkEntry)\n\
         \x20\x20(hstream : ∀ cur rest pc, validateCalleesStream c1 cur rest pc = validateCalleesStream c2 cur rest pc) :\n\
         \x20\x20validateStoreWorldLinked prog c1 callerChunks linkedImageChunks =\n\
         \x20\x20validateStoreWorldLinked prog c2 callerChunks linkedImageChunks := by\n\
         \x20\x20unfold validateStoreWorldLinked\n\
         \x20\x20dsimp only\n\
         \x20\x20rw [hmap]\n\
         \x20\x20cases validateStoreWorldProg prog (c2.map LinkedCallee.toLinkEntry) callerChunks with\n\
         \x20\x20| false => rfl\n\
         \x20\x20| true =>\n\
         \x20\x20\x20\x20cases validateStoreWorldCallerPrefix prog (c2.map LinkedCallee.toLinkEntry) linkedImageChunks with\n\
         \x20\x20\x20\x20| err => rfl\n\
         \x20\x20\x20\x20| ok cur3 rest3 pc3 => exact hstream cur3 rest3 pc3\n\n",
    );
    out.push_str(&format!(
        "theorem sw_validate_linked\n\
         \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
         \x20\x20validateStoreWorldLinked {prog_ident} (swLinkedCallees ymmInit zmmHiInit kInit) swCallerChunks swLinkedImageChunks = true :=\n\
         \x20\x20(sw_validate_congr {prog_ident} (swLinkedCallees ymmInit zmmHiInit kInit) (swLinkedCallees (fun _ => 0#256) (fun _ => 0#256) (fun _ => 0#64)) swCallerChunks swLinkedImageChunks (sw_link_table_eq ymmInit zmmHiInit kInit) (sw_callees_stream_eq ymmInit zmmHiInit kInit)).trans sw_validate_linked_closed\n\n"
    ));
    if use_sw_pre_map {
        out.push_str(&format!(
            "theorem sw_check_safe\n\
             \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
             \x20\x20checkStoreWorldSafeWithCallees {prog_ident} ((swLinkedCallees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry) {entry_pre_ident} swPreMap = true := by\n\
             \x20\x20rw [sw_link_table_eq ymmInit zmmHiInit kInit]\n\
             \x20\x20rfl\n\n"
        ));
    } else {
        out.push_str(&format!(
            "theorem sw_check_safe\n\
             \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
             \x20\x20checkStoreWorldSafe {prog_ident} ((swLinkedCallees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry) {entry_pre_ident} = true := by\n\
             \x20\x20rw [sw_link_table_eq ymmInit zmmHiInit kInit]\n\
             \x20\x20rfl\n\n"
        ));
    }
    out.push_str(&format!(
        "theorem sw_static_stack_bound\n\
         \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
         \x20\x20swStaticStackBound {prog_ident} ((swLinkedCallees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry) = {static_stack} := by\n\
         \x20\x20rw [sw_link_table_eq ymmInit zmmHiInit kInit]\n\
         \x20\x20rfl\n\n"
    ));

    // 4. Callee frame-preservation discharge
    out.push_str(
        "theorem sw_callees_frame_preserving\n\
         \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
         \x20\x20∀ lc ∈ swLinkedCallees ymmInit zmmHiInit kInit, CalleeFramePreserving lc.contract := by\n",
    );
    emit_lean_list_mem_proof(&mut out, "lc", "hlc", "swLinkedCallees", &frame_proofs, "  ", true);

    let hsafe_discharge = if use_sw_pre_map {
        format!(
            "checkStoreWorldSafeWithCallees_sound {prog_ident} ((swLinkedCallees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry) {entry_pre_ident} swPreMap\n    (sw_check_safe ymmInit zmmHiInit kInit) (sw_pre_map_sound ymmInit zmmHiInit kInit) init writable hpre"
        )
    } else {
        format!(
            "checkStoreWorldSafe_sound {prog_ident} ((swLinkedCallees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry) {entry_pre_ident}\n    (sw_check_safe ymmInit zmmHiInit kInit) init writable hpre"
        )
    };

    // 5. Top-level concrete linked-binary certification theorem combining
    //    `validateStoreWorldLinked_sound` + `checkStoreWorldSafe*_sound` on actual ELF bytes,
    //    quantified UNIVERSALLY over arbitrary incoming vector & opmask state `(ymmInit, zmmHiInit, kInit)`!
    out.push_str(&format!(
        "theorem sw_store_world_pcc_sound\n\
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
         \x20\x20(hpre : SWEntryPreSat {entry_pre_ident} init writable) :\n\
         \x20\x20let linkTable := (swLinkedCallees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry\n\
         \x20\x20let spec := evalStoreWorldProg {prog_ident} linkTable init.rdi init.rsi init.rdx init.rcx init.mem0\n\
         \x20\x20∀ (havoc : Nat → CallerSavedHavoc),\n\
         \x20\x20\x20\x20∃ (steps : Nat) (post : CallLinkState),\n\
         \x20\x20\x20\x20\x20\x20ExecStoreWorldLinked swLinkedImageChunks.flatten (swLinkedCallees ymmInit zmmHiInit kInit) havoc steps\n\
         \x20\x20\x20\x20\x20\x20\x20\x20(initCallLinkState init writable stackLimit stackMem0) post ∧\n\
         \x20\x20\x20\x20\x20\x20steps ≤ swStepBound {prog_ident} linkTable init ∧\n\
         \x20\x20\x20\x20\x20\x20post.halted = true ∧\n\
         \x20\x20\x20\x20\x20\x20post.rax = spec.1 ∧\n\
         \x20\x20\x20\x20\x20\x20(∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧\n\
         \x20\x20\x20\x20\x20\x20memFramePreserved init.mem0 post.mem writable ∧\n\
         \x20\x20\x20\x20\x20\x20post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧\n\
         \x20\x20\x20\x20\x20\x20post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧\n\
         \x20\x20\x20\x20\x20\x20post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧\n\
         \x20\x20\x20\x20\x20\x20post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧\n\
         \x20\x20\x20\x20\x20\x20post.maxStackUsed ≤ {static_stack} := by\n\
         \x20\x20have hstack' : swStaticStackBound {prog_ident} ((swLinkedCallees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry) ≤ stackLimit := by\n\
         \x20\x20\x20\x20rw [sw_static_stack_bound ymmInit zmmHiInit kInit]; exact hstack\n\
         \x20\x20have hsafe := {hsafe_discharge}\n\
         \x20\x20have hres := validateStoreWorldLinked_sound {prog_ident} (swLinkedCallees ymmInit zmmHiInit kInit) swCallerChunks swLinkedImageChunks\n\
         \x20\x20\x20\x20(sw_validate_linked ymmInit zmmHiInit kInit) (sw_callees_frame_preserving ymmInit zmmHiInit kInit) init writable stackLimit stackMem0 halign hstack' hdisj hsafe\n\
         \x20\x20dsimp only at hres\n\
         \x20\x20rw [sw_static_stack_bound ymmInit zmmHiInit kInit] at hres\n\
         \x20\x20exact hres\n\n"
    ));

    // 5B. Callee resource-soundness discharge + companion inclusive resource-soundness theorem
    //     (`validateStoreWorldLinked_inclusive_sound`, bounding `totalSteps ≤ swInclusiveStepBound`,
    //     with concrete non-vacuous `lc.peakStackFn`, unit: modeled x86_64 machine instructions!)
    out.push_str(
        "theorem sw_callees_resource_sound\n\
         \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
         \x20\x20∀ lc ∈ swLinkedCallees ymmInit zmmHiInit kInit, CalleeResourceSound lc.execFn lc.peakStackFn lc.calleeBytes lc.contract := by\n",
    );
    emit_lean_list_mem_proof(&mut out, "lc", "hlc", "swLinkedCallees", &resource_proofs, "  ", true);

    out.push_str(&format!(
        "theorem sw_inclusive_resource_sound\n\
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
         \x20\x20(hpre : SWEntryPreSat {entry_pre_ident} init writable) :\n\
         \x20\x20let linkTable := (swLinkedCallees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry\n\
         \x20\x20let spec := evalStoreWorldProg {prog_ident} linkTable init.rdi init.rsi init.rdx init.rcx init.mem0\n\
         \x20\x20∀ (havoc : Nat → CallerSavedHavoc),\n\
         \x20\x20\x20\x20∃ (steps totalSteps : Nat) (post : CallLinkState),\n\
         \x20\x20\x20\x20\x20\x20ExecStoreWorldLinkedWithRes swLinkedImageChunks.flatten (swLinkedCallees ymmInit zmmHiInit kInit) havoc steps totalSteps\n\
         \x20\x20\x20\x20\x20\x20\x20\x20(initCallLinkState init writable stackLimit stackMem0) post ∧\n\
         \x20\x20\x20\x20\x20\x20steps ≤ swStepBound {prog_ident} linkTable init ∧\n\
         \x20\x20\x20\x20\x20\x20totalSteps ≤ swInclusiveStepBound {prog_ident} linkTable init ∧\n\
         \x20\x20\x20\x20\x20\x20post.halted = true ∧\n\
         \x20\x20\x20\x20\x20\x20post.rax = spec.1 ∧\n\
         \x20\x20\x20\x20\x20\x20(∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧\n\
         \x20\x20\x20\x20\x20\x20memFramePreserved init.mem0 post.mem writable ∧\n\
         \x20\x20\x20\x20\x20\x20post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧\n\
         \x20\x20\x20\x20\x20\x20post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧\n\
         \x20\x20\x20\x20\x20\x20post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧\n\
         \x20\x20\x20\x20\x20\x20post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧\n\
         \x20\x20\x20\x20\x20\x20post.maxStackUsed ≤ {static_stack} := by\n\
         \x20\x20have hstack' : swStaticStackBound {prog_ident} ((swLinkedCallees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry) ≤ stackLimit := by\n\
         \x20\x20\x20\x20rw [sw_static_stack_bound ymmInit zmmHiInit kInit]; exact hstack\n\
         \x20\x20have hsafe := {hsafe_discharge}\n\
         \x20\x20have hres := validateStoreWorldLinked_inclusive_sound {prog_ident} (swLinkedCallees ymmInit zmmHiInit kInit) swCallerChunks swLinkedImageChunks\n\
         \x20\x20\x20\x20(sw_validate_linked ymmInit zmmHiInit kInit) (sw_callees_frame_preserving ymmInit zmmHiInit kInit) (sw_callees_resource_sound ymmInit zmmHiInit kInit) init writable stackLimit stackMem0 halign hstack' hdisj hsafe\n\
         \x20\x20dsimp only at hres\n\
         \x20\x20rw [sw_static_stack_bound ymmInit zmmHiInit kInit] at hres\n\
         \x20\x20exact hres\n\n"
    ));

    // 6. Constructive non-vacuity witness (`checkSWEntryPreSat_sound_full`):
    //    proves `SWEntryPreSat` + stack alignment/disjointness is inhabited!
    out.push_str(&format!(
        "theorem sw_entry_pre_nonvacuous :\n\
         \x20\x20∃ (init : MemAbiInitState) (writable : List MemRange),\n\
         \x20\x20\x20\x20init.rsp0.toNat % 16 = 8 ∧\n\
         \x20\x20\x20\x20StackMemDisjoint init.rsp0 {static_stack} init.readable writable ∧\n\
         \x20\x20\x20\x20SWEntryPreSat {entry_pre_ident} init writable :=\n\
         \x20\x20checkSWEntryPreSat_sound_full {entry_pre_ident} {static_stack} (by decide) rfl\n\n"
    ));

    // 7. Optional NSSA-2C lifted `StoreWorldCallee` contract + frame + resource theorems
    //    for `--register-store` (strictly using `&CanonicalStoreWorldCalleeIds`!).
    if let Some((canon_ids, raw_linked_hash, arity)) = export_lifted {
        let ns = canon_ids.lean_module();
        out.push_str(&format!("end {ns}\n\n"));
        let (prog_ref, entry_pre_ref) = if parsed_defs.is_some() {
            (format!("{ns}.{prog_ident}"), format!("{ns}.{entry_pre_ident}"))
        } else {
            (prog_ident.to_string(), entry_pre_ident.to_string())
        };
        let fn_ident = canon_ids.lean_callee_fn();
        let contract_thm = canon_ids.lean_contract_theorem();
        let frame_thm = canon_ids.lean_frame_theorem();
        let res_thm = canon_ids.lean_resource_theorem();
        out.push_str(&format!(
            "noncomputable def {fn_ident}\n\
             \x20\x20(targetOff : Nat)\n\
             \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
             \x20\x20StoreWorldCallee :=\n\
             \x20\x20store_world_to_callee_contract\n\
             \x20\x20\x20\x20\"{raw_linked_hash}\"\n\
             \x20\x20\x20\x20{arity}\n\
             \x20\x20\x20\x20targetOff\n\
             \x20\x20\x20\x20{prog_ref}\n\
             \x20\x20\x20\x20({ns}.swLinkedCallees ymmInit zmmHiInit kInit)\n\
             \x20\x20\x20\x20{ns}.swCallerChunks\n\
             \x20\x20\x20\x20{ns}.swLinkedImageChunks\n\
             \x20\x20\x20\x20{entry_pre_ref}\n\
             \x20\x20\x20\x20{ns}.swPreMap\n\
             \x20\x20\x20\x20rfl\n\
             \x20\x20\x20\x20({ns}.sw_validate_linked ymmInit zmmHiInit kInit)\n\
             \x20\x20\x20\x20({ns}.sw_check_safe ymmInit zmmHiInit kInit)\n\
             \x20\x20\x20\x20({ns}.sw_pre_map_sound ymmInit zmmHiInit kInit)\n\
             \x20\x20\x20\x20({ns}.sw_callees_frame_preserving ymmInit zmmHiInit kInit)\n\
             \x20\x20\x20\x20({ns}.sw_callees_resource_sound ymmInit zmmHiInit kInit)\n\
             \x20\x20\x20\x20rfl\n\
             \x20\x20\x20\x20(by rw [{ns}.sw_static_stack_bound ymmInit zmmHiInit kInit]; decide)\n\n"
        ));
        out.push_str(&format!(
            "theorem {frame_thm}\n\
             \x20\x20(targetOff : Nat)\n\
             \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
             \x20\x20CalleeFramePreserving ({fn_ident} targetOff ymmInit zmmHiInit kInit).linked.contract :=\n\
             \x20\x20({fn_ident} targetOff ymmInit zmmHiInit kInit).frame_sound\n\n"
        ));
        out.push_str(&format!(
            "theorem {res_thm}\n\
             \x20\x20(targetOff : Nat)\n\
             \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
             \x20\x20CalleeResourceSound\n\
             \x20\x20\x20\x20({fn_ident} targetOff ymmInit zmmHiInit kInit).linked.execFn\n\
             \x20\x20\x20\x20({fn_ident} targetOff ymmInit zmmHiInit kInit).linked.peakStackFn\n\
             \x20\x20\x20\x20({fn_ident} targetOff ymmInit zmmHiInit kInit).linked.calleeBytes\n\
             \x20\x20\x20\x20({fn_ident} targetOff ymmInit zmmHiInit kInit).linked.contract :=\n\
             \x20\x20({fn_ident} targetOff ymmInit zmmHiInit kInit).res_sound\n\n"
        ));
        out.push_str(&format!(
            "theorem {contract_thm}\n\
             \x20\x20(targetOff : Nat)\n\
             \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
             \x20\x20let swc := {fn_ident} targetOff ymmInit zmmHiInit kInit\n\
             \x20\x20CalleeResourceSound swc.linked.execFn swc.linked.peakStackFn swc.linked.calleeBytes swc.linked.contract ∧\n\
             \x20\x20(∀ (init : MemAbiInitState) (writable : List MemRange) (stackMem0 : Mem),\n\
             \x20\x20\x20\x20init.rsp0.toNat % 16 = 8 →\n\
             \x20\x20\x20\x20StackMemDisjoint init.rsp0 swc.linked.contract.calleeStackBytes init.readable writable →\n\
             \x20\x20\x20\x20swc.linked.contract.precond init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable →\n\
             \x20\x20\x20\x20∀ (havoc : Nat → CallerSavedHavoc),\n\
             \x20\x20\x20\x20∃ (steps totalSteps : Nat) (post : CallLinkState),\n\
             \x20\x20\x20\x20\x20\x20ExecStoreWorldLinkedWithRes swc.linked.calleeBytes ({ns}.swLinkedCallees ymmInit zmmHiInit kInit) havoc steps totalSteps\n\
             \x20\x20\x20\x20\x20\x20\x20\x20(initCallLinkState init writable swc.linked.contract.calleeStackBytes stackMem0) post ∧\n\
             \x20\x20\x20\x20\x20\x20steps ≤ swStepBound {prog_ref} (({ns}.swLinkedCallees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry) init ∧\n\
             \x20\x20\x20\x20\x20\x20totalSteps ≤ swc.linked.contract.calleeStepBound init.rdi init.rsi init.rdx init.rcx init.mem0 ∧\n\
             \x20\x20\x20\x20\x20\x20post.halted = true ∧\n\
             \x20\x20\x20\x20\x20\x20post.rax = swc.linked.contract.specRet init.rdi init.rsi init.rdx init.rcx init.mem0 ∧\n\
             \x20\x20\x20\x20\x20\x20(∀ addr : BitVec 64, post.mem addr = swc.linked.contract.specMem init.rdi init.rsi init.rdx init.rcx init.mem0 addr) ∧\n\
             \x20\x20\x20\x20\x20\x20memFramePreserved init.mem0 post.mem writable ∧\n\
             \x20\x20\x20\x20\x20\x20post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧\n\
             \x20\x20\x20\x20\x20\x20post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧\n\
             \x20\x20\x20\x20\x20\x20post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧\n\
             \x20\x20\x20\x20\x20\x20post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧\n\
             \x20\x20\x20\x20\x20\x20post.maxStackUsed ≤ swc.linked.contract.calleeStackBytes) :=\n\
             \x20\x20store_world_to_callee_resource_sound\n\
             \x20\x20\x20\x20\"{raw_linked_hash}\"\n\
             \x20\x20\x20\x20{arity}\n\
             \x20\x20\x20\x20targetOff\n\
             \x20\x20\x20\x20{prog_ref}\n\
             \x20\x20\x20\x20({ns}.swLinkedCallees ymmInit zmmHiInit kInit)\n\
             \x20\x20\x20\x20{ns}.swCallerChunks\n\
             \x20\x20\x20\x20{ns}.swLinkedImageChunks\n\
             \x20\x20\x20\x20{entry_pre_ref}\n\
             \x20\x20\x20\x20{ns}.swPreMap\n\
             \x20\x20\x20\x20rfl\n\
             \x20\x20\x20\x20({ns}.sw_validate_linked ymmInit zmmHiInit kInit)\n\
             \x20\x20\x20\x20({ns}.sw_check_safe ymmInit zmmHiInit kInit)\n\
             \x20\x20\x20\x20({ns}.sw_pre_map_sound ymmInit zmmHiInit kInit)\n\
             \x20\x20\x20\x20({ns}.sw_callees_frame_preserving ymmInit zmmHiInit kInit)\n\
             \x20\x20\x20\x20({ns}.sw_callees_resource_sound ymmInit zmmHiInit kInit)\n\
             \x20\x20\x20\x20rfl\n\
             \x20\x20\x20\x20(by rw [{ns}.sw_static_stack_bound ymmInit zmmHiInit kInit]; decide)\n\n"
        ));
        out.push_str(&format!("#print axioms {ns}.sw_store_world_pcc_sound\n"));
        out.push_str(&format!("#print axioms {ns}.sw_inclusive_resource_sound\n"));
        out.push_str(&format!("#print axioms {ns}.sw_entry_pre_nonvacuous\n"));
        for bthm in &binding_theorems {
            out.push_str(&format!("#print axioms {ns}.{bthm}\n"));
        }
        out.push_str(&format!("#print axioms {frame_thm}\n"));
        out.push_str(&format!("#print axioms {res_thm}\n"));
        out.push_str(&format!("#print axioms {contract_thm}\n"));
    } else {
        out.push_str("#print axioms sw_store_world_pcc_sound\n");
        out.push_str("#print axioms sw_inclusive_resource_sound\n");
        out.push_str("#print axioms sw_entry_pre_nonvacuous\n");
        for bthm in &binding_theorems {
            out.push_str(&format!("#print axioms {bthm}\n"));
        }
    }
    let qualified_binding_theorems: Vec<String> = binding_theorems
        .into_iter()
        .map(|bthm| {
            if let Some(ns) = internal_ns {
                format!("{ns}.{bthm}")
            } else {
                bthm
            }
        })
        .collect();
    Ok((out, qualified_binding_theorems))
}

/// Generate the consumer-owned Lean 4.35 verification module binding
/// `X86_64StoreWorldSem.validateStoreWorldLinked_sound` AND
/// `X86_64StoreWorldSem.checkStoreWorldSafe_sound` directly to the **ACTUAL extracted
/// loader-view ELF bytes** for a canonical built-in `StoreWorldProgram`.
pub fn render_store_world_pcc_lean_module(
    program: StoreWorldProgram,
    caller_bytes: &[u8],
    linked_image_bytes: &[u8],
    callees: &[VerifiedStoreWorldCalleeInfo],
) -> Result<String, PccElfError> {
    let empty_bindings = BTreeMap::new();
    render_store_world_pcc_lean_module_inner(RenderStoreWorldLeanInnerParams {
        parsed_defs: None,
        prog_ident: program.lean_prog_ident(),
        entry_pre_ident: program.lean_entry_pre_ident(),
        static_stack: program.expected_static_stack_bound_bytes(),
        caller_bytes,
        linked_image_bytes,
        callees,
        sw_callee_bindings: &empty_bindings,
        sw_store: None,
        export_lifted: None,
    })
    .map(|(src, _)| src)
}

/// Generate the consumer-owned Lean 4.35 verification module directly from an independently
/// consumer-parsed `StoreWorldSsaProgram` (`--ssa` mode), supporting admitted mutable `StoreWorld`
/// callees (`sw_callee_bindings`) with consumer-owned child constructor/AST/bytes/execFn binding
/// theorems (`sw_callee_binding_*`) and optional `--register-store` lifted callee exports.
pub fn render_store_world_ssa_pcc_lean_module_with_callees(
    parsed: &StoreWorldSsaProgram,
    caller_bytes: &[u8],
    linked_image_bytes: &[u8],
    callees: &[VerifiedStoreWorldCalleeInfo],
    sw_callee_bindings: &BTreeMap<usize, AuthenticatedSwCalleeBinding>,
    sw_store: Option<&StoreWorldCalleeStore>,
    export_lifted: Option<(&CanonicalStoreWorldCalleeIds, &Blake3Hex)>,
) -> Result<(String, Vec<String>), PccElfError> {
    let lifted_arg = export_lifted.map(|(ids, raw_h)| (ids, raw_h, parsed.arity()));
    render_store_world_pcc_lean_module_inner(RenderStoreWorldLeanInnerParams {
        parsed_defs: Some(parsed),
        prog_ident: "swParsedProg",
        entry_pre_ident: "swParsedEntryPre",
        static_stack: parsed.static_stack_bound_bytes(),
        caller_bytes,
        linked_image_bytes,
        callees,
        sw_callee_bindings,
        sw_store,
        export_lifted: lifted_arg,
    })
}

/// Render the consumer-owned Lean verification module for an `ssa:*` `StoreWorld` program AND
/// compute the canonical `stmt_blake3` strictly over the base proposition (`export_lifted = None`,
/// `R34 P2-5`) so an ordinary `verify-store-world-pcc` receipt and a `--register-store`
/// `StoreWorldCalleeRecord` for the exact same source and bytes ALWAYS share the exact same
/// `stmt_blake3`.
pub fn render_store_world_ssa_pcc_lean_and_canonical_stmt(
    parsed: &StoreWorldSsaProgram,
    caller_bytes: &[u8],
    linked_image_bytes: &[u8],
    callees: &[VerifiedStoreWorldCalleeInfo],
    sw_callee_bindings: &BTreeMap<usize, AuthenticatedSwCalleeBinding>,
    sw_store: Option<&StoreWorldCalleeStore>,
    export_lifted: Option<(&CanonicalStoreWorldCalleeIds, &Blake3Hex)>,
) -> Result<(String, String, Vec<String>), PccElfError> {
    let (base_lean_src, base_binding_theorems) = render_store_world_ssa_pcc_lean_module_with_callees(
        parsed,
        caller_bytes,
        linked_image_bytes,
        callees,
        sw_callee_bindings,
        sw_store,
        None,
    )?;
    let stmt_blake3 = blake3_domain(PCC_STORE_WORLD_STMT_DOMAIN, base_lean_src.as_bytes());
    let (lean_src, binding_theorems) = if let Some(lifted) = export_lifted {
        render_store_world_ssa_pcc_lean_module_with_callees(
            parsed,
            caller_bytes,
            linked_image_bytes,
            callees,
            sw_callee_bindings,
            sw_store,
            Some(lifted),
        )?
    } else {
        (base_lean_src, base_binding_theorems)
    };
    Ok((lean_src, stmt_blake3, binding_theorems))
}

/// Backwards-compatible wrapper for builtin-only `--ssa` Lean module rendering.
#[cfg(test)]
pub fn render_store_world_ssa_pcc_lean_module(
    parsed: &StoreWorldSsaProgram,
    caller_bytes: &[u8],
    linked_image_bytes: &[u8],
    callees: &[VerifiedStoreWorldCalleeInfo],
) -> Result<String, PccElfError> {
    render_store_world_ssa_pcc_lean_module_with_callees(
        parsed,
        caller_bytes,
        linked_image_bytes,
        callees,
        &BTreeMap::new(),
        None,
        None,
    )
    .map(|(src, _)| src)
}

// ============================================================================
// Subprocess Sandbox, Olean Cache, Pure Axiom Audit, `nanoda_bin` 8 MB &
// `leanchecker-paranoid --fresh` Runner
// ============================================================================


/// Canonicalize `proof_dir` before switching `cwd` into the isolated sandbox so relative
/// paths (such as default `verification/gpu-lower/proofs`) work cleanly on cold caches.
pub fn canonicalize_store_world_proof_dir(proof_dir: &Path) -> Result<PathBuf, PccElfError> {
    fs::canonicalize(proof_dir).map_err(|e| {
        PccElfError::new(
            "E_PCC_PROOF_LIB_MISSING",
            format!(
                "failed canonicalizing proof_dir `{}`: {e}",
                proof_dir.display()
            ),
        )
    })
}
