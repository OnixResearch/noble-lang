#![forbid(unsafe_code)]
//! NSSA-2C: TRUSTED Consumer-Derived Loader-View ELF64 Coverage Report & CI Monotonicity Gate.
//!
//! **Strict TCB & Accounting Principles (`AGENTS.md §1, §3, §4`):**
//! - Reads executable byte extents strictly from the **ELF64 loader view (`PF_X` `PT_LOAD`
//!   program headers)** — NEVER trusting `.text` or any other ELF section headers (works even
//!   on completely stripped `e_shoff == 0` binaries!).
//! - Computes canonical `image_id` as a domain-separated BLAKE3 digest over consumed ELF64
//!   header fields + `PT_LOAD`/`PT_NOTE` program header entries + `PT_LOAD` file bytes, so
//!   appending a non-alloc trailer or editing section headers leaves `image_id` invariant while
//!   any change to loaded bytes or program headers invalidates it.
//! - Rejects overlapping `PT_LOAD` segments fail-closed (`E_PCC_OVERLAPPING_PT_LOAD`), W+X
//!   `PT_LOAD` segments (`E_PCC_WX_SEGMENT`), and executable `PT_GNU_STACK`
//!   (`E_PCC_EXEC_STACK_FORBIDDEN`).
//! - Accepts ONLY independently verified `noble-pcc` receipts (`VerifyLinkedPccReceipt`,
//!   `VerifyStoreWorldPccReceipt`, `VerifyMemPccReceipt`, `VerifyElfPccReceipt`) — NEVER unsigned
//!   producer manifests — re-verifies that every claimed `[vaddr_start, vaddr_end)` lies strictly
//!   inside a `PF_X` `PT_LOAD` segment and matches the actual ELF bytes, and computes the **exact
//!   deduplicated set union** of verified ranges so aliased/overlapping symbols can NEVER be
//!   subtracted twice and padding always counts as unverified.
//! - Under `--require-independent-kernel`, enforces compiled-in toolchain SHA-256 pins (`lean`,
//!   `leanexport`, `nanoda_bin`, `leanchecker-paranoid`) and compiled-in Lean semantics BLAKE3
//!   pins fail-closed (`E_PCC_UNPINNED_TOOL_RECEIPT`, `E_PCC_UNPINNED_SEMANTICS_RECEIPT`).
//!   **Honest trust disclosure:** offline JSON receipt ingestion still relies on a trusted receipt
//!   transport channel or in-process verification (offline JSON files are not HSM-signed).
//! - Enforces the binding CI monotonicity gate (`check-coverage-gate`): fails closed with
//!   `E_PCC_UNVERIFIED_BYTES_REGRESSION` whenever `current.unverified_text_bytes > baseline.unverified_text_bytes`.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use serde::{Deserialize, Serialize};

use noble_pcc_core::elf64_loader::PAGE_SIZE;
use noble_pcc_core::interval_math::{
    check_monotonic_unverified_gate as core_check_monotonic_unverified_gate,
    compute_unverified_exec_bytes as core_compute_unverified_exec_bytes,
    merge_sorted_intervals_in_place as core_merge_sorted_intervals_in_place,
    validate_canonical_intervals as core_validate_canonical_intervals, HalfOpenInterval,
    IntervalCoreError,
};
use noble_pcc_core::pvh_pt_audit::{
    R5_BOOT_ENTRY, R5_GPU_LEN, R5_GPU_VADDR, R5_GUARD_VADDR, R5_NVME_LEN, R5_NVME_VADDR,
    R5_PML4_VADDR, R5_RX_PAGE_COUNT,
};
use noble_ssa::identity::{
    compute_abi_id, compute_contract_id, compute_spec_id, AbiInput, ContractInput,
};
use noble_ssa::ir::blake3_domain;
use noble_ssa::nssa_call_ir::{
    hex_to_bytes, parse_strict_json_object, validate_strict_json_object_rows, Blake3Hex,
    CalleeOrigin, CalleeRecord, CalleeRegistry, ContractRegistry, ResolvedCallee, StrictJsonError,
};
use noble_ssa::nssa_store_world_ir::{
    parse_store_world_ssa, StoreWorldCalleeOrigin, StoreWorldCalleeRecord, StoreWorldCalleeStore,
    UnifiedStoreWorldCallee,
};
use noble_ssa::pcc_ssa::{bytes_to_hex, hash_pcc_ssa_source, hash_pcc_text_bytes, PccElfError};

use crate::claim_registry::{
    ClaimKind, ClaimKindCounts, ClaimProvenance, ClaimRecord, ClaimRegistry,
};
use crate::loader_image::{
    AdmittedEntry, AdmittedOsImage, CandidatePinPolicy, ConnectedEvidenceIdentity, LoaderImage,
    ProfileEntry, ReplayedKernelClaim, StaticPvh, StaticPvhProfileContract,
    E_CLAIM_THEOREM_NOT_PROVED_IN_EVIDENCE, E_PROFILE_BEHAVIORAL_ONLY_UNSUPPORTED,
    E_PROFILE_MISSING_CONNECTED_OBLIGATION, E_PROFILE_UNVERIFIED_RX_CEILING_EXCEEDED,
};

use crate::pcc_elf::{
    compute_proof_cache_key, extract_elf_dynamic_symbol_text_loader_view_only,
    resolve_and_verify_lean_toolchain, LeanTrustOptions, VerifyElfPccReceipt,
    MAX_PCC_LINKED_TEXT_BYTES, MAX_PCC_TEXT_BYTES, PCC_PROOF_SCHEMA,
    PINNED_LEANCHECKER_PARANOID_435_SHA256, PINNED_LEANEXPORT_435_SHA256,
    PINNED_LEAN_435_BINARY_SHA256, PINNED_NANODA_435_SHA256,
};
use crate::release::check::{
    decode_hex_32, BoundObligation, ReleaseChecker, StoreWorldConnectedNvmeObligationInput,
    StoreWorldSsaObligationInput, Subject,
};
use crate::release::custody::{
    ApprovedSourceClosure, CustodyMode, PinnedToolchain, LEGACY_DUAL_KERNEL_TRUST_MODEL,
    RELEASE_TRUST_MODEL,
};
use crate::release::receipt::{
    FormatValidatedUnreplayed, ReleasePolicy, ReleaseReceipt, UntrustedReceipt,
};
use crate::pcc_leaf::{
    canonical_leaf_text_hex, compute_leaf_ssa_blake3, compute_leaf_stmt_blake3,
    enforce_static_pvh_vaddr_policy, is_pinned_leaf_semantics, render_leaf_verification_lean,
    validate_leaf_provenance_entry, LeafKernel, VerifyLeafPccReceipt,
    LEAF_EXTRACTION_MODE_DYNAMIC_SYMBOL, LEAF_EXTRACTION_MODE_STATIC_PVH_VADDR,
    PCC_LEAF_RECEIPT_SCHEMA,
};
pub use crate::pcc_leaf::{
    PinnedLeafProvenanceEntry, PinnedLeafProvenanceManifestFile, PCC_LEAF_MANIFEST_SCHEMA,
};
use crate::pcc_linked::{
    collect_verified_linked_call_sites, compute_static_step_bound_opt, VerifiedCallSiteInfo,
    VerifiedLinkedCalleeInfo, VerifyLinkedPccReceipt, PCC_LINKED_RECEIPT_SCHEMA,
    PINNED_CALL_LINK_SEMANTICS_BLAKE3,
};
use crate::pcc_mem::{
    compute_mem_clause_entry_witness, compute_mem_ssa_blake3, has_nested_loop,
    parse_mem_ssa_for_report, recompute_mem_stmt_blake3, validate_mem_bounded_lengths, ProofMode,
    VerifyMemPccReceipt, ANCHORED_AVX2_SOURCE_CLOSURE, ANCHORED_AVX512_SOURCE_CLOSURE,
    ANCHORED_SOURCE_CLOSURE, PCC_MEM_PROOF_SCHEMA, PCC_MEM_PROOF_SCHEMA_V3,
    PINNED_BOUNDED_MEM_SEMANTICS_BLAKE3,
};
use crate::refinement_store::{ProofScope, DEFAULT_UNBOUNDED_MAX_ADMISSIBLE_LEN};
use crate::pcc_store_world::{
    canonicalize_store_world_proof_dir, collect_verified_store_world_builtin_call_sites,
    collect_verified_store_world_ssa_call_sites, render_store_world_pcc_lean_module,
    validate_builtin_store_world_entry, CodeBodySubrange, StoreWorldExtractionMode,
    StoreWorldProgram, VerifiedStoreWorldCalleeInfo, VerifyStoreWorldPccReceipt,
    PCC_STORE_WORLD_RECEIPT_SCHEMA, PCC_STORE_WORLD_STMT_DOMAIN,
    PINNED_STORE_WORLD_SEMANTICS_BLAKE3,
};
pub use crate::pcc_store_world::{
    PinnedBuiltinStoreWorldEntry, PinnedBuiltinStoreWorldManifestFile,
    PCC_BUILTIN_SW_MANIFEST_SCHEMA,
};

/// Strict 8 MiB `nanoda_bin` stack limit enforced across ALL schemas under
/// `--require-independent-kernel` (`E_PCC_NANODA_STACK_LIMIT_MISMATCH` if violated).
pub const REQUIRED_NANODA_STACK_BYTES: u64 = 8_388_608;

/// Maximum executable byte span allowed for static PVH StoreWorld extraction (256 KiB).
/// Shares the single compile-time `const` with `pcc_elf::MAX_PCC_LINKED_TEXT_BYTES` and
/// `verify-store-world-pcc --vaddr`.
pub const MAX_STATIC_STORE_WORLD_BYTES: usize = MAX_PCC_LINKED_TEXT_BYTES;

/// Hard upper bound (64 MiB) on cumulative `PT_LOAD` mapped file bytes hashed by
/// `parse_elf64_loader_view` (further capped at `2 * elf_bytes.len()` to defeat aliased-segment
/// amplification fail-closed with `E_PCC_ELF_HASH_BUDGET_EXCEEDED`).
pub const MAX_ELF_LOADER_HASH_BYTES: u64 = 64 * 1024 * 1024;

/// Realistic minimum compiled x86_64 code size for canonical built-in `wire_echo_be`
/// (real `noble-lower` emission is 366 B; rejects impossible stub/synthetic fixtures such as
/// 12-byte prologue/epilogue snippets under strict provenance).
pub const MIN_BUILTIN_WIRE_ECHO_BE_BYTES: usize = 256;

/// Realistic minimum compiled x86_64 code size for canonical built-in `kv_wire_tx`
/// (real `noble-lower` emission is 3,030 B linked / 2,846 B caller + 2 callees).
pub const MIN_BUILTIN_KV_WIRE_TX_BYTES: usize = 1_024;

/// Schema tag for consumer-derived loader-view ELF64 coverage reports (`v2`: mandatory explicit
/// non-padding `verified_code_ranges` on every `VerifiedFunctionRecord`, `R27 P1-C`).
pub const PCC_COVERAGE_REPORT_SCHEMA: &str = "noble-pcc-coverage-report/v2";

/// Schema tag for `check-coverage-gate` CI monotonicity gate reports.
pub const PCC_COVERAGE_GATE_SCHEMA: &str = "noble-pcc-coverage-gate/v1";

/// Domain tag for canonical loader-view `image_id` BLAKE3 digest.
pub const PCC_IMAGE_ID_DOMAIN: &str = "noble-pcc-image-id/v1";

/// Domain tag for per-function verified `contract_hash` BLAKE3 digest.
pub const PCC_CONTRACT_HASH_DOMAIN: &str = "noble-pcc-contract-hash/v1";

/// Domain tag for canonical StoreWorld program-specification identity when synthesizing
/// `VerifiedFunctionRecord.ssa_blake3` from a `VerifyStoreWorldPccReceipt`.
pub const PCC_STORE_WORLD_PROGRAM_SPEC_DOMAIN: &str = "noble-pcc-store-world-program/v1";

/// Compiled-in BLAKE3 pin of `verify-mem-pcc --proof-mode resp-index-avx512` semantics closure
/// (`noble-pcc-mem-semantics/v6-resp-index-avx512`) on `HEAD`.
pub const PINNED_RESP_INDEX_AVX512_SEMANTICS_BLAKE3: &str =
    "e869c82420ee1b0de0bf60052b17d6de962b2fcd60b8e65af10dd98eeac7c232";

const ELF_MAGIC: [u8; 4] = [0x7f, b'E', b'L', b'F'];
const ELFCLASS64: u8 = 2;
const ELFDATA2LSB: u8 = 1;
const EV_CURRENT: u8 = 1;
const ET_EXEC: u16 = 2;
const ET_DYN: u16 = 3;
const EM_X86_64: u16 = 62;
const ELF64_EHDR_SIZE: usize = 64;
const ELF64_PHDR_SIZE: usize = 56;
const PN_XNUM: u16 = 0xffff;

const PT_LOAD: u32 = 1;
const PT_DYNAMIC: u32 = 2;
const PT_INTERP: u32 = 3;
const PT_NOTE: u32 = 4;
const PT_GNU_STACK: u32 = 0x6474_e551;
const PF_X: u32 = 0x1;
const PF_W: u32 = 0x2;

/// Half-open virtual-address byte range `[vaddr_start, vaddr_end)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct VaddrRange {
    pub vaddr_start: u64,
    pub vaddr_end: u64,
}

impl VaddrRange {
    pub fn len(self) -> u64 {
        self.vaddr_end.saturating_sub(self.vaddr_start)
    }

    pub fn is_empty(self) -> bool {
        self.vaddr_start >= self.vaddr_end
    }
}

/// Loader-view executable `PF_X` `PT_LOAD` segment descriptor.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ExecSegmentRange {
    pub p_vaddr: u64,
    pub p_offset: u64,
    pub p_filesz: u64,
    pub p_memsz: u64,
    pub p_flags: u32,
}

/// One independently verified function record bound to `[vaddr_start, vaddr_end)` inside `PF_X`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct VerifiedFunctionRecord {
    pub fn_name: String,
    pub vaddr_start: u64,
    pub vaddr_end: u64,
    /// Mandatory non-empty exact non-padding verified machine-code ranges inside
    /// `[vaddr_start, vaddr_end)` (`R27 P1-C`). Single-body leaf/mem/scalar records carry
    /// `vec![VaddrRange { vaddr_start, vaddr_end }]`; composite linked / nested StoreWorld records
    /// carry the caller body plus each disjoint embedded callee's non-padding body subranges
    /// (excluding both outer and nested alignment padding gaps). Empty `verified_code_ranges` is
    /// ALWAYS rejected fail-closed (`E_PCC_COVERAGE_MISSING_CODE_RANGES`).
    #[serde(default)]
    pub verified_code_ranges: Vec<VaddrRange>,
    pub code_blake3: String,
    pub ssa_blake3: String,
    pub contract_hash: String,
    pub stack_bound: Option<u64>,
    /// Unconditional static step upper bound (valid for ALL admissible inputs; `None` whenever a
    /// proof is bounded to specific lengths, has non-empty linked callees, or has only a
    /// symbolic/unbounded step bound).
    pub step_bound: Option<u64>,
    /// Caller-only static step upper bound for linked callers (`VerifyLinkedPccReceipt` with
    /// non-empty `callees`). Always paired with `step_bound: None` so consumers reading
    /// `step_bound` never mistake caller-only steps for a whole-call step bound.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub caller_step_bound: Option<u64>,
    /// Bounded-length step upper bound valid ONLY for the lengths listed in `proof_scope`
    /// (`ProofScope::Bounded { lengths }`). Always paired with `step_bound: None` so consumers
    /// reading `step_bound` can NEVER mistake a bounded-length claim for an unconditional bound.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub bounded_step_bound: Option<u64>,
    /// Explicit proof-validity scope when established by the ingested receipt.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub proof_scope: Option<ProofScope>,
    pub callee_hashes: Vec<String>,
    /// True ONLY when this receipt was ingested under `--require-independent-kernel`, carried a
    /// passing independent-kernel recheck (`nanoda_bin` 8 MB stack + `leanchecker-paranoid --fresh`),
    /// AND matched compiled-in toolchain SHA-256 & Lean semantics BLAKE3 pins.
    #[serde(default)]
    pub independent_kernel_verified: bool,
}

/// Honest classification of what a `CoverageReport` actually establishes.
///
/// Offline JSON receipt ingestion (`noble-pcc coverage-report --receipt ...`) verifies ELF
/// loader-view extraction, byte/range equality, and compiled-in tool/semantics pin consistency —
/// NOT live in-process Lean kernel re-execution or an HSM-signed admission certificate.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum CertEvidenceKind {
    /// Offline JSON receipt consistency check against ELF loader-view bytes and compiled-in pins.
    OfflineReceiptConsistencyOnly,
}

const fn default_cert_evidence_kind() -> CertEvidenceKind {
    CertEvidenceKind::OfflineReceiptConsistencyOnly
}

const fn default_offline_receipt_consistency_only() -> bool {
    true
}

/// Authoritative, canonical consumer-derived loader-view ELF64 coverage report.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CoverageReport {
    pub schema: String,
    pub image_id: String,
    pub total_exec_bytes: u64,
    pub verified_exec_bytes: u64,
    pub unverified_text_bytes: u64,
    /// True ONLY when `verified_functions` is non-empty AND every ingested receipt passed BOTH
    /// `--require-independent-kernel` (`nanoda_bin` 8 MB + `leanchecker-paranoid --fresh`) AND
    /// compiled-in toolchain SHA-256 / Lean semantics BLAKE3 pin checks.
    ///
    /// **Honest trust disclosure:** offline JSON receipt ingestion still relies on a trusted
    /// receipt transport channel or in-process verification (offline JSON receipts are not
    /// asymmetrically HSM-signed); see `cert_evidence_kind` and `offline_receipt_consistency_only`.
    #[serde(default)]
    pub provenance_verified: bool,
    /// Honest evidence classification distinguishing offline receipt/ELF consistency from live
    /// kernel re-verification or signed admission certificates.
    #[serde(default = "default_cert_evidence_kind")]
    pub cert_evidence_kind: CertEvidenceKind,
    /// Explicit boolean companion to `cert_evidence_kind`: always `true` for offline JSON receipt
    /// coverage reports.
    #[serde(default = "default_offline_receipt_consistency_only")]
    pub offline_receipt_consistency_only: bool,
    pub exec_segments: Vec<ExecSegmentRange>,
    pub merged_verified_ranges: Vec<VaddrRange>,
    pub verified_functions: Vec<VerifiedFunctionRecord>,
}

/// Optional fail-closed coverage floor constraints for `noble-pcc check-coverage-gate`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CoverageGateOptions {
    /// Minimum number of distinct merged non-overlapping verified intervals required in `current`
    /// (`E_PCC_VERIFIED_SLOTS_BELOW_MIN` if fewer).
    pub require_verified_slots: Option<usize>,
    /// Minimum deduplicated `verified_exec_bytes` required in `current`
    /// (`E_PCC_VERIFIED_BYTES_BELOW_MIN` if fewer).
    pub min_verified_exec_bytes: Option<u64>,
    /// Require `current.provenance_verified == true` (`E_PCC_PROVENANCE_REQUIRED` otherwise).
    pub require_provenance: bool,
}

/// Result emitted by `noble-pcc check-coverage-gate`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CoverageGateReport {
    pub schema: String,
    pub status: String,
    pub passed: bool,
    pub baseline_image_id: String,
    pub current_image_id: String,
    pub old_unverified_text_bytes: u64,
    pub new_unverified_text_bytes: u64,
    pub delta_bytes: i64,
    pub added_verified_ranges: Vec<VaddrRange>,
    pub removed_verified_ranges: Vec<VaddrRange>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub error_code: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub error: Option<String>,
}

/// Failure returned by `check_coverage_gate`, retaining full delta details on regression.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoverageGateFailure {
    pub error: PccElfError,
    pub report: Option<CoverageGateReport>,
}

/// CLI/library arguments for `noble-pcc coverage-report`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoverageReportArgs {
    pub elf_path: PathBuf,
    pub receipt_paths: Vec<PathBuf>,
    pub out_path: Option<PathBuf>,
    /// When `true`, reject any receipt lacking a passing `independent_kernel_recheck`
    /// (`nanoda_bin` + `leanchecker-paranoid --fresh`) fail-closed with
    /// `E_PCC_INDEPENDENT_KERNEL_REQUIRED`.
    pub require_independent_kernel: bool,
    /// Consumer-enforced StoreWorld extraction policy (`StrictMatchElf` by default; deployments
    /// targeting static PVH unikernels can enforce `RequireStaticPvhVaddr` via
    /// `--require-extraction-policy static-pvh`).
    pub extraction_policy: StoreWorldCoveragePolicy,
    /// Optional scalar linked callee store path (`--callee-store <PATH>`).
    /// MUST be paired with `expected_callee_store_blake3` (`E_PCC_REPORT_UNPINNED_STORE` otherwise).
    pub callee_store: Option<PathBuf>,
    /// Explicit 64-hex BLAKE3 pin of the scalar linked callee store index JSON
    /// (`--expected-callee-store-blake3 <64-HEX>`).
    pub expected_callee_store_blake3: Option<String>,
    /// Optional StoreWorld callee store path (`--store-world-callee-store <PATH>`).
    /// MUST be paired with `expected_store_world_callee_store_blake3`
    /// (`E_PCC_REPORT_UNPINNED_STORE` otherwise).
    pub store_world_callee_store: Option<PathBuf>,
    /// Explicit 64-hex BLAKE3 pin of the StoreWorld callee store index JSON
    /// (`--expected-store-world-callee-store-blake3 <64-HEX>`).
    pub expected_store_world_callee_store_blake3: Option<String>,
    /// Optional non-callable Built-In StoreWorld manifest path (`--builtin-sw-manifest <PATH>`,
    /// `R34 P1-A`). MUST be paired with `expected_builtin_sw_manifest_blake3`
    /// (`E_PCC_REPORT_UNPINNED_STORE` otherwise).
    pub builtin_sw_manifest: Option<PathBuf>,
    /// Explicit 64-hex BLAKE3 pin of the non-callable Built-In StoreWorld manifest JSON
    /// (`--expected-builtin-sw-manifest-blake3 <64-HEX>`, `R34 P1-A`).
    pub expected_builtin_sw_manifest_blake3: Option<String>,
    /// Optional `verify-mem-pcc` program manifest path (`--mem-manifest <PATH>`).
    /// MUST be paired with `expected_mem_manifest_blake3` (`E_PCC_REPORT_UNPINNED_STORE` otherwise).
    pub mem_manifest: Option<PathBuf>,
    /// Explicit 64-hex BLAKE3 pin of the `verify-mem-pcc` program manifest JSON
    /// (`--expected-mem-manifest-blake3 <64-HEX>`).
    pub expected_mem_manifest_blake3: Option<String>,
    /// Optional `verify-elf-pcc` scalar proof manifest path (`--scalar-manifest <PATH>`, `R33 P1-1`).
    /// MUST be paired with `expected_scalar_manifest_blake3` (`E_PCC_REPORT_UNPINNED_STORE` otherwise).
    pub scalar_manifest: Option<PathBuf>,
    /// Explicit 64-hex BLAKE3 pin of the `verify-elf-pcc` scalar proof manifest JSON
    /// (`--expected-scalar-manifest-blake3 <64-HEX>`, `R33 P1-1`).
    pub expected_scalar_manifest_blake3: Option<String>,
    /// Optional canonical leaf provenance manifest path (`--leaf-manifest <PATH>`, `R35 P1-2`).
    /// MUST be paired with `expected_leaf_manifest_blake3` (`E_PCC_REPORT_UNPINNED_STORE` otherwise).
    pub leaf_manifest: Option<PathBuf>,
    /// Explicit 64-hex BLAKE3 pin of the canonical leaf provenance manifest JSON
    /// (`--expected-leaf-manifest-blake3 <64-HEX>`, `R35 P1-2`).
    pub expected_leaf_manifest_blake3: Option<String>,
}

/// Hash-pinned scalar `CalleeRegistry` whose on-disk store index JSON was verified against an
/// explicit external 64-hex BLAKE3 pin (`--expected-callee-store-blake3`).
///
/// Private fields + verified constructor make unpinned scalar callee stores unrepresentable at
/// compile time (`R30 P1-F`).
#[derive(Clone, Debug)]
pub struct PinnedCalleeStore {
    registry: CalleeRegistry,
    store_blake3: String,
}

impl PinnedCalleeStore {
    /// Load a scalar `CalleeRegistry` store from disk and authenticate its raw on-disk index JSON
    /// against `expected_blake3` (single-read, zero TOCTOU), verifying recursive dependencies and
    /// every record's cryptographic integrity fail-closed.
    pub fn load_pinned(store_path: &Path, expected_blake3: &str) -> Result<Self, PccElfError> {
        let expected_hex = Blake3Hex::parse(expected_blake3).map_err(|_| {
            PccElfError::new(
                "E_PCC_REPORT_UNPINNED_STORE",
                format!(
                    "invalid --expected-callee-store-blake3 `{expected_blake3}` (expected 64-hex BLAKE3 digest)"
                ),
            )
        })?;
        validate_non_placeholder_digest(expected_hex.as_str(), "expected_callee_store_blake3")
            .map_err(|e| PccElfError::new("E_PCC_REPORT_UNPINNED_STORE", e.message))?;

        let (registry, actual_opt) =
            CalleeRegistry::with_builtin_and_store_with_blake3(Some(store_path)).map_err(|e| {
                if e.code == "E_PCC_DUPLICATE_JSON_KEY" {
                    PccElfError::new(e.code, e.message)
                } else {
                    PccElfError::new(
                        "E_PCC_REPORT_STORE_LOAD",
                        format!(
                            "failed loading pinned scalar callee store {}: {} ({})",
                            store_path.display(),
                            e.code,
                            e.message
                        ),
                    )
                }
            })?;
        let Some(actual_blake3) = actual_opt else {
            return Err(PccElfError::new(
                "E_PCC_REPORT_STORE_LOAD",
                format!(
                    "scalar callee store {} produced no index digest",
                    store_path.display()
                ),
            ));
        };
        if actual_blake3 != expected_hex.as_str() {
            return Err(PccElfError::new(
                "E_PCC_REPORT_STORE_PIN_MISMATCH",
                format!(
                    "scalar callee store {} index BLAKE3 `{actual_blake3}` disagrees with --expected-callee-store-blake3 `{}`",
                    store_path.display(),
                    expected_hex.as_str()
                ),
            ));
        }
        registry.verify_recursive_dependencies().map_err(|e| {
            PccElfError::new(
                "E_PCC_REPORT_STORE_LOAD",
                format!(
                    "pinned scalar callee store {} failed recursive dependency check: {} ({})",
                    store_path.display(),
                    e.code,
                    e.message
                ),
            )
        })?;
        for rec in registry.all() {
            CalleeRegistry::verify_record_integrity(rec).map_err(|e| {
                PccElfError::new(
                    "E_PCC_REPORT_STORE_LOAD",
                    format!(
                        "pinned scalar callee store {} record `{}` failed integrity check: {} ({})",
                        store_path.display(),
                        rec.canonical_name,
                        e.code,
                        e.message
                    ),
                )
            })?;
        }
        Ok(Self {
            registry,
            store_blake3: actual_blake3,
        })
    }

    pub fn store_blake3(&self) -> &str {
        &self.store_blake3
    }

    pub fn registry(&self) -> &CalleeRegistry {
        &self.registry
    }
}

/// Hash-pinned `StoreWorldCalleeStore` whose on-disk store index JSON was verified against an
/// explicit external 64-hex BLAKE3 pin (`--expected-store-world-callee-store-blake3`).
///
/// Private fields + verified constructor make unpinned StoreWorld callee stores unrepresentable at
/// compile time (`R30 P1-F`).
#[derive(Clone, Debug)]
pub struct PinnedStoreWorldCalleeStore {
    store: StoreWorldCalleeStore,
    store_blake3: String,
}

impl PinnedStoreWorldCalleeStore {
    /// Load a `StoreWorldCalleeStore` from disk and authenticate its raw on-disk index JSON
    /// against `expected_blake3` (single-read, zero TOCTOU), verifying recursive dependencies and
    /// every record's cryptographic integrity fail-closed.
    pub fn load_pinned(store_path: &Path, expected_blake3: &str) -> Result<Self, PccElfError> {
        let expected_hex = Blake3Hex::parse(expected_blake3).map_err(|_| {
            PccElfError::new(
                "E_PCC_REPORT_UNPINNED_STORE",
                format!(
                    "invalid --expected-store-world-callee-store-blake3 `{expected_blake3}` (expected 64-hex BLAKE3 digest)"
                ),
            )
        })?;
        validate_non_placeholder_digest(
            expected_hex.as_str(),
            "expected_store_world_callee_store_blake3",
        )
        .map_err(|e| PccElfError::new("E_PCC_REPORT_UNPINNED_STORE", e.message))?;

        let (store, actual_blake3) = StoreWorldCalleeStore::load_from_path_with_blake3(store_path)
            .map_err(|e| {
                if e.code == "E_PCC_DUPLICATE_JSON_KEY" {
                    PccElfError::new(e.code, e.message)
                } else {
                    PccElfError::new(
                        "E_PCC_REPORT_STORE_LOAD",
                        format!(
                            "failed loading pinned StoreWorld callee store {}: {} ({})",
                            store_path.display(),
                            e.code,
                            e.message
                        ),
                    )
                }
            })?;
        if actual_blake3 != expected_hex.as_str() {
            return Err(PccElfError::new(
                "E_PCC_REPORT_STORE_PIN_MISMATCH",
                format!(
                    "StoreWorld callee store {} index BLAKE3 `{actual_blake3}` disagrees with --expected-store-world-callee-store-blake3 `{}`",
                    store_path.display(),
                    expected_hex.as_str()
                ),
            ));
        }
        for rec in store.all() {
            StoreWorldCalleeStore::verify_record_integrity(rec).map_err(|e| {
                PccElfError::new(
                    "E_PCC_REPORT_STORE_LOAD",
                    format!(
                        "pinned StoreWorld callee store {} record `{}` failed integrity check: {} ({})",
                        store_path.display(),
                        rec.canonical_name,
                        e.code,
                        e.message
                    ),
                )
            })?;
        }
        Ok(Self {
            store,
            store_blake3: actual_blake3,
        })
    }

    pub fn store_blake3(&self) -> &str {
        &self.store_blake3
    }

    pub fn store(&self) -> &StoreWorldCalleeStore {
        &self.store
    }
}

/// Non-callable hash-pinned Built-In `StoreWorld` manifest (`wire_echo_be` / `kv_wire_tx`) whose
/// raw on-disk JSON was authenticated against an explicit external 64-hex BLAKE3 pin
/// (`--expected-builtin-sw-manifest-blake3`, `R34 P1-A`).
///
/// Physically disjoint from `PinnedStoreWorldCalleeStore`: contains ZERO `ssa_source`, ZERO
/// `parsed_prog`, and ZERO `entry_pre`, so built-in programs can NEVER enter callable SSA stores.
#[derive(Clone, Debug)]
pub struct PinnedBuiltinStoreWorldManifest {
    entries: Vec<PinnedBuiltinStoreWorldEntry>,
    manifest_blake3: String,
}

impl PinnedBuiltinStoreWorldManifest {
    /// Load a `PinnedBuiltinStoreWorldManifestFile` from disk and authenticate its raw on-disk
    /// bytes against `expected_blake3` (single-read, zero TOCTOU), enforcing explicit
    /// `"export_blake3"` JSON key presence (`R34 P2-1`), canonical built-in invariants, and
    /// `independent_kernel_verified == export_blake3.is_some()` fail-closed.
    pub fn load_pinned(manifest_path: &Path, expected_blake3: &str) -> Result<Self, PccElfError> {
        let expected_hex = Blake3Hex::parse(expected_blake3).map_err(|_| {
            PccElfError::new(
                "E_PCC_REPORT_UNPINNED_STORE",
                format!(
                    "invalid --expected-builtin-sw-manifest-blake3 `{expected_blake3}` (expected 64-hex BLAKE3 digest)"
                ),
            )
        })?;
        validate_non_placeholder_digest(
            expected_hex.as_str(),
            "expected_builtin_sw_manifest_blake3",
        )
        .map_err(|e| PccElfError::new("E_PCC_REPORT_UNPINNED_STORE", e.message))?;

        let raw_bytes = fs::read(manifest_path).map_err(|e| {
            PccElfError::new(
                "E_PCC_REPORT_STORE_LOAD",
                format!(
                    "failed reading pinned built-in StoreWorld manifest {}: {e}",
                    manifest_path.display()
                ),
            )
        })?;
        let actual_blake3 = blake3::hash(&raw_bytes).to_hex().to_string();
        if actual_blake3 != expected_hex.as_str() {
            return Err(PccElfError::new(
                "E_PCC_REPORT_STORE_PIN_MISMATCH",
                format!(
                    "built-in StoreWorld manifest {} BLAKE3 `{actual_blake3}` disagrees with --expected-builtin-sw-manifest-blake3 `{}`",
                    manifest_path.display(),
                    expected_hex.as_str()
                ),
            ));
        }

        let raw_str = std::str::from_utf8(&raw_bytes).map_err(|e| {
            PccElfError::new(
                "E_PCC_REPORT_INVALID_BUILTIN_SW_MANIFEST",
                format!(
                    "pinned built-in StoreWorld manifest {} is not valid UTF-8: {e}",
                    manifest_path.display()
                ),
            )
        })?;
        let raw_val = parse_strict_json_object(raw_str).map_err(|e| match e {
            StrictJsonError::DuplicateKey(k) => PccElfError::new(
                "E_PCC_DUPLICATE_JSON_KEY",
                format!(
                    "pinned built-in StoreWorld manifest {} contains duplicate JSON object key `{k}`",
                    manifest_path.display()
                ),
            ),
            other => PccElfError::new(
                "E_PCC_REPORT_INVALID_BUILTIN_SW_MANIFEST",
                format!(
                    "failed parsing pinned built-in StoreWorld manifest {}: {other}",
                    manifest_path.display()
                ),
            ),
        })?;
        validate_strict_json_object_rows(
            &raw_val,
            "entries",
            Some("export_blake3"),
            &format!("pinned built-in StoreWorld manifest {}", manifest_path.display()),
        )
        .map_err(|msg| PccElfError::new("E_PCC_REPORT_INVALID_BUILTIN_SW_MANIFEST", msg))?;
        let file: PinnedBuiltinStoreWorldManifestFile =
            serde_json::from_value(raw_val).map_err(|e| {
                PccElfError::new(
                    "E_PCC_REPORT_INVALID_BUILTIN_SW_MANIFEST",
                    format!(
                        "failed deserializing pinned built-in StoreWorld manifest {}: {e}",
                        manifest_path.display()
                    ),
                )
            })?;
        if file.schema != PCC_BUILTIN_SW_MANIFEST_SCHEMA {
            return Err(PccElfError::new(
                "E_PCC_REPORT_INVALID_BUILTIN_SW_MANIFEST",
                format!(
                    "pinned built-in StoreWorld manifest {} has unsupported schema `{}` (expected `{PCC_BUILTIN_SW_MANIFEST_SCHEMA}`)",
                    manifest_path.display(),
                    file.schema
                ),
            ));
        }
        for entry in &file.entries {
            let _ = validate_builtin_store_world_entry(entry)?;
            validate_non_placeholder_digest(&entry.code_blake3, "builtin_sw_manifest.code_blake3")
                .map_err(|e| {
                    PccElfError::new("E_PCC_REPORT_INVALID_BUILTIN_SW_MANIFEST", e.message)
                })?;
            validate_non_placeholder_digest(
                &entry.raw_text_blake3,
                "builtin_sw_manifest.raw_text_blake3",
            )
            .map_err(|e| {
                PccElfError::new("E_PCC_REPORT_INVALID_BUILTIN_SW_MANIFEST", e.message)
            })?;
            validate_non_placeholder_digest(&entry.stmt_blake3, "builtin_sw_manifest.stmt_blake3")
                .map_err(|e| {
                    PccElfError::new("E_PCC_REPORT_INVALID_BUILTIN_SW_MANIFEST", e.message)
                })?;
            validate_non_placeholder_digest(
                &entry.semantics_blake3,
                "builtin_sw_manifest.semantics_blake3",
            )
            .map_err(|e| {
                PccElfError::new("E_PCC_REPORT_INVALID_BUILTIN_SW_MANIFEST", e.message)
            })?;
            if let Some(ref exp_b3) = entry.export_blake3 {
                validate_non_placeholder_digest(exp_b3, "builtin_sw_manifest.export_blake3")
                    .map_err(|e| {
                        PccElfError::new("E_PCC_REPORT_INVALID_BUILTIN_SW_MANIFEST", e.message)
                    })?;
            }
        }
        Ok(Self {
            entries: file.entries,
            manifest_blake3: actual_blake3,
        })
    }

    pub fn manifest_blake3(&self) -> &str {
        &self.manifest_blake3
    }

    pub fn entries(&self) -> &[PinnedBuiltinStoreWorldEntry] {
        &self.entries
    }
}

/// Schema tag for hash-pinned `verify-mem-pcc` program manifests (`R32 P1-B`).
pub const PCC_MEM_MANIFEST_SCHEMA: &str = "noble-pcc-mem-manifest/v1";

/// Schema tag for hash-pinned `verify-elf-pcc` scalar ELF proof manifests (`R33 P1-1`).
pub const PCC_SCALAR_ELF_MANIFEST_SCHEMA: &str = "noble-pcc-scalar-elf-manifest/v1";

/// One consumer-pinned `verify-mem-pcc` manifest entry binding function name, `.nssa` source,
/// proof mode, fuel, machine-code digest, proved Lean statement digest, semantics closure digest,
/// AND independent-kernel provenance tier + export digest (`R32 P1-B`, `R33 P1-3`).
///
/// No `#[serde(default)]` on provenance fields: every entry MUST explicitly declare
/// `independent_kernel_verified` and `export_blake3` with exact invariant
/// `independent_kernel_verified == export_blake3.is_some()`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PinnedMemProofEntry {
    pub fn_name: String,
    pub ssa_source: String,
    pub proof_mode: ProofMode,
    pub fuel: usize,
    pub text_blake3: String,
    pub stmt_blake3: String,
    pub semantics_blake3: String,
    pub independent_kernel_verified: bool,
    pub export_blake3: Option<String>,
}

/// On-disk JSON container for hash-pinned `verify-mem-pcc` authorities (`R32 P1-B`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PinnedMemProofManifestFile {
    pub schema: String,
    pub entries: Vec<PinnedMemProofEntry>,
}

/// Hash-pinned `verify-mem-pcc` manifest whose raw on-disk JSON was authenticated against an
/// explicit external 64-hex BLAKE3 pin (`--expected-mem-manifest-blake3`, `R32 P1-B`).
///
/// Private fields + verified constructor make unpinned memory-proof manifests unrepresentable at
/// compile time.
#[derive(Clone, Debug)]
pub struct PinnedMemProofManifest {
    entries: Vec<PinnedMemProofEntry>,
    manifest_blake3: String,
}

impl PinnedMemProofManifest {
    /// Load a `PinnedMemProofManifestFile` from disk and authenticate its raw on-disk bytes
    /// against `expected_blake3` (single-read, zero TOCTOU), validating schema, digests,
    /// provenance invariants (`R33 P1-3`), and `.nssa` parseability of every entry fail-closed.
    pub fn load_pinned(manifest_path: &Path, expected_blake3: &str) -> Result<Self, PccElfError> {
        let expected_hex = Blake3Hex::parse(expected_blake3).map_err(|_| {
            PccElfError::new(
                "E_PCC_REPORT_UNPINNED_STORE",
                format!(
                    "invalid --expected-mem-manifest-blake3 `{expected_blake3}` (expected 64-hex BLAKE3 digest)"
                ),
            )
        })?;
        validate_non_placeholder_digest(expected_hex.as_str(), "expected_mem_manifest_blake3")
            .map_err(|e| PccElfError::new("E_PCC_REPORT_UNPINNED_STORE", e.message))?;

        let raw_bytes = fs::read(manifest_path).map_err(|e| {
            PccElfError::new(
                "E_PCC_REPORT_STORE_LOAD",
                format!(
                    "failed reading pinned mem manifest {}: {e}",
                    manifest_path.display()
                ),
            )
        })?;
        let actual_blake3 = blake3::hash(&raw_bytes).to_hex().to_string();
        if actual_blake3 != expected_hex.as_str() {
            return Err(PccElfError::new(
                "E_PCC_REPORT_STORE_PIN_MISMATCH",
                format!(
                    "mem manifest {} BLAKE3 `{actual_blake3}` disagrees with --expected-mem-manifest-blake3 `{}`",
                    manifest_path.display(),
                    expected_hex.as_str()
                ),
            ));
        }

        let raw_str = std::str::from_utf8(&raw_bytes).map_err(|e| {
            PccElfError::new(
                "E_PCC_REPORT_STORE_LOAD",
                format!(
                    "pinned mem manifest {} is not valid UTF-8: {e}",
                    manifest_path.display()
                ),
            )
        })?;
        let raw_val = parse_strict_json_object(raw_str).map_err(|e| match e {
            StrictJsonError::DuplicateKey(k) => PccElfError::new(
                "E_PCC_DUPLICATE_JSON_KEY",
                format!(
                    "pinned mem manifest {} contains duplicate JSON object key `{k}`",
                    manifest_path.display()
                ),
            ),
            other => PccElfError::new(
                "E_PCC_REPORT_INVALID_MEM_MANIFEST",
                format!(
                    "failed parsing pinned mem manifest {}: {other}",
                    manifest_path.display()
                ),
            ),
        })?;
        validate_strict_json_object_rows(
            &raw_val,
            "entries",
            Some("export_blake3"),
            &format!("pinned mem manifest {}", manifest_path.display()),
        )
        .map_err(|msg| PccElfError::new("E_PCC_REPORT_INVALID_MEM_MANIFEST", msg))?;
        let file: PinnedMemProofManifestFile = serde_json::from_value(raw_val).map_err(|e| {
            PccElfError::new(
                "E_PCC_REPORT_STORE_LOAD",
                format!(
                    "failed parsing pinned mem manifest {}: {e}",
                    manifest_path.display()
                ),
            )
        })?;
        if file.schema != PCC_MEM_MANIFEST_SCHEMA {
            return Err(PccElfError::new(
                "E_PCC_REPORT_STORE_LOAD",
                format!(
                    "pinned mem manifest {} has unsupported schema `{}` (expected `{PCC_MEM_MANIFEST_SCHEMA}`)",
                    manifest_path.display(),
                    file.schema
                ),
            ));
        }
        for (idx, entry) in file.entries.iter().enumerate() {
            let PinnedMemProofEntry {
                fn_name,
                ssa_source,
                proof_mode,
                fuel: _,
                text_blake3,
                stmt_blake3,
                semantics_blake3,
                independent_kernel_verified,
                export_blake3,
            } = entry;
            if fn_name.trim().is_empty() {
                return Err(PccElfError::new(
                    "E_PCC_REPORT_STORE_LOAD",
                    format!(
                        "pinned mem manifest {} entries[{idx}] has empty fn_name",
                        manifest_path.display()
                    ),
                ));
            }
            validate_non_placeholder_digest(text_blake3, "mem_manifest.text_blake3")
                .map_err(|e| PccElfError::new("E_PCC_REPORT_STORE_LOAD", e.message))?;
            validate_non_placeholder_digest(stmt_blake3, "mem_manifest.stmt_blake3")
                .map_err(|e| PccElfError::new("E_PCC_REPORT_STORE_LOAD", e.message))?;
            validate_non_placeholder_digest(semantics_blake3, "mem_manifest.semantics_blake3")
                .map_err(|e| PccElfError::new("E_PCC_REPORT_STORE_LOAD", e.message))?;
            if *independent_kernel_verified != export_blake3.is_some() {
                return Err(PccElfError::new(
                    "E_PCC_REPORT_INVALID_MEM_MANIFEST",
                    format!(
                        "pinned mem manifest {} entries[{idx}] (`{fn_name}`) violates provenance invariant: independent_kernel_verified ({independent_kernel_verified}) != export_blake3.is_some() ({})",
                        manifest_path.display(),
                        export_blake3.is_some()
                    ),
                ));
            }
            if let Some(exp_b3) = export_blake3 {
                validate_non_placeholder_digest(exp_b3, "mem_manifest.export_blake3").map_err(
                    |e| PccElfError::new("E_PCC_REPORT_INVALID_MEM_MANIFEST", e.message),
                )?;
            }
            let parsed_ssa = parse_mem_ssa_for_report(ssa_source, fn_name).map_err(|e| {
                PccElfError::new(
                    "E_PCC_REPORT_STORE_LOAD",
                    format!(
                        "pinned mem manifest {} entries[{idx}] (`{fn_name}`) invalid ssa_source: {} ({})",
                        manifest_path.display(),
                        e.code,
                        e.message
                    ),
                )
            })?;
            if proof_mode.is_unbounded() && has_nested_loop(&parsed_ssa.stmts) {
                return Err(PccElfError::new(
                    "E_PCC_MEM_NESTED_LOOP_UNSUPPORTED",
                    format!(
                        "pinned mem manifest {} entries[{idx}] (`{fn_name}`) contains nested source loops, which are unsupported in unbounded mode {:?}",
                        manifest_path.display(),
                        proof_mode
                    ),
                ));
            }
            if *proof_mode == ProofMode::Bounded && !parsed_ssa.has_loop {
                let _ = compute_mem_clause_entry_witness(&parsed_ssa, None)?;
            }
        }
        Ok(Self {
            entries: file.entries,
            manifest_blake3: actual_blake3,
        })
    }

    pub fn manifest_blake3(&self) -> &str {
        &self.manifest_blake3
    }

    pub fn entries(&self) -> &[PinnedMemProofEntry] {
        &self.entries
    }
}

/// One consumer-pinned `verify-elf-pcc` (`PCC_PROOF_SCHEMA`) manifest entry binding function name,
/// `.nssa` source (hashed under `noble-pcc-ssa/v1`), domain-separated machine-code digest, Lean
/// semantics digest, Lean version, and producer `proof_cache_key` (`R33 P1-1`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PinnedScalarElfProofEntry {
    pub fn_name: String,
    pub ssa_source: String,
    pub text_blake3: String,
    pub semantics_blake3: String,
    pub lean_version: String,
    pub proof_cache_key: String,
}

/// On-disk JSON container for hash-pinned `verify-elf-pcc` scalar ELF authorities (`R33 P1-1`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PinnedScalarElfProofManifestFile {
    pub schema: String,
    pub entries: Vec<PinnedScalarElfProofEntry>,
}

/// Hash-pinned `verify-elf-pcc` scalar ELF manifest whose raw on-disk JSON was authenticated
/// against an explicit external 64-hex BLAKE3 pin (`--expected-scalar-manifest-blake3`, `R33 P1-1`).
///
/// Private fields + verified constructor make unpinned scalar ELF manifests unrepresentable at
/// compile time.
#[derive(Clone, Debug)]
pub struct PinnedScalarElfProofManifest {
    entries: Vec<PinnedScalarElfProofEntry>,
    manifest_blake3: String,
}

impl PinnedScalarElfProofManifest {
    /// Load a `PinnedScalarElfProofManifestFile` from disk and authenticate its raw on-disk bytes
    /// against `expected_blake3` (single-read, zero TOCTOU), validating schema and entry digests
    /// fail-closed.
    pub fn load_pinned(manifest_path: &Path, expected_blake3: &str) -> Result<Self, PccElfError> {
        let expected_hex = Blake3Hex::parse(expected_blake3).map_err(|_| {
            PccElfError::new(
                "E_PCC_REPORT_UNPINNED_STORE",
                format!(
                    "invalid --expected-scalar-manifest-blake3 `{expected_blake3}` (expected 64-hex BLAKE3 digest)"
                ),
            )
        })?;
        validate_non_placeholder_digest(expected_hex.as_str(), "expected_scalar_manifest_blake3")
            .map_err(|e| PccElfError::new("E_PCC_REPORT_UNPINNED_STORE", e.message))?;

        let raw_bytes = fs::read(manifest_path).map_err(|e| {
            PccElfError::new(
                "E_PCC_REPORT_STORE_LOAD",
                format!(
                    "failed reading pinned scalar ELF manifest {}: {e}",
                    manifest_path.display()
                ),
            )
        })?;
        let actual_blake3 = blake3::hash(&raw_bytes).to_hex().to_string();
        if actual_blake3 != expected_hex.as_str() {
            return Err(PccElfError::new(
                "E_PCC_REPORT_STORE_PIN_MISMATCH",
                format!(
                    "scalar ELF manifest {} BLAKE3 `{actual_blake3}` disagrees with --expected-scalar-manifest-blake3 `{}`",
                    manifest_path.display(),
                    expected_hex.as_str()
                ),
            ));
        }

        let raw_str = std::str::from_utf8(&raw_bytes).map_err(|e| {
            PccElfError::new(
                "E_PCC_REPORT_STORE_LOAD",
                format!(
                    "pinned scalar ELF manifest {} is not valid UTF-8: {e}",
                    manifest_path.display()
                ),
            )
        })?;
        let raw_val = parse_strict_json_object(raw_str).map_err(|e| match e {
            StrictJsonError::DuplicateKey(k) => PccElfError::new(
                "E_PCC_DUPLICATE_JSON_KEY",
                format!(
                    "pinned scalar ELF manifest {} contains duplicate JSON object key `{k}`",
                    manifest_path.display()
                ),
            ),
            other => PccElfError::new(
                "E_PCC_REPORT_STORE_LOAD",
                format!(
                    "failed parsing pinned scalar ELF manifest {}: {other}",
                    manifest_path.display()
                ),
            ),
        })?;
        validate_strict_json_object_rows(
            &raw_val,
            "entries",
            None,
            &format!("pinned scalar ELF manifest {}", manifest_path.display()),
        )
        .map_err(|msg| PccElfError::new("E_PCC_REPORT_STORE_LOAD", msg))?;
        let file: PinnedScalarElfProofManifestFile =
            serde_json::from_value(raw_val).map_err(|e| {
                PccElfError::new(
                    "E_PCC_REPORT_STORE_LOAD",
                    format!(
                        "failed parsing pinned scalar ELF manifest {}: {e}",
                        manifest_path.display()
                    ),
                )
            })?;
        if file.schema != PCC_SCALAR_ELF_MANIFEST_SCHEMA {
            return Err(PccElfError::new(
                "E_PCC_REPORT_STORE_LOAD",
                format!(
                    "pinned scalar ELF manifest {} has unsupported schema `{}` (expected `{PCC_SCALAR_ELF_MANIFEST_SCHEMA}`)",
                    manifest_path.display(),
                    file.schema
                ),
            ));
        }
        for (idx, entry) in file.entries.iter().enumerate() {
            let PinnedScalarElfProofEntry {
                fn_name,
                ssa_source,
                text_blake3,
                semantics_blake3,
                lean_version,
                proof_cache_key,
            } = entry;
            if fn_name.trim().is_empty()
                || ssa_source.trim().is_empty()
                || lean_version.trim().is_empty()
            {
                return Err(PccElfError::new(
                    "E_PCC_REPORT_STORE_LOAD",
                    format!(
                        "pinned scalar ELF manifest {} entries[{idx}] has empty fn_name, ssa_source, or lean_version",
                        manifest_path.display()
                    ),
                ));
            }
            validate_non_placeholder_digest(text_blake3, "scalar_manifest.text_blake3")
                .map_err(|e| PccElfError::new("E_PCC_REPORT_STORE_LOAD", e.message))?;
            validate_non_placeholder_digest(semantics_blake3, "scalar_manifest.semantics_blake3")
                .map_err(|e| PccElfError::new("E_PCC_REPORT_STORE_LOAD", e.message))?;
            validate_non_placeholder_digest(proof_cache_key, "scalar_manifest.proof_cache_key")
                .map_err(|e| PccElfError::new("E_PCC_REPORT_STORE_LOAD", e.message))?;
            crate::pcc_elf::parse_pcc_ssa_function(ssa_source, fn_name).map_err(|e| {
                PccElfError::new(
                    "E_PCC_REPORT_STORE_LOAD",
                    format!(
                        "pinned scalar ELF manifest {} entries[{idx}] (`{fn_name}`) invalid ssa_source: {} ({})",
                        manifest_path.display(),
                        e.code,
                        e.message
                    ),
                )
            })?;
        }
        Ok(Self {
            entries: file.entries,
            manifest_blake3: actual_blake3,
        })
    }

    pub fn manifest_blake3(&self) -> &str {
        &self.manifest_blake3
    }

    pub fn entries(&self) -> &[PinnedScalarElfProofEntry] {
        &self.entries
    }
}

/// Hash-pinned canonical leaf provenance manifest (`noble-pcc-leaf-manifest/v1`) whose raw on-disk
/// JSON was authenticated against an explicit external 64-hex BLAKE3 pin
/// (`--expected-leaf-manifest-blake3`, `R35 P1-2`).
///
/// Private fields + verified constructor make unpinned leaf provenance manifests unrepresentable
/// at compile time.
#[derive(Clone, Debug)]
pub struct PinnedLeafProvenanceManifest {
    entries: Vec<PinnedLeafProvenanceEntry>,
    manifest_blake3: String,
}

impl PinnedLeafProvenanceManifest {
    /// Load a `PinnedLeafProvenanceManifestFile` from disk and authenticate its raw on-disk bytes
    /// against `expected_blake3` (single-read, zero TOCTOU), enforcing strict JSON object syntax,
    /// zero duplicate JSON keys (`E_PCC_DUPLICATE_JSON_KEY`), explicit `"export_blake3"` key
    /// presence (`R35 P2-1`), unique `leaf_name`, canonical leaf `stmt_blake3` &
    /// `semantics_blake3`, and `independent_kernel_verified == export_blake3.is_some()` fail-closed.
    pub fn load_pinned(manifest_path: &Path, expected_blake3: &str) -> Result<Self, PccElfError> {
        let expected_hex = Blake3Hex::parse(expected_blake3).map_err(|_| {
            PccElfError::new(
                "E_PCC_REPORT_UNPINNED_STORE",
                format!(
                    "invalid --expected-leaf-manifest-blake3 `{expected_blake3}` (expected 64-hex BLAKE3 digest)"
                ),
            )
        })?;
        validate_non_placeholder_digest(expected_hex.as_str(), "expected_leaf_manifest_blake3")
            .map_err(|e| PccElfError::new("E_PCC_REPORT_UNPINNED_STORE", e.message))?;

        let raw_bytes = fs::read(manifest_path).map_err(|e| {
            PccElfError::new(
                "E_PCC_REPORT_STORE_LOAD",
                format!(
                    "failed reading pinned leaf manifest {}: {e}",
                    manifest_path.display()
                ),
            )
        })?;
        let actual_blake3 = blake3::hash(&raw_bytes).to_hex().to_string();
        if actual_blake3 != expected_hex.as_str() {
            return Err(PccElfError::new(
                "E_PCC_REPORT_STORE_PIN_MISMATCH",
                format!(
                    "leaf manifest {} BLAKE3 `{actual_blake3}` disagrees with --expected-leaf-manifest-blake3 `{}`",
                    manifest_path.display(),
                    expected_hex.as_str()
                ),
            ));
        }

        let raw_str = std::str::from_utf8(&raw_bytes).map_err(|e| {
            PccElfError::new(
                "E_PCC_REPORT_INVALID_LEAF_MANIFEST",
                format!(
                    "pinned leaf manifest {} is not valid UTF-8: {e}",
                    manifest_path.display()
                ),
            )
        })?;
        let raw_val = parse_strict_json_object(raw_str).map_err(|e| match e {
            StrictJsonError::DuplicateKey(k) => PccElfError::new(
                "E_PCC_DUPLICATE_JSON_KEY",
                format!(
                    "pinned leaf manifest {} contains duplicate JSON object key `{k}`",
                    manifest_path.display()
                ),
            ),
            other => PccElfError::new(
                "E_PCC_REPORT_INVALID_LEAF_MANIFEST",
                format!(
                    "failed parsing pinned leaf manifest {}: {other}",
                    manifest_path.display()
                ),
            ),
        })?;
        validate_strict_json_object_rows(
            &raw_val,
            "entries",
            Some("export_blake3"),
            &format!("pinned leaf manifest {}", manifest_path.display()),
        )
        .map_err(|msg| PccElfError::new("E_PCC_REPORT_INVALID_LEAF_MANIFEST", msg))?;

        let file: PinnedLeafProvenanceManifestFile =
            serde_json::from_value(raw_val).map_err(|e| {
                PccElfError::new(
                    "E_PCC_REPORT_INVALID_LEAF_MANIFEST",
                    format!(
                        "failed deserializing pinned leaf manifest {}: {e}",
                        manifest_path.display()
                    ),
                )
            })?;
        if file.schema != PCC_LEAF_MANIFEST_SCHEMA {
            return Err(PccElfError::new(
                "E_PCC_REPORT_INVALID_LEAF_MANIFEST",
                format!(
                    "pinned leaf manifest {} has unsupported schema `{}` (expected `{PCC_LEAF_MANIFEST_SCHEMA}`)",
                    manifest_path.display(),
                    file.schema
                ),
            ));
        }
        let mut seen_leaves = BTreeSet::new();
        for entry in &file.entries {
            let _ = validate_leaf_provenance_entry(entry)?;
            if !seen_leaves.insert(entry.leaf_name.as_str()) {
                return Err(PccElfError::new(
                    "E_PCC_REPORT_INVALID_LEAF_MANIFEST",
                    format!(
                        "pinned leaf manifest {} contains duplicate leaf_name `{}`",
                        manifest_path.display(),
                        entry.leaf_name
                    ),
                ));
            }
            validate_non_placeholder_digest(&entry.stmt_blake3, "leaf_manifest.stmt_blake3")
                .map_err(|e| PccElfError::new("E_PCC_REPORT_INVALID_LEAF_MANIFEST", e.message))?;
            validate_non_placeholder_digest(
                &entry.semantics_blake3,
                "leaf_manifest.semantics_blake3",
            )
            .map_err(|e| PccElfError::new("E_PCC_REPORT_INVALID_LEAF_MANIFEST", e.message))?;
            if let Some(ref exp_b3) = entry.export_blake3 {
                validate_non_placeholder_digest(exp_b3, "leaf_manifest.export_blake3").map_err(
                    |e| PccElfError::new("E_PCC_REPORT_INVALID_LEAF_MANIFEST", e.message),
                )?;
            }
        }
        Ok(Self {
            entries: file.entries,
            manifest_blake3: actual_blake3,
        })
    }

    pub fn manifest_blake3(&self) -> &str {
        &self.manifest_blake3
    }

    pub fn entries(&self) -> &[PinnedLeafProvenanceEntry] {
        &self.entries
    }

    pub fn find_leaf(&self, leaf_name: &str) -> Option<&PinnedLeafProvenanceEntry> {
        self.entries.iter().find(|e| e.leaf_name == leaf_name)
    }
}

/// Optional CLI-supplied store and proof-manifest pins loaded by `PinnedLayoutAuthority::from_cli_pins`.
#[derive(Clone, Copy, Debug, Default)]
pub struct CliPinSpecs<'a> {
    pub callee_store: Option<&'a Path>,
    pub expected_callee_store_blake3: Option<&'a str>,
    pub store_world_callee_store: Option<&'a Path>,
    pub expected_store_world_callee_store_blake3: Option<&'a str>,
    pub builtin_sw_manifest: Option<&'a Path>,
    pub expected_builtin_sw_manifest_blake3: Option<&'a str>,
    pub mem_manifest: Option<&'a Path>,
    pub expected_mem_manifest_blake3: Option<&'a str>,
    pub scalar_manifest: Option<&'a Path>,
    pub expected_scalar_manifest_blake3: Option<&'a str>,
    pub leaf_manifest: Option<&'a Path>,
    pub expected_leaf_manifest_blake3: Option<&'a str>,
}

/// Compile-time-enforced authoritative layout and proof-manifest anchor for ALL 5 receipt schemas
/// (`Leaf`, `Linked`, `StoreWorld`, `Mem`, `Elf`; `R30 P1-F`, `R31 P1-1/P1-2`, `R32 P1-B/P1-C`,
/// `R33 P1-1/P1-2/P1-3`).
///
/// Guarantees that NO offline JSON receipt can EVER decide its own leaf-vs-composite status,
/// fabricate a step bound / proof scope / provenance tier / `stmt_blake3`, or widen either child
/// `body_subranges` OR outer `caller_len` into internal alignment padding:
/// - Compiled-in atomic leaves are anchored to `CalleeRegistry::with_builtin_proved_kernels()`
///   (and `VerifyLeafPccReceipt` to `LeafKernel` canonical bytes/SSA/statement),
/// - EVERY non-builtin `VerifyLinkedPccReceipt` (both 0-callee AND composite) MUST be anchored by
///   a hash-pinned `PinnedCalleeStore` with authenticated `(stmt_blake3, semantics_blake3)`,
/// - EVERY `VerifyStoreWorldPccReceipt` (both `ssa:*` AND built-in `wire_echo_be`/`kv_wire_tx`,
///   both 0-callee AND composite) MUST be anchored by a hash-pinned `PinnedStoreWorldCalleeStore`
///   with exact `(program, stmt_blake3)` commitment,
/// - EVERY `VerifyMemPccReceipt` (`PCC_MEM_PROOF_SCHEMA` / `V3`) MUST be anchored by a
///   hash-pinned `PinnedMemProofManifest` with parsed AST `has_loop` scope enforcement,
///   consumer-recomputed Lean `stmt_blake3`, and pinned independent-kernel provenance/export pin,
/// - EVERY `VerifyElfPccReceipt` (`PCC_PROOF_SCHEMA`) MUST be anchored by a hash-pinned
///   `PinnedScalarElfProofManifest` with recomputed `noble-pcc-ssa/v1` digest and producer
///   `compute_proof_cache_key`.
#[derive(Clone, Debug)]
pub struct PinnedLayoutAuthority {
    builtin_registry: CalleeRegistry,
    callee_store: Option<PinnedCalleeStore>,
    store_world_callee_store: Option<PinnedStoreWorldCalleeStore>,
    pinned_builtin_sw_manifest: Option<PinnedBuiltinStoreWorldManifest>,
    pinned_mem_manifest: Option<PinnedMemProofManifest>,
    pinned_scalar_manifest: Option<PinnedScalarElfProofManifest>,
    pinned_leaf_manifest: Option<PinnedLeafProvenanceManifest>,
}

impl PinnedLayoutAuthority {
    /// Construct an authority containing ONLY compiled-in atomic leaves (zero external stores or
    /// manifests).
    pub fn builtins_only() -> Self {
        Self {
            builtin_registry: CalleeRegistry::with_builtin_proved_kernels(),
            callee_store: None,
            store_world_callee_store: None,
            pinned_builtin_sw_manifest: None,
            pinned_mem_manifest: None,
            pinned_scalar_manifest: None,
            pinned_leaf_manifest: None,
        }
    }

    /// Construct an authority from already-authenticated hash-pinned callee stores.
    pub fn new(
        callee_store: Option<PinnedCalleeStore>,
        store_world_callee_store: Option<PinnedStoreWorldCalleeStore>,
    ) -> Self {
        Self {
            builtin_registry: CalleeRegistry::with_builtin_proved_kernels(),
            callee_store,
            store_world_callee_store,
            pinned_builtin_sw_manifest: None,
            pinned_mem_manifest: None,
            pinned_scalar_manifest: None,
            pinned_leaf_manifest: None,
        }
    }

    /// Attach an already-authenticated hash-pinned `PinnedBuiltinStoreWorldManifest` (`R34 P1-A`).
    pub fn with_builtin_sw_manifest(
        mut self,
        manifest: Option<PinnedBuiltinStoreWorldManifest>,
    ) -> Self {
        self.pinned_builtin_sw_manifest = manifest;
        self
    }

    /// Attach an already-authenticated hash-pinned `PinnedMemProofManifest`.
    pub fn with_mem_manifest(mut self, manifest: Option<PinnedMemProofManifest>) -> Self {
        self.pinned_mem_manifest = manifest;
        self
    }

    /// Attach an already-authenticated hash-pinned `PinnedScalarElfProofManifest` (`R33 P1-1`).
    pub fn with_scalar_manifest(mut self, manifest: Option<PinnedScalarElfProofManifest>) -> Self {
        self.pinned_scalar_manifest = manifest;
        self
    }

    /// Attach an already-authenticated hash-pinned `PinnedLeafProvenanceManifest` (`R35 P1-2`).
    pub fn with_leaf_manifest(mut self, manifest: Option<PinnedLeafProvenanceManifest>) -> Self {
        self.pinned_leaf_manifest = manifest;
        self
    }

    /// Load and authenticate optional CLI-supplied callee stores and proof manifests, failing
    /// closed with `E_PCC_REPORT_UNPINNED_STORE` whenever a path is provided without its expected
    /// BLAKE3 pin or vice versa.
    pub fn from_cli_pins(pins: &CliPinSpecs<'_>) -> Result<Self, PccElfError> {
        let CliPinSpecs {
            callee_store,
            expected_callee_store_blake3,
            store_world_callee_store,
            expected_store_world_callee_store_blake3,
            builtin_sw_manifest,
            expected_builtin_sw_manifest_blake3,
            mem_manifest,
            expected_mem_manifest_blake3,
            scalar_manifest,
            expected_scalar_manifest_blake3,
            leaf_manifest,
            expected_leaf_manifest_blake3,
        } = *pins;
        let pinned_linked = match (callee_store, expected_callee_store_blake3) {
            (Some(path), Some(pin)) => Some(PinnedCalleeStore::load_pinned(path, pin)?),
            (None, None) => None,
            (Some(path), None) => {
                return Err(PccElfError::new(
                    "E_PCC_REPORT_UNPINNED_STORE",
                    format!(
                        "--callee-store {} requires --expected-callee-store-blake3 <64-HEX>",
                        path.display()
                    ),
                ));
            }
            (None, Some(_)) => {
                return Err(PccElfError::new(
                    "E_PCC_REPORT_UNPINNED_STORE",
                    "--expected-callee-store-blake3 requires --callee-store <PATH>",
                ));
            }
        };
        let pinned_sw = match (
            store_world_callee_store,
            expected_store_world_callee_store_blake3,
        ) {
            (Some(path), Some(pin)) => Some(PinnedStoreWorldCalleeStore::load_pinned(path, pin)?),
            (None, None) => None,
            (Some(path), None) => {
                return Err(PccElfError::new(
                    "E_PCC_REPORT_UNPINNED_STORE",
                    format!(
                        "--store-world-callee-store {} requires --expected-store-world-callee-store-blake3 <64-HEX>",
                        path.display()
                    ),
                ));
            }
            (None, Some(_)) => {
                return Err(PccElfError::new(
                    "E_PCC_REPORT_UNPINNED_STORE",
                    "--expected-store-world-callee-store-blake3 requires --store-world-callee-store <PATH>",
                ));
            }
        };
        let pinned_builtin_sw = match (builtin_sw_manifest, expected_builtin_sw_manifest_blake3) {
            (Some(path), Some(pin)) => {
                Some(PinnedBuiltinStoreWorldManifest::load_pinned(path, pin)?)
            }
            (None, None) => None,
            (Some(path), None) => {
                return Err(PccElfError::new(
                    "E_PCC_REPORT_UNPINNED_STORE",
                    format!(
                        "--builtin-sw-manifest {} requires --expected-builtin-sw-manifest-blake3 <64-HEX>",
                        path.display()
                    ),
                ));
            }
            (None, Some(_)) => {
                return Err(PccElfError::new(
                    "E_PCC_REPORT_UNPINNED_STORE",
                    "--expected-builtin-sw-manifest-blake3 requires --builtin-sw-manifest <PATH>",
                ));
            }
        };
        let pinned_mem = match (mem_manifest, expected_mem_manifest_blake3) {
            (Some(path), Some(pin)) => Some(PinnedMemProofManifest::load_pinned(path, pin)?),
            (None, None) => None,
            (Some(path), None) => {
                return Err(PccElfError::new(
                    "E_PCC_REPORT_UNPINNED_STORE",
                    format!(
                        "--mem-manifest {} requires --expected-mem-manifest-blake3 <64-HEX>",
                        path.display()
                    ),
                ));
            }
            (None, Some(_)) => {
                return Err(PccElfError::new(
                    "E_PCC_REPORT_UNPINNED_STORE",
                    "--expected-mem-manifest-blake3 requires --mem-manifest <PATH>",
                ));
            }
        };
        let pinned_scalar = match (scalar_manifest, expected_scalar_manifest_blake3) {
            (Some(path), Some(pin)) => {
                Some(PinnedScalarElfProofManifest::load_pinned(path, pin)?)
            }
            (None, None) => None,
            (Some(path), None) => {
                return Err(PccElfError::new(
                    "E_PCC_REPORT_UNPINNED_STORE",
                    format!(
                        "--scalar-manifest {} requires --expected-scalar-manifest-blake3 <64-HEX>",
                        path.display()
                    ),
                ));
            }
            (None, Some(_)) => {
                return Err(PccElfError::new(
                    "E_PCC_REPORT_UNPINNED_STORE",
                    "--expected-scalar-manifest-blake3 requires --scalar-manifest <PATH>",
                ));
            }
        };
        let pinned_leaf = match (leaf_manifest, expected_leaf_manifest_blake3) {
            (Some(path), Some(pin)) => {
                Some(PinnedLeafProvenanceManifest::load_pinned(path, pin)?)
            }
            (None, None) => None,
            (Some(path), None) => {
                return Err(PccElfError::new(
                    "E_PCC_REPORT_UNPINNED_STORE",
                    format!(
                        "--leaf-manifest {} requires --expected-leaf-manifest-blake3 <64-HEX>",
                        path.display()
                    ),
                ));
            }
            (None, Some(_)) => {
                return Err(PccElfError::new(
                    "E_PCC_REPORT_UNPINNED_STORE",
                    "--expected-leaf-manifest-blake3 requires --leaf-manifest <PATH>",
                ));
            }
        };
        Ok(Self::new(pinned_linked, pinned_sw)
            .with_builtin_sw_manifest(pinned_builtin_sw)
            .with_mem_manifest(pinned_mem)
            .with_scalar_manifest(pinned_scalar)
            .with_leaf_manifest(pinned_leaf))
    }

    pub fn callee_store(&self) -> Option<&PinnedCalleeStore> {
        self.callee_store.as_ref()
    }

    pub fn store_world_callee_store(&self) -> Option<&PinnedStoreWorldCalleeStore> {
        self.store_world_callee_store.as_ref()
    }

    pub fn pinned_builtin_sw_manifest(&self) -> Option<&PinnedBuiltinStoreWorldManifest> {
        self.pinned_builtin_sw_manifest.as_ref()
    }

    pub fn pinned_mem_manifest(&self) -> Option<&PinnedMemProofManifest> {
        self.pinned_mem_manifest.as_ref()
    }

    pub fn pinned_scalar_manifest(&self) -> Option<&PinnedScalarElfProofManifest> {
        self.pinned_scalar_manifest.as_ref()
    }

    pub fn pinned_leaf_manifest(&self) -> Option<&PinnedLeafProvenanceManifest> {
        self.pinned_leaf_manifest.as_ref()
    }
}

#[derive(Clone, Debug)]
struct RawPhdr {
    p_type: u32,
    p_flags: u32,
    p_offset: u64,
    p_vaddr: u64,
    p_paddr: u64,
    p_filesz: u64,
    p_memsz: u64,
    p_align: u64,
}

/// Parsed loader-view summary of an ELF64 executable or shared object (zero section-header trust).
///
/// Fields are `pub(crate)` (`R34 P2-6`) so external callers cannot forge or mutate a
/// `LoaderViewElf` outside `noble-pcc`; only `parse_elf64_loader_view` constructs it.
#[derive(Clone, Debug)]
pub struct LoaderViewElf {
    pub(crate) image_id: String,
    pub(crate) total_exec_bytes: u64,
    pub(crate) exec_segments: Vec<ExecSegmentRange>,
}

fn read_u16_le(bytes: &[u8], off: usize) -> Option<u16> {
    let slice: [u8; 2] = bytes.get(off..off.checked_add(2)?)?.try_into().ok()?;
    Some(u16::from_le_bytes(slice))
}

fn read_u32_le(bytes: &[u8], off: usize) -> Option<u32> {
    let slice: [u8; 4] = bytes.get(off..off.checked_add(4)?)?.try_into().ok()?;
    Some(u32::from_le_bytes(slice))
}

fn read_u64_le(bytes: &[u8], off: usize) -> Option<u64> {
    let slice: [u8; 8] = bytes.get(off..off.checked_add(8)?)?.try_into().ok()?;
    Some(u64::from_le_bytes(slice))
}

/// Parse an ELF64 image strictly from its ELF header and Program Header Table (NEVER reading
/// section headers or `.text`!).
///
/// Enforces fail-closed:
/// - ELF64 little-endian `EM_X86_64`, `ET_EXEC` or `ET_DYN`
/// - Zero W+X `PT_LOAD` segments (`E_PCC_WX_SEGMENT`)
/// - Zero empty (`p_memsz == 0`) `PT_LOAD` segments (`E_PCC_ELF_EMPTY_PT_LOAD`)
/// - Zero overlapping `PT_LOAD` segments (`E_PCC_OVERLAPPING_PT_LOAD`)
/// - Zero executable `PT_GNU_STACK` (`E_PCC_EXEC_STACK_FORBIDDEN`)
/// - All `PT_LOAD` `p_filesz <= p_memsz` and file slices in bounds
pub fn parse_elf64_loader_view(bytes: &[u8]) -> Result<LoaderViewElf, PccElfError> {
    if bytes.len() < ELF64_EHDR_SIZE {
        return Err(PccElfError::new(
            "E_PCC_NOT_ELF64",
            format!("file too small ({} bytes) to be an ELF64 image", bytes.len()),
        ));
    }
    if bytes[0..4] != ELF_MAGIC {
        return Err(PccElfError::new("E_PCC_NOT_ELF64", "missing ELF magic bytes"));
    }
    if bytes[4] != ELFCLASS64 {
        return Err(PccElfError::new(
            "E_PCC_NOT_ELF64",
            format!("unsupported ELF class {} (expected ELFCLASS64=2)", bytes[4]),
        ));
    }
    if bytes[5] != ELFDATA2LSB {
        return Err(PccElfError::new(
            "E_PCC_NOT_ELF64",
            format!("unsupported ELF endianness {} (expected ELFDATA2LSB=1)", bytes[5]),
        ));
    }
    if bytes[6] != EV_CURRENT {
        return Err(PccElfError::new(
            "E_PCC_NOT_ELF64",
            format!("unsupported ELF ident version {} (expected 1)", bytes[6]),
        ));
    }

    let e_type = read_u16_le(bytes, 16)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated e_type"))?;
    let e_machine = read_u16_le(bytes, 18)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated e_machine"))?;
    let e_version = read_u32_le(bytes, 20)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated e_version"))?;
    let e_entry = read_u64_le(bytes, 24)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated e_entry"))?;
    let e_phoff = read_u64_le(bytes, 32)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated e_phoff"))?;
    let e_flags = read_u32_le(bytes, 48)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated e_flags"))?;
    let e_ehsize = read_u16_le(bytes, 52)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated e_ehsize"))?;
    let e_phentsize = read_u16_le(bytes, 54)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated e_phentsize"))?;
    let e_phnum = read_u16_le(bytes, 56)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated e_phnum"))?;

    if e_version != u32::from(EV_CURRENT) {
        return Err(PccElfError::new(
            "E_PCC_ELF_BAD_VERSION",
            format!("unsupported ELF e_version {e_version} (expected EV_CURRENT=1)"),
        ));
    }
    if e_machine != EM_X86_64 {
        return Err(PccElfError::new(
            "E_PCC_UNSUPPORTED_ARCH",
            format!("unsupported ELF machine {e_machine} (expected EM_X86_64={EM_X86_64})"),
        ));
    }
    if !matches!(e_type, ET_EXEC | ET_DYN) {
        return Err(PccElfError::new(
            "E_PCC_UNSUPPORTED_ELF_TYPE",
            format!("unsupported ELF e_type {e_type} (expected ET_EXEC=2 or ET_DYN=3)"),
        ));
    }
    if usize::from(e_ehsize) < ELF64_EHDR_SIZE {
        return Err(PccElfError::new(
            "E_PCC_NOT_ELF64",
            format!("invalid e_ehsize {e_ehsize} (expected >= {ELF64_EHDR_SIZE})"),
        ));
    }
    if e_phoff == 0 || e_phnum == 0 {
        return Err(PccElfError::new(
            "E_PCC_LOADER_VIEW_MISMATCH",
            "ELF64 image has no Program Header Table (e_phoff == 0 or e_phnum == 0)",
        ));
    }
    if e_phnum == PN_XNUM {
        return Err(PccElfError::new(
            "E_PCC_LOADER_VIEW_MISMATCH",
            "extended PN_XNUM program header count is unsupported in loader-view mode (requires section header 0)",
        ));
    }
    let phentsize = usize::from(e_phentsize);
    if phentsize != ELF64_PHDR_SIZE {
        return Err(PccElfError::new(
            "E_PCC_ELF_BAD_PHENTSIZE",
            format!("invalid e_phentsize {phentsize} (expected exact {ELF64_PHDR_SIZE})"),
        ));
    }
    let phoff = usize::try_from(e_phoff)
        .map_err(|_| PccElfError::new("E_PCC_NOT_ELF64", "e_phoff overflows usize"))?;
    let phnum = usize::from(e_phnum);
    let ph_table_bytes = phnum
        .checked_mul(phentsize)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "program header table size overflow"))?;
    let ph_table_end = phoff
        .checked_add(ph_table_bytes)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "program header table end overflow"))?;
    if ph_table_end > bytes.len() {
        return Err(PccElfError::new(
            "E_PCC_NOT_ELF64",
            format!(
                "program header table exceeds file bounds ({ph_table_end} > {})",
                bytes.len()
            ),
        ));
    }

    let mut phdrs = Vec::with_capacity(phnum);
    for i in 0..phnum {
        let base = phoff + i * phentsize;
        let p_type = read_u32_le(bytes, base)
            .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated p_type"))?;
        let p_flags = read_u32_le(bytes, base + 4)
            .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated p_flags"))?;
        let p_offset = read_u64_le(bytes, base + 8)
            .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated p_offset"))?;
        let p_vaddr = read_u64_le(bytes, base + 16)
            .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated p_vaddr"))?;
        let p_paddr = read_u64_le(bytes, base + 24)
            .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated p_paddr"))?;
        let p_filesz = read_u64_le(bytes, base + 32)
            .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated p_filesz"))?;
        let p_memsz = read_u64_le(bytes, base + 40)
            .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated p_memsz"))?;
        let p_align = read_u64_le(bytes, base + 48)
            .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated p_align"))?;
        phdrs.push(RawPhdr {
            p_type,
            p_flags,
            p_offset,
            p_vaddr,
            p_paddr,
            p_filesz,
            p_memsz,
            p_align,
        });
    }

    // Validate PT_LOAD and PT_GNU_STACK invariants fail-closed.
    let mut load_vaddr_ranges: Vec<(u64, u64, usize)> = Vec::new();
    let mut exec_segments: Vec<ExecSegmentRange> = Vec::new();
    let mut load_count = 0usize;
    let mut total_mapped_filesz = 0u64;
    let max_hash_budget = (bytes.len() as u64)
        .saturating_mul(2)
        .min(MAX_ELF_LOADER_HASH_BYTES);

    for (idx, ph) in phdrs.iter().enumerate() {
        match ph.p_type {
            PT_LOAD => {
                load_count += 1;
                total_mapped_filesz =
                    total_mapped_filesz.checked_add(ph.p_filesz).ok_or_else(|| {
                        PccElfError::new(
                            "E_PCC_ELF_HASH_BUDGET_EXCEEDED",
                            format!(
                                "PT_LOAD segment {idx} cumulative p_filesz overflowed u64 hash budget"
                            ),
                        )
                    })?;
                if total_mapped_filesz > max_hash_budget {
                    return Err(PccElfError::new(
                        "E_PCC_ELF_HASH_BUDGET_EXCEEDED",
                        format!(
                            "cumulative PT_LOAD p_filesz ({total_mapped_filesz} B) exceeds loader hash budget ({max_hash_budget} B; file_size={} B, max={MAX_ELF_LOADER_HASH_BYTES} B)",
                            bytes.len()
                        ),
                    ));
                }
                if (ph.p_flags & (PF_W | PF_X)) == (PF_W | PF_X) {
                    return Err(PccElfError::new(
                        "E_PCC_WX_SEGMENT",
                        format!(
                            "PT_LOAD segment {idx} (vaddr=0x{:x}) has forbidden W+X flags (0x{:x})",
                            ph.p_vaddr, ph.p_flags
                        ),
                    ));
                }
                if ph.p_filesz > ph.p_memsz {
                    return Err(PccElfError::new(
                        "E_PCC_LOADER_VIEW_MISMATCH",
                        format!(
                            "PT_LOAD segment {idx} has p_filesz ({}) > p_memsz ({})",
                            ph.p_filesz, ph.p_memsz
                        ),
                    ));
                }
                if ph.p_memsz == 0 {
                    return Err(PccElfError::new(
                        "E_PCC_ELF_EMPTY_PT_LOAD",
                        format!(
                            "PT_LOAD segment {idx} (vaddr=0x{:x}, offset=0x{:x}) has forbidden zero p_memsz",
                            ph.p_vaddr, ph.p_offset
                        ),
                    ));
                }
                let seg_mem_end = ph.p_vaddr.checked_add(ph.p_memsz).ok_or_else(|| {
                    PccElfError::new(
                        "E_PCC_LOADER_VIEW_MISMATCH",
                        format!("PT_LOAD segment {idx} vaddr+memsz overflow"),
                    )
                })?;
                let file_off = usize::try_from(ph.p_offset).map_err(|_| {
                    PccElfError::new("E_PCC_NOT_ELF64", "PT_LOAD p_offset overflows usize")
                })?;
                let file_sz = usize::try_from(ph.p_filesz).map_err(|_| {
                    PccElfError::new("E_PCC_NOT_ELF64", "PT_LOAD p_filesz overflows usize")
                })?;
                let file_end = file_off.checked_add(file_sz).ok_or_else(|| {
                    PccElfError::new("E_PCC_NOT_ELF64", "PT_LOAD file range overflow")
                })?;
                if file_end > bytes.len() {
                    return Err(PccElfError::new(
                        "E_PCC_NOT_ELF64",
                        format!(
                            "PT_LOAD segment {idx} file range [0x{file_off:x}, 0x{file_end:x}) exceeds file size {}",
                            bytes.len()
                        ),
                    ));
                }

                load_vaddr_ranges.push((ph.p_vaddr, seg_mem_end, idx));

                // Omit zero-file-size PF_X segments from `exec_segments` (while retaining them in
                // `load_vaddr_ranges` above for overlap enforcement) so `parse_elf64_loader_view`
                // never emits a segment that `validate_coverage_report_invariants` rejects (R26 P2 #1).
                if (ph.p_flags & PF_X) != 0 && ph.p_filesz > 0 {
                    exec_segments.push(ExecSegmentRange {
                        p_vaddr: ph.p_vaddr,
                        p_offset: ph.p_offset,
                        p_filesz: ph.p_filesz,
                        p_memsz: ph.p_memsz,
                        p_flags: ph.p_flags,
                    });
                }
            }
            PT_GNU_STACK if (ph.p_flags & PF_X) != 0 => {
                return Err(PccElfError::new(
                    "E_PCC_EXEC_STACK_FORBIDDEN",
                    format!(
                        "PT_GNU_STACK segment {idx} has forbidden executable stack flag PF_X (flags=0x{:x})",
                        ph.p_flags
                    ),
                ));
            }
            _ => {}
        }
    }

    if load_count == 0 {
        return Err(PccElfError::new(
            "E_PCC_LOADER_VIEW_MISMATCH",
            "ELF64 image contains zero PT_LOAD segments",
        ));
    }

    // Reject ANY overlapping PT_LOAD virtual-address ranges in O(n log n) time (R25 P2 #2).
    load_vaddr_ranges.sort_unstable_by_key(|&(start, end, idx)| (start, end, idx));
    for win in load_vaddr_ranges.windows(2) {
        let (prev_start, prev_end, prev_idx) = win[0];
        let (cur_start, cur_end, cur_idx) = win[1];
        if prev_end > cur_start {
            return Err(PccElfError::new(
                "E_PCC_OVERLAPPING_PT_LOAD",
                format!(
                    "PT_LOAD segment {cur_idx} [0x{cur_start:x}, 0x{cur_end:x}) overlaps PT_LOAD segment {prev_idx} [0x{prev_start:x}, 0x{prev_end:x})"
                ),
            ));
        }
    }

    exec_segments.sort_by_key(|s| (s.p_vaddr, s.p_offset));
    let mut total_exec_bytes = 0u64;
    for seg in &exec_segments {
        total_exec_bytes = total_exec_bytes.checked_add(seg.p_filesz).ok_or_else(|| {
            PccElfError::new(
                "E_PCC_LOADER_VIEW_MISMATCH",
                "total executable PF_X byte count overflow",
            )
        })?;
    }

    // Compute canonical `image_id` = domain-separated streaming BLAKE3 over:
    //   1. Consumed ELF64 header fields (excluding e_shoff/e_shentsize/e_shnum/e_shstrndx)
    //   2. PT_LOAD & PT_NOTE program header entries
    //   3. PT_LOAD file bytes
    // Streamed directly into `blake3::Hasher` with ZERO concatenated `Vec<u8>` allocation
    // (R24 P1 #4), producing bit-for-bit identical digests to `blake3_domain(PCC_IMAGE_ID_DOMAIN, ...)`.
    // Appending a non-alloc trailer or mutating section headers does NOT change `image_id`!
    let mut hasher = blake3::Hasher::new();
    hasher.update(PCC_IMAGE_ID_DOMAIN.as_bytes());
    hasher.update(b"\0");
    hasher.update(&bytes[0..16]); // e_ident
    hasher.update(&e_type.to_le_bytes());
    hasher.update(&e_machine.to_le_bytes());
    hasher.update(&e_version.to_le_bytes());
    hasher.update(&e_entry.to_le_bytes());
    hasher.update(&e_flags.to_le_bytes());
    hasher.update(&e_ehsize.to_le_bytes());
    hasher.update(&e_phentsize.to_le_bytes());

    let load_and_note_count = phdrs
        .iter()
        .filter(|ph| matches!(ph.p_type, PT_LOAD | PT_NOTE))
        .count() as u64;
    hasher.update(&load_and_note_count.to_le_bytes());
    for ph in phdrs
        .iter()
        .filter(|ph| matches!(ph.p_type, PT_LOAD | PT_NOTE))
    {
        hasher.update(&ph.p_type.to_le_bytes());
        hasher.update(&ph.p_flags.to_le_bytes());
        hasher.update(&ph.p_offset.to_le_bytes());
        hasher.update(&ph.p_vaddr.to_le_bytes());
        hasher.update(&ph.p_paddr.to_le_bytes());
        hasher.update(&ph.p_filesz.to_le_bytes());
        hasher.update(&ph.p_memsz.to_le_bytes());
        hasher.update(&ph.p_align.to_le_bytes());
    }

    hasher.update(&(load_count as u64).to_le_bytes());
    for ph in phdrs.iter().filter(|ph| ph.p_type == PT_LOAD) {
        let off = ph.p_offset as usize;
        let end = off + (ph.p_filesz as usize);
        hasher.update(&ph.p_vaddr.to_le_bytes());
        hasher.update(&ph.p_filesz.to_le_bytes());
        hasher.update(&bytes[off..end]);
    }

    let image_id = hasher.finalize().to_hex().to_string();

    Ok(LoaderViewElf {
        image_id,
        total_exec_bytes,
        exec_segments,
    })
}

/// Compute canonical domain-separated `contract_hash` from receipt cryptographic anchors.
pub fn compute_contract_hash(
    ssa_blake3: &str,
    stmt_or_key: &str,
    semantics_blake3: &str,
) -> String {
    let mut buf = Vec::with_capacity(ssa_blake3.len() + stmt_or_key.len() + semantics_blake3.len() + 3);
    buf.extend_from_slice(ssa_blake3.as_bytes());
    buf.push(0);
    buf.extend_from_slice(stmt_or_key.as_bytes());
    buf.push(0);
    buf.extend_from_slice(semantics_blake3.as_bytes());
    blake3_domain(PCC_CONTRACT_HASH_DOMAIN, &buf)
}

/// Compute the exact deduplicated set union of half-open `[vaddr_start, vaddr_end)` ranges.
///
/// Merges overlapping and adjacent intervals via Verus-verified
/// `noble_pcc_core::interval_math::merge_sorted_intervals_in_place` so aliased/overlapping
/// symbols can NEVER be double-counted or subtracted twice.
pub fn merge_vaddr_ranges(ranges: &[VaddrRange]) -> Vec<VaddrRange> {
    let mut intervals: Vec<HalfOpenInterval> = ranges
        .iter()
        .filter(|r| r.vaddr_start < r.vaddr_end)
        .map(|r| HalfOpenInterval {
            lo: r.vaddr_start,
            hi: r.vaddr_end,
        })
        .collect();
    intervals.sort_by_key(|iv| (iv.lo, iv.hi));

    let out_len = core_merge_sorted_intervals_in_place(&mut intervals).unwrap_or_default();
    intervals[..out_len]
        .iter()
        .map(|iv| VaddrRange {
            vaddr_start: iv.lo,
            vaddr_end: iv.hi,
        })
        .collect()
}

/// Exact set difference `a \ b` of two sorted, merged `VaddrRange` sets.
pub fn diff_vaddr_ranges(a: &[VaddrRange], b: &[VaddrRange]) -> Vec<VaddrRange> {
    let a_merged = merge_vaddr_ranges(a);
    let b_merged = merge_vaddr_ranges(b);
    let mut out = Vec::new();
    let mut bi = 0usize;

    for seg in a_merged {
        let mut cur = seg.vaddr_start;
        while bi < b_merged.len() && b_merged[bi].vaddr_end <= cur {
            bi += 1;
        }
        let mut j = bi;
        while j < b_merged.len() && b_merged[j].vaddr_start < seg.vaddr_end {
            let cut = b_merged[j];
            if cut.vaddr_start > cur {
                out.push(VaddrRange {
                    vaddr_start: cur,
                    vaddr_end: cut.vaddr_start.min(seg.vaddr_end),
                });
            }
            cur = cur.max(cut.vaddr_end);
            if cur >= seg.vaddr_end {
                break;
            }
            j += 1;
        }
        if cur < seg.vaddr_end {
            out.push(VaddrRange {
                vaddr_start: cur,
                vaddr_end: seg.vaddr_end,
            });
        }
    }
    out
}

fn slice_exec_vaddr_bytes<'a>(
    elf_bytes: &'a [u8],
    exec_segments: &[ExecSegmentRange],
    vaddr_start: u64,
    vaddr_end: u64,
) -> Result<&'a [u8], PccElfError> {
    if vaddr_start >= vaddr_end {
        return Err(PccElfError::new(
            "E_PCC_INVALID_VERIFIED_RANGE",
            format!(
                "invalid verified range [0x{vaddr_start:x}, 0x{vaddr_end:x}): start >= end"
            ),
        ));
    }
    for seg in exec_segments {
        let seg_end = seg.p_vaddr.saturating_add(seg.p_filesz);
        if vaddr_start >= seg.p_vaddr && vaddr_end <= seg_end {
            let rel = vaddr_start - seg.p_vaddr;
            let len = vaddr_end - vaddr_start;
            let off = usize::try_from(seg.p_offset.checked_add(rel).ok_or_else(|| {
                PccElfError::new("E_PCC_RANGE_OUTSIDE_PF_X", "file offset overflow")
            })?)
            .map_err(|_| PccElfError::new("E_PCC_RANGE_OUTSIDE_PF_X", "file offset overflows usize"))?;
            let len_u = usize::try_from(len)
                .map_err(|_| PccElfError::new("E_PCC_RANGE_OUTSIDE_PF_X", "range len overflows usize"))?;
            let end = off
                .checked_add(len_u)
                .ok_or_else(|| PccElfError::new("E_PCC_RANGE_OUTSIDE_PF_X", "file slice end overflow"))?;
            return elf_bytes.get(off..end).ok_or_else(|| {
                PccElfError::new(
                    "E_PCC_RANGE_OUTSIDE_PF_X",
                    format!("verified range file slice [0x{off:x}, 0x{end:x}) exceeds ELF length"),
                )
            });
        }
    }
    Err(PccElfError::new(
        "E_PCC_RANGE_OUTSIDE_PF_X",
        format!(
            "verified range [0x{vaddr_start:x}, 0x{vaddr_end:x}) does not lie strictly inside any PF_X PT_LOAD segment"
        ),
    ))
}

fn map_file_offset_to_exec_vaddr(
    exec_segments: &[ExecSegmentRange],
    file_offset: u64,
    byte_len: u64,
) -> Result<VaddrRange, PccElfError> {
    if byte_len == 0 {
        return Err(PccElfError::new(
            "E_PCC_INVALID_VERIFIED_RANGE",
            "verified receipt has zero-length machine code",
        ));
    }
    let file_end = file_offset.checked_add(byte_len).ok_or_else(|| {
        PccElfError::new("E_PCC_RANGE_OUTSIDE_PF_X", "receipt file offset + len overflow")
    })?;
    for seg in exec_segments {
        let seg_file_end = seg.p_offset.saturating_add(seg.p_filesz);
        if file_offset >= seg.p_offset && file_end <= seg_file_end {
            let rel = file_offset - seg.p_offset;
            let vaddr_start = seg.p_vaddr.checked_add(rel).ok_or_else(|| {
                PccElfError::new("E_PCC_RANGE_OUTSIDE_PF_X", "vaddr computation overflow")
            })?;
            let vaddr_end = vaddr_start.checked_add(byte_len).ok_or_else(|| {
                PccElfError::new("E_PCC_RANGE_OUTSIDE_PF_X", "vaddr end overflow")
            })?;
            return Ok(VaddrRange {
                vaddr_start,
                vaddr_end,
            });
        }
    }
    Err(PccElfError::new(
        "E_PCC_RANGE_OUTSIDE_PF_X",
        format!(
            "receipt file range [0x{file_offset:x}, 0x{file_end:x}) does not map into any PF_X PT_LOAD segment"
        ),
    ))
}

fn locate_unique_bytes_in_exec_segments(
    elf_bytes: &[u8],
    exec_segments: &[ExecSegmentRange],
    needle: &[u8],
) -> Result<VaddrRange, PccElfError> {
    if needle.is_empty() {
        return Err(PccElfError::new(
            "E_PCC_INVALID_VERIFIED_RANGE",
            "verified receipt machine bytes are empty",
        ));
    }
    // Linear-time KMP (`O(n + m)`) with `O(1)` match storage (R26 P2 #3): build LPS table once,
    // abort immediately on the 2nd match with `E_PCC_AMBIGUOUS_RECEIPT_VADDR`, and advance via
    // `lps[j - 1]` on match so overlapping occurrences (e.g. `[0x90, 0x90]` in `[0x90, 0x90, 0x90]`)
    // are also caught immediately.
    let mut lps = vec![0usize; needle.len()];
    let mut prefix_len = 0usize;
    let mut pat_idx = 1usize;
    while pat_idx < needle.len() {
        if needle[pat_idx] == needle[prefix_len] {
            prefix_len += 1;
            lps[pat_idx] = prefix_len;
            pat_idx += 1;
        } else if prefix_len != 0 {
            prefix_len = lps[prefix_len - 1];
        } else {
            lps[pat_idx] = 0;
            pat_idx += 1;
        }
    }

    let mut first_match: Option<VaddrRange> = None;
    for seg in exec_segments {
        let off = usize::try_from(seg.p_offset).map_err(|_| {
            PccElfError::new(
                "E_PCC_LOADER_VIEW_BOUNDS",
                format!(
                    "exec segment p_offset (0x{:x}) overflows usize",
                    seg.p_offset
                ),
            )
        })?;
        let len = usize::try_from(seg.p_filesz).map_err(|_| {
            PccElfError::new(
                "E_PCC_LOADER_VIEW_BOUNDS",
                format!(
                    "exec segment p_filesz (0x{:x}) overflows usize",
                    seg.p_filesz
                ),
            )
        })?;
        let end = off.checked_add(len).ok_or_else(|| {
            PccElfError::new(
                "E_PCC_LOADER_VIEW_BOUNDS",
                format!("exec segment file range [0x{off:x} + 0x{len:x}) overflows usize"),
            )
        })?;
        let seg_bytes = elf_bytes.get(off..end).ok_or_else(|| {
            PccElfError::new(
                "E_PCC_LOADER_VIEW_BOUNDS",
                format!(
                    "exec segment file range [0x{off:x}, 0x{end:x}) exceeds ELF buffer length ({} B); stale or mismatched LoaderViewElf",
                    elf_bytes.len()
                ),
            )
        })?;
        if needle.len() > seg_bytes.len() {
            continue;
        }
        let mut matched = 0usize;
        for (idx, &byte) in seg_bytes.iter().enumerate() {
            while matched > 0 && byte != needle[matched] {
                matched = lps[matched - 1];
            }
            if byte == needle[matched] {
                matched += 1;
                if matched == needle.len() {
                    let pos = idx + 1 - needle.len();
                    let vaddr_start = seg.p_vaddr.checked_add(pos as u64).ok_or_else(|| {
                        PccElfError::new(
                            "E_PCC_LOADER_VIEW_BOUNDS",
                            format!(
                                "matched vaddr_start overflow (p_vaddr=0x{:x}, pos=0x{pos:x})",
                                seg.p_vaddr
                            ),
                        )
                    })?;
                    let vaddr_end =
                        vaddr_start
                            .checked_add(needle.len() as u64)
                            .ok_or_else(|| {
                                PccElfError::new(
                                    "E_PCC_LOADER_VIEW_BOUNDS",
                                    format!(
                                        "matched vaddr_end overflow (vaddr_start=0x{vaddr_start:x}, len={})",
                                        needle.len()
                                    ),
                                )
                            })?;
                    let hit = VaddrRange {
                        vaddr_start,
                        vaddr_end,
                    };
                    if let Some(prev) = first_match {
                        return Err(PccElfError::new(
                            "E_PCC_AMBIGUOUS_RECEIPT_VADDR",
                            format!(
                                "receipt omits vaddr_start and its verified machine bytes appear multiple times in PF_X PT_LOAD (first at [0x{:x}, 0x{:x}), second at [0x{:x}, 0x{:x}))",
                                prev.vaddr_start, prev.vaddr_end, hit.vaddr_start, hit.vaddr_end
                            ),
                        ));
                    }
                    first_match = Some(hit);
                    matched = lps[matched - 1];
                }
            }
        }
    }
    first_match.ok_or_else(|| {
        PccElfError::new(
            "E_PCC_RECEIPT_BYTES_MISMATCH",
            "verified receipt machine bytes do not match any bytes in ELF PF_X PT_LOAD segments",
        )
    })
}

/// Validate that a cryptographic digest string is an exact 64-lowercase-hex digest with NO
/// leading/trailing whitespace and NOT an empty, malformed, or forged placeholder string
/// (`"0000..."`, `"bbbb..."`, `"abab..."`, `"deadbeef..."`).
pub fn validate_non_placeholder_digest(val: &str, field_name: &str) -> Result<(), PccElfError> {
    if val.len() != 64
        || !val
            .bytes()
            .all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
    {
        return Err(PccElfError::new(
            "E_PCC_PLACEHOLDER_DIGEST",
            format!(
                "receipt field `{field_name}` must be an exact 64-lowercase-hex cryptographic digest with no whitespace (got len={})",
                val.len()
            ),
        ));
    }
    let bytes = val.as_bytes();
    for period in [1usize, 2, 4, 8] {
        let pat = &bytes[..period];
        if bytes.chunks_exact(period).all(|c| c == pat) {
            return Err(PccElfError::new(
                "E_PCC_PLACEHOLDER_DIGEST",
                format!(
                    "receipt field `{field_name}` contains a forged/placeholder repeating hex digest `{}`",
                    &val[..16]
                ),
            ));
        }
    }
    Ok(())
}

fn validate_receipt_pure_axioms(axioms: &[String], fn_name: &str) -> Result<(), PccElfError> {
    for ax in axioms {
        if !matches!(ax.as_str(), "propext" | "Classical.choice" | "Quot.sound") {
            return Err(PccElfError::new(
                "E_PCC_FORBIDDEN_AXIOM",
                format!(
                    "receipt for `{fn_name}` declares forbidden axiom `{ax}`"
                ),
            ));
        }
    }
    Ok(())
}

fn is_pinned_linked_semantics(semantics_blake3: &str) -> bool {
    semantics_blake3 == PINNED_CALL_LINK_SEMANTICS_BLAKE3
}

fn is_pinned_store_world_semantics(semantics_blake3: &str) -> bool {
    semantics_blake3 == PINNED_STORE_WORLD_SEMANTICS_BLAKE3
}

fn is_pinned_mem_semantics_for_mode(proof_mode: ProofMode, semantics_blake3: &str) -> bool {
    match proof_mode {
        ProofMode::Bounded => semantics_blake3 == PINNED_BOUNDED_MEM_SEMANTICS_BLAKE3,
        ProofMode::Unbounded => ANCHORED_SOURCE_CLOSURE == Some(semantics_blake3),
        ProofMode::Avx2Unbounded => ANCHORED_AVX2_SOURCE_CLOSURE == Some(semantics_blake3),
        ProofMode::Avx512Unbounded => ANCHORED_AVX512_SOURCE_CLOSURE == Some(semantics_blake3),
        ProofMode::RespIndexAvx512 => semantics_blake3 == PINNED_RESP_INDEX_AVX512_SEMANTICS_BLAKE3,
    }
}

/// Consumer-derived expected binding for an untrusted v2 `release_receipt` attached to a
/// serialized leaf, linked, or StoreWorld verification receipt.
pub(crate) struct OwnedV2ReleaseReceiptCheck {
    pub(crate) untrusted: UntrustedReceipt,
    pub(crate) outer_release_receipt_blake3: Option<String>,
    pub(crate) outer_receipt_axioms: Vec<String>,
    pub(crate) expected_subject_kind: &'static str,
    pub(crate) expected_source_closure_blake3: &'static str,
    pub(crate) expected_artifact_blake3: [u8; 32],
    pub(crate) expected_claim_id: [u8; 32],
}

/// Parse an optional `"release_receipt"` JSON value strictly as `UntrustedReceipt`
/// (`#[serde(deny_unknown_fields)]`, zero `#[serde(default)]`).
///
/// Fails closed with `E_PCC_RELEASE_RECEIPT_MISSING` if `outer_release_receipt_blake3` is
/// present while the embedded `"release_receipt"` payload is absent or `null`.
pub(crate) fn parse_optional_untrusted_release_receipt(
    raw: Option<serde_json::Value>,
    outer_release_receipt_blake3: Option<&str>,
    receipt_kind: &str,
    fn_name: &str,
) -> Result<Option<UntrustedReceipt>, PccElfError> {
    match raw {
        None | Some(serde_json::Value::Null) => {
            if let Some(dangling) = outer_release_receipt_blake3 {
                return Err(PccElfError::new(
                    "E_PCC_RELEASE_RECEIPT_MISSING",
                    format!(
                        "{receipt_kind} receipt `{fn_name}` declares release_receipt_blake3 `{dangling}` without an embedded v2 release_receipt"
                    ),
                ));
            }
            Ok(None)
        }
        Some(val) => serde_json::from_value::<UntrustedReceipt>(val)
            .map(Some)
            .map_err(|e| {
                PccElfError::new(
                    "E_PCC_INVALID_RELEASE_RECEIPT",
                    format!(
                        "{receipt_kind} receipt `{fn_name}` carries malformed v2 release_receipt: {e}"
                    ),
                )
            }),
    }
}

/// Bind an untrusted v2 `release_receipt` to the consumer-derived `ApprovedSourceClosure` and
/// `Subject` identity (`expected_subject_kind`, `expected_source_closure_blake3`,
/// `expected_artifact_blake3`, `expected_claim_id`).
pub(crate) fn build_v2_release_receipt_check(
    untrusted: UntrustedReceipt,
    outer_release_receipt_blake3: Option<String>,
    outer_receipt_axioms: Vec<String>,
    approved_closure: ApprovedSourceClosure,
    subject: Subject,
) -> Result<OwnedV2ReleaseReceiptCheck, PccElfError> {
    let expected_source_closure_blake3 = approved_closure.pinned_source_closure_blake3();
    let source_closure_bytes =
        decode_hex_32(expected_source_closure_blake3, "source_closure_blake3")
            .map_err(PccElfError::from)?;
    let expected_subject_kind = subject.kind_tag();
    let expected_artifact_blake3 = subject.artifact_blake3();
    let expected_claim_id = subject.claim_id(&source_closure_bytes);
    Ok(OwnedV2ReleaseReceiptCheck {
        untrusted,
        outer_release_receipt_blake3,
        outer_receipt_axioms,
        expected_subject_kind,
        expected_source_closure_blake3,
        expected_artifact_blake3,
        expected_claim_id,
    })
}

/// Revalidate an untrusted v2 `release_receipt` via `UntrustedReceipt::revalidate_against`
/// against `ReleasePolicy::pinned_435()` and verify exact binding to the outer receipt's
/// `trust_model`, `subject_kind`, `source_closure_blake3`, `export_blake3`,
/// `release_receipt_blake3`, and `axioms` (both top-level and `independent_kernel_recheck`;
/// ZERO `..` wildcards!).
pub(crate) fn validate_v2_release_receipt_against_outer(
    receipt_kind: &str,
    fn_name: &str,
    outer_trust_model: &str,
    outer_export_blake3: &str,
    outer_ind_axioms: &[String],
    v2: &OwnedV2ReleaseReceiptCheck,
) -> Result<FormatValidatedUnreplayed, PccElfError> {
    let OwnedV2ReleaseReceiptCheck {
        ref untrusted,
        ref outer_release_receipt_blake3,
        ref outer_receipt_axioms,
        expected_subject_kind,
        expected_source_closure_blake3,
        expected_artifact_blake3,
        expected_claim_id,
    } = *v2;

    if outer_trust_model != RELEASE_TRUST_MODEL {
        return Err(PccElfError::new(
            "E_RELEASE_RECEIPT_TRUST_MODEL",
            format!(
                "{receipt_kind} receipt for `{fn_name}` attaches v2 release_receipt with non-release trust_model `{outer_trust_model}` (required `{RELEASE_TRUST_MODEL}`)"
            ),
        ));
    }

    let validated = untrusted
        .revalidate_against(
            &ReleasePolicy::pinned_435(),
            expected_artifact_blake3,
            expected_claim_id,
        )
        .map_err(PccElfError::from)?;

    if validated.subject_kind() != expected_subject_kind {
        return Err(PccElfError::new(
            "E_RELEASE_RECEIPT_SUBJECT_KIND",
            format!(
                "{receipt_kind} receipt for `{fn_name}` v2 release_receipt subject_kind `{}` disagrees with expected `{expected_subject_kind}`",
                validated.subject_kind()
            ),
        ));
    }
    if validated.source_closure_blake3() != expected_source_closure_blake3 {
        return Err(PccElfError::new(
            "E_RELEASE_RECEIPT_SOURCE_CLOSURE_MISMATCH",
            format!(
                "{receipt_kind} receipt for `{fn_name}` v2 release_receipt source_closure_blake3 `{}` disagrees with expected `{expected_source_closure_blake3}`",
                validated.source_closure_blake3()
            ),
        ));
    }
    if untrusted.export_blake3 != outer_export_blake3 {
        return Err(PccElfError::new(
            "E_PCC_RELEASE_RECEIPT_EXPORT_MISMATCH",
            format!(
                "{receipt_kind} receipt for `{fn_name}` v2 release_receipt export_blake3 `{}` disagrees with independent_kernel_recheck.export_blake3 `{outer_export_blake3}`",
                untrusted.export_blake3
            ),
        ));
    }
    if outer_release_receipt_blake3.as_deref() != Some(validated.receipt_blake3()) {
        return Err(PccElfError::new(
            "E_PCC_RELEASE_RECEIPT_DIGEST_MISMATCH",
            format!(
                "{receipt_kind} receipt for `{fn_name}` outer release_receipt_blake3 ({outer_release_receipt_blake3:?}) disagrees with validated v2 release_receipt `{}`",
                validated.receipt_blake3()
            ),
        ));
    }
    if untrusted.axioms.as_slice() != outer_ind_axioms
        || untrusted.axioms.as_slice() != outer_receipt_axioms.as_slice()
    {
        return Err(PccElfError::new(
            "E_PCC_RELEASE_RECEIPT_AXIOM_MISMATCH",
            format!(
                "{receipt_kind} receipt for `{fn_name}` v2 release_receipt axioms ({:?}) disagree with outer receipt ({outer_receipt_axioms:?}) / independent_kernel_recheck ({outer_ind_axioms:?})",
                untrusted.axioms
            ),
        ));
    }
    Ok(validated)
}

struct StrictProvenanceCheck<'a> {
    receipt_kind: &'a str,
    fn_name: &'a str,
    trust_model: &'a str,
    semantics_blake3: &'a str,
    semantics_pinned: bool,
    lean_binary_sha256: &'a str,
    ind_recheck: Option<IndRecheckFields<'a>>,
    v2_release_receipt: Option<&'a OwnedV2ReleaseReceiptCheck>,
    require_independent_kernel: bool,
}

struct IndRecheckFields<'a> {
    nanoda_passed: bool,
    leanchecker_paranoid_passed: bool,
    nanoda_declarations_checked: usize,
    nanoda_stack_size_bytes: u64,
    export_blake3: &'a str,
    leanexport_sha256: &'a str,
    nanoda_sha256: &'a str,
    leanchecker_paranoid_sha256: &'a str,
    axioms: &'a [String],
}

fn enforce_receipt_provenance(check: &StrictProvenanceCheck<'_>) -> Result<bool, PccElfError> {
    let StrictProvenanceCheck {
        receipt_kind,
        fn_name,
        trust_model,
        semantics_blake3,
        semantics_pinned,
        lean_binary_sha256,
        ind_recheck,
        v2_release_receipt,
        require_independent_kernel,
    } = check;

    let mut has_ind_pass = false;
    let mut tools_pinned = false;

    if let Some(ref ind) = ind_recheck {
        let IndRecheckFields {
            nanoda_passed,
            leanchecker_paranoid_passed,
            nanoda_declarations_checked,
            nanoda_stack_size_bytes,
            export_blake3,
            leanexport_sha256,
            nanoda_sha256,
            leanchecker_paranoid_sha256,
            axioms,
        } = *ind;

        validate_non_placeholder_digest(
            export_blake3,
            "independent_kernel_recheck.export_blake3",
        )?;
        validate_non_placeholder_digest(
            leanexport_sha256,
            "independent_kernel_recheck.leanexport_sha256",
        )?;
        validate_non_placeholder_digest(
            nanoda_sha256,
            "independent_kernel_recheck.nanoda_sha256",
        )?;
        if leanchecker_paranoid_passed || !leanchecker_paranoid_sha256.is_empty() {
            validate_non_placeholder_digest(
                leanchecker_paranoid_sha256,
                "independent_kernel_recheck.leanchecker_paranoid_sha256",
            )?;
        }
        validate_receipt_pure_axioms(axioms, fn_name)?;
        if *require_independent_kernel && nanoda_stack_size_bytes != REQUIRED_NANODA_STACK_BYTES {
            return Err(PccElfError::new(
                "E_PCC_NANODA_STACK_LIMIT_MISMATCH",
                format!(
                    "{receipt_kind} receipt for `{fn_name}` reports nanoda_stack_size_bytes={nanoda_stack_size_bytes} (required strict 8 MiB = {REQUIRED_NANODA_STACK_BYTES})"
                ),
            ));
        }

        tools_pinned = *lean_binary_sha256 == PINNED_LEAN_435_BINARY_SHA256
            && leanexport_sha256 == PINNED_LEANEXPORT_435_SHA256
            && nanoda_sha256 == PINNED_NANODA_435_SHA256
            && leanchecker_paranoid_sha256 == PINNED_LEANCHECKER_PARANOID_435_SHA256;

        if let Some(v2) = v2_release_receipt {
            let validated = validate_v2_release_receipt_against_outer(
                receipt_kind,
                fn_name,
                trust_model,
                export_blake3,
                axioms,
                v2,
            )?;
            has_ind_pass = nanoda_passed
                && leanchecker_paranoid_passed
                && nanoda_declarations_checked > 0
                && nanoda_stack_size_bytes == REQUIRED_NANODA_STACK_BYTES
                && validated.con_ron_declarations_checked() > 0;
        } else {
            // Strictly dual-only for legacy v1 records without a v2 `release_receipt`!
            // NEVER accept `RELEASE_TRUST_MODEL` on a v1-only dual-field record!
            has_ind_pass = nanoda_passed
                && leanchecker_paranoid_passed
                && nanoda_declarations_checked > 0
                && nanoda_stack_size_bytes == REQUIRED_NANODA_STACK_BYTES
                && *trust_model == LEGACY_DUAL_KERNEL_TRUST_MODEL;
        }
    } else if v2_release_receipt.is_some() {
        return Err(PccElfError::new(
            "E_PCC_INDEPENDENT_KERNEL_REQUIRED",
            format!(
                "{receipt_kind} receipt for `{fn_name}` carries v2 release_receipt without independent_kernel_recheck"
            ),
        ));
    }

    if *require_independent_kernel {
        if !has_ind_pass {
            return Err(PccElfError::new(
                "E_PCC_INDEPENDENT_KERNEL_REQUIRED",
                format!(
                    "{receipt_kind} receipt for `{fn_name}` lacks verified independent-kernel provenance (legacy dual-kernel or validated v2 triple-kernel release_receipt on pinned trust root)"
                ),
            ));
        }
        if !*semantics_pinned {
            return Err(PccElfError::new(
                "E_PCC_UNPINNED_SEMANTICS_RECEIPT",
                format!(
                    "{receipt_kind} receipt for `{fn_name}` carries unpinned semantics_blake3 `{semantics_blake3}` (does not match any compiled-in semantics pin)"
                ),
            ));
        }
        if !tools_pinned {
            return Err(PccElfError::new(
                "E_PCC_UNPINNED_TOOL_RECEIPT",
                format!(
                    "{receipt_kind} receipt for `{fn_name}` carries unpinned toolchain SHA-256 digest(s) (lean/leanexport/nanoda_bin/leanchecker-paranoid must match compiled-in Lean 4.35 pins)"
                ),
            ));
        }
        Ok(true)
    } else {
        Ok(false)
    }
}

/// Parse an independently verified `noble-pcc` receipt JSON (`VerifyLinkedPccReceipt`,
/// `VerifyStoreWorldPccReceipt`, `VerifyMemPccReceipt`, or `VerifyElfPccReceipt`) and bind it
/// strictly against the ELF's loader-view `PF_X` `PT_LOAD` bytes.
///
/// Rejects unsigned producer manifests (`LinkedCallWitness`, arbitrary JSON), forged placeholder
/// digests (`E_PCC_PLACEHOLDER_DIGEST`), forbidden axioms (`E_PCC_FORBIDDEN_AXIOM`), and any
/// receipt with `verified != true` fail-closed with `E_PCC_UNVERIFIED_RECEIPT`.
#[cfg(test)]
pub(crate) fn extract_verified_record_from_receipt_json(
    elf_bytes: &[u8],
    loader_view: &LoaderViewElf,
    raw_json: &str,
) -> Result<VerifiedFunctionRecord, PccElfError> {
    extract_verified_record_from_receipt_json_with_options(elf_bytes, loader_view, raw_json, false)
}

/// Consumer-chosen loader extraction policy for `VerifyStoreWorldPccReceipt` ingestion.
///
/// The consumer—NEVER the receipt's self-reported `extraction_mode`—decides which ELF loader
/// invariants must hold.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum StoreWorldCoveragePolicy {
    /// Enforce exact loader-view verification matching the target ELF:
    /// - Static PVH ELF (`enforce_static_pvh_vaddr_policy` passes): requires `StaticPvhVaddr`.
    /// - Dynamic ELF: requires `DynamicSymbol` with live `extract_elf_symbol_text_with_max_bytes`
    ///   re-extraction and exact `(vaddr, len, bytes)` equality.
    #[default]
    StrictMatchElf,
    /// Require static PVH vaddr extraction (`StaticPvhVaddr`) + `enforce_static_pvh_vaddr_policy`.
    RequireStaticPvhVaddr,
    /// Require dynamic symbol extraction (`DynamicSymbol`) + live symbol re-extraction.
    RequireDynamicSymbol,
}

impl StoreWorldCoveragePolicy {
    pub fn parse_cli(raw: &str) -> Result<Self, PccElfError> {
        match raw.trim() {
            "strict-match-elf" => Ok(Self::StrictMatchElf),
            "static-pvh" => Ok(Self::RequireStaticPvhVaddr),
            "dynamic-symbol" => Ok(Self::RequireDynamicSymbol),
            other => Err(PccElfError::new(
                "E_USAGE",
                format!(
                    "invalid --require-extraction-policy `{other}` (expected `strict-match-elf`, `static-pvh`, or `dynamic-symbol`)"
                ),
            )),
        }
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::StrictMatchElf => "strict-match-elf",
            Self::RequireStaticPvhVaddr => "static-pvh",
            Self::RequireDynamicSymbol => "dynamic-symbol",
        }
    }
}

/// Validate full bidirectional consistency between `receipt.call_sites` and `receipt.callees`
/// on `VerifyLinkedPccReceipt` (R25 P1-1 + R30 P2-B, mirroring `linkset.rs`):
/// - Rejects contradictory empty/non-empty pairs (`callees.is_empty() != call_sites.is_empty()`)
///   with `E_PCC_REPORT_CALL_SITE_MISMATCH`,
/// - Validates every embedded callee has a non-empty name and non-placeholder digests,
/// - Requires exact sequential `site_{idx}` ordinals, in-bounds `callee_index`, and exact
///   callee `fn_name` / `raw_text_blake3` / `ssa_blake3` / `contract_blake3` equality,
/// - Requires every entry in `callees` to be referenced by at least one verified call site.
fn validate_linked_receipt_call_sites(
    fn_name: &str,
    call_sites: &[VerifiedCallSiteInfo],
    callees: &[VerifiedLinkedCalleeInfo],
) -> Result<(), PccElfError> {
    if callees.is_empty() && !call_sites.is_empty() {
        return Err(PccElfError::new(
            "E_PCC_REPORT_CALL_SITE_MISMATCH",
            format!(
                "linked PCC receipt `{fn_name}` declares 0 callees but carries {} call_sites",
                call_sites.len()
            ),
        ));
    }
    if !callees.is_empty() && call_sites.is_empty() {
        return Err(PccElfError::new(
            "E_PCC_REPORT_CALL_SITE_MISMATCH",
            format!(
                "linked PCC receipt `{fn_name}` declares {} callee(s) but carries empty call_sites",
                callees.len()
            ),
        ));
    }

    for (idx, callee) in callees.iter().enumerate() {
        let VerifiedLinkedCalleeInfo {
            callee_idx,
            name,
            depth: _,
            ssa_blake3,
            raw_text_blake3,
            text_blake3,
            target_offset: _,
            byte_len: _,
            arity: _,
            static_stack_bytes: _,
            contract_blake3,
            selected_impl_ssa_blake3,
            selected_impl_text_blake3,
            isa_required: _,
            contract_max_stack_bytes: _,
            body_subranges: _,
        } = callee;
        if *callee_idx != idx {
            return Err(PccElfError::new(
                "E_PCC_REPORT_CALL_SITE_MISMATCH",
                format!(
                    "linked PCC receipt `{fn_name}` callees[{idx}] (`{name}`) has callee_idx {callee_idx} (expected sequential index {idx})"
                ),
            ));
        }
        if name.trim().is_empty() {
            return Err(PccElfError::new(
                "E_PCC_UNVERIFIED_RECEIPT",
                format!("linked PCC receipt `{fn_name}` callees[{idx}] has empty name"),
            ));
        }
        validate_non_placeholder_digest(ssa_blake3, "callee.ssa_blake3")?;
        validate_non_placeholder_digest(raw_text_blake3, "callee.raw_text_blake3")?;
        validate_non_placeholder_digest(text_blake3, "callee.text_blake3")?;
        if let Some(ch) = contract_blake3 {
            validate_non_placeholder_digest(ch, "callee.contract_blake3")?;
        }
        if let Some(sh) = selected_impl_ssa_blake3 {
            validate_non_placeholder_digest(sh, "callee.selected_impl_ssa_blake3")?;
            if sh != ssa_blake3 {
                return Err(PccElfError::new(
                    "E_PCC_UNVERIFIED_RECEIPT",
                    format!(
                        "linked PCC receipt `{fn_name}` callees[{idx}] (`{name}`) selected_impl_ssa_blake3 `{sh}` != ssa_blake3 `{ssa_blake3}`"
                    ),
                ));
            }
        }
        if let Some(th) = selected_impl_text_blake3 {
            validate_non_placeholder_digest(th, "callee.selected_impl_text_blake3")?;
            if th != text_blake3 {
                return Err(PccElfError::new(
                    "E_PCC_UNVERIFIED_RECEIPT",
                    format!(
                        "linked PCC receipt `{fn_name}` callees[{idx}] (`{name}`) selected_impl_text_blake3 `{th}` != text_blake3 `{text_blake3}`"
                    ),
                ));
            }
        }
    }

    let mut referenced_callees: BTreeSet<usize> = BTreeSet::new();
    for (idx, site) in call_sites.iter().enumerate() {
        let VerifiedCallSiteInfo {
            site_id,
            callee_index,
            callee_fn,
            callee_code_blake3,
            callee_ssa_blake3,
            callee_contract_blake3,
        } = site;

        let expected_site_id = format!("site_{idx}");
        if site_id != &expected_site_id {
            return Err(PccElfError::new(
                "E_PCC_REPORT_CALL_SITE_MISMATCH",
                format!(
                    "linked PCC receipt `{fn_name}` call_sites[{idx}] has site_id `{site_id}` (expected exact sequential ordinal `{expected_site_id}`)"
                ),
            ));
        }
        if callee_fn.trim().is_empty() {
            return Err(PccElfError::new(
                "E_PCC_REPORT_CALL_SITE_MISMATCH",
                format!("linked PCC receipt `{fn_name}` call site `{site_id}` has empty callee_fn"),
            ));
        }
        let Some(callee) = callees.get(*callee_index) else {
            return Err(PccElfError::new(
                "E_PCC_REPORT_CALL_SITE_MISMATCH",
                format!(
                    "linked PCC receipt `{fn_name}` call site `{site_id}` references out-of-bounds callee_index {callee_index} (callees.len() = {})",
                    callees.len()
                ),
            ));
        };
        if callee_fn != &callee.name
            || callee_code_blake3 != &callee.raw_text_blake3
            || callee_ssa_blake3 != &callee.ssa_blake3
            || callee_contract_blake3 != &callee.contract_blake3
        {
            return Err(PccElfError::new(
                "E_PCC_REPORT_CALL_SITE_MISMATCH",
                format!(
                    "linked PCC receipt `{fn_name}` call site `{site_id}` disagrees with callees[{callee_index}] (`{}`)",
                    callee.name
                ),
            ));
        }
        referenced_callees.insert(*callee_index);
    }

    for (idx, callee) in callees.iter().enumerate() {
        if !referenced_callees.contains(&idx) {
            return Err(PccElfError::new(
                "E_PCC_REPORT_CALL_SITE_MISMATCH",
                format!(
                    "linked PCC receipt `{fn_name}` callees[{idx}] (`{}`) is not referenced by any call_sites entry",
                    callee.name
                ),
            ));
        }
    }

    Ok(())
}

/// Validate full bidirectional consistency between `receipt.call_sites` and `receipt.callees`
/// on `VerifyStoreWorldPccReceipt` (`R30 P2-B`, mirroring `validate_linked_receipt_call_sites`):
/// - Rejects contradictory empty/non-empty pairs (`callees.is_empty() != call_sites.is_empty()`)
///   with `E_PCC_REPORT_CALL_SITE_MISMATCH`,
/// - Validates every embedded StoreWorld callee has a non-empty name and non-placeholder digests,
/// - Requires exact sequential `site_{idx}` ordinals, in-bounds `callee_index`, exact
///   `callee_fn` / `raw_text_blake3` / `ssa_blake3` equality, and `callee_contract_blake3.is_none()`,
/// - Requires every entry in `callees` to be referenced by at least one verified call site.
fn validate_store_world_receipt_call_sites(
    fn_name: &str,
    call_sites: &[VerifiedCallSiteInfo],
    callees: &[VerifiedStoreWorldCalleeInfo],
) -> Result<(), PccElfError> {
    if callees.is_empty() && !call_sites.is_empty() {
        return Err(PccElfError::new(
            "E_PCC_REPORT_CALL_SITE_MISMATCH",
            format!(
                "StoreWorld PCC receipt `{fn_name}` declares 0 callees but carries {} call_sites",
                call_sites.len()
            ),
        ));
    }
    if !callees.is_empty() && call_sites.is_empty() {
        return Err(PccElfError::new(
            "E_PCC_REPORT_CALL_SITE_MISMATCH",
            format!(
                "StoreWorld PCC receipt `{fn_name}` declares {} callee(s) but carries empty call_sites",
                callees.len()
            ),
        ));
    }

    for (idx, callee) in callees.iter().enumerate() {
        let VerifiedStoreWorldCalleeInfo {
            callee_idx,
            name,
            builtin_kind: _,
            ssa_blake3,
            raw_text_blake3,
            text_blake3,
            target_offset: _,
            byte_len: _,
            arity: _,
            static_stack_bytes: _,
            isa_required: _,
            body_subranges: _,
        } = callee;
        if *callee_idx != idx {
            return Err(PccElfError::new(
                "E_PCC_REPORT_CALL_SITE_MISMATCH",
                format!(
                    "StoreWorld PCC receipt `{fn_name}` callees[{idx}] (`{name}`) has callee_idx {callee_idx} (expected sequential index {idx})"
                ),
            ));
        }
        if name.trim().is_empty() {
            return Err(PccElfError::new(
                "E_PCC_UNVERIFIED_RECEIPT",
                format!("StoreWorld PCC receipt `{fn_name}` callees[{idx}] has empty name"),
            ));
        }
        validate_non_placeholder_digest(ssa_blake3, "callee.ssa_blake3")?;
        validate_non_placeholder_digest(raw_text_blake3, "callee.raw_text_blake3")?;
        validate_non_placeholder_digest(text_blake3, "callee.text_blake3")?;
    }

    let mut referenced_callees: BTreeSet<usize> = BTreeSet::new();
    for (idx, site) in call_sites.iter().enumerate() {
        let VerifiedCallSiteInfo {
            site_id,
            callee_index,
            callee_fn,
            callee_code_blake3,
            callee_ssa_blake3,
            callee_contract_blake3,
        } = site;

        let expected_site_id = format!("site_{idx}");
        if site_id != &expected_site_id {
            return Err(PccElfError::new(
                "E_PCC_REPORT_CALL_SITE_MISMATCH",
                format!(
                    "StoreWorld PCC receipt `{fn_name}` call_sites[{idx}] has site_id `{site_id}` (expected exact sequential ordinal `{expected_site_id}`)"
                ),
            ));
        }
        if callee_fn.trim().is_empty() {
            return Err(PccElfError::new(
                "E_PCC_REPORT_CALL_SITE_MISMATCH",
                format!(
                    "StoreWorld PCC receipt `{fn_name}` call site `{site_id}` has empty callee_fn"
                ),
            ));
        }
        let Some(callee) = callees.get(*callee_index) else {
            return Err(PccElfError::new(
                "E_PCC_REPORT_CALL_SITE_MISMATCH",
                format!(
                    "StoreWorld PCC receipt `{fn_name}` call site `{site_id}` references out-of-bounds callee_index {callee_index} (callees.len() = {})",
                    callees.len()
                ),
            ));
        };
        if callee_fn != &callee.name
            || callee_code_blake3 != &callee.raw_text_blake3
            || callee_ssa_blake3 != &callee.ssa_blake3
            || callee_contract_blake3.is_some()
        {
            return Err(PccElfError::new(
                "E_PCC_REPORT_CALL_SITE_MISMATCH",
                format!(
                    "StoreWorld PCC receipt `{fn_name}` call site `{site_id}` disagrees with callees[{callee_index}] (`{}`)",
                    callee.name
                ),
            ));
        }
        referenced_callees.insert(*callee_index);
    }

    for (idx, callee) in callees.iter().enumerate() {
        if !referenced_callees.contains(&idx) {
            return Err(PccElfError::new(
                "E_PCC_REPORT_CALL_SITE_MISMATCH",
                format!(
                    "StoreWorld PCC receipt `{fn_name}` callees[{idx}] (`{}`) is not referenced by any call_sites entry",
                    callee.name
                ),
            ));
        }
    }

    Ok(())
}

/// Check whether a `CalleeRecord` matches a receipt's contract binding when `contract_blake3` is
/// present.
fn callee_record_matches_optional_contract(
    rec: &CalleeRecord,
    contract_blake3: Option<&str>,
) -> bool {
    let Some(cb) = contract_blake3 else {
        return true;
    };
    let contracts = ContractRegistry::builtin_contracts();
    let Ok(contract) = contracts.resolve_by_hash(cb) else {
        return false;
    };
    ContractRegistry::admits_impl(contract, &rec.canonical_name)
}

/// Authenticated outer layout classification returned ONLY after pinned-store or compiled-in
/// atomic-leaf anchoring succeeds (`R31 P1-1` + `R32 P1-A`).
///
/// Compile-time closed enum preventing untrusted `receipt.callees.is_empty()` or untrusted JSON
/// `receipt.static_step_bound` from ever deciding leaf-vs-composite status or publishing an
/// unauthenticated constant step bound:
/// - `BuiltinAtomicLeaf`: built-in atomic leaves (`fnv1a_hash_u8`, `bytes_eq_avx512`, etc.) ALWAYS
///   publish `step_bound: None, caller_step_bound: None` (matching `VerifyLeafPccReceipt`).
/// - `PinnedAtomicNoCallees` / `PinnedCompositeWithCallees`: carry the exact consumer-derived
///   `derived_step_bound` computed directly from the pinned record's parsed SSA AST via
///   `compute_static_step_bound_opt(&parsed_fn.prog)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum AuthenticatedOuterLayout {
    BuiltinAtomicLeaf,
    PinnedAtomicNoCallees { derived_step_bound: Option<u64> },
    PinnedCompositeWithCallees { derived_step_bound: Option<u64> },
}

/// Enforce canonical leaf dual-kernel export provenance against `PinnedLeafProvenanceManifest`
/// identically on BOTH `PCC_LEAF_RECEIPT_SCHEMA` and the linked compiled-in atomic-leaf route
/// (`R35 P1-2`):
/// - When `authority.pinned_leaf_manifest` is `Some(manifest)`:
///   - Lookup `leaf.canonical_name()`. If absent: fail closed `E_PCC_REPORT_LEAF_PROVENANCE_UNPINNED`
///     when `require_independent_kernel`, or return `Ok(false)` in non-strict mode.
///   - Verify `entry.stmt_blake3 == expected_stmt` and
///     `entry.semantics_blake3 == leaf.pinned_semantics_blake3()`.
///   - If `!entry.independent_kernel_verified`: fail closed `E_PCC_REPORT_PROVENANCE_UNPINNED`
///     when `require_independent_kernel`, or force `Ok(false)` in non-strict mode.
///   - If `entry.independent_kernel_verified`: require `enforce_receipt_provenance(..., true)` to
///     pass AND `ind_recheck.export_blake3 == entry.export_blake3.unwrap()` (else fail closed
///     `E_PCC_REPORT_EXPORT_MISMATCH`), returning `Ok(require_independent_kernel)`.
/// - When `authority.pinned_leaf_manifest` is `None`:
///   - Under `require_independent_kernel == true`: fail closed `E_PCC_REPORT_LEAF_PROVENANCE_UNPINNED`.
///   - Under `require_independent_kernel == false`: withhold strict export provenance (`Ok(false)`),
///     retaining canonical-byte coverage.
struct LeafProvenanceCheck<'a> {
    leaf: LeafKernel,
    receipt_kind: &'a str,
    fn_name: &'a str,
    expected_stmt: &'a str,
    trust_model: &'a str,
    semantics_blake3: &'a str,
    lean_binary_sha256: &'a str,
    ind_recheck: Option<IndRecheckFields<'a>>,
    v2_release_receipt: Option<&'a OwnedV2ReleaseReceiptCheck>,
    authority: &'a PinnedLayoutAuthority,
    require_independent_kernel: bool,
}

fn verify_leaf_provenance_authority(check: &LeafProvenanceCheck<'_>) -> Result<bool, PccElfError> {
    let LeafProvenanceCheck {
        leaf,
        receipt_kind,
        fn_name,
        expected_stmt,
        trust_model,
        semantics_blake3,
        lean_binary_sha256,
        ind_recheck,
        v2_release_receipt,
        authority,
        require_independent_kernel,
    } = check;

    let Some(manifest) = authority.pinned_leaf_manifest() else {
        if *require_independent_kernel {
            return Err(PccElfError::new(
                "E_PCC_REPORT_LEAF_PROVENANCE_UNPINNED",
                format!(
                    "{receipt_kind} receipt `{fn_name}` (`{}`) requires a hash-pinned --leaf-manifest + --expected-leaf-manifest-blake3 under --require-independent-kernel",
                    leaf.canonical_name()
                ),
            ));
        }
        return Ok(false);
    };

    let Some(entry) = manifest.find_leaf(leaf.canonical_name()) else {
        if *require_independent_kernel {
            return Err(PccElfError::new(
                "E_PCC_REPORT_LEAF_PROVENANCE_UNPINNED",
                format!(
                    "{receipt_kind} receipt `{fn_name}` (`{}`) not found in pinned leaf manifest `{}` under --require-independent-kernel",
                    leaf.canonical_name(),
                    manifest.manifest_blake3()
                ),
            ));
        }
        return Ok(false);
    };

    if entry.semantics_blake3 != leaf.pinned_semantics_blake3() {
        return Err(PccElfError::new(
            "E_PCC_REPORT_SEMANTICS_MISMATCH",
            format!(
                "{receipt_kind} receipt `{fn_name}` pinned leaf manifest semantics_blake3 `{}` disagrees with compiled-in `{}`",
                entry.semantics_blake3,
                leaf.pinned_semantics_blake3()
            ),
        ));
    }
    if entry.stmt_blake3 != *expected_stmt {
        return Err(PccElfError::new(
            "E_PCC_REPORT_STMT_MISMATCH",
            format!(
                "{receipt_kind} receipt `{fn_name}` pinned leaf manifest stmt_blake3 `{}` disagrees with canonical `{expected_stmt}`",
                entry.stmt_blake3
            ),
        ));
    }

    if !entry.independent_kernel_verified {
        if *require_independent_kernel {
            return Err(PccElfError::new(
                "E_PCC_REPORT_PROVENANCE_UNPINNED",
                format!(
                    "{receipt_kind} receipt `{fn_name}` (`{}`) matched pinned leaf manifest entry with independent_kernel_verified=false under --require-independent-kernel",
                    leaf.canonical_name()
                ),
            ));
        }
        return Ok(false);
    }

    enforce_receipt_provenance(&StrictProvenanceCheck {
        receipt_kind,
        fn_name,
        trust_model,
        semantics_blake3,
        semantics_pinned: is_pinned_leaf_semantics(leaf.canonical_name(), semantics_blake3),
        lean_binary_sha256,
        ind_recheck: ind_recheck.as_ref().map(|ind| IndRecheckFields {
            nanoda_passed: ind.nanoda_passed,
            leanchecker_paranoid_passed: ind.leanchecker_paranoid_passed,
            nanoda_declarations_checked: ind.nanoda_declarations_checked,
            nanoda_stack_size_bytes: ind.nanoda_stack_size_bytes,
            export_blake3: ind.export_blake3,
            leanexport_sha256: ind.leanexport_sha256,
            nanoda_sha256: ind.nanoda_sha256,
            leanchecker_paranoid_sha256: ind.leanchecker_paranoid_sha256,
            axioms: ind.axioms,
        }),
        v2_release_receipt: *v2_release_receipt,
        require_independent_kernel: true,
    })?;

    let receipt_export = ind_recheck.as_ref().map(|r| r.export_blake3);
    if entry.export_blake3.is_none() || receipt_export != entry.export_blake3.as_deref() {
        return Err(PccElfError::new(
            "E_PCC_REPORT_EXPORT_MISMATCH",
            format!(
                "{receipt_kind} receipt `{fn_name}` (`{}`) independent_kernel_recheck.export_blake3 ({receipt_export:?}) disagrees with pinned leaf manifest export_blake3 ({:?})",
                leaf.canonical_name(),
                entry.export_blake3
            ),
        ));
    }

    Ok(*require_independent_kernel)
}

/// Enforce authoritative pinned layout anchoring UNCONDITIONALLY for EVERY `VerifyLinkedPccReceipt`
/// (whether `receipt.callees` is empty OR non-empty, `R30 P1-F`, `R31 P1-1`, `R32 P1-A/P2-B`):
/// 1. Every child's `body_subranges` MUST match either a compiled-in atomic leaf in
///    `CalleeRegistry::with_builtin_proved_kernels()` or an authenticated `CertifiedCaller`
///    record in `authority.callee_store` (`E_PCC_REPORT_UNPINNED_CHILD_LAYOUT` /
///    `E_PCC_REPORT_CHILD_LAYOUT_MISMATCH`).
/// 2. The outer function's own `caller_len`, full computed `verified_code_ranges` (translated
///    relative to `vaddr_start`), exact callee dependency set, AND exact call-site sequence MUST
///    match either:
///    (a) ONLY when `receipt.callees.is_empty()`, a compiled-in atomic leaf in
///    `CalleeRegistry::with_builtin_proved_kernels()` (`body_subranges == [[0, len)]`), OR
///    (b) an authenticated `CertifiedCaller` record in `authority.callee_store` with exact
///    unmerged `body_subranges == computed_relative_subranges`,
///    `body_subranges[0] == [0, receipt.caller_len)`, exact dependency equality between
///    `parsed_fn.callees` and `receipt.callees`, and exact call-site sequence equality against
///    `collect_verified_linked_call_sites(&parsed_fn.prog.body, &receipt.callees)`
///    (`E_PCC_REPORT_UNPINNED_OUTER_LAYOUT` / `E_PCC_REPORT_LAYOUT_MISMATCH` /
///    `E_PCC_REPORT_CALL_SITE_MISMATCH`).
fn verify_linked_layout_authority(
    receipt: &VerifyLinkedPccReceipt,
    expected_bytes: &[u8],
    vaddr_start: u64,
    verified_code_ranges: &[VaddrRange],
    v2_release_receipt: Option<&OwnedV2ReleaseReceiptCheck>,
    authority: &PinnedLayoutAuthority,
    require_independent_kernel: bool,
) -> Result<(AuthenticatedOuterLayout, bool), PccElfError> {
    // 1. Child `body_subranges` authority.
    for (idx, callee) in receipt.callees.iter().enumerate() {
        let VerifiedLinkedCalleeInfo {
            callee_idx: _,
            name,
            depth: _,
            ssa_blake3,
            raw_text_blake3,
            text_blake3,
            target_offset: _,
            byte_len,
            arity,
            static_stack_bytes,
            contract_blake3,
            selected_impl_ssa_blake3: _,
            selected_impl_text_blake3: _,
            isa_required: _,
            contract_max_stack_bytes: _,
            body_subranges,
        } = callee;

        let builtin_match = authority.builtin_registry.all().iter().find(|rec| {
            rec.builtin_kind().is_some()
                && rec.canonical_name == *name
                && rec.ssa_blake3 == *ssa_blake3
                && rec.raw_text_blake3 == *raw_text_blake3
                && rec.text_blake3 == *text_blake3
                && rec.text_bytes.len() == *byte_len
                && rec.arity == *arity
                && rec.static_stack_bytes == *static_stack_bytes
                && callee_record_matches_optional_contract(rec, contract_blake3.as_deref())
        });

        if let Some(rec) = builtin_match {
            if body_subranges != &rec.body_subranges {
                return Err(PccElfError::new(
                    "E_PCC_REPORT_CHILD_LAYOUT_MISMATCH",
                    format!(
                        "linked PCC receipt `{}` built-in leaf callee[{idx}] (`{name}`) body_subranges {:?} disagrees with canonical atomic layout {:?}",
                        receipt.fn_name, body_subranges, rec.body_subranges
                    ),
                ));
            }
            continue;
        }

        let Some(pinned) = &authority.callee_store else {
            return Err(PccElfError::new(
                "E_PCC_REPORT_UNPINNED_CHILD_LAYOUT",
                format!(
                    "linked PCC receipt `{}` non-builtin callee[{idx}] (`{name}`) requires a hash-pinned --callee-store + --expected-callee-store-blake3 to anchor body_subranges",
                    receipt.fn_name
                ),
            ));
        };

        let store_match = pinned.registry().all().iter().find(|rec| {
            rec.builtin_kind().is_none()
                && rec.canonical_name == *name
                && rec.ssa_blake3 == *ssa_blake3
                && rec.raw_text_blake3 == *raw_text_blake3
                && rec.text_blake3 == *text_blake3
                && rec.text_bytes.len() == *byte_len
                && rec.arity == *arity
                && rec.static_stack_bytes == *static_stack_bytes
                && callee_record_matches_optional_contract(rec, contract_blake3.as_deref())
        });

        let Some(rec) = store_match else {
            return Err(PccElfError::new(
                "E_PCC_REPORT_UNPINNED_CHILD_LAYOUT",
                format!(
                    "linked PCC receipt `{}` callee[{idx}] (`{name}`, ssa=`{ssa_blake3}`, raw=`{raw_text_blake3}`) not found in pinned scalar callee store `{}`",
                    receipt.fn_name,
                    pinned.store_blake3()
                ),
            ));
        };

        if body_subranges != &rec.body_subranges {
            return Err(PccElfError::new(
                "E_PCC_REPORT_CHILD_LAYOUT_MISMATCH",
                format!(
                    "linked PCC receipt `{}` callee[{idx}] (`{name}`) body_subranges {:?} disagrees with pinned store record {:?}",
                    receipt.fn_name, body_subranges, rec.body_subranges
                ),
            ));
        }
    }

    // 2. Compute exact unmerged relative subranges from `verified_code_ranges`.
    let mut computed_relative_subranges = Vec::with_capacity(verified_code_ranges.len());
    for r in verified_code_ranges {
        let start_offset = r.vaddr_start.checked_sub(vaddr_start).ok_or_else(|| {
            PccElfError::new(
                "E_PCC_INVALID_VERIFIED_RANGE",
                format!(
                    "linked PCC receipt `{}` verified_code_range start 0x{:x} < vaddr_start 0x{vaddr_start:x}",
                    receipt.fn_name, r.vaddr_start
                ),
            )
        })?;
        let end_offset = r.vaddr_end.checked_sub(vaddr_start).ok_or_else(|| {
            PccElfError::new(
                "E_PCC_INVALID_VERIFIED_RANGE",
                format!(
                    "linked PCC receipt `{}` verified_code_range end 0x{:x} < vaddr_start 0x{vaddr_start:x}",
                    receipt.fn_name, r.vaddr_end
                ),
            )
        })?;
        computed_relative_subranges.push(CodeBodySubrange {
            start_offset,
            end_offset,
        });
    }

    // 3a. Compiled-in atomic leaf check (ONLY permitted when `receipt.callees.is_empty()`).
    if receipt.callees.is_empty() {
        if let Some(builtin_outer) = authority.builtin_registry.all().iter().find(|rec| {
            rec.builtin_kind().is_some()
                && rec.canonical_name == receipt.fn_name
                && rec.ssa_blake3 == receipt.ssa_blake3
                && rec.raw_text_blake3 == receipt.raw_linked_text_blake3
                && rec.text_blake3 == receipt.linked_text_blake3
                && rec.text_bytes.len() == expected_bytes.len()
                && rec.static_stack_bytes == receipt.static_stack_bound_bytes
        }) {
            let expected_caller_prefix = CodeBodySubrange {
                start_offset: 0,
                end_offset: receipt.caller_len as u64,
            };
            if builtin_outer.body_subranges != computed_relative_subranges
                || builtin_outer.body_subranges.len() != 1
                || builtin_outer.body_subranges[0] != expected_caller_prefix
                || receipt.caller_len != expected_bytes.len()
            {
                return Err(PccElfError::new(
                    "E_PCC_REPORT_LAYOUT_MISMATCH",
                    format!(
                        "linked PCC receipt `{}` compiled-in atomic leaf layout {:?} (caller_len={}) disagrees with canonical {:?}",
                        receipt.fn_name,
                        computed_relative_subranges,
                        receipt.caller_len,
                        builtin_outer.body_subranges
                    ),
                ));
            }
            // R33 P1-2 + R35 P1-2: Authenticate `stmt_blake3`, `semantics_blake3`, AND pinned
            // leaf `export_blake3` provenance for built-in atomic leaves!
            let leaf_ind_verified =
                if let Ok(leaf) = LeafKernel::parse_cli(builtin_outer.canonical_name.as_str()) {
                    if !is_pinned_leaf_semantics(leaf.canonical_name(), &receipt.semantics_blake3)
                        || builtin_outer.semantics_blake3 != receipt.semantics_blake3
                    {
                        return Err(PccElfError::new(
                            "E_PCC_REPORT_SEMANTICS_MISMATCH",
                            format!(
                                "linked PCC receipt `{}` built-in leaf semantics_blake3 `{}` disagrees with pinned leaf closure `{}`",
                                receipt.fn_name,
                                receipt.semantics_blake3,
                                leaf.pinned_semantics_blake3()
                            ),
                        ));
                    }
                    let canonical_stmt = compute_leaf_stmt_blake3(&render_leaf_verification_lean(
                        leaf,
                        expected_bytes,
                    ));
                    if receipt.stmt_blake3 != canonical_stmt
                        || builtin_outer.stmt_blake3 != canonical_stmt
                    {
                        return Err(PccElfError::new(
                            "E_PCC_REPORT_STMT_MISMATCH",
                            format!(
                                "linked PCC receipt `{}` built-in leaf stmt_blake3 `{}` disagrees with consumer-recomputed `{canonical_stmt}`",
                                receipt.fn_name, receipt.stmt_blake3
                            ),
                        ));
                    }
                    verify_leaf_provenance_authority(&LeafProvenanceCheck {
                        leaf,
                        receipt_kind: "linked PCC",
                        fn_name: &receipt.fn_name,
                        expected_stmt: &canonical_stmt,
                        trust_model: &receipt.trust_model,
                        semantics_blake3: &receipt.semantics_blake3,
                        lean_binary_sha256: &receipt.lean_binary_sha256,
                        ind_recheck: receipt.independent_kernel_recheck.as_ref().map(|ind| {
                            IndRecheckFields {
                                nanoda_passed: ind.nanoda_passed,
                                leanchecker_paranoid_passed: ind.leanchecker_paranoid_passed,
                                nanoda_declarations_checked: ind.nanoda_declarations_checked,
                                nanoda_stack_size_bytes: ind.nanoda_stack_size_bytes,
                                export_blake3: &ind.export_blake3,
                                leanexport_sha256: &ind.leanexport_sha256,
                                nanoda_sha256: &ind.nanoda_sha256,
                                leanchecker_paranoid_sha256: &ind.leanchecker_paranoid_sha256,
                                axioms: &ind.axioms,
                            }
                        }),
                        v2_release_receipt,
                        authority,
                        require_independent_kernel,
                    })?
                } else {
                    if !is_pinned_linked_semantics(&receipt.semantics_blake3)
                        || builtin_outer.semantics_blake3 != receipt.semantics_blake3
                    {
                        return Err(PccElfError::new(
                            "E_PCC_REPORT_SEMANTICS_MISMATCH",
                            format!(
                                "linked PCC receipt `{}` built-in semantics_blake3 `{}` disagrees with canonical `{}`",
                                receipt.fn_name,
                                receipt.semantics_blake3,
                                builtin_outer.semantics_blake3
                            ),
                        ));
                    }
                    if receipt.stmt_blake3 != builtin_outer.stmt_blake3 {
                        return Err(PccElfError::new(
                            "E_PCC_REPORT_STMT_MISMATCH",
                            format!(
                                "linked PCC receipt `{}` built-in stmt_blake3 `{}` disagrees with canonical `{}`",
                                receipt.fn_name, receipt.stmt_blake3, builtin_outer.stmt_blake3
                            ),
                        ));
                    }
                    if require_independent_kernel {
                        return Err(PccElfError::new(
                            "E_PCC_REPORT_LEAF_PROVENANCE_UNPINNED",
                            format!(
                                "linked PCC receipt `{}` built-in `{}` lacks a hash-pinned leaf provenance manifest entry",
                                receipt.fn_name, builtin_outer.canonical_name
                            ),
                        ));
                    }
                    false
                };
            return Ok((
                AuthenticatedOuterLayout::BuiltinAtomicLeaf,
                leaf_ind_verified,
            ));
        }
    }

    // 3b. Hash-pinned `PinnedCalleeStore` outer layout + dependency authority (UNCONDITIONAL).
    let Some(pinned) = &authority.callee_store else {
        return Err(PccElfError::new(
            "E_PCC_REPORT_UNPINNED_OUTER_LAYOUT",
            format!(
                "linked PCC receipt `{}` requires a hash-pinned --callee-store + --expected-callee-store-blake3 to anchor outer caller_len, layout, and callee set",
                receipt.fn_name
            ),
        ));
    };

    let outer_matches: Vec<&CalleeRecord> = pinned
        .registry()
        .all()
        .iter()
        .filter(|rec| {
            rec.builtin_kind().is_none()
                && rec.canonical_name == receipt.fn_name
                && rec.ssa_blake3 == receipt.ssa_blake3
                && rec.raw_text_blake3 == receipt.raw_linked_text_blake3
                && rec.text_blake3 == receipt.linked_text_blake3
                && rec.text_bytes.len() == expected_bytes.len()
                && rec.static_stack_bytes == receipt.static_stack_bound_bytes
        })
        .collect();

    if outer_matches.is_empty() {
        return Err(PccElfError::new(
            "E_PCC_REPORT_UNPINNED_OUTER_LAYOUT",
            format!(
                "linked PCC receipt `{}` (ssa=`{}`, raw=`{}`) not found in pinned scalar callee store `{}`",
                receipt.fn_name,
                receipt.ssa_blake3,
                receipt.raw_linked_text_blake3,
                pinned.store_blake3()
            ),
        ));
    }

    let expected_caller_prefix = CodeBodySubrange {
        start_offset: 0,
        end_offset: receipt.caller_len as u64,
    };
    let mut authenticated_layout: Option<(AuthenticatedOuterLayout, bool)> = None;
    let mut last_stmt_mismatch: Option<String> = None;
    let mut last_sem_mismatch: Option<String> = None;
    let mut last_prov_err: Option<PccElfError> = None;

    for rec in outer_matches {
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
                "E_PCC_REPORT_LAYOUT_MISMATCH",
                format!(
                    "linked PCC receipt `{}` matched non-CertifiedCaller store record",
                    receipt.fn_name
                ),
            ));
        };

        if rec.body_subranges != computed_relative_subranges {
            return Err(PccElfError::new(
                "E_PCC_REPORT_LAYOUT_MISMATCH",
                format!(
                    "linked PCC receipt `{}` computed relative layout {:?} (caller_len={}) disagrees with pinned store record {:?}",
                    receipt.fn_name, computed_relative_subranges, receipt.caller_len, rec.body_subranges
                ),
            ));
        }

        if rec.body_subranges.first() != Some(&expected_caller_prefix) {
            return Err(PccElfError::new(
                "E_PCC_REPORT_LAYOUT_MISMATCH",
                format!(
                    "linked PCC receipt `{}` caller prefix [0, {}) disagrees with pinned store first subrange {:?}",
                    receipt.fn_name,
                    receipt.caller_len,
                    rec.body_subranges.first()
                ),
            ));
        }

        let expected_deps = &parsed_fn.callees;
        if expected_deps.len() != receipt.callees.len() {
            return Err(PccElfError::new(
                "E_PCC_REPORT_LAYOUT_MISMATCH",
                format!(
                    "linked PCC receipt `{}` declares {} callee(s) but pinned store record requires {} callee dependency(ies)",
                    receipt.fn_name,
                    receipt.callees.len(),
                    expected_deps.len()
                ),
            ));
        }

        if expected_deps.is_empty() {
            if rec.body_subranges.len() != 1 || receipt.caller_len != expected_bytes.len() {
                return Err(PccElfError::new(
                    "E_PCC_REPORT_LAYOUT_MISMATCH",
                    format!(
                        "linked PCC receipt `{}` zero-callee store record must have single full-body subrange (got {:?}, caller_len={}, len={})",
                        receipt.fn_name,
                        rec.body_subranges,
                        receipt.caller_len,
                        expected_bytes.len()
                    ),
                ));
            }
        } else if rec.body_subranges.len() <= 1 {
            return Err(PccElfError::new(
                "E_PCC_REPORT_LAYOUT_MISMATCH",
                format!(
                    "linked PCC receipt `{}` composite store record with {} dependencies must carry > 1 unmerged body_subranges (got {:?})",
                    receipt.fn_name,
                    expected_deps.len(),
                    rec.body_subranges
                ),
            ));
        }

        for (dep_idx, (exp, act)) in expected_deps.iter().zip(receipt.callees.iter()).enumerate() {
            let ResolvedCallee {
                callee_idx: exp_idx,
                origin: _,
                depth: _,
                canonical_name: exp_name,
                ssa_blake3: exp_ssa,
                raw_text_blake3: exp_raw,
                text_blake3: exp_text,
                lean_contract_ident: _,
                arity: exp_arity,
                static_stack_bytes: exp_stack,
                text_bytes: exp_bytes,
                body_subranges: exp_subranges,
                contract_blake3: exp_contract,
                contract_max_stack_bytes: _,
                isa_required: _,
            } = exp;
            let VerifiedLinkedCalleeInfo {
                callee_idx: act_idx,
                name: act_name,
                depth: _,
                ssa_blake3: act_ssa,
                raw_text_blake3: act_raw,
                text_blake3: act_text,
                target_offset: _,
                byte_len: act_len,
                arity: act_arity,
                static_stack_bytes: act_stack,
                contract_blake3: act_contract,
                selected_impl_ssa_blake3: _,
                selected_impl_text_blake3: _,
                isa_required: _,
                contract_max_stack_bytes: _,
                body_subranges: act_subranges,
            } = act;
            if exp_idx != act_idx
                || exp_name != act_name
                || exp_ssa != act_ssa
                || exp_raw != act_raw
                || exp_text != act_text
                || exp_bytes.len() != *act_len
                || exp_arity != act_arity
                || exp_stack != act_stack
                || exp_contract != act_contract
                || exp_subranges != act_subranges
            {
                return Err(PccElfError::new(
                    "E_PCC_REPORT_LAYOUT_MISMATCH",
                    format!(
                        "linked PCC receipt `{}` callee[{dep_idx}] (`{act_name}`) disagrees with pinned store dependency `{exp_name}`",
                        receipt.fn_name
                    ),
                ));
            }
        }

        // R32 P2-B: Authenticate exact call-site sequence (count, source order, site_ordinal,
        // callee_idx, callee_fn, callee_ssa_blake3, callee_code_blake3, contract_blake3) directly
        // against the pinned record's parsed SSA AST!
        let expected_call_sites =
            collect_verified_linked_call_sites(&parsed_fn.prog.body, &receipt.callees).map_err(
                |e| {
                    PccElfError::new(
                        "E_PCC_REPORT_CALL_SITE_MISMATCH",
                        format!(
                            "linked PCC receipt `{}` failed pinned AST call-site collection: {} ({})",
                            receipt.fn_name, e.code, e.message
                        ),
                    )
                },
            )?;
        if receipt.call_sites != expected_call_sites {
            return Err(PccElfError::new(
                "E_PCC_REPORT_CALL_SITE_MISMATCH",
                format!(
                    "linked PCC receipt `{}` call_sites ({} entries) disagree with pinned AST call-site sequence ({} entries)",
                    receipt.fn_name,
                    receipt.call_sites.len(),
                    expected_call_sites.len()
                ),
            ));
        }

        // R33 P1-2: Authenticate BOTH `semantics_blake3` AND `stmt_blake3` against the pinned
        // `PinnedCalleeStore` record before accepting the receipt!
        if rec.semantics_blake3 != receipt.semantics_blake3 {
            last_sem_mismatch = Some(format!(
                "linked PCC receipt `{}` semantics_blake3 `{}` disagrees with pinned store record `{}`",
                receipt.fn_name, receipt.semantics_blake3, rec.semantics_blake3
            ));
            continue;
        }
        if rec.stmt_blake3 != receipt.stmt_blake3 {
            last_stmt_mismatch = Some(format!(
                "linked PCC receipt `{}` stmt_blake3 `{}` disagrees with pinned store record `{}`",
                receipt.fn_name, receipt.stmt_blake3, rec.stmt_blake3
            ));
            continue;
        }

        // R34 P1-B: Enforce pinned independent-kernel provenance tier & `export_blake3` against
        // BOTH the pinned `CalleeRecord` AND the submitted receipt!
        let rec_ind_verified = if !rec.independent_kernel_verified {
            if require_independent_kernel {
                last_prov_err = Some(PccElfError::new(
                    "E_PCC_REPORT_PROVENANCE_UNPINNED",
                    format!(
                        "linked PCC receipt `{}` matched pinned store record with independent_kernel_verified=false under --require-independent-kernel",
                        receipt.fn_name
                    ),
                ));
                continue;
            }
            false
        } else {
            let strict_ok = enforce_receipt_provenance(&StrictProvenanceCheck {
                receipt_kind: "linked PCC",
                fn_name: &receipt.fn_name,
                trust_model: &receipt.trust_model,
                semantics_blake3: &receipt.semantics_blake3,
                semantics_pinned: is_pinned_linked_semantics(&receipt.semantics_blake3),
                lean_binary_sha256: &receipt.lean_binary_sha256,
                ind_recheck: receipt.independent_kernel_recheck.as_ref().map(|ind| {
                    IndRecheckFields {
                        nanoda_passed: ind.nanoda_passed,
                        leanchecker_paranoid_passed: ind.leanchecker_paranoid_passed,
                        nanoda_declarations_checked: ind.nanoda_declarations_checked,
                        nanoda_stack_size_bytes: ind.nanoda_stack_size_bytes,
                        export_blake3: &ind.export_blake3,
                        leanexport_sha256: &ind.leanexport_sha256,
                        nanoda_sha256: &ind.nanoda_sha256,
                        leanchecker_paranoid_sha256: &ind.leanchecker_paranoid_sha256,
                        axioms: &ind.axioms,
                    }
                }),
                v2_release_receipt,
                require_independent_kernel: true,
            });
            if let Err(err) = strict_ok {
                last_prov_err = Some(err);
                continue;
            }
            let receipt_export = receipt
                .independent_kernel_recheck
                .as_ref()
                .map(|r| r.export_blake3.as_str());
            if rec.export_blake3.is_none() || receipt_export != rec.export_blake3.as_deref() {
                last_prov_err = Some(PccElfError::new(
                    "E_PCC_REPORT_EXPORT_MISMATCH",
                    format!(
                        "linked PCC receipt `{}` independent_kernel_recheck.export_blake3 ({receipt_export:?}) disagrees with pinned store record export_blake3 ({:?})",
                        receipt.fn_name, rec.export_blake3
                    ),
                ));
                continue;
            }
            require_independent_kernel
        };

        // R32 P1-A: Derive caller static step bound directly from the pinned record's authenticated
        // parsed SSA AST (NEVER copying an unauthenticated constant from offline JSON!).
        let derived_step_bound = compute_static_step_bound_opt(&parsed_fn.prog);
        let rec_layout = if expected_deps.is_empty() {
            AuthenticatedOuterLayout::PinnedAtomicNoCallees { derived_step_bound }
        } else {
            AuthenticatedOuterLayout::PinnedCompositeWithCallees { derived_step_bound }
        };
        let rec_outcome = (rec_layout, rec_ind_verified);
        if let Some(prev_outcome) = authenticated_layout {
            if prev_outcome != rec_outcome {
                return Err(PccElfError::new(
                    "E_PCC_REPORT_LAYOUT_MISMATCH",
                    format!(
                        "linked PCC receipt `{}` matched conflicting pinned store records ({prev_outcome:?} vs {rec_outcome:?})",
                        receipt.fn_name
                    ),
                ));
            }
        } else {
            authenticated_layout = Some(rec_outcome);
        }
    }

    if let Some(outcome) = authenticated_layout {
        Ok(outcome)
    } else if let Some(err) = last_prov_err {
        Err(err)
    } else if let Some(msg) = last_stmt_mismatch {
        Err(PccElfError::new("E_PCC_REPORT_STMT_MISMATCH", msg))
    } else if let Some(msg) = last_sem_mismatch {
        Err(PccElfError::new("E_PCC_REPORT_SEMANTICS_MISMATCH", msg))
    } else {
        Err(PccElfError::new(
            "E_PCC_REPORT_UNPINNED_OUTER_LAYOUT",
            format!(
                "linked PCC receipt `{}` produced no authenticated outer layout kind",
                receipt.fn_name
            ),
        ))
    }
}

/// Enforce authoritative pinned layout & provenance anchoring UNCONDITIONALLY for EVERY
/// `VerifyStoreWorldPccReceipt` (BOTH `ssa:*` AND built-in `wire_echo_be`/`kv_wire_tx`, BOTH
/// `callees.is_empty()` AND `!callees.is_empty()`, `R30 P1-F`, `R31 P1-1/P1-2`, `R34 P1-A/P1-B`):
/// 1. Every child's `body_subranges` MUST match either a compiled-in atomic leaf in
///    `CalleeRegistry::with_builtin_proved_kernels()` or an authenticated `StoreWorldCalleeRecord`
///    in `authority.store_world_callee_store` (`E_PCC_REPORT_UNPINNED_CHILD_LAYOUT` /
///    `E_PCC_REPORT_CHILD_LAYOUT_MISMATCH`).
/// 2. Physically disjoint outer authority (`R34 P1-A`):
///    - Built-in `StoreWorldProgram` receipts (`wire_echo_be`, `kv_wire_tx`) authenticate ONLY
///      against the non-callable hash-pinned `authority.builtin_sw_manifest`
///      (`PinnedBuiltinStoreWorldManifest` — ZERO `ssa_source` / `parsed_prog` / `entry_pre`),
///      AND verify canonical `frame_bytes`/`static_stack_bound_bytes`, canonical callee list,
///      exact built-in call-site sequence, and consumer-recomputed Lean `stmt_blake3`
///      (`E_PCC_REPORT_STMT_MISMATCH`).
///    - `ssa:<name>` receipts authenticate ONLY against the hash-pinned callable
///      `authority.store_world_callee_store` (`StoreWorldCalleeStore`), which physically forbids
///      built-in program names (`E_SW_STORE_INVALID`).
/// 3. Pinned independent-kernel provenance (`R34 P1-B`):
///    - `!pinned.independent_kernel_verified`: fails closed `E_PCC_REPORT_PROVENANCE_UNPINNED`
///      when `require_independent_kernel == true`, else withholds provenance credit (`false`).
///    - `pinned.independent_kernel_verified`: requires strict receipt provenance AND exact
///      `receipt.independent_kernel_recheck.export_blake3 == pinned.export_blake3`
///      (`E_PCC_REPORT_EXPORT_MISMATCH`).
fn verify_store_world_layout_authority(
    receipt: &VerifyStoreWorldPccReceipt,
    expected_bytes: &[u8],
    vaddr_start: u64,
    verified_code_ranges: &[VaddrRange],
    v2_release_receipt: Option<&OwnedV2ReleaseReceiptCheck>,
    authority: &PinnedLayoutAuthority,
    require_independent_kernel: bool,
) -> Result<bool, PccElfError> {
    // 1. Child `body_subranges` authority.
    for (idx, callee) in receipt.callees.iter().enumerate() {
        let VerifiedStoreWorldCalleeInfo {
            callee_idx: _,
            name,
            builtin_kind,
            ssa_blake3,
            raw_text_blake3,
            text_blake3,
            target_offset: _,
            byte_len,
            arity,
            static_stack_bytes,
            isa_required: _,
            body_subranges,
        } = callee;

        let builtin_match = authority.builtin_registry.all().iter().find(|rec| {
            let CalleeOrigin::Builtin { kind } = rec.origin else {
                return false;
            };
            let kind_ok = builtin_kind.is_none_or(|bk| bk == kind);
            kind_ok
                && rec.canonical_name == *name
                && rec.ssa_blake3 == *ssa_blake3
                && rec.raw_text_blake3 == *raw_text_blake3
                && rec.text_blake3 == *text_blake3
                && rec.text_bytes.len() == *byte_len
                && rec.arity == *arity
                && rec.static_stack_bytes == *static_stack_bytes
        });

        if let Some(rec) = builtin_match {
            if body_subranges != &rec.body_subranges {
                return Err(PccElfError::new(
                    "E_PCC_REPORT_CHILD_LAYOUT_MISMATCH",
                    format!(
                        "StoreWorld PCC receipt `{}` built-in leaf callee[{idx}] (`{name}`) body_subranges {:?} disagrees with canonical atomic layout {:?}",
                        receipt.fn_name, body_subranges, rec.body_subranges
                    ),
                ));
            }
            continue;
        }

        if builtin_kind.is_some() {
            return Err(PccElfError::new(
                "E_PCC_REPORT_UNPINNED_CHILD_LAYOUT",
                format!(
                    "StoreWorld PCC receipt `{}` callee[{idx}] (`{name}`) declares builtin_kind {:?} that does not match any compiled-in atomic leaf",
                    receipt.fn_name, builtin_kind
                ),
            ));
        }

        let Some(pinned) = &authority.store_world_callee_store else {
            return Err(PccElfError::new(
                "E_PCC_REPORT_UNPINNED_CHILD_LAYOUT",
                format!(
                    "StoreWorld PCC receipt `{}` non-builtin callee[{idx}] (`{name}`) requires a hash-pinned --store-world-callee-store + --expected-store-world-callee-store-blake3 to anchor body_subranges",
                    receipt.fn_name
                ),
            ));
        };

        let store_matches: Vec<&StoreWorldCalleeRecord> = pinned
            .store()
            .all()
            .iter()
            .filter(|rec| {
                rec.canonical_name == *name
                    && rec.ssa_blake3.as_str() == ssa_blake3
                    && rec.raw_text_blake3.as_str() == raw_text_blake3
                    && rec.text_blake3.as_str() == text_blake3
                    && rec.text_bytes.len() == *byte_len
                    && rec.arity == *arity
                    && rec.static_stack_bytes == *static_stack_bytes
                    && rec.semantics_closure_blake3 == receipt.semantics_blake3
            })
            .collect();

        if store_matches.is_empty() {
            return Err(PccElfError::new(
                "E_PCC_REPORT_UNPINNED_CHILD_LAYOUT",
                format!(
                    "StoreWorld PCC receipt `{}` callee[{idx}] (`{name}`, ssa=`{ssa_blake3}`, raw=`{raw_text_blake3}`) not found in pinned StoreWorld callee store `{}`",
                    receipt.fn_name,
                    pinned.store_blake3()
                ),
            ));
        }

        for rec in store_matches {
            if body_subranges != &rec.body_subranges {
                return Err(PccElfError::new(
                    "E_PCC_REPORT_CHILD_LAYOUT_MISMATCH",
                    format!(
                        "StoreWorld PCC receipt `{}` callee[{idx}] (`{name}`) body_subranges {:?} disagrees with pinned store record {:?}",
                        receipt.fn_name, body_subranges, rec.body_subranges
                    ),
                ));
            }
        }
    }

    // 2. Compute exact unmerged relative subranges from `verified_code_ranges`.
    let mut computed_relative_subranges = Vec::with_capacity(verified_code_ranges.len());
    for r in verified_code_ranges {
        let start_offset = r.vaddr_start.checked_sub(vaddr_start).ok_or_else(|| {
            PccElfError::new(
                "E_PCC_INVALID_VERIFIED_RANGE",
                format!(
                    "StoreWorld PCC receipt `{}` verified_code_range start 0x{:x} < vaddr_start 0x{vaddr_start:x}",
                    receipt.fn_name, r.vaddr_start
                ),
            )
        })?;
        let end_offset = r.vaddr_end.checked_sub(vaddr_start).ok_or_else(|| {
            PccElfError::new(
                "E_PCC_INVALID_VERIFIED_RANGE",
                format!(
                    "StoreWorld PCC receipt `{}` verified_code_range end 0x{:x} < vaddr_start 0x{vaddr_start:x}",
                    receipt.fn_name, r.vaddr_end
                ),
            )
        })?;
        computed_relative_subranges.push(CodeBodySubrange {
            start_offset,
            end_offset,
        });
    }

    let expected_caller_prefix = CodeBodySubrange {
        start_offset: 0,
        end_offset: receipt.caller_len as u64,
    };

    let canonical_builtin_prog = StoreWorldProgram::parse_cli(&receipt.program)
        .ok()
        .filter(|p| p.canonical_name() == receipt.program);

    // 3A. R34 P1-A + P1-B: Built-in `StoreWorldProgram` (`wire_echo_be` / `kv_wire_tx`)
    //     authenticates EXCLUSIVELY against the physically disjoint, non-callable
    //     `PinnedBuiltinStoreWorldManifest` (`--builtin-sw-manifest` +
    //     `--expected-builtin-sw-manifest-blake3`)!
    if let Some(builtin_prog) = canonical_builtin_prog {
        if receipt.ssa_blake3.is_some() {
            return Err(PccElfError::new(
                "E_PCC_REPORT_SPEC_IDENTITY_MISMATCH",
                format!(
                    "StoreWorld built-in `{}` receipt must not carry an ssa_blake3 digest",
                    builtin_prog.canonical_name()
                ),
            ));
        }

        let Some(pinned_builtin) = authority.pinned_builtin_sw_manifest() else {
            return Err(PccElfError::new(
                "E_PCC_REPORT_UNPINNED_OUTER_LAYOUT",
                format!(
                    "StoreWorld built-in PCC receipt `{}` (program=`{}`) requires a hash-pinned --builtin-sw-manifest + --expected-builtin-sw-manifest-blake3 (built-in StoreWorld programs are physically disjoint from callable --store-world-callee-store)",
                    receipt.fn_name, receipt.program
                ),
            ));
        };

        let outer_candidates: Vec<&PinnedBuiltinStoreWorldEntry> = pinned_builtin
            .entries()
            .iter()
            .filter(|entry| {
                let PinnedBuiltinStoreWorldEntry {
                    program: _,
                    fn_name,
                    code_blake3,
                    raw_text_blake3,
                    body_subranges: _,
                    static_stack_bound_bytes,
                    stmt_blake3: _,
                    semantics_blake3,
                    independent_kernel_verified: _,
                    export_blake3: _,
                } = entry;
                *fn_name == receipt.fn_name
                    && *raw_text_blake3 == receipt.raw_linked_text_blake3
                    && *code_blake3 == receipt.linked_text_blake3
                    && *static_stack_bound_bytes == receipt.static_stack_bound_bytes
                    && *semantics_blake3 == receipt.semantics_blake3
            })
            .collect();

        if outer_candidates.is_empty() {
            return Err(PccElfError::new(
                "E_PCC_REPORT_UNPINNED_OUTER_LAYOUT",
                format!(
                    "StoreWorld built-in PCC receipt `{}` (program=`{}`, raw=`{}`) not found in pinned built-in StoreWorld manifest `{}`",
                    receipt.fn_name,
                    receipt.program,
                    receipt.raw_linked_text_blake3,
                    pinned_builtin.manifest_blake3()
                ),
            ));
        }

        let spec_matches: Vec<&PinnedBuiltinStoreWorldEntry> = outer_candidates
            .into_iter()
            .filter(|entry| {
                entry.program == builtin_prog.canonical_name() && entry.program == receipt.program
            })
            .collect();

        if spec_matches.is_empty() {
            return Err(PccElfError::new(
                "E_PCC_REPORT_SPEC_IDENTITY_MISMATCH",
                format!(
                    "StoreWorld built-in PCC receipt `{}` (program=`{}`) disagrees with pinned built-in StoreWorld manifest `{}` spec identity",
                    receipt.fn_name,
                    receipt.program,
                    pinned_builtin.manifest_blake3()
                ),
            ));
        }

        // Canonical built-in structural checks (frame/stack/callees/call-sites) and consumer-owned
        // Lean `stmt_blake3` recomputation.
        if receipt.frame_bytes != builtin_prog.expected_frame_bytes()
            || receipt.static_stack_bound_bytes != builtin_prog.expected_static_stack_bound_bytes()
        {
            return Err(PccElfError::new(
                "E_PCC_REPORT_LAYOUT_MISMATCH",
                format!(
                    "StoreWorld built-in `{}` receipt frame/stack ({}/{}) disagrees with canonical ({}/{})",
                    builtin_prog.canonical_name(),
                    receipt.frame_bytes,
                    receipt.static_stack_bound_bytes,
                    builtin_prog.expected_frame_bytes(),
                    builtin_prog.expected_static_stack_bound_bytes()
                ),
            ));
        }
        let expected_names = builtin_prog.expected_callee_names();
        if receipt.callees.len() != expected_names.len()
            || receipt
                .callees
                .iter()
                .zip(expected_names.iter())
                .any(|(c, &expected_name)| c.name != expected_name)
        {
            return Err(PccElfError::new(
                "E_PCC_REPORT_LAYOUT_MISMATCH",
                format!(
                    "StoreWorld built-in `{}` receipt callees disagree with canonical callee list {:?}",
                    builtin_prog.canonical_name(),
                    expected_names
                ),
            ));
        }
        let expected_builtin_call_sites =
            collect_verified_store_world_builtin_call_sites(builtin_prog, &receipt.callees)
                .map_err(|e| {
                    PccElfError::new(
                        "E_PCC_REPORT_CALL_SITE_MISMATCH",
                        format!(
                            "StoreWorld built-in `{}` failed canonical call-site collection: {} ({})",
                            builtin_prog.canonical_name(),
                            e.code,
                            e.message
                        ),
                    )
                })?;
        if receipt.call_sites != expected_builtin_call_sites {
            return Err(PccElfError::new(
                "E_PCC_REPORT_CALL_SITE_MISMATCH",
                format!(
                    "StoreWorld built-in `{}` receipt call_sites ({} entries) disagree with canonical call-site sequence ({} entries)",
                    builtin_prog.canonical_name(),
                    receipt.call_sites.len(),
                    expected_builtin_call_sites.len()
                ),
            ));
        }

        let lean_src = render_store_world_pcc_lean_module(
            builtin_prog,
            &expected_bytes[..receipt.caller_len],
            expected_bytes,
            &receipt.callees,
        )?;
        let recomputed_stmt = blake3_domain(PCC_STORE_WORLD_STMT_DOMAIN, lean_src.as_bytes());

        let mut authenticated_ind: Option<bool> = None;
        let mut last_stmt_mismatch: Option<String> = None;
        let mut last_prov_err: Option<PccElfError> = None;

        for entry in spec_matches {
            let PinnedBuiltinStoreWorldEntry {
                program: _,
                fn_name: _,
                code_blake3: _,
                raw_text_blake3: _,
                body_subranges,
                static_stack_bound_bytes: _,
                stmt_blake3,
                semantics_blake3: _,
                independent_kernel_verified,
                export_blake3,
            } = entry;

            if body_subranges != &computed_relative_subranges {
                return Err(PccElfError::new(
                    "E_PCC_REPORT_LAYOUT_MISMATCH",
                    format!(
                        "StoreWorld built-in PCC receipt `{}` computed relative layout {:?} (caller_len={}) disagrees with pinned built-in manifest {:?}",
                        receipt.fn_name,
                        computed_relative_subranges,
                        receipt.caller_len,
                        body_subranges
                    ),
                ));
            }
            if body_subranges.first() != Some(&expected_caller_prefix) {
                return Err(PccElfError::new(
                    "E_PCC_REPORT_LAYOUT_MISMATCH",
                    format!(
                        "StoreWorld built-in PCC receipt `{}` caller prefix [0, {}) disagrees with pinned built-in manifest first subrange {:?}",
                        receipt.fn_name,
                        receipt.caller_len,
                        body_subranges.first()
                    ),
                ));
            }

            if *stmt_blake3 != receipt.stmt_blake3 || receipt.stmt_blake3 != recomputed_stmt {
                last_stmt_mismatch = Some(format!(
                    "StoreWorld built-in `{}` receipt stmt_blake3 ({}) disagrees with pinned manifest ({stmt_blake3}) / consumer Lean statement ({recomputed_stmt})",
                    builtin_prog.canonical_name(),
                    receipt.stmt_blake3
                ));
                continue;
            }

            // R34 P1-B: Enforce pinned independent-kernel provenance tier & export digest!
            let entry_ind_verified = if !*independent_kernel_verified {
                if require_independent_kernel {
                    last_prov_err = Some(PccElfError::new(
                        "E_PCC_REPORT_PROVENANCE_UNPINNED",
                        format!(
                            "StoreWorld built-in PCC receipt `{}` matched pinned manifest entry with independent_kernel_verified=false under --require-independent-kernel",
                            receipt.fn_name
                        ),
                    ));
                    continue;
                }
                false
            } else {
                let strict_ok = enforce_receipt_provenance(&StrictProvenanceCheck {
                    receipt_kind: "StoreWorld PCC",
                    fn_name: &receipt.fn_name,
                    trust_model: &receipt.trust_model,
                    semantics_blake3: &receipt.semantics_blake3,
                    semantics_pinned: is_pinned_store_world_semantics(&receipt.semantics_blake3),
                    lean_binary_sha256: &receipt.lean_binary_sha256,
                    ind_recheck: receipt.independent_kernel_recheck.as_ref().map(|ind| {
                        IndRecheckFields {
                            nanoda_passed: ind.nanoda_passed,
                            leanchecker_paranoid_passed: ind.leanchecker_paranoid_passed,
                            nanoda_declarations_checked: ind.nanoda_declarations_checked,
                            nanoda_stack_size_bytes: ind.nanoda_stack_size_bytes,
                            export_blake3: &ind.export_blake3,
                            leanexport_sha256: &ind.leanexport_sha256,
                            nanoda_sha256: &ind.nanoda_sha256,
                            leanchecker_paranoid_sha256: &ind.leanchecker_paranoid_sha256,
                            axioms: &ind.axioms,
                        }
                    }),
                    v2_release_receipt,
                    require_independent_kernel: true,
                });
                if let Err(err) = strict_ok {
                    last_prov_err = Some(err);
                    continue;
                }
                let receipt_export = receipt
                    .independent_kernel_recheck
                    .as_ref()
                    .map(|r| r.export_blake3.as_str());
                if export_blake3.is_none() || receipt_export != export_blake3.as_deref() {
                    last_prov_err = Some(PccElfError::new(
                        "E_PCC_REPORT_EXPORT_MISMATCH",
                        format!(
                            "StoreWorld built-in PCC receipt `{}` independent_kernel_recheck.export_blake3 ({receipt_export:?}) disagrees with pinned manifest export_blake3 ({export_blake3:?})",
                            receipt.fn_name
                        ),
                    ));
                    continue;
                }
                require_independent_kernel
            };

            if let Some(prev_ind) = authenticated_ind {
                if prev_ind != entry_ind_verified {
                    return Err(PccElfError::new(
                        "E_PCC_REPORT_LAYOUT_MISMATCH",
                        format!(
                            "StoreWorld built-in PCC receipt `{}` matched conflicting pinned built-in manifest entries ({prev_ind} vs {entry_ind_verified})",
                            receipt.fn_name
                        ),
                    ));
                }
            } else {
                authenticated_ind = Some(entry_ind_verified);
            }
        }

        return if let Some(ind_ok) = authenticated_ind {
            Ok(ind_ok)
        } else if let Some(err) = last_prov_err {
            Err(err)
        } else if let Some(msg) = last_stmt_mismatch {
            Err(PccElfError::new("E_PCC_REPORT_STMT_MISMATCH", msg))
        } else {
            Err(PccElfError::new(
                "E_PCC_REPORT_UNPINNED_OUTER_LAYOUT",
                format!(
                    "StoreWorld built-in PCC receipt `{}` produced no authenticated pinned manifest entry",
                    receipt.fn_name
                ),
            ))
        };
    }

    // 3B. `ssa:<name>` StoreWorld receipts authenticate EXCLUSIVELY against hash-pinned
    //     `PinnedStoreWorldCalleeStore` (`--store-world-callee-store` +
    //     `--expected-store-world-callee-store-blake3`).
    if !receipt.program.starts_with("ssa:") {
        return Err(PccElfError::new(
            "E_PCC_REPORT_SPEC_IDENTITY_MISMATCH",
            format!(
                "StoreWorld receipt `{}` has unrecognized program `{}`",
                receipt.fn_name, receipt.program
            ),
        ));
    }

    let Some(pinned) = &authority.store_world_callee_store else {
        return Err(PccElfError::new(
            "E_PCC_REPORT_UNPINNED_OUTER_LAYOUT",
            format!(
                "StoreWorld PCC receipt `{}` (program=`{}`) requires a hash-pinned --store-world-callee-store + --expected-store-world-callee-store-blake3 to anchor outer caller_len, layout, and callee set",
                receipt.fn_name, receipt.program
            ),
        ));
    };

    let Some(ssa_h) = receipt.ssa_blake3.as_deref() else {
        return Err(PccElfError::new(
            "E_PCC_REPORT_SPEC_IDENTITY_MISMATCH",
            format!(
                "StoreWorld SSA receipt `{}` (program=`{}`) missing required ssa_blake3 for outer spec identity",
                receipt.fn_name, receipt.program
            ),
        ));
    };

    // Stage 1: Locate machine-code / structural candidates in the hash-pinned StoreWorld store.
    let outer_candidates: Vec<&StoreWorldCalleeRecord> = pinned
        .store()
        .all()
        .iter()
        .filter(|rec| {
            rec.canonical_name == receipt.fn_name
                && rec.raw_text_blake3.as_str() == receipt.raw_linked_text_blake3
                && rec.text_blake3.as_str() == receipt.linked_text_blake3
                && rec.text_bytes.len() == expected_bytes.len()
                && rec.frame_bytes == receipt.frame_bytes
                && rec.static_stack_bytes == receipt.static_stack_bound_bytes
                && rec.semantics_closure_blake3 == receipt.semantics_blake3
        })
        .collect();

    if outer_candidates.is_empty() {
        return Err(PccElfError::new(
            "E_PCC_REPORT_UNPINNED_OUTER_LAYOUT",
            format!(
                "StoreWorld PCC receipt `{}` (program=`{}`, ssa={:?}, raw=`{}`) not found in pinned StoreWorld callee store `{}`",
                receipt.fn_name,
                receipt.program,
                receipt.ssa_blake3,
                receipt.raw_linked_text_blake3,
                pinned.store_blake3()
            ),
        ));
    }

    // Stage 2 (R32 P1-C): Strict spec-identity binding (`program` + `ssa_blake3`).
    let spec_matches: Vec<&StoreWorldCalleeRecord> = outer_candidates
        .into_iter()
        .filter(|rec| rec.program == receipt.program && rec.ssa_blake3.as_str() == ssa_h)
        .collect();

    if spec_matches.is_empty() {
        return Err(PccElfError::new(
            "E_PCC_REPORT_SPEC_IDENTITY_MISMATCH",
            format!(
                "StoreWorld PCC receipt `{}` (program=`{}`, ssa={:?}) disagrees with pinned StoreWorld store `{}` spec identity",
                receipt.fn_name,
                receipt.program,
                receipt.ssa_blake3,
                pinned.store_blake3()
            ),
        ));
    }

    let mut authenticated_ind: Option<bool> = None;
    let mut last_stmt_mismatch: Option<String> = None;
    let mut last_prov_err: Option<PccElfError> = None;

    for rec in &spec_matches {
        let StoreWorldCalleeOrigin::CertifiedStoreWorld {
            depth: _,
            lean_module: _,
            lean_callee_fn: _,
            lean_contract_theorem: _,
            lean_frame_theorem: _,
            lean_resource_theorem: _,
            olean_dir: _,
            olean_blake3: _,
            callee_target_offsets,
            parsed_prog,
        } = &rec.origin
        else {
            return Err(PccElfError::new(
                "E_PCC_REPORT_LAYOUT_MISMATCH",
                format!(
                    "StoreWorld PCC receipt `{}` matched non-CertifiedStoreWorld store record",
                    receipt.fn_name
                ),
            ));
        };

        if rec.body_subranges != computed_relative_subranges {
            return Err(PccElfError::new(
                "E_PCC_REPORT_LAYOUT_MISMATCH",
                format!(
                    "StoreWorld PCC receipt `{}` computed relative layout {:?} (caller_len={}) disagrees with pinned store record {:?}",
                    receipt.fn_name, computed_relative_subranges, receipt.caller_len, rec.body_subranges
                ),
            ));
        }

        if rec.body_subranges.first() != Some(&expected_caller_prefix) {
            return Err(PccElfError::new(
                "E_PCC_REPORT_LAYOUT_MISMATCH",
                format!(
                    "StoreWorld PCC receipt `{}` caller prefix [0, {}) disagrees with pinned store first subrange {:?}",
                    receipt.fn_name,
                    receipt.caller_len,
                    rec.body_subranges.first()
                ),
            ));
        }

        let expected_callees = parsed_prog.unified_link_callees();
        if expected_callees.len() != receipt.callees.len() {
            return Err(PccElfError::new(
                "E_PCC_REPORT_LAYOUT_MISMATCH",
                format!(
                    "StoreWorld PCC receipt `{}` declares {} callee(s) but pinned store record requires {} callee dependency(ies)",
                    receipt.fn_name,
                    receipt.callees.len(),
                    expected_callees.len()
                ),
            ));
        }

        if expected_callees.is_empty() {
            if rec.body_subranges.len() != 1 || receipt.caller_len != expected_bytes.len() {
                return Err(PccElfError::new(
                    "E_PCC_REPORT_LAYOUT_MISMATCH",
                    format!(
                        "StoreWorld PCC receipt `{}` zero-callee store record must have single full-body subrange (got {:?}, caller_len={}, len={})",
                        receipt.fn_name,
                        rec.body_subranges,
                        receipt.caller_len,
                        expected_bytes.len()
                    ),
                ));
            }
        } else if rec.body_subranges.len() <= 1 {
            return Err(PccElfError::new(
                "E_PCC_REPORT_LAYOUT_MISMATCH",
                format!(
                    "StoreWorld PCC receipt `{}` composite store record with {} dependencies must carry > 1 unmerged body_subranges (got {:?})",
                    receipt.fn_name,
                    expected_callees.len(),
                    rec.body_subranges
                ),
            ));
        }

        for (dep_idx, (exp, act)) in expected_callees
            .iter()
            .zip(receipt.callees.iter())
            .enumerate()
        {
            let VerifiedStoreWorldCalleeInfo {
                callee_idx: act_idx,
                name: act_name,
                builtin_kind: act_builtin_kind,
                ssa_blake3: act_ssa,
                raw_text_blake3: act_raw,
                text_blake3: act_text,
                target_offset: _,
                byte_len: act_len,
                arity: act_arity,
                static_stack_bytes: act_stack,
                isa_required: _,
                body_subranges: act_subranges,
            } = act;
            let origin_and_subranges_ok = match exp {
                UnifiedStoreWorldCallee::Builtin(b) => {
                    let kind_ok = act_builtin_kind
                        .is_none_or(|bk| b.origin == CalleeOrigin::Builtin { kind: bk });
                    kind_ok && act_subranges == &b.body_subranges
                }
                UnifiedStoreWorldCallee::StoreWorld(_) => act_builtin_kind.is_none(),
            };
            if exp.callee_idx() != *act_idx
                || exp.canonical_name() != act_name.as_str()
                || exp.ssa_blake3() != act_ssa.as_str()
                || exp.raw_text_blake3() != act_raw.as_str()
                || exp.text_blake3() != act_text.as_str()
                || exp.text_bytes().len() != *act_len
                || exp.arity() != *act_arity
                || exp.static_stack_bytes() != *act_stack
                || !origin_and_subranges_ok
            {
                return Err(PccElfError::new(
                    "E_PCC_REPORT_LAYOUT_MISMATCH",
                    format!(
                        "StoreWorld PCC receipt `{}` callee[{dep_idx}] (`{act_name}`) disagrees with pinned store dependency `{}`",
                        receipt.fn_name,
                        exp.canonical_name()
                    ),
                ));
            }
        }

        if !callee_target_offsets.is_empty() {
            let actual_offsets: Vec<(usize, usize)> = receipt
                .callees
                .iter()
                .map(|c| (c.callee_idx, c.target_offset))
                .collect();
            if callee_target_offsets != &actual_offsets {
                return Err(PccElfError::new(
                    "E_PCC_REPORT_LAYOUT_MISMATCH",
                    format!(
                        "StoreWorld PCC receipt `{}` callee target offsets {actual_offsets:?} disagree with pinned store offsets {callee_target_offsets:?}",
                        receipt.fn_name
                    ),
                ));
            }
        }

        // R32 P2-B: Authenticate exact call-site sequence directly against pinned record's parsed
        // SSA AST!
        let expected_call_sites =
            collect_verified_store_world_ssa_call_sites(parsed_prog.body(), &receipt.callees)
                .map_err(|e| {
                    PccElfError::new(
                        "E_PCC_REPORT_CALL_SITE_MISMATCH",
                        format!(
                            "StoreWorld PCC receipt `{}` failed pinned AST call-site collection: {} ({})",
                            receipt.fn_name, e.code, e.message
                        ),
                    )
                })?;
        if receipt.call_sites != expected_call_sites {
            return Err(PccElfError::new(
                "E_PCC_REPORT_CALL_SITE_MISMATCH",
                format!(
                    "StoreWorld PCC receipt `{}` call_sites ({} entries) disagree with pinned AST call-site sequence ({} entries)",
                    receipt.fn_name,
                    receipt.call_sites.len(),
                    expected_call_sites.len()
                ),
            ));
        }

        // Stage 3 (R32 P1-C): Strict proved Lean `stmt_blake3` commitment against pinned record!
        if rec.stmt_blake3 != receipt.stmt_blake3 {
            last_stmt_mismatch = Some(format!(
                "StoreWorld PCC receipt `{}` (program=`{}`) stmt_blake3 `{}` disagrees with pinned StoreWorld store `{}` (`{}`)",
                receipt.fn_name,
                receipt.program,
                receipt.stmt_blake3,
                pinned.store_blake3(),
                rec.stmt_blake3
            ));
            continue;
        }

        // Stage 4 (R34 P1-B): Enforce pinned independent-kernel provenance tier & export digest!
        let rec_ind_verified = if !rec.independent_kernel_verified {
            if require_independent_kernel {
                last_prov_err = Some(PccElfError::new(
                    "E_PCC_REPORT_PROVENANCE_UNPINNED",
                    format!(
                        "StoreWorld PCC receipt `{}` matched pinned store record with independent_kernel_verified=false under --require-independent-kernel",
                        receipt.fn_name
                    ),
                ));
                continue;
            }
            false
        } else {
            let strict_ok = enforce_receipt_provenance(&StrictProvenanceCheck {
                receipt_kind: "StoreWorld PCC",
                fn_name: &receipt.fn_name,
                trust_model: &receipt.trust_model,
                semantics_blake3: &receipt.semantics_blake3,
                semantics_pinned: is_pinned_store_world_semantics(&receipt.semantics_blake3),
                lean_binary_sha256: &receipt.lean_binary_sha256,
                ind_recheck: receipt.independent_kernel_recheck.as_ref().map(|ind| {
                    IndRecheckFields {
                        nanoda_passed: ind.nanoda_passed,
                        leanchecker_paranoid_passed: ind.leanchecker_paranoid_passed,
                        nanoda_declarations_checked: ind.nanoda_declarations_checked,
                        nanoda_stack_size_bytes: ind.nanoda_stack_size_bytes,
                        export_blake3: &ind.export_blake3,
                        leanexport_sha256: &ind.leanexport_sha256,
                        nanoda_sha256: &ind.nanoda_sha256,
                        leanchecker_paranoid_sha256: &ind.leanchecker_paranoid_sha256,
                        axioms: &ind.axioms,
                    }
                }),
                v2_release_receipt,
                require_independent_kernel: true,
            });
            if let Err(err) = strict_ok {
                last_prov_err = Some(err);
                continue;
            }
            let receipt_export = receipt
                .independent_kernel_recheck
                .as_ref()
                .map(|r| r.export_blake3.as_str());
            if rec.export_blake3.is_none() || receipt_export != rec.export_blake3.as_deref() {
                last_prov_err = Some(PccElfError::new(
                    "E_PCC_REPORT_EXPORT_MISMATCH",
                    format!(
                        "StoreWorld PCC receipt `{}` independent_kernel_recheck.export_blake3 ({receipt_export:?}) disagrees with pinned store record export_blake3 ({:?})",
                        receipt.fn_name, rec.export_blake3
                    ),
                ));
                continue;
            }
            require_independent_kernel
        };

        if let Some(prev_ind) = authenticated_ind {
            if prev_ind != rec_ind_verified {
                return Err(PccElfError::new(
                    "E_PCC_REPORT_LAYOUT_MISMATCH",
                    format!(
                        "StoreWorld PCC receipt `{}` matched conflicting pinned store records ({prev_ind} vs {rec_ind_verified})",
                        receipt.fn_name
                    ),
                ));
            }
        } else {
            authenticated_ind = Some(rec_ind_verified);
        }
    }

    if let Some(ind_ok) = authenticated_ind {
        Ok(ind_ok)
    } else if let Some(err) = last_prov_err {
        Err(err)
    } else if let Some(msg) = last_stmt_mismatch {
        Err(PccElfError::new("E_PCC_REPORT_STMT_MISMATCH", msg))
    } else {
        Err(PccElfError::new(
            "E_PCC_REPORT_UNPINNED_OUTER_LAYOUT",
            format!(
                "StoreWorld PCC receipt `{}` produced no authenticated pinned store record",
                receipt.fn_name
            ),
        ))
    }
}

/// Enforce exact consistency between `VerifyMemPccReceipt`'s serialized ISA disclosure booleans
/// (`requires_avx2_popcnt`, `requires_avx512bw`) and the canonical requirements of
/// `receipt.proof_mode` (`R44-P2-3`, `R45-P2-2`).
pub(crate) fn verify_mem_receipt_isa_consistency(
    receipt: &VerifyMemPccReceipt,
) -> Result<(), PccElfError> {
    if receipt.requires_avx2_popcnt != receipt.proof_mode.requires_avx2_popcnt()
        || receipt.requires_avx512bw != receipt.proof_mode.requires_avx512bw()
    {
        return Err(PccElfError::new(
            "E_PCC_REPORT_ISA_MISMATCH",
            format!(
                "memory receipt ISA disclosure (requires_avx2_popcnt={}, requires_avx512bw={}) disagrees with proof_mode `{}` (expected requires_avx2_popcnt={}, requires_avx512bw={})",
                receipt.requires_avx2_popcnt,
                receipt.requires_avx512bw,
                receipt.proof_mode.as_str(),
                receipt.proof_mode.requires_avx2_popcnt(),
                receipt.proof_mode.requires_avx512bw(),
            ),
        ));
    }
    Ok(())
}

/// Authenticate a `VerifyMemPccReceipt` (`PCC_MEM_PROOF_SCHEMA` / `PCC_MEM_PROOF_SCHEMA_V3`)
/// against a hash-pinned `PinnedMemProofManifest` (`R32 P1-B`, `R33 P1-3`, `R33 P2-2/P2-3`,
/// `R44-P2-3`), returning consumer-derived `(step_bound, bounded_step_bound,
/// independent_kernel_verified)`:
/// 0. Enforces exact ISA disclosure consistency between `(receipt.requires_avx2_popcnt,
///    receipt.requires_avx512bw)` and `receipt.proof_mode` (`E_PCC_REPORT_ISA_MISMATCH`).
/// 1. Requires `authority.pinned_mem_manifest` to be present and contain a matching entry for
///    `(fn_name, text_blake3, stmt_blake3, semantics_blake3, proof_mode, fuel)`
///    (`E_PCC_REPORT_UNPINNED_MEM_PROOF`).
/// 2. Recomputes `compute_mem_ssa_blake3(&entry.ssa_source)` and requires equality with
///    `receipt.ssa_blake3` (`E_PCC_REPORT_MEM_SPEC_MISMATCH`).
/// 3. Parses `entry.ssa_source` into `PccMemFunction`, validates bounded length lists BEFORE
///    rendering (`E_PCC_MEM_BOUNDED_LENGTHS_INVALID`), and enforces `ssa_fn.has_loop` vs
///    `(entry.proof_mode, receipt.proof_scope)` (`E_PCC_REPORT_MEM_SCOPE_MISMATCH`).
/// 4. Recomputes the consumer-owned Lean `stmt_blake3` directly from `(entry.proof_mode,
///    expected_bytes, &ssa_fn, &receipt.bounded_lengths, receipt.max_unroll, entry.fuel)` and
///    requires `recomputed_stmt == entry.stmt_blake3 == receipt.stmt_blake3`
///    (`E_PCC_REPORT_STMT_MISMATCH`).
/// 5. Enforces pinned independent-kernel provenance tier & `export_blake3` (`R33 P1-3`):
///    - `!entry.independent_kernel_verified`: fails closed `E_PCC_REPORT_MEM_PROVENANCE_UNPINNED`
///      when `require_independent_kernel == true`, else withholds provenance credit (`false`).
///    - `entry.independent_kernel_verified`: requires `enforce_receipt_provenance(..., true)` AND
///      exact `receipt.independent_kernel_recheck.export_blake3 == entry.export_blake3`
///      (`E_PCC_REPORT_MEM_EXPORT_MISMATCH`).
fn verify_mem_manifest_authority(
    receipt: &VerifyMemPccReceipt,
    expected_bytes: &[u8],
    authority: &PinnedLayoutAuthority,
    require_independent_kernel: bool,
) -> Result<(Option<u64>, Option<u64>, bool), PccElfError> {
    verify_mem_receipt_isa_consistency(receipt)?;

    let Some(manifest) = authority.pinned_mem_manifest() else {
        return Err(PccElfError::new(
            "E_PCC_REPORT_UNPINNED_MEM_PROOF",
            format!(
                "mem PCC receipt `{}` requires a hash-pinned --mem-manifest + --expected-mem-manifest-blake3",
                receipt.fn_name
            ),
        ));
    };

    let candidates: Vec<&PinnedMemProofEntry> = manifest
        .entries()
        .iter()
        .filter(|entry| {
            let PinnedMemProofEntry {
                fn_name,
                ssa_source: _,
                proof_mode,
                fuel,
                text_blake3,
                stmt_blake3: _,
                semantics_blake3,
                independent_kernel_verified: _,
                export_blake3: _,
            } = entry;
            *fn_name == receipt.fn_name
                && *proof_mode == receipt.proof_mode
                && *fuel == receipt.fuel
                && *text_blake3 == receipt.text_blake3
                && *semantics_blake3 == receipt.semantics_blake3
        })
        .collect();

    if candidates.is_empty() {
        return Err(PccElfError::new(
            "E_PCC_REPORT_UNPINNED_MEM_PROOF",
            format!(
                "mem PCC receipt `{}` (mode={:?}, fuel={}, text=`{}`, sem=`{}`) not found in pinned mem manifest `{}`",
                receipt.fn_name,
                receipt.proof_mode,
                receipt.fuel,
                receipt.text_blake3,
                receipt.semantics_blake3,
                manifest.manifest_blake3()
            ),
        ));
    }

    let spec_matches: Vec<&PinnedMemProofEntry> = candidates
        .into_iter()
        .filter(|entry| compute_mem_ssa_blake3(&entry.ssa_source) == receipt.ssa_blake3)
        .collect();

    if spec_matches.is_empty() {
        return Err(PccElfError::new(
            "E_PCC_REPORT_MEM_SPEC_MISMATCH",
            format!(
                "mem PCC receipt `{}` ssa_blake3 `{}` disagrees with pinned mem manifest `{}` ssa_source",
                receipt.fn_name,
                receipt.ssa_blake3,
                manifest.manifest_blake3()
            ),
        ));
    }

    let mut derived_result: Option<(Option<u64>, Option<u64>, bool)> = None;
    let mut last_stmt_mismatch: Option<String> = None;
    let mut last_prov_err: Option<PccElfError> = None;
    for entry in spec_matches {
        let ssa_fn = parse_mem_ssa_for_report(&entry.ssa_source, &entry.fn_name).map_err(|e| {
            PccElfError::new(
                "E_PCC_REPORT_MEM_SPEC_MISMATCH",
                format!(
                    "pinned mem manifest entry `{}` failed SSA parse: {} ({})",
                    entry.fn_name, e.code, e.message
                ),
            )
        })?;

        if entry.proof_mode.is_unbounded() {
            if has_nested_loop(&ssa_fn.stmts) {
                return Err(PccElfError::new(
                    "E_PCC_MEM_NESTED_LOOP_UNSUPPORTED",
                    format!(
                        "mem PCC receipt `{}` contains nested source loops, which are unsupported in unbounded mode {:?}",
                        receipt.fn_name, entry.proof_mode
                    ),
                ));
            }
            if !ssa_fn.has_loop {
                return Err(PccElfError::new(
                    "E_PCC_REPORT_MEM_SCOPE_MISMATCH",
                    format!(
                        "mem PCC receipt `{}` claims unbounded mode {:?} for loop-free SSA function",
                        receipt.fn_name, entry.proof_mode
                    ),
                ));
            }
            if !receipt.bounded_lengths.is_empty() {
                return Err(PccElfError::new(
                    "E_PCC_MEM_BOUNDED_LENGTHS_INVALID",
                    format!(
                        "mem PCC receipt `{}` unbounded mode {:?} must have empty bounded_lengths (got {:?})",
                        receipt.fn_name, entry.proof_mode, receipt.bounded_lengths
                    ),
                ));
            }
            // R39-P2-6: Live unbounded verification always emits `max_unroll == 0`; reject any
            // non-zero `max_unroll` on offline unbounded receipts!
            if receipt.max_unroll != 0 {
                return Err(PccElfError::new(
                    "E_PCC_MEM_BOUNDED_LENGTHS_INVALID",
                    format!(
                        "mem PCC receipt `{}` unbounded mode {:?} must have max_unroll == 0 (got {})",
                        receipt.fn_name, entry.proof_mode, receipt.max_unroll
                    ),
                ));
            }
            if receipt.proof_scope
                != (ProofScope::Unbounded {
                    max_admissible_len: DEFAULT_UNBOUNDED_MAX_ADMISSIBLE_LEN,
                })
            {
                return Err(PccElfError::new(
                    "E_PCC_REPORT_MEM_SCOPE_MISMATCH",
                    format!(
                        "mem PCC receipt `{}` unbounded mode {:?} disagrees with proof_scope {:?}",
                        receipt.fn_name, entry.proof_mode, receipt.proof_scope
                    ),
                ));
            }
        } else {
            // `ProofMode::Bounded`: enforce bounded-length validity BEFORE rendering (`R33 P2-2/P2-3`)
            // and exact match between AST `has_loop` and `proof_scope`.
            if entry.fuel == 0 {
                return Err(PccElfError::new(
                    "E_PCC_REPORT_MEM_SCOPE_MISMATCH",
                    format!(
                        "mem PCC receipt `{}` bounded mode requires positive fuel (got 0)",
                        receipt.fn_name
                    ),
                ));
            }
            if ssa_fn.has_loop {
                match &receipt.proof_scope {
                    ProofScope::Bounded { lengths } => {
                        validate_mem_bounded_lengths(lengths, true)?;
                        validate_mem_bounded_lengths(&receipt.bounded_lengths, true)?;
                        if lengths != &receipt.bounded_lengths {
                            return Err(PccElfError::new(
                                "E_PCC_REPORT_MEM_SCOPE_MISMATCH",
                                format!(
                                    "mem PCC receipt `{}` proof_scope Bounded lengths {:?} disagree with bounded_lengths {:?}",
                                    receipt.fn_name, lengths, receipt.bounded_lengths
                                ),
                            ));
                        }
                    }
                    other => {
                        return Err(PccElfError::new(
                            "E_PCC_REPORT_MEM_SCOPE_MISMATCH",
                            format!(
                                "mem PCC receipt `{}` has loop in pinned SSA AST but claims incompatible proof_scope {other:?} (expected Bounded {{ lengths: {:?} }})",
                                receipt.fn_name, receipt.bounded_lengths
                            ),
                        ));
                    }
                }
            } else {
                // R37-P2-4: Loop-free receipts MUST carry empty `bounded_lengths` (never strip
                // non-empty lengths during offline recomputation!).
                if !receipt.bounded_lengths.is_empty() {
                    return Err(PccElfError::new(
                        "E_PCC_MEM_BOUNDED_LENGTHS_INVALID",
                        format!(
                            "mem PCC receipt `{}` is loop-free in pinned SSA AST but carries non-empty bounded_lengths {:?}",
                            receipt.fn_name, receipt.bounded_lengths
                        ),
                    ));
                }
                if receipt.proof_scope != ProofScope::LoopFree {
                    return Err(PccElfError::new(
                        "E_PCC_REPORT_MEM_SCOPE_MISMATCH",
                        format!(
                            "mem PCC receipt `{}` is loop-free in pinned SSA AST but claims proof_scope {:?} (expected LoopFree)",
                            receipt.fn_name, receipt.proof_scope
                        ),
                    ));
                }
            }
        }

        let recomputed_stmt = recompute_mem_stmt_blake3(
            entry.proof_mode,
            expected_bytes,
            &ssa_fn,
            &receipt.bounded_lengths,
            receipt.max_unroll,
            entry.fuel,
        )
        .map_err(|e| {
            if e.code == "E_PCC_MEM_VACUOUS_ENTRY_FRAME"
                || e.code == "E_PCC_MEM_NESTED_LOOP_UNSUPPORTED"
                || e.code == "E_PCC_MEM_BOUNDED_LENGTHS_INVALID"
                || e.code == "E_PCC_MEM_INVALID_AST_INVARIANT"
            {
                e
            } else {
                PccElfError::new(
                    "E_PCC_REPORT_STMT_MISMATCH",
                    format!(
                        "mem PCC receipt `{}` failed consumer Lean stmt_blake3 recomputation: {} ({})",
                        receipt.fn_name, e.code, e.message
                    ),
                )
            }
        })?;
        if recomputed_stmt != entry.stmt_blake3 || recomputed_stmt != receipt.stmt_blake3 {
            last_stmt_mismatch = Some(format!(
                "mem PCC receipt `{}` stmt_blake3 `{}` disagrees with pinned entry `{}` / consumer-recomputed `{recomputed_stmt}`",
                receipt.fn_name, receipt.stmt_blake3, entry.stmt_blake3
            ));
            continue;
        }

        // R33 P1-3: Enforce pinned independent-kernel provenance tier & export digest!
        let entry_ind_verified = if !entry.independent_kernel_verified {
            if require_independent_kernel {
                last_prov_err = Some(PccElfError::new(
                    "E_PCC_REPORT_MEM_PROVENANCE_UNPINNED",
                    format!(
                        "mem PCC receipt `{}` matched pinned manifest entry with independent_kernel_verified=false under --require-independent-kernel",
                        receipt.fn_name
                    ),
                ));
                continue;
            }
            false
        } else {
            let strict_ok = enforce_receipt_provenance(&StrictProvenanceCheck {
                receipt_kind: "mem PCC",
                fn_name: &receipt.fn_name,
                trust_model: &receipt.trust_model,
                semantics_blake3: &receipt.semantics_blake3,
                semantics_pinned: is_pinned_mem_semantics_for_mode(
                    receipt.proof_mode,
                    &receipt.semantics_blake3,
                ),
                lean_binary_sha256: &receipt.lean_binary_sha256,
                ind_recheck: receipt.independent_kernel_recheck.as_ref().map(|ind| {
                    IndRecheckFields {
                        nanoda_passed: ind.nanoda_passed,
                        leanchecker_paranoid_passed: ind.leanchecker_paranoid_passed,
                        nanoda_declarations_checked: ind.nanoda_declarations_checked,
                        nanoda_stack_size_bytes: ind.nanoda_stack_size_bytes,
                        export_blake3: &ind.export_blake3,
                        leanexport_sha256: &ind.leanexport_sha256,
                        nanoda_sha256: &ind.nanoda_sha256,
                        leanchecker_paranoid_sha256: &ind.leanchecker_paranoid_sha256,
                        axioms: &ind.axioms,
                    }
                }),
                v2_release_receipt: None,
                require_independent_kernel: true,
            });
            if let Err(err) = strict_ok {
                last_prov_err = Some(err);
                continue;
            }
            let receipt_export = receipt
                .independent_kernel_recheck
                .as_ref()
                .map(|r| r.export_blake3.as_str());
            if receipt_export != entry.export_blake3.as_deref() {
                last_prov_err = Some(PccElfError::new(
                    "E_PCC_REPORT_MEM_EXPORT_MISMATCH",
                    format!(
                        "mem PCC receipt `{}` independent_kernel_recheck.export_blake3 ({receipt_export:?}) disagrees with pinned manifest export_blake3 ({:?})",
                        receipt.fn_name, entry.export_blake3
                    ),
                ));
                continue;
            }
            require_independent_kernel
        };

        let (step_b, bounded_b) = match entry.proof_mode {
            ProofMode::Bounded if entry.fuel > 0 => {
                if !ssa_fn.has_loop {
                    (Some(entry.fuel as u64), None)
                } else {
                    (None, Some(entry.fuel as u64))
                }
            }
            _ => (None, None),
        };
        let entry_res = (step_b, bounded_b, entry_ind_verified);
        if let Some(prev) = derived_result {
            if prev != entry_res {
                return Err(PccElfError::new(
                    "E_PCC_REPORT_MEM_SCOPE_MISMATCH",
                    format!(
                        "mem PCC receipt `{}` matched conflicting pinned manifest entries ({prev:?} vs {entry_res:?})",
                        receipt.fn_name
                    ),
                ));
            }
        } else {
            derived_result = Some(entry_res);
        }
    }

    if let Some(res) = derived_result {
        Ok(res)
    } else if let Some(err) = last_prov_err {
        Err(err)
    } else if let Some(msg) = last_stmt_mismatch {
        Err(PccElfError::new("E_PCC_REPORT_STMT_MISMATCH", msg))
    } else {
        Err(PccElfError::new(
            "E_PCC_REPORT_UNPINNED_MEM_PROOF",
            format!(
                "mem PCC receipt `{}` produced no authenticated pinned manifest entry",
                receipt.fn_name
            ),
        ))
    }
}

/// Authenticate a `VerifyElfPccReceipt` (`PCC_PROOF_SCHEMA`) against a dedicated hash-pinned
/// `PinnedScalarElfProofManifest` (`R33 P1-1`), returning consumer-authenticated
/// `(expected_ssa_blake3, expected_proof_cache_key, authenticated_semantics_blake3)`:
/// 1. Requires `authority.pinned_scalar_manifest` to contain an entry matching
///    `(fn_name, text_blake3, semantics_blake3, lean_version)` (`E_PCC_REPORT_UNPINNED_SCALAR_PROOF`).
/// 2. Recomputes `expected_ssa = noble_ssa::pcc_ssa::hash_pcc_ssa_source(&entry.ssa_source)`
///    (`noble-pcc-ssa/v1`) and requires `receipt.ssa_blake3 == expected_ssa`
///    (`E_PCC_REPORT_SCALAR_SPEC_MISMATCH`).
/// 3. Recomputes `expected_cache_key = compute_proof_cache_key(&expected_ssa, &entry.text_blake3,
///    &entry.semantics_blake3, &entry.lean_version)` and requires
///    `entry.proof_cache_key == expected_cache_key && receipt.proof_cache_key == expected_cache_key`
///    (`E_PCC_REPORT_SCALAR_CACHE_KEY_MISMATCH`).
fn verify_scalar_elf_pcc_authority(
    receipt: &VerifyElfPccReceipt,
    authority: &PinnedLayoutAuthority,
) -> Result<(String, String, String), PccElfError> {
    let Some(manifest) = authority.pinned_scalar_manifest() else {
        return Err(PccElfError::new(
            "E_PCC_REPORT_UNPINNED_SCALAR_PROOF",
            format!(
                "scalar ELF PCC receipt `{}` requires a hash-pinned --scalar-manifest + --expected-scalar-manifest-blake3",
                receipt.fn_name
            ),
        ));
    };

    let candidates: Vec<&PinnedScalarElfProofEntry> = manifest
        .entries()
        .iter()
        .filter(|entry| {
            let PinnedScalarElfProofEntry {
                fn_name,
                ssa_source: _,
                text_blake3,
                semantics_blake3,
                lean_version,
                proof_cache_key: _,
            } = entry;
            *fn_name == receipt.fn_name
                && *text_blake3 == receipt.text_blake3
                && *semantics_blake3 == receipt.semantics_blake3
                && *lean_version == receipt.lean_version
        })
        .collect();

    if candidates.is_empty() {
        return Err(PccElfError::new(
            "E_PCC_REPORT_UNPINNED_SCALAR_PROOF",
            format!(
                "scalar ELF PCC receipt `{}` (text=`{}`, sem=`{}`, lean=`{}`) not found in pinned scalar ELF manifest `{}`",
                receipt.fn_name,
                receipt.text_blake3,
                receipt.semantics_blake3,
                receipt.lean_version,
                manifest.manifest_blake3()
            ),
        ));
    }

    let spec_matches: Vec<(&PinnedScalarElfProofEntry, String)> = candidates
        .into_iter()
        .filter_map(|entry| {
            let expected_ssa = hash_pcc_ssa_source(&entry.ssa_source);
            if receipt.ssa_blake3 == expected_ssa {
                Some((entry, expected_ssa))
            } else {
                None
            }
        })
        .collect();

    if spec_matches.is_empty() {
        return Err(PccElfError::new(
            "E_PCC_REPORT_SCALAR_SPEC_MISMATCH",
            format!(
                "scalar ELF PCC receipt `{}` ssa_blake3 `{}` disagrees with pinned scalar ELF manifest `{}` ssa_source (`noble-pcc-ssa/v1`)",
                receipt.fn_name,
                receipt.ssa_blake3,
                manifest.manifest_blake3()
            ),
        ));
    }

    for (entry, expected_ssa) in spec_matches {
        let expected_cache_key = compute_proof_cache_key(
            &expected_ssa,
            &entry.text_blake3,
            &entry.semantics_blake3,
            &entry.lean_version,
        );
        if entry.proof_cache_key == expected_cache_key
            && receipt.proof_cache_key == expected_cache_key
        {
            return Ok((
                expected_ssa,
                expected_cache_key,
                entry.semantics_blake3.clone(),
            ));
        }
    }

    Err(PccElfError::new(
        "E_PCC_REPORT_SCALAR_CACHE_KEY_MISMATCH",
        format!(
            "scalar ELF PCC receipt `{}` proof_cache_key `{}` disagrees with consumer-recomputed producer cache key",
            receipt.fn_name, receipt.proof_cache_key
        ),
    ))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum TargetElfLoaderKind {
    StaticPvh,
    Dynamic,
}

/// Classify a validated ELF64 target image as either dynamic (`ET_DYN`, or `ET_EXEC` carrying
/// `PT_DYNAMIC` / `PT_INTERP`) or static PVH (`ET_EXEC` without `PT_DYNAMIC` / `PT_INTERP`) so
/// receipt ingestion ALWAYS re-enforces target-appropriate ELF loader invariants (R26 P1-1).
fn classify_target_elf_loader_kind(elf_bytes: &[u8]) -> Result<TargetElfLoaderKind, PccElfError> {
    if elf_bytes.len() < ELF64_EHDR_SIZE || elf_bytes[0..4] != ELF_MAGIC {
        return Err(PccElfError::new(
            "E_PCC_NOT_ELF64",
            "target file is not a valid ELF64 image",
        ));
    }
    let e_type = read_u16_le(elf_bytes, 16)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated e_type"))?;
    let e_version = read_u32_le(elf_bytes, 20)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated e_version"))?;
    let e_phoff = read_u64_le(elf_bytes, 32)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated e_phoff"))?;
    let e_phentsize = read_u16_le(elf_bytes, 54)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated e_phentsize"))?;
    let e_phnum = read_u16_le(elf_bytes, 56)
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated e_phnum"))?;

    if e_version != u32::from(EV_CURRENT) {
        return Err(PccElfError::new(
            "E_PCC_ELF_BAD_VERSION",
            format!("unsupported ELF e_version {e_version} (expected EV_CURRENT=1)"),
        ));
    }
    if !matches!(e_type, ET_EXEC | ET_DYN) {
        return Err(PccElfError::new(
            "E_PCC_UNSUPPORTED_ELF_TYPE",
            format!("unsupported ELF e_type {e_type} (expected ET_EXEC=2 or ET_DYN=3)"),
        ));
    }
    let phentsize = usize::from(e_phentsize);
    if phentsize != ELF64_PHDR_SIZE {
        return Err(PccElfError::new(
            "E_PCC_ELF_BAD_PHENTSIZE",
            format!("invalid e_phentsize {phentsize} (expected exact {ELF64_PHDR_SIZE})"),
        ));
    }
    if e_type == ET_DYN {
        return Ok(TargetElfLoaderKind::Dynamic);
    }
    if e_phoff == 0 || e_phnum == 0 || e_phnum == PN_XNUM {
        return Err(PccElfError::new(
            "E_PCC_LOADER_VIEW_MISMATCH",
            "ELF64 image has missing or unsupported Program Header Table",
        ));
    }
    let phoff = usize::try_from(e_phoff)
        .map_err(|_| PccElfError::new("E_PCC_NOT_ELF64", "e_phoff overflows usize"))?;
    let phnum = usize::from(e_phnum);
    let ph_table_end = phnum
        .checked_mul(phentsize)
        .and_then(|sz| phoff.checked_add(sz))
        .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "program header table overflow"))?;
    if ph_table_end > elf_bytes.len() {
        return Err(PccElfError::new(
            "E_PCC_NOT_ELF64",
            format!(
                "program header table exceeds file bounds ({ph_table_end} > {})",
                elf_bytes.len()
            ),
        ));
    }
    for i in 0..phnum {
        let base = phoff + i * phentsize;
        let p_type = read_u32_le(elf_bytes, base)
            .ok_or_else(|| PccElfError::new("E_PCC_NOT_ELF64", "truncated p_type"))?;
        if matches!(p_type, PT_DYNAMIC | PT_INTERP) {
            return Ok(TargetElfLoaderKind::Dynamic);
        }
    }
    Ok(TargetElfLoaderKind::StaticPvh)
}

/// Reapply target-appropriate ELF loader policy for linked, memory, and scalar PCC receipt
/// ingestion (R26 P1-1):
/// - **Dynamic ELF (`ET_DYN` or `PT_DYNAMIC`/`PT_INTERP`):** re-extract `fn_name` through full
///   loader-view symbol extraction (enforcing relocation overlap `E_PCC_RELOC_IN_FUNC`, IFUNC,
///   `DT_RELACOUNT`, `DT_NULL`, `DT_SYMENT`, page congruence, and forbidden-dep checks) and verify
///   the extracted `[vaddr_start, vaddr_end)` and exact bytes match the credited range.
/// - **Static PVH ELF (`ET_EXEC` without `PT_DYNAMIC`/`PT_INTERP`):** enforce
///   `enforce_static_pvh_vaddr_policy` (`p_paddr == p_vaddr`, disjoint physical `PT_LOAD`, zero
///   relocation/dynamic sections) and the static length cap.
fn enforce_target_elf_loader_policy(
    elf_bytes: &[u8],
    receipt_kind: &str,
    fn_name: &str,
    range: VaddrRange,
    expected_bytes: &[u8],
    max_text_bytes: usize,
    sw_policy: StoreWorldCoveragePolicy,
) -> Result<(), PccElfError> {
    match classify_target_elf_loader_kind(elf_bytes)? {
        TargetElfLoaderKind::Dynamic => {
            if sw_policy == StoreWorldCoveragePolicy::RequireStaticPvhVaddr {
                return Err(PccElfError::new(
                    "E_PCC_REPORT_POLICY_MISMATCH",
                    format!(
                        "{receipt_kind} receipt `{fn_name}` targets a dynamic ELF under RequireStaticPvhVaddr policy"
                    ),
                ));
            }
            let extracted = extract_elf_dynamic_symbol_text_loader_view_only(
                elf_bytes,
                fn_name,
                max_text_bytes,
            )?;
            let extracted_end = extracted.vaddr.checked_add(extracted.bytes.len() as u64);
            if extracted.vaddr != range.vaddr_start
                || extracted_end != Some(range.vaddr_end)
                || extracted.bytes.len() != expected_bytes.len()
                || extracted.bytes.as_slice() != expected_bytes
            {
                return Err(PccElfError::new(
                    "E_PCC_REPORT_SYMBOL_MISMATCH",
                    format!(
                        "{receipt_kind} dynamic symbol `{fn_name}` loader-view slice [0x{:x}, {:?}) ({} B) disagrees with credited range [0x{:x}, 0x{:x}) ({} B)",
                        extracted.vaddr,
                        extracted_end,
                        extracted.bytes.len(),
                        range.vaddr_start,
                        range.vaddr_end,
                        expected_bytes.len()
                    ),
                ));
            }
            Ok(())
        }
        TargetElfLoaderKind::StaticPvh => {
            if sw_policy == StoreWorldCoveragePolicy::RequireDynamicSymbol {
                return Err(PccElfError::new(
                    "E_PCC_REPORT_POLICY_MISMATCH",
                    format!(
                        "{receipt_kind} receipt `{fn_name}` targets a static PVH ELF under RequireDynamicSymbol policy"
                    ),
                ));
            }
            enforce_static_pvh_vaddr_policy(elf_bytes)?;
            if expected_bytes.len() > max_text_bytes {
                return Err(PccElfError::new(
                    "E_PCC_REPORT_STATIC_LEN_EXCEEDED",
                    format!(
                        "{receipt_kind} receipt `{fn_name}` static interval length ({} B) exceeds max ({max_text_bytes} B)",
                        expected_bytes.len()
                    ),
                ));
            }
            Ok(())
        }
    }
}

struct LinkedCalleeSpan<'a> {
    idx: usize,
    name: &'a str,
    target_offset: usize,
    byte_len: usize,
    raw_text_blake3: &'a str,
    text_blake3: &'a str,
    body_subranges: &'a [CodeBodySubrange],
}

/// Compute exact non-padding verified code ranges inside a composite linked / StoreWorld image
/// `[vaddr_start, vaddr_end)` (R26 P1-2):
/// - Caller body `[vaddr_start, vaddr_start + caller_len)`, PLUS
/// - Each embedded callee body `[vaddr_start + target_offset, vaddr_start + target_offset + byte_len)`
///   after validating bounds, sorting, rejecting any overlap with the caller or other callees
///   BEFORE hashing each child slice, and verifying each child slice's BLAKE3 digests.
///
/// Internal linker alignment padding gaps between caller & callees or between callees are
/// strictly excluded so padding NEVER earns `verified_exec_bytes` credit.
fn compute_linked_verified_code_ranges(
    receipt_kind: &str,
    fn_name: &str,
    vaddr_start: u64,
    vaddr_end: u64,
    caller_len: usize,
    linked_bytes: &[u8],
    callees: &[LinkedCalleeSpan<'_>],
) -> Result<Vec<VaddrRange>, PccElfError> {
    if caller_len == 0 || caller_len > linked_bytes.len() {
        return Err(PccElfError::new(
            "E_PCC_INVALID_VERIFIED_RANGE",
            format!(
                "{receipt_kind} receipt `{fn_name}` caller_len ({caller_len}) outside [1, {}]",
                linked_bytes.len()
            ),
        ));
    }
    let caller_end = vaddr_start.checked_add(caller_len as u64).ok_or_else(|| {
        PccElfError::new(
            "E_PCC_INVALID_VERIFIED_RANGE",
            format!("{receipt_kind} receipt `{fn_name}` caller vaddr overflow"),
        )
    })?;
    if caller_end > vaddr_end {
        return Err(PccElfError::new(
            "E_PCC_INVALID_VERIFIED_RANGE",
            format!(
                "{receipt_kind} receipt `{fn_name}` caller range [0x{vaddr_start:x}, 0x{caller_end:x}) exceeds linked image [0x{vaddr_start:x}, 0x{vaddr_end:x})"
            ),
        ));
    }

    let mut callee_spans: Vec<(usize, usize, &LinkedCalleeSpan<'_>)> =
        Vec::with_capacity(callees.len());
    for c in callees {
        if c.byte_len == 0 {
            return Err(PccElfError::new(
                "E_PCC_INVALID_VERIFIED_RANGE",
                format!(
                    "{receipt_kind} receipt `{fn_name}` callee[{}] (`{}`) has zero byte_len",
                    c.idx, c.name
                ),
            ));
        }
        if c.target_offset < caller_len {
            return Err(PccElfError::new(
                "E_PCC_INVALID_VERIFIED_RANGE",
                format!(
                    "{receipt_kind} receipt `{fn_name}` callee[{}] (`{}`) target_offset ({}) overlaps caller body [0..{caller_len})",
                    c.idx, c.name, c.target_offset
                ),
            ));
        }
        let end_off = c.target_offset.checked_add(c.byte_len).ok_or_else(|| {
            PccElfError::new(
                "E_PCC_INVALID_VERIFIED_RANGE",
                format!(
                    "{receipt_kind} receipt `{fn_name}` callee[{}] (`{}`) offset+len overflow",
                    c.idx, c.name
                ),
            )
        })?;
        if end_off > linked_bytes.len() {
            return Err(PccElfError::new(
                "E_PCC_INVALID_VERIFIED_RANGE",
                format!(
                    "{receipt_kind} receipt `{fn_name}` callee[{}] (`{}`) slice [{}..{end_off}) exceeds linked_text_len ({})",
                    c.idx,
                    c.name,
                    c.target_offset,
                    linked_bytes.len()
                ),
            ));
        }
        callee_spans.push((c.target_offset, end_off, c));
    }

    // Sort and reject overlapping callee intervals BEFORE hashing each child slice.
    callee_spans.sort_unstable_by_key(|&(start, end, c)| (start, end, c.idx));
    for win in callee_spans.windows(2) {
        let (s0, e0, c0) = win[0];
        let (s1, e1, c1) = win[1];
        if e0 > s1 {
            return Err(PccElfError::new(
                "E_PCC_INVALID_VERIFIED_RANGE",
                format!(
                    "{receipt_kind} receipt `{fn_name}` callee[{}] (`{}`) [{s0}..{e0}) overlaps callee[{}] (`{}`) [{s1}..{e1})",
                    c0.idx, c0.name, c1.idx, c1.name
                ),
            ));
        }
    }

    let mut ranges = Vec::with_capacity(1 + callee_spans.len());
    ranges.push(VaddrRange {
        vaddr_start,
        vaddr_end: caller_end,
    });
    for (start_off, end_off, c) in callee_spans {
        let slice = &linked_bytes[start_off..end_off];
        let actual_raw = blake3::hash(slice).to_hex().to_string();
        let actual_dom = hash_pcc_text_bytes(slice);
        if actual_raw != c.raw_text_blake3 || actual_dom != c.text_blake3 {
            return Err(PccElfError::new(
                "E_PCC_RECEIPT_BYTES_MISMATCH",
                format!(
                    "{receipt_kind} receipt `{fn_name}` embedded callee[{}] (`{}`) slice [{start_off}..{end_off}) disagrees with declared callee hashes",
                    c.idx, c.name
                ),
            ));
        }
        let c_start = vaddr_start.checked_add(start_off as u64).ok_or_else(|| {
            PccElfError::new(
                "E_PCC_INVALID_VERIFIED_RANGE",
                format!(
                    "{receipt_kind} receipt `{fn_name}` callee[{}] (`{}`) vaddr start overflow",
                    c.idx, c.name
                ),
            )
        })?;
        let c_end = vaddr_start.checked_add(end_off as u64).ok_or_else(|| {
            PccElfError::new(
                "E_PCC_INVALID_VERIFIED_RANGE",
                format!(
                    "{receipt_kind} receipt `{fn_name}` callee[{}] (`{}`) vaddr end overflow",
                    c.idx, c.name
                ),
            )
        })?;
        if c.body_subranges.is_empty() {
            return Err(PccElfError::new(
                "E_PCC_MISSING_CHILD_BODY_SUBRANGES",
                format!(
                    "{receipt_kind} receipt `{fn_name}` callee[{}] (`{}`) has empty body_subranges (silent full-span fallback is forbidden)",
                    c.idx, c.name
                ),
            ));
        }
        let child_len_u64 = c.byte_len as u64;
        let mut prev_sub_end: Option<u64> = None;
        for (sub_idx, sub) in c.body_subranges.iter().enumerate() {
            let CodeBodySubrange {
                start_offset,
                end_offset,
            } = *sub;
            if start_offset >= end_offset {
                return Err(PccElfError::new(
                    "E_PCC_INVALID_VERIFIED_RANGE",
                    format!(
                        "{receipt_kind} receipt `{fn_name}` callee[{}] (`{}`) body_subranges[{sub_idx}] has empty/inverted range [{start_offset}, {end_offset})",
                        c.idx, c.name
                    ),
                ));
            }
            if end_offset > child_len_u64 {
                return Err(PccElfError::new(
                    "E_PCC_INVALID_VERIFIED_RANGE",
                    format!(
                        "{receipt_kind} receipt `{fn_name}` callee[{}] (`{}`) body_subranges[{sub_idx}] [{start_offset}, {end_offset}) exceeds callee byte_len ({child_len_u64})",
                        c.idx, c.name
                    ),
                ));
            }
            if let Some(pe) = prev_sub_end {
                if start_offset < pe {
                    return Err(PccElfError::new(
                        "E_PCC_INVALID_VERIFIED_RANGE",
                        format!(
                            "{receipt_kind} receipt `{fn_name}` callee[{}] (`{}`) body_subranges[{sub_idx}] [{start_offset}, {end_offset}) is unsorted or overlaps previous end {pe}",
                            c.idx, c.name
                        ),
                    ));
                }
            }
            prev_sub_end = Some(end_offset);
            let sub_start = c_start.checked_add(start_offset).ok_or_else(|| {
                PccElfError::new(
                    "E_PCC_INVALID_VERIFIED_RANGE",
                    format!(
                        "{receipt_kind} receipt `{fn_name}` callee[{}] (`{}`) body_subranges[{sub_idx}] vaddr start overflow",
                        c.idx, c.name
                    ),
                )
            })?;
            let sub_end = c_start.checked_add(end_offset).ok_or_else(|| {
                PccElfError::new(
                    "E_PCC_INVALID_VERIFIED_RANGE",
                    format!(
                        "{receipt_kind} receipt `{fn_name}` callee[{}] (`{}`) body_subranges[{sub_idx}] vaddr end overflow",
                        c.idx, c.name
                    ),
                )
            })?;
            if sub_end > c_end {
                return Err(PccElfError::new(
                    "E_PCC_INVALID_VERIFIED_RANGE",
                    format!(
                        "{receipt_kind} receipt `{fn_name}` callee[{}] (`{}`) body_subranges[{sub_idx}] [0x{sub_start:x}, 0x{sub_end:x}) exceeds callee span [0x{c_start:x}, 0x{c_end:x})",
                        c.idx, c.name
                    ),
                ));
            }
            ranges.push(VaddrRange {
                vaddr_start: sub_start,
                vaddr_end: sub_end,
            });
        }
    }

    Ok(ranges)
}

/// Validate `rec.verified_code_ranges` invariants (mandatory non-empty, sorted, non-overlapping,
/// contained strictly inside `[rec.vaddr_start, rec.vaddr_end)`; `R27 P1-C`).
fn validate_verified_code_ranges(
    rec: &VerifiedFunctionRecord,
    label: &str,
) -> Result<(), PccElfError> {
    if rec.verified_code_ranges.is_empty() {
        return Err(PccElfError::new(
            "E_PCC_COVERAGE_MISSING_CODE_RANGES",
            format!(
                "{label} verified_functions entry `{}` has empty verified_code_ranges (explicit non-padding verified_code_ranges are mandatory in {PCC_COVERAGE_REPORT_SCHEMA})",
                rec.fn_name
            ),
        ));
    }
    let mut prev_end: Option<u64> = None;
    for (idx, r) in rec.verified_code_ranges.iter().enumerate() {
        let VaddrRange {
            vaddr_start,
            vaddr_end,
        } = *r;
        if vaddr_start >= vaddr_end {
            return Err(PccElfError::new(
                "E_PCC_INVALID_COVERAGE_REPORT",
                format!(
                    "{label} verified_functions entry `{}` verified_code_ranges[{idx}] has empty/inverted range [0x{vaddr_start:x}, 0x{vaddr_end:x})",
                    rec.fn_name
                ),
            ));
        }
        if vaddr_start < rec.vaddr_start || vaddr_end > rec.vaddr_end {
            return Err(PccElfError::new(
                "E_PCC_INVALID_COVERAGE_REPORT",
                format!(
                    "{label} verified_functions entry `{}` verified_code_ranges[{idx}] [0x{vaddr_start:x}, 0x{vaddr_end:x}) lies outside function span [0x{:x}, 0x{:x})",
                    rec.fn_name, rec.vaddr_start, rec.vaddr_end
                ),
            ));
        }
        if let Some(pe) = prev_end {
            if vaddr_start < pe {
                return Err(PccElfError::new(
                    "E_PCC_INVALID_COVERAGE_REPORT",
                    format!(
                        "{label} verified_functions entry `{}` verified_code_ranges[{idx}] [0x{vaddr_start:x}, 0x{vaddr_end:x}) is unsorted or overlaps previous end 0x{pe:x}",
                        rec.fn_name
                    ),
                ));
            }
        }
        prev_end = Some(vaddr_end);
    }
    Ok(())
}

/// Parse and authenticate a `noble-pcc` verification receipt JSON with optional strict
/// independent-kernel (`nanoda_bin` + `leanchecker-paranoid`) and compiled-in tool/semantics
/// pin provenance enforcement.
#[cfg(test)]
pub(crate) fn extract_verified_record_from_receipt_json_with_options(
    elf_bytes: &[u8],
    loader_view: &LoaderViewElf,
    raw_json: &str,
    require_independent_kernel: bool,
) -> Result<VerifiedFunctionRecord, PccElfError> {
    extract_verified_record_from_receipt_json_with_policy(
        elf_bytes,
        loader_view,
        raw_json,
        require_independent_kernel,
        StoreWorldCoveragePolicy::StrictMatchElf,
    )
}

/// Parse and authenticate a `noble-pcc` verification receipt JSON under an explicit
/// consumer-chosen `StoreWorldCoveragePolicy` (using `PinnedLayoutAuthority::builtins_only()`).
#[cfg(test)]
pub(crate) fn extract_verified_record_from_receipt_json_with_policy(
    elf_bytes: &[u8],
    loader_view: &LoaderViewElf,
    raw_json: &str,
    require_independent_kernel: bool,
    sw_policy: StoreWorldCoveragePolicy,
) -> Result<VerifiedFunctionRecord, PccElfError> {
    extract_verified_record_from_receipt_json_with_authority(
        elf_bytes,
        loader_view,
        raw_json,
        require_independent_kernel,
        sw_policy,
        &PinnedLayoutAuthority::builtins_only(),
    )
}

/// Parse and authenticate a `noble-pcc` verification receipt JSON under an explicit
/// consumer-chosen `StoreWorldCoveragePolicy` and authoritative `PinnedLayoutAuthority`
/// (`R30 P1-F`, narrowed to `pub(crate)` in `R34 P2-6`).
pub(crate) fn extract_verified_record_from_receipt_json_with_authority(
    elf_bytes: &[u8],
    loader_view: &LoaderViewElf,
    raw_json: &str,
    require_independent_kernel: bool,
    sw_policy: StoreWorldCoveragePolicy,
    authority: &PinnedLayoutAuthority,
) -> Result<VerifiedFunctionRecord, PccElfError> {
    let val: serde_json::Value = parse_strict_json_object(raw_json).map_err(|e| match e {
        StrictJsonError::DuplicateKey(k) => PccElfError::new(
            "E_PCC_DUPLICATE_JSON_KEY",
            format!("PCC verification receipt contains duplicate JSON object key `{k}`"),
        ),
        StrictJsonError::NonObjectRoot => PccElfError::new(
            "E_PCC_UNVERIFIED_RECEIPT",
            "PCC verification receipt root JSON value must be an object (positional array structs are forbidden)",
        ),
        StrictJsonError::Syntax(msg) => PccElfError::new(
            "E_PCC_UNVERIFIED_RECEIPT",
            format!("invalid JSON in PCC verification receipt: {msg}"),
        ),
    })?;
    let schema = val
        .get("schema")
        .and_then(|v| v.as_str())
        .ok_or_else(|| {
            PccElfError::new(
                "E_PCC_UNVERIFIED_RECEIPT",
                "receipt missing `schema` string field (unsigned producer manifests are forbidden)",
            )
        })?;

    match schema {
        PCC_LINKED_RECEIPT_SCHEMA => {
            let raw_release_receipt = val.get("release_receipt").cloned();
            let receipt: VerifyLinkedPccReceipt = serde_json::from_value(val).map_err(|e| {
                PccElfError::new(
                    "E_PCC_UNVERIFIED_RECEIPT",
                    format!("malformed VerifyLinkedPccReceipt JSON: {e}"),
                )
            })?;
            if !receipt.verified || receipt.status != "verified" {
                return Err(PccElfError::new(
                    "E_PCC_UNVERIFIED_RECEIPT",
                    format!(
                        "linked PCC receipt for `{}` is not verified (status=`{}`, verified={})",
                        receipt.fn_name, receipt.status, receipt.verified
                    ),
                ));
            }
            validate_non_placeholder_digest(&receipt.ssa_blake3, "ssa_blake3")?;
            validate_non_placeholder_digest(&receipt.stmt_blake3, "stmt_blake3")?;
            validate_non_placeholder_digest(&receipt.semantics_blake3, "semantics_blake3")?;
            validate_non_placeholder_digest(&receipt.lean_binary_sha256, "lean_binary_sha256")?;
            validate_receipt_pure_axioms(&receipt.axioms, &receipt.fn_name)?;

            let untrusted_v2 = parse_optional_untrusted_release_receipt(
                raw_release_receipt,
                receipt.release_receipt_blake3.as_deref(),
                "linked PCC",
                &receipt.fn_name,
            )?;
            let v2_release_check = match untrusted_v2 {
                Some(untrusted) => {
                    let v2_bytes =
                        hex_to_bytes(&receipt.verified_linked_text_hex).map_err(|e| {
                            PccElfError::new(
                                "E_PCC_UNVERIFIED_RECEIPT",
                                format!("invalid verified_linked_text_hex in receipt: {e}"),
                            )
                        })?;
                    let ssa_b3 = decode_hex_32(&receipt.ssa_blake3, "ssa_blake3")
                        .map_err(PccElfError::from)?;
                    let stmt_b3 = decode_hex_32(&receipt.stmt_blake3, "stmt_blake3")
                        .map_err(PccElfError::from)?;
                    let elf_text_blake3 = *blake3::hash(&v2_bytes).as_bytes();
                    Some(build_v2_release_receipt_check(
                        untrusted,
                        receipt.release_receipt_blake3.clone(),
                        receipt.axioms.clone(),
                        ApprovedSourceClosure::Linked,
                        Subject::Linked {
                            fn_name: receipt.fn_name.clone(),
                            ssa_blake3: ssa_b3,
                            elf_text_blake3,
                            stmt_blake3: stmt_b3,
                            callee_count: receipt.callees.len(),
                        },
                    )?)
                }
                None => None,
            };

            let independent_kernel_verified = enforce_receipt_provenance(&StrictProvenanceCheck {
                receipt_kind: "linked PCC",
                fn_name: &receipt.fn_name,
                trust_model: &receipt.trust_model,
                semantics_blake3: &receipt.semantics_blake3,
                semantics_pinned: is_pinned_linked_semantics(&receipt.semantics_blake3)
                    || (receipt.callees.is_empty()
                        && is_pinned_leaf_semantics(&receipt.fn_name, &receipt.semantics_blake3)),
                lean_binary_sha256: &receipt.lean_binary_sha256,
                ind_recheck: receipt.independent_kernel_recheck.as_ref().map(|ind| {
                    IndRecheckFields {
                        nanoda_passed: ind.nanoda_passed,
                        leanchecker_paranoid_passed: ind.leanchecker_paranoid_passed,
                        nanoda_declarations_checked: ind.nanoda_declarations_checked,
                        nanoda_stack_size_bytes: ind.nanoda_stack_size_bytes,
                        export_blake3: &ind.export_blake3,
                        leanexport_sha256: &ind.leanexport_sha256,
                        nanoda_sha256: &ind.nanoda_sha256,
                        leanchecker_paranoid_sha256: &ind.leanchecker_paranoid_sha256,
                        axioms: &ind.axioms,
                    }
                }),
                v2_release_receipt: v2_release_check.as_ref(),
                require_independent_kernel,
            })?;

            let expected_bytes = hex_to_bytes(&receipt.verified_linked_text_hex).map_err(|e| {
                PccElfError::new(
                    "E_PCC_UNVERIFIED_RECEIPT",
                    format!("invalid verified_linked_text_hex in receipt: {e}"),
                )
            })?;
            if expected_bytes.len() != receipt.linked_text_len {
                return Err(PccElfError::new(
                    "E_PCC_UNVERIFIED_RECEIPT",
                    format!(
                        "receipt linked_text_len ({}) != decoded hex len ({})",
                        receipt.linked_text_len,
                        expected_bytes.len()
                    ),
                ));
            }
            let actual_raw_blake3 = blake3::hash(&expected_bytes).to_hex().to_string();
            if actual_raw_blake3 != receipt.raw_linked_text_blake3
                || hash_pcc_text_bytes(&expected_bytes) != receipt.linked_text_blake3
            {
                return Err(PccElfError::new(
                    "E_PCC_UNVERIFIED_RECEIPT",
                    format!(
                        "receipt `{}` internal BLAKE3 self-check failed",
                        receipt.fn_name
                    ),
                ));
            }

            let range = match (receipt.vaddr_start, receipt.vaddr_end) {
                (Some(vs), Some(ve)) => {
                    if ve.checked_sub(vs) != Some(expected_bytes.len() as u64) {
                        return Err(PccElfError::new(
                            "E_PCC_INVALID_VERIFIED_RANGE",
                            format!(
                                "receipt vaddr range [0x{vs:x}, 0x{ve:x}) length disagrees with linked_text_len ({})",
                                expected_bytes.len()
                            ),
                        ));
                    }
                    let elf_slice =
                        slice_exec_vaddr_bytes(elf_bytes, &loader_view.exec_segments, vs, ve)?;
                    if elf_slice != expected_bytes.as_slice() {
                        return Err(PccElfError::new(
                            "E_PCC_RECEIPT_BYTES_MISMATCH",
                            format!(
                                "ELF PF_X bytes at [0x{vs:x}, 0x{ve:x}) disagree with verified linked receipt for `{}`",
                                receipt.fn_name
                            ),
                        ));
                    }
                    VaddrRange {
                        vaddr_start: vs,
                        vaddr_end: ve,
                    }
                }
                (None, None) => locate_unique_bytes_in_exec_segments(
                    elf_bytes,
                    &loader_view.exec_segments,
                    &expected_bytes,
                )?,
                (Some(vs), None) => {
                    return Err(PccElfError::new(
                        "E_PCC_HALF_VADDR_PAIR",
                        format!(
                            "linked PCC receipt `{}` provides vaddr_start (0x{vs:x}) without vaddr_end",
                            receipt.fn_name
                        ),
                    ));
                }
                (None, Some(ve)) => {
                    return Err(PccElfError::new(
                        "E_PCC_HALF_VADDR_PAIR",
                        format!(
                            "linked PCC receipt `{}` provides vaddr_end (0x{ve:x}) without vaddr_start",
                            receipt.fn_name
                        ),
                    ));
                }
            };

            // R26 P1-1: Reapply target-appropriate ELF loader policy (dynamic symbol extraction
            // with full relocation/IFUNC/DT_* checks on dynamic ELFs, or static PVH physical
            // placement policy `p_paddr == p_vaddr` on static PVH ELFs).
            enforce_target_elf_loader_policy(
                elf_bytes,
                "linked PCC",
                &receipt.fn_name,
                range,
                &expected_bytes,
                MAX_PCC_LINKED_TEXT_BYTES,
                sw_policy,
            )?;

            validate_linked_receipt_call_sites(
                &receipt.fn_name,
                &receipt.call_sites,
                &receipt.callees,
            )?;

            // R26 P1-2: Compute exact non-padding verified code ranges (caller body + each
            // disjoint embedded callee body, excluding internal linker alignment padding).
            let callee_spans: Vec<LinkedCalleeSpan<'_>> = receipt
                .callees
                .iter()
                .enumerate()
                .map(|(idx, c)| LinkedCalleeSpan {
                    idx,
                    name: &c.name,
                    target_offset: c.target_offset,
                    byte_len: c.byte_len,
                    raw_text_blake3: &c.raw_text_blake3,
                    text_blake3: &c.text_blake3,
                    body_subranges: &c.body_subranges,
                })
                .collect();
            let verified_code_ranges = compute_linked_verified_code_ranges(
                "linked PCC",
                &receipt.fn_name,
                range.vaddr_start,
                range.vaddr_end,
                receipt.caller_len,
                &expected_bytes,
                &callee_spans,
            )?;

            // R30 P1-F + R31 P1-1 + R32 P1-A/P2-B + R34 P1-B: Anchor BOTH child `body_subranges`
            // AND outer `caller_len`/layout/callee-set/call-sites/step-bound/provenance
            // UNCONDITIONALLY against compiled-in atomic leaves + hash-pinned `PinnedCalleeStore`!
            let (outer_layout, pinned_ind_verified) = verify_linked_layout_authority(
                &receipt,
                &expected_bytes,
                range.vaddr_start,
                &verified_code_ranges,
                v2_release_check.as_ref(),
                authority,
                require_independent_kernel,
            )?;

            let mut callee_set: BTreeSet<String> = BTreeSet::new();
            for c in &receipt.callees {
                callee_set.insert(c.ssa_blake3.clone());
            }

            // R24 P1 #1 + R25 P1-1 + R31 P1-1 + R32 P1-A: NEVER copy an unauthenticated
            // `static_step_bound` from offline JSON!
            // - Built-in atomic leaves ALWAYS publish `(None, None)` (matching `VerifyLeafPccReceipt`).
            // - Pinned `PinnedCalleeStore` records derive `derived_step_bound` directly from the
            //   authenticated parsed SSA AST; when `inclusive_resource_verified == true`, require
            //   exact equality with `receipt.static_step_bound` (`E_PCC_REPORT_STEP_BOUND_MISMATCH`)
            //   and publish ONLY `derived_step_bound`.
            let (step_bound, caller_step_bound) = match outer_layout {
                AuthenticatedOuterLayout::BuiltinAtomicLeaf => (None, None),
                AuthenticatedOuterLayout::PinnedAtomicNoCallees { derived_step_bound } => {
                    if receipt.inclusive_resource_verified {
                        if receipt.static_step_bound != derived_step_bound {
                            return Err(PccElfError::new(
                                "E_PCC_REPORT_STEP_BOUND_MISMATCH",
                                format!(
                                    "linked PCC receipt `{}` static_step_bound ({:?}) disagrees with pinned AST-derived step bound ({:?})",
                                    receipt.fn_name, receipt.static_step_bound, derived_step_bound
                                ),
                            ));
                        }
                        (derived_step_bound, None)
                    } else {
                        (None, None)
                    }
                }
                AuthenticatedOuterLayout::PinnedCompositeWithCallees { derived_step_bound } => {
                    if receipt.inclusive_resource_verified {
                        if receipt.static_step_bound != derived_step_bound {
                            return Err(PccElfError::new(
                                "E_PCC_REPORT_STEP_BOUND_MISMATCH",
                                format!(
                                    "linked PCC receipt `{}` static_step_bound ({:?}) disagrees with pinned AST-derived caller step bound ({:?})",
                                    receipt.fn_name, receipt.static_step_bound, derived_step_bound
                                ),
                            ));
                        }
                        (None, derived_step_bound)
                    } else {
                        (None, None)
                    }
                }
            };

            Ok(VerifiedFunctionRecord {
                fn_name: receipt.fn_name,
                vaddr_start: range.vaddr_start,
                vaddr_end: range.vaddr_end,
                verified_code_ranges,
                code_blake3: actual_raw_blake3,
                ssa_blake3: receipt.ssa_blake3.clone(),
                contract_hash: compute_contract_hash(
                    &receipt.ssa_blake3,
                    &receipt.stmt_blake3,
                    &receipt.semantics_blake3,
                ),
                stack_bound: Some(receipt.static_stack_bound_bytes as u64),
                step_bound,
                caller_step_bound,
                bounded_step_bound: None,
                proof_scope: None,
                callee_hashes: callee_set.into_iter().collect(),
                independent_kernel_verified: independent_kernel_verified && pinned_ind_verified,
            })
        }
        PCC_STORE_WORLD_RECEIPT_SCHEMA => {
            let raw_release_receipt = val.get("release_receipt").cloned();
            let receipt: VerifyStoreWorldPccReceipt = serde_json::from_value(val).map_err(|e| {
                PccElfError::new(
                    "E_PCC_UNVERIFIED_RECEIPT",
                    format!("malformed VerifyStoreWorldPccReceipt JSON: {e}"),
                )
            })?;
            if !receipt.verified || receipt.status != "verified" {
                return Err(PccElfError::new(
                    "E_PCC_UNVERIFIED_RECEIPT",
                    format!(
                        "StoreWorld PCC receipt for `{}` is not verified (status=`{}`, verified={})",
                        receipt.fn_name, receipt.status, receipt.verified
                    ),
                ));
            }
            validate_non_placeholder_digest(&receipt.stmt_blake3, "stmt_blake3")?;
            validate_non_placeholder_digest(&receipt.semantics_blake3, "semantics_blake3")?;
            validate_non_placeholder_digest(&receipt.lean_binary_sha256, "lean_binary_sha256")?;
            validate_receipt_pure_axioms(&receipt.axioms, &receipt.fn_name)?;

            let actual_elf_blake3 = blake3::hash(elf_bytes).to_hex().to_string();
            if (require_independent_kernel || !receipt.elf_blake3.is_empty())
                && receipt.elf_blake3 != actual_elf_blake3
            {
                return Err(PccElfError::new(
                    "E_PCC_REPORT_RECEIPT_ELF_MISMATCH",
                    format!(
                        "StoreWorld PCC receipt `{}` elf_blake3 (`{}`) disagrees with target ELF (`{actual_elf_blake3}`)",
                        receipt.fn_name, receipt.elf_blake3
                    ),
                ));
            }

            let untrusted_v2 = parse_optional_untrusted_release_receipt(
                raw_release_receipt,
                receipt.release_receipt_blake3.as_deref(),
                "StoreWorld PCC",
                &receipt.fn_name,
            )?;
            let v2_release_check = match untrusted_v2 {
                Some(untrusted) => {
                    let v2_bytes =
                        hex_to_bytes(&receipt.verified_linked_text_hex).map_err(|e| {
                            PccElfError::new(
                                "E_PCC_UNVERIFIED_RECEIPT",
                                format!("invalid verified_linked_text_hex in StoreWorld receipt: {e}"),
                            )
                        })?;
                    let ssa_b3 = match receipt.ssa_blake3.as_deref() {
                        Some(h) => decode_hex_32(h, "ssa_blake3").map_err(PccElfError::from)?,
                        None => [0u8; 32],
                    };
                    let stmt_b3 = decode_hex_32(&receipt.stmt_blake3, "stmt_blake3")
                        .map_err(PccElfError::from)?;
                    let elf_text_blake3 = *blake3::hash(&v2_bytes).as_bytes();
                    Some(build_v2_release_receipt_check(
                        untrusted,
                        receipt.release_receipt_blake3.clone(),
                        receipt.axioms.clone(),
                        ApprovedSourceClosure::StoreWorld,
                        Subject::StoreWorld {
                            fn_name: receipt.fn_name.clone(),
                            ssa_blake3: ssa_b3,
                            elf_text_blake3,
                            stmt_blake3: stmt_b3,
                        },
                    )?)
                }
                None => None,
            };

            let independent_kernel_verified = enforce_receipt_provenance(&StrictProvenanceCheck {
                receipt_kind: "StoreWorld PCC",
                fn_name: &receipt.fn_name,
                trust_model: &receipt.trust_model,
                semantics_blake3: &receipt.semantics_blake3,
                semantics_pinned: is_pinned_store_world_semantics(&receipt.semantics_blake3),
                lean_binary_sha256: &receipt.lean_binary_sha256,
                ind_recheck: receipt.independent_kernel_recheck.as_ref().map(|ind| {
                    IndRecheckFields {
                        nanoda_passed: ind.nanoda_passed,
                        leanchecker_paranoid_passed: ind.leanchecker_paranoid_passed,
                        nanoda_declarations_checked: ind.nanoda_declarations_checked,
                        nanoda_stack_size_bytes: ind.nanoda_stack_size_bytes,
                        export_blake3: &ind.export_blake3,
                        leanexport_sha256: &ind.leanexport_sha256,
                        nanoda_sha256: &ind.nanoda_sha256,
                        leanchecker_paranoid_sha256: &ind.leanchecker_paranoid_sha256,
                        axioms: &ind.axioms,
                    }
                }),
                v2_release_receipt: v2_release_check.as_ref(),
                require_independent_kernel,
            })?;

            let expected_bytes = hex_to_bytes(&receipt.verified_linked_text_hex).map_err(|e| {
                PccElfError::new(
                    "E_PCC_UNVERIFIED_RECEIPT",
                    format!("invalid verified_linked_text_hex in StoreWorld receipt: {e}"),
                )
            })?;
            if expected_bytes.len() != receipt.linked_text_len {
                return Err(PccElfError::new(
                    "E_PCC_UNVERIFIED_RECEIPT",
                    format!(
                        "StoreWorld receipt linked_text_len ({}) != decoded hex len ({})",
                        receipt.linked_text_len,
                        expected_bytes.len()
                    ),
                ));
            }
            let actual_raw_blake3 = blake3::hash(&expected_bytes).to_hex().to_string();
            if actual_raw_blake3 != receipt.raw_linked_text_blake3
                || hash_pcc_text_bytes(&expected_bytes) != receipt.linked_text_blake3
            {
                return Err(PccElfError::new(
                    "E_PCC_UNVERIFIED_RECEIPT",
                    format!(
                        "StoreWorld receipt `{}` internal BLAKE3 self-check failed",
                        receipt.fn_name
                    ),
                ));
            }
            if receipt.vaddr_end.checked_sub(receipt.vaddr_start)
                != Some(expected_bytes.len() as u64)
            {
                return Err(PccElfError::new(
                    "E_PCC_INVALID_VERIFIED_RANGE",
                    format!(
                        "StoreWorld receipt vaddr range [0x{:x}, 0x{:x}) length disagrees with linked_text_len ({})",
                        receipt.vaddr_start,
                        receipt.vaddr_end,
                        expected_bytes.len()
                    ),
                ));
            }

            // Consumer-enforced loader-policy verification (receipt's self-reported
            // `extraction_mode` can NEVER bypass ELF loader checks!):
            let reverify_dynamic_symbol = |fn_name: &str| -> Result<(), PccElfError> {
                let extracted = extract_elf_dynamic_symbol_text_loader_view_only(
                    elf_bytes,
                    fn_name,
                    MAX_PCC_LINKED_TEXT_BYTES,
                )
                .map_err(|e| {
                    PccElfError::new(
                        "E_PCC_REPORT_SYMBOL_MISMATCH",
                        format!(
                            "StoreWorld DynamicSymbol loader-view extraction failed for `{fn_name}`: {} ({})",
                            e.code, e.message
                        ),
                    )
                })?;
                let extracted_end = extracted.vaddr.checked_add(extracted.bytes.len() as u64);
                if extracted.vaddr != receipt.vaddr_start
                    || extracted_end != Some(receipt.vaddr_end)
                    || extracted.bytes.len() != expected_bytes.len()
                    || extracted.bytes.as_slice() != expected_bytes.as_slice()
                {
                    return Err(PccElfError::new(
                        "E_PCC_REPORT_SYMBOL_MISMATCH",
                        format!(
                            "StoreWorld DynamicSymbol `{fn_name}` loader-view slice [0x{:x}, {:?}) ({} B) disagrees with receipt [0x{:x}, 0x{:x}) ({} B)",
                            extracted.vaddr,
                            extracted_end,
                            extracted.bytes.len(),
                            receipt.vaddr_start,
                            receipt.vaddr_end,
                            expected_bytes.len()
                        ),
                    ));
                }
                Ok(())
            };

            let enforce_static_len_cap = |len: usize, fn_name: &str| -> Result<(), PccElfError> {
                if len == 0 {
                    return Err(PccElfError::new(
                        "E_PCC_INVALID_VERIFIED_RANGE",
                        format!(
                            "StoreWorld PCC receipt `{fn_name}` has empty static byte range (0 bytes)"
                        ),
                    ));
                }
                if len > MAX_STATIC_STORE_WORLD_BYTES {
                    return Err(PccElfError::new(
                        "E_PCC_REPORT_STATIC_LEN_EXCEEDED",
                        format!(
                            "StoreWorld PCC receipt `{fn_name}` static interval length ({len} B) exceeds MAX_STATIC_STORE_WORLD_BYTES ({MAX_STATIC_STORE_WORLD_BYTES} B)"
                        ),
                    ));
                }
                Ok(())
            };

            match receipt.extraction_mode {
                Some(StoreWorldExtractionMode::StaticPvhVaddr) => {
                    if sw_policy == StoreWorldCoveragePolicy::RequireDynamicSymbol {
                        return Err(PccElfError::new(
                            "E_PCC_REPORT_POLICY_MISMATCH",
                            format!(
                                "StoreWorld PCC receipt `{}` reports StaticPvhVaddr under RequireDynamicSymbol policy",
                                receipt.fn_name
                            ),
                        ));
                    }
                    enforce_static_pvh_vaddr_policy(elf_bytes)?;
                    enforce_static_len_cap(expected_bytes.len(), &receipt.fn_name)?;
                }
                Some(StoreWorldExtractionMode::DynamicSymbol) => {
                    if sw_policy == StoreWorldCoveragePolicy::RequireStaticPvhVaddr {
                        return Err(PccElfError::new(
                            "E_PCC_REPORT_POLICY_MISMATCH",
                            format!(
                                "StoreWorld PCC receipt `{}` reports DynamicSymbol under RequireStaticPvhVaddr policy",
                                receipt.fn_name
                            ),
                        ));
                    }
                    if enforce_static_pvh_vaddr_policy(elf_bytes).is_ok() {
                        return Err(PccElfError::new(
                            "E_PCC_REPORT_SYMBOL_MISMATCH",
                            format!(
                                "StoreWorld PCC receipt `{}` claims DynamicSymbol on a static PVH ET_EXEC ELF (StaticPvhVaddr required)",
                                receipt.fn_name
                            ),
                        ));
                    }
                    reverify_dynamic_symbol(&receipt.fn_name)?;
                }
                None => {
                    if require_independent_kernel
                        || sw_policy != StoreWorldCoveragePolicy::StrictMatchElf
                    {
                        return Err(PccElfError::new(
                            "E_PCC_REPORT_RECEIPT_ELF_MISMATCH",
                            format!(
                                "StoreWorld PCC receipt `{}` missing required extraction_mode under strict provenance/policy mode",
                                receipt.fn_name
                            ),
                        ));
                    }
                    // Even in non-strict mode, NEVER allow `None` to bypass loader policy:
                    // must satisfy either static PVH vaddr policy (including 256 KiB cap) or
                    // exact dynamic symbol extraction.
                    if enforce_static_pvh_vaddr_policy(elf_bytes).is_ok() {
                        enforce_static_len_cap(expected_bytes.len(), &receipt.fn_name)?;
                    } else {
                        reverify_dynamic_symbol(&receipt.fn_name)?;
                    }
                }
            }

            // Under strict provenance (`require_independent_kernel`), enforce canonical built-in
            // StoreWorld program invariants (minimum realistic code length and canonical
            // frame/stack bounds) so impossible stub fixtures (e.g., 12-byte prologue/epilogue
            // claiming `wire_echo_be`) cannot obtain `independent_kernel_verified`. Consumer
            // `stmt_blake3` recomputation runs as defense-in-depth AFTER pinned-store outer layout
            // authority succeeds in `verify_store_world_layout_authority` (`R31 P1-2`).
            if require_independent_kernel {
                if let Some(builtin_prog) = StoreWorldProgram::parse_cli(&receipt.program)
                    .ok()
                    .filter(|p| p.canonical_name() == receipt.program)
                {
                    let min_bytes = match builtin_prog {
                        StoreWorldProgram::WireEchoBe => MIN_BUILTIN_WIRE_ECHO_BE_BYTES,
                        StoreWorldProgram::KvWireTx => MIN_BUILTIN_KV_WIRE_TX_BYTES,
                    };
                    if expected_bytes.len() < min_bytes {
                        return Err(PccElfError::new(
                            "E_PCC_REPORT_BUILTIN_CODE_TOO_SHORT",
                            format!(
                                "StoreWorld built-in `{}` receipt linked_text_len ({} B) is below minimum realistic canonical bound ({min_bytes} B); synthetic/stub fixtures cannot satisfy strict provenance",
                                builtin_prog.canonical_name(),
                                expected_bytes.len()
                            ),
                        ));
                    }
                    if receipt.caller_len == 0 || receipt.caller_len > expected_bytes.len() {
                        return Err(PccElfError::new(
                            "E_PCC_UNVERIFIED_RECEIPT",
                            format!(
                                "StoreWorld built-in `{}` receipt caller_len ({}) outside [1, {}]",
                                builtin_prog.canonical_name(),
                                receipt.caller_len,
                                expected_bytes.len()
                            ),
                        ));
                    }
                    if receipt.frame_bytes != builtin_prog.expected_frame_bytes()
                        || receipt.static_stack_bound_bytes
                            != builtin_prog.expected_static_stack_bound_bytes()
                    {
                        return Err(PccElfError::new(
                            "E_PCC_UNVERIFIED_RECEIPT",
                            format!(
                                "StoreWorld built-in `{}` receipt frame/stack ({}/{}) disagrees with canonical ({}/{})",
                                builtin_prog.canonical_name(),
                                receipt.frame_bytes,
                                receipt.static_stack_bound_bytes,
                                builtin_prog.expected_frame_bytes(),
                                builtin_prog.expected_static_stack_bound_bytes()
                            ),
                        ));
                    }
                } else if receipt.program.starts_with("ssa:") {
                    if receipt.ssa_blake3.is_none() {
                        return Err(PccElfError::new(
                            "E_PCC_UNVERIFIED_RECEIPT",
                            format!(
                                "StoreWorld SSA receipt `{}` missing required ssa_blake3 under strict provenance",
                                receipt.fn_name
                            ),
                        ));
                    }
                } else {
                    return Err(PccElfError::new(
                        "E_PCC_UNVERIFIED_RECEIPT",
                        format!(
                            "StoreWorld receipt `{}` has unknown program `{}` (expected built-in `wire_echo_be`/`kv_wire_tx` or `ssa:<name>`)",
                            receipt.fn_name, receipt.program
                        ),
                    ));
                }
            }

            let elf_slice = slice_exec_vaddr_bytes(
                elf_bytes,
                &loader_view.exec_segments,
                receipt.vaddr_start,
                receipt.vaddr_end,
            )?;
            if elf_slice != expected_bytes.as_slice() {
                return Err(PccElfError::new(
                    "E_PCC_RECEIPT_BYTES_MISMATCH",
                    format!(
                        "ELF PF_X bytes at [0x{:x}, 0x{:x}) disagree with verified StoreWorld receipt for `{}`",
                        receipt.vaddr_start, receipt.vaddr_end, receipt.fn_name
                    ),
                ));
            }

            // R30 P2-B: Validate full bidirectional call-site consistency between
            // `receipt.call_sites` and `receipt.callees` (rejecting empty/non-empty contradictions
            // and mismatched/unreferenced callees fail-closed with `E_PCC_REPORT_CALL_SITE_MISMATCH`).
            validate_store_world_receipt_call_sites(
                &receipt.fn_name,
                &receipt.call_sites,
                &receipt.callees,
            )?;

            // R26 P1-2: Compute exact non-padding verified code ranges for StoreWorld composite
            // images (caller body + each disjoint embedded callee body, excluding internal linker
            // alignment padding).
            let sw_callee_spans: Vec<LinkedCalleeSpan<'_>> = receipt
                .callees
                .iter()
                .enumerate()
                .map(|(idx, c)| LinkedCalleeSpan {
                    idx,
                    name: &c.name,
                    target_offset: c.target_offset,
                    byte_len: c.byte_len,
                    raw_text_blake3: &c.raw_text_blake3,
                    text_blake3: &c.text_blake3,
                    body_subranges: &c.body_subranges,
                })
                .collect();
            let verified_code_ranges = compute_linked_verified_code_ranges(
                "StoreWorld PCC",
                &receipt.fn_name,
                receipt.vaddr_start,
                receipt.vaddr_end,
                receipt.caller_len,
                &expected_bytes,
                &sw_callee_spans,
            )?;

            // R30 P1-F + R31 P1-1/P1-2 + R34 P1-A/P1-B: Anchor BOTH child `body_subranges` AND
            // outer `caller_len`/layout/callee-set/provenance UNCONDITIONALLY against compiled-in
            // atomic leaves + physically disjoint `PinnedBuiltinStoreWorldManifest` (for built-ins)
            // or `PinnedStoreWorldCalleeStore` (for `ssa:*`)!
            let pinned_ind_verified = verify_store_world_layout_authority(
                &receipt,
                &expected_bytes,
                receipt.vaddr_start,
                &verified_code_ranges,
                v2_release_check.as_ref(),
                authority,
                require_independent_kernel,
            )?;

            let mut callee_set: BTreeSet<String> = BTreeSet::new();
            for c in &receipt.callees {
                callee_set.insert(c.ssa_blake3.clone());
            }
            let effective_ssa_blake3 = if let Some(ref ssa_hash) = receipt.ssa_blake3 {
                validate_non_placeholder_digest(ssa_hash, "ssa_blake3")?;
                ssa_hash.clone()
            } else {
                blake3_domain(PCC_STORE_WORLD_PROGRAM_SPEC_DOMAIN, receipt.program.as_bytes())
            };
            Ok(VerifiedFunctionRecord {
                fn_name: receipt.fn_name,
                vaddr_start: receipt.vaddr_start,
                vaddr_end: receipt.vaddr_end,
                verified_code_ranges,
                code_blake3: actual_raw_blake3,
                ssa_blake3: effective_ssa_blake3.clone(),
                contract_hash: compute_contract_hash(
                    &effective_ssa_blake3,
                    &receipt.stmt_blake3,
                    &receipt.semantics_blake3,
                ),
                stack_bound: Some(receipt.static_stack_bound_bytes as u64),
                step_bound: None,
                caller_step_bound: None,
                bounded_step_bound: None,
                proof_scope: None,
                callee_hashes: callee_set.into_iter().collect(),
                independent_kernel_verified: independent_kernel_verified && pinned_ind_verified,
            })
        }
        PCC_MEM_PROOF_SCHEMA | PCC_MEM_PROOF_SCHEMA_V3 => {
            let receipt: VerifyMemPccReceipt = serde_json::from_value(val).map_err(|e| {
                PccElfError::new(
                    "E_PCC_UNVERIFIED_RECEIPT",
                    format!("malformed VerifyMemPccReceipt JSON: {e}"),
                )
            })?;
            if !receipt.verified || receipt.status != "verified" {
                return Err(PccElfError::new(
                    "E_PCC_UNVERIFIED_RECEIPT",
                    format!(
                        "mem PCC receipt for `{}` is not verified (status=`{}`, verified={})",
                        receipt.fn_name, receipt.status, receipt.verified
                    ),
                ));
            }
            validate_non_placeholder_digest(&receipt.ssa_blake3, "ssa_blake3")?;
            validate_non_placeholder_digest(&receipt.stmt_blake3, "stmt_blake3")?;
            validate_non_placeholder_digest(&receipt.semantics_blake3, "semantics_blake3")?;
            validate_non_placeholder_digest(&receipt.lean_binary_sha256, "lean_binary_sha256")?;
            validate_receipt_pure_axioms(&receipt.axioms, &receipt.fn_name)?;
            verify_mem_receipt_isa_consistency(&receipt)?;

            let independent_kernel_verified = enforce_receipt_provenance(&StrictProvenanceCheck {
                receipt_kind: "mem PCC",
                fn_name: &receipt.fn_name,
                trust_model: &receipt.trust_model,
                semantics_blake3: &receipt.semantics_blake3,
                semantics_pinned: is_pinned_mem_semantics_for_mode(
                    receipt.proof_mode,
                    &receipt.semantics_blake3,
                ),
                lean_binary_sha256: &receipt.lean_binary_sha256,
                ind_recheck: receipt.independent_kernel_recheck.as_ref().map(|ind| {
                    IndRecheckFields {
                        nanoda_passed: ind.nanoda_passed,
                        leanchecker_paranoid_passed: ind.leanchecker_paranoid_passed,
                        nanoda_declarations_checked: ind.nanoda_declarations_checked,
                        nanoda_stack_size_bytes: ind.nanoda_stack_size_bytes,
                        export_blake3: &ind.export_blake3,
                        leanexport_sha256: &ind.leanexport_sha256,
                        nanoda_sha256: &ind.nanoda_sha256,
                        leanchecker_paranoid_sha256: &ind.leanchecker_paranoid_sha256,
                        axioms: &ind.axioms,
                    }
                }),
                v2_release_receipt: None,
                require_independent_kernel,
            })?;

            let expected_bytes = hex_to_bytes(&receipt.verified_text_bytes_hex).map_err(|e| {
                PccElfError::new(
                    "E_PCC_UNVERIFIED_RECEIPT",
                    format!("invalid verified_text_bytes_hex in receipt: {e}"),
                )
            })?;
            if expected_bytes.len() != receipt.text_size_bytes
                || hash_pcc_text_bytes(&expected_bytes) != receipt.text_blake3
            {
                return Err(PccElfError::new(
                    "E_PCC_UNVERIFIED_RECEIPT",
                    format!(
                        "mem PCC receipt `{}` internal byte/hash self-check failed",
                        receipt.fn_name
                    ),
                ));
            }
            let range = map_file_offset_to_exec_vaddr(
                &loader_view.exec_segments,
                receipt.text_file_offset,
                expected_bytes.len() as u64,
            )?;
            let elf_slice = slice_exec_vaddr_bytes(
                elf_bytes,
                &loader_view.exec_segments,
                range.vaddr_start,
                range.vaddr_end,
            )?;
            if elf_slice != expected_bytes.as_slice() {
                return Err(PccElfError::new(
                    "E_PCC_RECEIPT_BYTES_MISMATCH",
                    format!(
                        "ELF PF_X bytes at [0x{:x}, 0x{:x}) disagree with verified mem PCC receipt for `{}`",
                        range.vaddr_start, range.vaddr_end, receipt.fn_name
                    ),
                ));
            }
            // R26 P1-1: Reapply target-appropriate ELF loader policy (dynamic symbol extraction
            // with full relocation/IFUNC/DT_* checks on dynamic ELFs, or static PVH physical
            // placement policy `p_paddr == p_vaddr` on static PVH ELFs).
            enforce_target_elf_loader_policy(
                elf_bytes,
                "mem PCC",
                &receipt.fn_name,
                range,
                &expected_bytes,
                MAX_PCC_TEXT_BYTES,
                sw_policy,
            )?;
            let code_blake3 = blake3::hash(&expected_bytes).to_hex().to_string();
            // R32 P1-B + R33 P1-3 + R33 P2-2/P2-3: Authenticate `VerifyMemPccReceipt` against
            // hash-pinned `PinnedMemProofManifest`, parsed SSA AST `has_loop` scope, bounded-length
            // validity, consumer-recomputed Lean `stmt_blake3`, AND pinned independent-kernel
            // provenance tier + `export_blake3` (ZERO self-reported schema/scope/fuel/provenance!).
            let (step_bound, bounded_step_bound, pinned_ind_verified) =
                verify_mem_manifest_authority(
                    &receipt,
                    &expected_bytes,
                    authority,
                    require_independent_kernel,
                )?;
            Ok(VerifiedFunctionRecord {
                fn_name: receipt.fn_name,
                vaddr_start: range.vaddr_start,
                vaddr_end: range.vaddr_end,
                verified_code_ranges: vec![range],
                code_blake3,
                ssa_blake3: receipt.ssa_blake3.clone(),
                contract_hash: compute_contract_hash(
                    &receipt.ssa_blake3,
                    &receipt.stmt_blake3,
                    &receipt.semantics_blake3,
                ),
                // Balanced RSP on return (`post.rsp = init.rsp0 + 8`) does NOT prove 0 peak stack:
                // `X86_64MemSem.lean` allows functions that push/pop callee-saved registers.
                stack_bound: None,
                step_bound,
                caller_step_bound: None,
                bounded_step_bound,
                proof_scope: Some(receipt.proof_scope),
                callee_hashes: Vec::new(),
                independent_kernel_verified: independent_kernel_verified && pinned_ind_verified,
            })
        }
        PCC_LEAF_RECEIPT_SCHEMA => {
            let raw_release_receipt = val.get("release_receipt").cloned();
            let receipt: VerifyLeafPccReceipt = serde_json::from_value(val).map_err(|e| {
                PccElfError::new(
                    "E_PCC_UNVERIFIED_RECEIPT",
                    format!("malformed VerifyLeafPccReceipt JSON: {e}"),
                )
            })?;
            if !receipt.verified || receipt.status != "verified" {
                return Err(PccElfError::new(
                    "E_PCC_UNVERIFIED_RECEIPT",
                    format!(
                        "leaf PCC receipt for `{}` is not verified (status=`{}`, verified={})",
                        receipt.fn_name, receipt.status, receipt.verified
                    ),
                ));
            }
            let leaf = LeafKernel::parse_cli(&receipt.leaf_name).map_err(|e| {
                PccElfError::new(
                    "E_PCC_UNVERIFIED_RECEIPT",
                    format!(
                        "leaf PCC receipt has unknown leaf_name `{}`: {}",
                        receipt.leaf_name, e.message
                    ),
                )
            })?;
            let actual_elf_blake3 = blake3::hash(elf_bytes).to_hex().to_string();
            if receipt.elf_blake3 != actual_elf_blake3 {
                return Err(PccElfError::new(
                    "E_PCC_RECEIPT_ELF_MISMATCH",
                    format!(
                        "leaf PCC receipt `{}` elf_blake3 ({}) disagrees with target ELF ({actual_elf_blake3})",
                        receipt.fn_name, receipt.elf_blake3
                    ),
                ));
            }
            validate_non_placeholder_digest(&receipt.ssa_blake3, "ssa_blake3")?;
            validate_non_placeholder_digest(&receipt.stmt_blake3, "stmt_blake3")?;
            validate_non_placeholder_digest(&receipt.semantics_blake3, "semantics_blake3")?;
            validate_non_placeholder_digest(&receipt.lean_binary_sha256, "lean_binary_sha256")?;
            validate_receipt_pure_axioms(&receipt.axioms, &receipt.fn_name)?;

            let untrusted_v2 = parse_optional_untrusted_release_receipt(
                raw_release_receipt,
                receipt.release_receipt_blake3.as_deref(),
                "leaf PCC",
                &receipt.fn_name,
            )?;
            let v2_release_check = match untrusted_v2 {
                Some(untrusted) => {
                    let v2_bytes = hex_to_bytes(&receipt.text_bytes_hex).map_err(|e| {
                        PccElfError::new(
                            "E_PCC_UNVERIFIED_RECEIPT",
                            format!("invalid text_bytes_hex in leaf receipt: {e}"),
                        )
                    })?;
                    let ssa_b3 = decode_hex_32(&receipt.ssa_blake3, "ssa_blake3")
                        .map_err(PccElfError::from)?;
                    let stmt_b3 = decode_hex_32(&receipt.stmt_blake3, "stmt_blake3")
                        .map_err(PccElfError::from)?;
                    let elf_text_blake3 = *blake3::hash(&v2_bytes).as_bytes();
                    Some(build_v2_release_receipt_check(
                        untrusted,
                        receipt.release_receipt_blake3.clone(),
                        receipt.axioms.clone(),
                        ApprovedSourceClosure::Leaf(leaf),
                        Subject::Leaf {
                            fn_name: receipt.fn_name.clone(),
                            ssa_blake3: ssa_b3,
                            elf_text_blake3,
                            stmt_blake3: stmt_b3,
                        },
                    )?)
                }
                None => None,
            };

            let independent_kernel_verified = enforce_receipt_provenance(&StrictProvenanceCheck {
                receipt_kind: "leaf PCC",
                fn_name: &receipt.fn_name,
                trust_model: &receipt.trust_model,
                semantics_blake3: &receipt.semantics_blake3,
                semantics_pinned: is_pinned_leaf_semantics(
                    &receipt.leaf_name,
                    &receipt.semantics_blake3,
                ),
                lean_binary_sha256: &receipt.lean_binary_sha256,
                ind_recheck: receipt.independent_kernel_recheck.as_ref().map(|ind| {
                    IndRecheckFields {
                        nanoda_passed: ind.nanoda_passed,
                        leanchecker_paranoid_passed: ind.leanchecker_paranoid_passed,
                        nanoda_declarations_checked: ind.nanoda_declarations_checked,
                        nanoda_stack_size_bytes: ind.nanoda_stack_size_bytes,
                        export_blake3: &ind.export_blake3,
                        leanexport_sha256: &ind.leanexport_sha256,
                        nanoda_sha256: &ind.nanoda_sha256,
                        leanchecker_paranoid_sha256: &ind.leanchecker_paranoid_sha256,
                        axioms: &ind.axioms,
                    }
                }),
                v2_release_receipt: v2_release_check.as_ref(),
                require_independent_kernel,
            })?;

            // R34 P1-C: Unconditionally authenticate `receipt.semantics_blake3` against the
            // compiled-in pinned semantics closure for `leaf`, even when
            // `require_independent_kernel == false`! Never derive `expected_ssa` or
            // `contract_hash` from an unpinned/forged `receipt.semantics_blake3`.
            let pinned_leaf_semantics = leaf.pinned_semantics_blake3();
            if !is_pinned_leaf_semantics(&receipt.leaf_name, &receipt.semantics_blake3)
                || receipt.semantics_blake3 != pinned_leaf_semantics
            {
                return Err(PccElfError::new(
                    "E_PCC_REPORT_SEMANTICS_MISMATCH",
                    format!(
                        "leaf PCC receipt `{}` (`{}`) semantics_blake3 `{}` disagrees with compiled-in pinned leaf semantics `{pinned_leaf_semantics}`",
                        receipt.fn_name,
                        leaf.canonical_name(),
                        receipt.semantics_blake3
                    ),
                ));
            }

            if receipt.text_size_bytes != leaf.expected_len() {
                return Err(PccElfError::new(
                    "E_PCC_UNVERIFIED_RECEIPT",
                    format!(
                        "leaf PCC receipt `{}` text_size_bytes ({}) disagrees with canonical `{}` length ({})",
                        receipt.fn_name,
                        receipt.text_size_bytes,
                        leaf.canonical_name(),
                        leaf.expected_len()
                    ),
                ));
            }
            let expected_bytes = hex_to_bytes(&receipt.text_bytes_hex).map_err(|e| {
                PccElfError::new(
                    "E_PCC_UNVERIFIED_RECEIPT",
                    format!("invalid text_bytes_hex in leaf receipt: {e}"),
                )
            })?;
            if expected_bytes.len() != receipt.text_size_bytes
                || hash_pcc_text_bytes(&expected_bytes) != receipt.text_blake3
            {
                return Err(PccElfError::new(
                    "E_PCC_UNVERIFIED_RECEIPT",
                    format!(
                        "leaf PCC receipt `{}` internal byte/hash self-check failed",
                        receipt.fn_name
                    ),
                ));
            }
            let canonical_bytes = hex_to_bytes(canonical_leaf_text_hex(leaf)).map_err(|e| {
                PccElfError::new(
                    "E_PCC_LEAF_NONCANONICAL_BYTES",
                    format!("internal canonical leaf hex decode error: {e}"),
                )
            })?;
            if expected_bytes != canonical_bytes {
                return Err(PccElfError::new(
                    "E_PCC_LEAF_NONCANONICAL_BYTES",
                    format!(
                        "leaf PCC receipt `{}` machine-code bytes disagree with canonical proved `{}` bytes",
                        receipt.fn_name,
                        leaf.canonical_name()
                    ),
                ));
            }
            if receipt.static_stack_bound_bytes != leaf.static_stack_bound_bytes() {
                return Err(PccElfError::new(
                    "E_PCC_UNVERIFIED_RECEIPT",
                    format!(
                        "leaf PCC receipt `{}` static_stack_bound_bytes ({}) disagrees with canonical `{}` bound ({})",
                        receipt.fn_name,
                        receipt.static_stack_bound_bytes,
                        leaf.canonical_name(),
                        leaf.static_stack_bound_bytes()
                    ),
                ));
            }
            let expected_ssa = compute_leaf_ssa_blake3(leaf, pinned_leaf_semantics);
            if receipt.ssa_blake3 != expected_ssa {
                return Err(PccElfError::new(
                    "E_PCC_UNVERIFIED_RECEIPT",
                    format!(
                        "leaf PCC receipt `{}` ssa_blake3 ({}) disagrees with canonical leaf spec digest ({expected_ssa})",
                        receipt.fn_name, receipt.ssa_blake3
                    ),
                ));
            }
            let expected_stmt =
                compute_leaf_stmt_blake3(&render_leaf_verification_lean(leaf, &expected_bytes));
            if receipt.stmt_blake3 != expected_stmt {
                return Err(PccElfError::new(
                    "E_PCC_UNVERIFIED_RECEIPT",
                    format!(
                        "leaf PCC receipt `{}` stmt_blake3 ({}) disagrees with recomputed consumer Lean statement digest ({expected_stmt})",
                        receipt.fn_name, receipt.stmt_blake3
                    ),
                ));
            }
            if receipt.vaddr_end.checked_sub(receipt.vaddr_start)
                != Some(expected_bytes.len() as u64)
            {
                return Err(PccElfError::new(
                    "E_PCC_INVALID_VERIFIED_RANGE",
                    format!(
                        "leaf PCC receipt vaddr range [0x{:x}, 0x{:x}) length disagrees with text_size_bytes ({})",
                        receipt.vaddr_start,
                        receipt.vaddr_end,
                        expected_bytes.len()
                    ),
                ));
            }

            // R24 P1 #3: Re-apply the producer ELF placement policy (`static_pvh_vaddr` vs
            // `dynamic_symbol`) so `p_paddr != p_vaddr` or dynamic-symbol mismatches can NEVER
            // bypass coverage reporting.
            let reverify_leaf_dynamic_symbol = |fn_name: &str| -> Result<(), PccElfError> {
                let extracted = extract_elf_dynamic_symbol_text_loader_view_only(
                    elf_bytes,
                    fn_name,
                    MAX_PCC_TEXT_BYTES,
                )
                .map_err(|e| {
                    PccElfError::new(
                        "E_PCC_REPORT_SYMBOL_MISMATCH",
                        format!(
                            "leaf DynamicSymbol loader-view extraction failed for `{fn_name}`: {} ({})",
                            e.code, e.message
                        ),
                    )
                })?;
                let extracted_end = extracted.vaddr.checked_add(extracted.bytes.len() as u64);
                if extracted.vaddr != receipt.vaddr_start
                    || extracted_end != Some(receipt.vaddr_end)
                    || extracted.bytes.len() != expected_bytes.len()
                    || extracted.bytes.as_slice() != expected_bytes.as_slice()
                {
                    return Err(PccElfError::new(
                        "E_PCC_REPORT_SYMBOL_MISMATCH",
                        format!(
                            "leaf DynamicSymbol `{fn_name}` loader-view slice [0x{:x}, {:?}) ({} B) disagrees with receipt [0x{:x}, 0x{:x}) ({} B)",
                            extracted.vaddr,
                            extracted_end,
                            extracted.bytes.len(),
                            receipt.vaddr_start,
                            receipt.vaddr_end,
                            expected_bytes.len()
                        ),
                    ));
                }
                Ok(())
            };

            match receipt.extraction_mode.as_deref() {
                Some(LEAF_EXTRACTION_MODE_STATIC_PVH_VADDR) => {
                    if sw_policy == StoreWorldCoveragePolicy::RequireDynamicSymbol {
                        return Err(PccElfError::new(
                            "E_PCC_REPORT_POLICY_MISMATCH",
                            format!(
                                "leaf PCC receipt `{}` reports static_pvh_vaddr under RequireDynamicSymbol policy",
                                receipt.fn_name
                            ),
                        ));
                    }
                    enforce_static_pvh_vaddr_policy(elf_bytes)?;
                    // R34 P2-7: Static PVH has no ELF symbol table lookup, so forbid arbitrary
                    // unauthenticated `fn_name` labels; require canonical leaf name!
                    if receipt.fn_name != leaf.canonical_name() {
                        return Err(PccElfError::new(
                            "E_PCC_REPORT_LEAF_NAME_MISMATCH",
                            format!(
                                "leaf PCC receipt `{}` under static_pvh_vaddr mode must use canonical leaf fn_name `{}`",
                                receipt.fn_name,
                                leaf.canonical_name()
                            ),
                        ));
                    }
                }
                Some(LEAF_EXTRACTION_MODE_DYNAMIC_SYMBOL) => {
                    if sw_policy == StoreWorldCoveragePolicy::RequireStaticPvhVaddr {
                        return Err(PccElfError::new(
                            "E_PCC_REPORT_POLICY_MISMATCH",
                            format!(
                                "leaf PCC receipt `{}` reports dynamic_symbol under RequireStaticPvhVaddr policy",
                                receipt.fn_name
                            ),
                        ));
                    }
                    if enforce_static_pvh_vaddr_policy(elf_bytes).is_ok() {
                        return Err(PccElfError::new(
                            "E_PCC_REPORT_SYMBOL_MISMATCH",
                            format!(
                                "leaf PCC receipt `{}` claims dynamic_symbol on a static PVH ET_EXEC ELF (static_pvh_vaddr required)",
                                receipt.fn_name
                            ),
                        ));
                    }
                    reverify_leaf_dynamic_symbol(&receipt.fn_name)?;
                }
                Some(other) => {
                    return Err(PccElfError::new(
                        "E_PCC_LEAF_INVALID_EXTRACTION_MODE",
                        format!(
                            "leaf PCC receipt `{}` carries unrecognized extraction_mode `{other}` (expected `{LEAF_EXTRACTION_MODE_STATIC_PVH_VADDR}` or `{LEAF_EXTRACTION_MODE_DYNAMIC_SYMBOL}`)",
                            receipt.fn_name
                        ),
                    ));
                }
                None => {
                    if require_independent_kernel
                        || sw_policy != StoreWorldCoveragePolicy::StrictMatchElf
                    {
                        return Err(PccElfError::new(
                            "E_PCC_LEAF_MISSING_EXTRACTION_MODE",
                            format!(
                                "leaf PCC receipt `{}` missing required extraction_mode under strict provenance/policy mode",
                                receipt.fn_name
                            ),
                        ));
                    }
                    // Even in non-strict mode, NEVER allow `None` to bypass ELF loader policy:
                    // must satisfy either static PVH vaddr policy (with canonical leaf name) or
                    // exact dynamic-symbol extraction.
                    if enforce_static_pvh_vaddr_policy(elf_bytes).is_ok() {
                        if receipt.fn_name != leaf.canonical_name() {
                            return Err(PccElfError::new(
                                "E_PCC_REPORT_LEAF_NAME_MISMATCH",
                                format!(
                                    "leaf PCC receipt `{}` under static_pvh_vaddr mode must use canonical leaf fn_name `{}`",
                                    receipt.fn_name,
                                    leaf.canonical_name()
                                ),
                            ));
                        }
                    } else {
                        reverify_leaf_dynamic_symbol(&receipt.fn_name)?;
                    }
                }
            }

            let elf_slice = slice_exec_vaddr_bytes(
                elf_bytes,
                &loader_view.exec_segments,
                receipt.vaddr_start,
                receipt.vaddr_end,
            )?;
            if elf_slice != expected_bytes.as_slice() {
                return Err(PccElfError::new(
                    "E_PCC_RECEIPT_BYTES_MISMATCH",
                    format!(
                        "ELF PF_X bytes at [0x{:x}, 0x{:x}) disagree with verified leaf PCC receipt for `{}`",
                        receipt.vaddr_start, receipt.vaddr_end, receipt.fn_name
                    ),
                ));
            }
            let pinned_leaf_ind_verified = verify_leaf_provenance_authority(&LeafProvenanceCheck {
                leaf,
                receipt_kind: "leaf PCC",
                fn_name: &receipt.fn_name,
                expected_stmt: &expected_stmt,
                trust_model: &receipt.trust_model,
                semantics_blake3: &receipt.semantics_blake3,
                lean_binary_sha256: &receipt.lean_binary_sha256,
                ind_recheck: receipt.independent_kernel_recheck.as_ref().map(|ind| {
                    IndRecheckFields {
                        nanoda_passed: ind.nanoda_passed,
                        leanchecker_paranoid_passed: ind.leanchecker_paranoid_passed,
                        nanoda_declarations_checked: ind.nanoda_declarations_checked,
                        nanoda_stack_size_bytes: ind.nanoda_stack_size_bytes,
                        export_blake3: &ind.export_blake3,
                        leanexport_sha256: &ind.leanexport_sha256,
                        nanoda_sha256: &ind.nanoda_sha256,
                        leanchecker_paranoid_sha256: &ind.leanchecker_paranoid_sha256,
                        axioms: &ind.axioms,
                    }
                }),
                v2_release_receipt: v2_release_check.as_ref(),
                authority,
                require_independent_kernel,
            })?;

            let code_blake3 = blake3::hash(&expected_bytes).to_hex().to_string();
            Ok(VerifiedFunctionRecord {
                fn_name: receipt.fn_name,
                vaddr_start: receipt.vaddr_start,
                vaddr_end: receipt.vaddr_end,
                verified_code_ranges: vec![VaddrRange {
                    vaddr_start: receipt.vaddr_start,
                    vaddr_end: receipt.vaddr_end,
                }],
                code_blake3,
                ssa_blake3: expected_ssa.clone(),
                contract_hash: compute_contract_hash(
                    &expected_ssa,
                    &receipt.stmt_blake3,
                    pinned_leaf_semantics,
                ),
                stack_bound: Some(leaf.static_stack_bound_bytes()),
                step_bound: None,
                caller_step_bound: None,
                bounded_step_bound: None,
                proof_scope: None,
                callee_hashes: Vec::new(),
                independent_kernel_verified: independent_kernel_verified
                    && pinned_leaf_ind_verified,
            })
        }
        PCC_PROOF_SCHEMA => {
            let receipt: VerifyElfPccReceipt = serde_json::from_value(val).map_err(|e| {
                PccElfError::new(
                    "E_PCC_UNVERIFIED_RECEIPT",
                    format!("malformed VerifyElfPccReceipt JSON: {e}"),
                )
            })?;
            if !receipt.verified || receipt.status != "verified" {
                return Err(PccElfError::new(
                    "E_PCC_UNVERIFIED_RECEIPT",
                    format!(
                        "scalar ELF PCC receipt for `{}` is not verified (status=`{}`, verified={})",
                        receipt.fn_name, receipt.status, receipt.verified
                    ),
                ));
            }
            validate_non_placeholder_digest(&receipt.ssa_blake3, "ssa_blake3")?;
            validate_non_placeholder_digest(&receipt.proof_cache_key, "proof_cache_key")?;
            validate_non_placeholder_digest(&receipt.semantics_blake3, "semantics_blake3")?;
            validate_receipt_pure_axioms(&receipt.axioms, &receipt.fn_name)?;

            if require_independent_kernel {
                return Err(PccElfError::new(
                    "E_PCC_INDEPENDENT_KERNEL_REQUIRED",
                    format!(
                        "scalar ELF PCC receipt for `{}` does not carry an independent-kernel recheck report",
                        receipt.fn_name
                    ),
                ));
            }

            let expected_bytes = hex_to_bytes(&receipt.verified_text_bytes_hex).map_err(|e| {
                PccElfError::new(
                    "E_PCC_UNVERIFIED_RECEIPT",
                    format!("invalid verified_text_bytes_hex in receipt: {e}"),
                )
            })?;
            if expected_bytes.len() != receipt.text_size_bytes
                || hash_pcc_text_bytes(&expected_bytes) != receipt.text_blake3
            {
                return Err(PccElfError::new(
                    "E_PCC_UNVERIFIED_RECEIPT",
                    format!(
                        "scalar ELF PCC receipt `{}` internal byte/hash self-check failed",
                        receipt.fn_name
                    ),
                ));
            }
            let range = map_file_offset_to_exec_vaddr(
                &loader_view.exec_segments,
                receipt.text_file_offset,
                expected_bytes.len() as u64,
            )?;
            let elf_slice = slice_exec_vaddr_bytes(
                elf_bytes,
                &loader_view.exec_segments,
                range.vaddr_start,
                range.vaddr_end,
            )?;
            if elf_slice != expected_bytes.as_slice() {
                return Err(PccElfError::new(
                    "E_PCC_RECEIPT_BYTES_MISMATCH",
                    format!(
                        "ELF PF_X bytes at [0x{:x}, 0x{:x}) disagree with verified scalar PCC receipt for `{}`",
                        range.vaddr_start, range.vaddr_end, receipt.fn_name
                    ),
                ));
            }
            enforce_target_elf_loader_policy(
                elf_bytes,
                "scalar ELF PCC",
                &receipt.fn_name,
                range,
                &expected_bytes,
                MAX_PCC_TEXT_BYTES,
                sw_policy,
            )?;
            let code_blake3 = blake3::hash(&expected_bytes).to_hex().to_string();
            // R33 P1-1: Require `PCC_PROOF_SCHEMA` (`VerifyElfPccReceipt`) to be anchored to a
            // dedicated hash-pinned `PinnedScalarElfProofManifest` with recomputed
            // `noble-pcc-ssa/v1` digest and producer `compute_proof_cache_key`!
            let (auth_ssa, auth_cache_key, auth_semantics) =
                verify_scalar_elf_pcc_authority(&receipt, authority)?;
            Ok(VerifiedFunctionRecord {
                fn_name: receipt.fn_name,
                vaddr_start: range.vaddr_start,
                vaddr_end: range.vaddr_end,
                verified_code_ranges: vec![range],
                code_blake3,
                ssa_blake3: auth_ssa.clone(),
                contract_hash: compute_contract_hash(&auth_ssa, &auth_cache_key, &auth_semantics),
                // Balanced RSP on return does NOT prove 0 peak stack (`X86_64Sem.lean` permits
                // functions that push/pop callee-saved registers).
                stack_bound: None,
                step_bound: None,
                caller_step_bound: None,
                bounded_step_bound: None,
                proof_scope: None,
                callee_hashes: Vec::new(),
                independent_kernel_verified: false,
            })
        }
        other => Err(PccElfError::new(
            "E_PCC_UNVERIFIED_RECEIPT",
            format!(
                "untrusted/unsupported receipt schema `{other}` (expected verified noble-pcc receipt; unsigned producer manifests are forbidden)"
            ),
        )),
    }
}

/// Build an authoritative loader-view `CoverageReport` directly from ELF64 bytes and receipt
/// JSON strings under an explicit consumer-chosen `StoreWorldCoveragePolicy` (using
/// `PinnedLayoutAuthority::builtins_only()`).
pub fn build_coverage_report_with_policy(
    elf_bytes: &[u8],
    receipt_jsons: &[&str],
    require_independent_kernel: bool,
    sw_policy: StoreWorldCoveragePolicy,
) -> Result<CoverageReport, PccElfError> {
    build_coverage_report_with_authority(
        elf_bytes,
        receipt_jsons,
        require_independent_kernel,
        sw_policy,
        &PinnedLayoutAuthority::builtins_only(),
    )
}

/// Build an authoritative loader-view `CoverageReport` directly from ELF64 bytes and receipt
/// JSON strings under an explicit `StoreWorldCoveragePolicy` and `PinnedLayoutAuthority`
/// (`R30 P1-F`).
pub fn build_coverage_report_with_authority(
    elf_bytes: &[u8],
    receipt_jsons: &[&str],
    require_independent_kernel: bool,
    sw_policy: StoreWorldCoveragePolicy,
    authority: &PinnedLayoutAuthority,
) -> Result<CoverageReport, PccElfError> {
    let loader_view = parse_elf64_loader_view(elf_bytes)?;
    let mut records = Vec::with_capacity(receipt_jsons.len());
    for raw in receipt_jsons {
        let rec = extract_verified_record_from_receipt_json_with_authority(
            elf_bytes,
            &loader_view,
            raw,
            require_independent_kernel,
            sw_policy,
            authority,
        )?;
        records.push(rec);
    }
    compute_coverage_report(elf_bytes, records)
}

/// Compute an authoritative loader-view `CoverageReport` from raw ELF64 bytes and a set of
/// independently verified function records.
///
/// Re-verifies every record against the ELF's `PF_X` `PT_LOAD` segments (`code_blake3` must match
/// exact loader-view ELF bytes!) and computes the exact deduplicated set union of verified ranges
/// so aliased/overlapping ranges can NEVER be subtracted twice.
///
/// Narrowed to `pub(crate)` (`R34 P2-6`) so external callers can NEVER construct unauthenticated
/// `VerifiedFunctionRecord` structs and bypass receipt/authority verification.
pub(crate) fn compute_coverage_report(
    elf_bytes: &[u8],
    mut verified_functions: Vec<VerifiedFunctionRecord>,
) -> Result<CoverageReport, PccElfError> {
    let loader_view = parse_elf64_loader_view(elf_bytes)?;
    let mut raw_ranges = Vec::with_capacity(verified_functions.len());

    for rec in &mut verified_functions {
        let slice = slice_exec_vaddr_bytes(
            elf_bytes,
            &loader_view.exec_segments,
            rec.vaddr_start,
            rec.vaddr_end,
        )?;
        let actual_code_blake3 = blake3::hash(slice).to_hex().to_string();
        if actual_code_blake3 != rec.code_blake3 {
            return Err(PccElfError::new(
                "E_PCC_RECEIPT_BYTES_MISMATCH",
                format!(
                    "function `{}` [0x{:x}, 0x{:x}) code_blake3 mismatch: expected {}, got {}",
                    rec.fn_name, rec.vaddr_start, rec.vaddr_end, rec.code_blake3, actual_code_blake3
                ),
            ));
        }
        rec.callee_hashes.sort();
        rec.callee_hashes.dedup();
        validate_verified_code_ranges(rec, "computed")?;
        raw_ranges.extend_from_slice(&rec.verified_code_ranges);
    }

    verified_functions.sort_by(|a, b| {
        (
            a.vaddr_start,
            a.vaddr_end,
            &a.code_blake3,
            &a.ssa_blake3,
            &a.fn_name,
        )
            .cmp(&(
                b.vaddr_start,
                b.vaddr_end,
                &b.code_blake3,
                &b.ssa_blake3,
                &b.fn_name,
            ))
    });

    let merged_verified_ranges = merge_vaddr_ranges(&raw_ranges);
    let merged_intervals: Vec<HalfOpenInterval> = merged_verified_ranges
        .iter()
        .map(|r| HalfOpenInterval {
            lo: r.vaddr_start,
            hi: r.vaddr_end,
        })
        .collect();
    let verified_exec_bytes = core_validate_canonical_intervals(&merged_intervals).map_err(|err| {
        let detail = match err {
            IntervalCoreError::EmptyOrInvertedInterval => {
                "merged_verified_ranges contains empty/inverted interval"
            }
            IntervalCoreError::UnsortedOrUnmergedIntervals => {
                "merged_verified_ranges is unsorted or unmerged"
            }
            IntervalCoreError::LengthSumOverflow => "verified_exec_bytes summation overflow",
            _ => "merged_verified_ranges validation failed",
        };
        PccElfError::new("E_PCC_INVALID_VERIFIED_RANGE", detail)
    })?;

    let unverified_text_bytes =
        core_compute_unverified_exec_bytes(loader_view.total_exec_bytes, verified_exec_bytes)
            .map_err(|_| {
                PccElfError::new(
                    "E_PCC_INVALID_VERIFIED_RANGE",
                    format!(
                        "verified_exec_bytes ({verified_exec_bytes}) exceeds total_exec_bytes ({})",
                        loader_view.total_exec_bytes
                    ),
                )
            })?;

    let provenance_verified = !verified_functions.is_empty()
        && verified_functions
            .iter()
            .all(|f| f.independent_kernel_verified);

    Ok(CoverageReport {
        schema: PCC_COVERAGE_REPORT_SCHEMA.to_string(),
        image_id: loader_view.image_id,
        total_exec_bytes: loader_view.total_exec_bytes,
        verified_exec_bytes,
        unverified_text_bytes,
        provenance_verified,
        cert_evidence_kind: CertEvidenceKind::OfflineReceiptConsistencyOnly,
        offline_receipt_consistency_only: true,
        exec_segments: loader_view.exec_segments,
        merged_verified_ranges,
        verified_functions,
    })
}

/// CLI entrypoint for `noble-pcc coverage-report`.
pub fn run_coverage_report(args: &CoverageReportArgs) -> Result<CoverageReport, PccElfError> {
    let CoverageReportArgs {
        elf_path,
        receipt_paths,
        out_path,
        require_independent_kernel,
        extraction_policy,
        callee_store,
        expected_callee_store_blake3,
        store_world_callee_store,
        expected_store_world_callee_store_blake3,
        builtin_sw_manifest,
        expected_builtin_sw_manifest_blake3,
        mem_manifest,
        expected_mem_manifest_blake3,
        scalar_manifest,
        expected_scalar_manifest_blake3,
        leaf_manifest,
        expected_leaf_manifest_blake3,
    } = args;
    let authority = PinnedLayoutAuthority::from_cli_pins(&CliPinSpecs {
        callee_store: callee_store.as_deref(),
        expected_callee_store_blake3: expected_callee_store_blake3.as_deref(),
        store_world_callee_store: store_world_callee_store.as_deref(),
        expected_store_world_callee_store_blake3: expected_store_world_callee_store_blake3
            .as_deref(),
        builtin_sw_manifest: builtin_sw_manifest.as_deref(),
        expected_builtin_sw_manifest_blake3: expected_builtin_sw_manifest_blake3.as_deref(),
        mem_manifest: mem_manifest.as_deref(),
        expected_mem_manifest_blake3: expected_mem_manifest_blake3.as_deref(),
        scalar_manifest: scalar_manifest.as_deref(),
        expected_scalar_manifest_blake3: expected_scalar_manifest_blake3.as_deref(),
        leaf_manifest: leaf_manifest.as_deref(),
        expected_leaf_manifest_blake3: expected_leaf_manifest_blake3.as_deref(),
    })?;
    let elf_bytes = fs::read(elf_path).map_err(|e| {
        PccElfError::new(
            "E_PCC_ELF_IO",
            format!("failed reading ELF {}: {e}", elf_path.display()),
        )
    })?;
    let mut receipt_raws = Vec::with_capacity(receipt_paths.len());
    for rp in receipt_paths {
        let raw = fs::read_to_string(rp).map_err(|e| {
            PccElfError::new(
                "E_PCC_RECEIPT_IO",
                format!("failed reading receipt {}: {e}", rp.display()),
            )
        })?;
        receipt_raws.push(raw);
    }
    let receipt_refs: Vec<&str> = receipt_raws.iter().map(String::as_str).collect();
    let report = build_coverage_report_with_authority(
        &elf_bytes,
        &receipt_refs,
        *require_independent_kernel,
        *extraction_policy,
        &authority,
    )?;
    if let Some(ref out_path) = out_path {
        let json = serde_json::to_string_pretty(&report).map_err(|e| {
            PccElfError::new(
                "E_PCC_REPORT_IO",
                format!("failed serializing coverage report: {e}"),
            )
        })?;
        fs::write(out_path, format!("{json}\n")).map_err(|e| {
            PccElfError::new(
                "E_PCC_REPORT_IO",
                format!("failed writing coverage report {}: {e}", out_path.display()),
            )
        })?;
    }
    Ok(report)
}

fn validate_coverage_report_invariants(
    report: &CoverageReport,
    label: &str,
) -> Result<(), PccElfError> {
    if report.schema != PCC_COVERAGE_REPORT_SCHEMA {
        return Err(PccElfError::new(
            "E_PCC_COVERAGE_SCHEMA_UNSUPPORTED",
            format!(
                "{label} coverage report has unsupported schema `{}` (expected `{PCC_COVERAGE_REPORT_SCHEMA}`)",
                report.schema
            ),
        ));
    }

    // R25 P1-2: Reconcile `exec_segments`, `total_exec_bytes`, and `verified_functions` containment!
    let mut seg_file_ranges: Vec<(u64, u64)> = Vec::with_capacity(report.exec_segments.len());
    let mut seg_mem_ranges: Vec<(u64, u64)> = Vec::with_capacity(report.exec_segments.len());
    let mut expected_total_exec = 0u64;
    for (idx, seg) in report.exec_segments.iter().enumerate() {
        let ExecSegmentRange {
            p_vaddr,
            p_offset: _,
            p_filesz,
            p_memsz,
            p_flags,
        } = *seg;
        if p_filesz == 0 {
            return Err(PccElfError::new(
                "E_PCC_INVALID_COVERAGE_REPORT",
                format!("{label} exec_segments[{idx}] has forbidden zero p_filesz"),
            ));
        }
        if p_filesz > p_memsz {
            return Err(PccElfError::new(
                "E_PCC_INVALID_COVERAGE_REPORT",
                format!(
                    "{label} exec_segments[{idx}] has p_filesz ({p_filesz}) > p_memsz ({p_memsz})"
                ),
            ));
        }
        if (p_flags & PF_X) == 0 || (p_flags & PF_W) != 0 {
            return Err(PccElfError::new(
                "E_PCC_INVALID_COVERAGE_REPORT",
                format!(
                    "{label} exec_segments[{idx}] has invalid p_flags (0x{p_flags:x}; expected PF_X without PF_W)"
                ),
            ));
        }
        let file_end = p_vaddr.checked_add(p_filesz).ok_or_else(|| {
            PccElfError::new(
                "E_PCC_INVALID_COVERAGE_REPORT",
                format!("{label} exec_segments[{idx}] p_vaddr + p_filesz overflow"),
            )
        })?;
        let mem_end = p_vaddr.checked_add(p_memsz).ok_or_else(|| {
            PccElfError::new(
                "E_PCC_INVALID_COVERAGE_REPORT",
                format!("{label} exec_segments[{idx}] p_vaddr + p_memsz overflow"),
            )
        })?;
        expected_total_exec = expected_total_exec.checked_add(p_filesz).ok_or_else(|| {
            PccElfError::new(
                "E_PCC_INVALID_COVERAGE_REPORT",
                format!("{label} exec_segments p_filesz sum overflow"),
            )
        })?;
        seg_file_ranges.push((p_vaddr, file_end));
        seg_mem_ranges.push((p_vaddr, mem_end));
    }
    seg_mem_ranges.sort_unstable_by_key(|&(start, end)| (start, end));
    for win in seg_mem_ranges.windows(2) {
        if win[0].1 > win[1].0 {
            return Err(PccElfError::new(
                "E_PCC_INVALID_COVERAGE_REPORT",
                format!(
                    "{label} exec_segments contain overlapping virtual address ranges [0x{:x}, 0x{:x}) and [0x{:x}, 0x{:x})",
                    win[0].0, win[0].1, win[1].0, win[1].1
                ),
            ));
        }
    }
    if expected_total_exec != report.total_exec_bytes {
        return Err(PccElfError::new(
            "E_PCC_COVERAGE_TOTAL_EXEC_MISMATCH",
            format!(
                "{label} total_exec_bytes ({}) disagrees with exec_segments p_filesz sum ({expected_total_exec})",
                report.total_exec_bytes
            ),
        ));
    }
    seg_file_ranges.sort_unstable_by_key(|&(start, end)| (start, end));

    let mut raw_ranges = Vec::with_capacity(report.verified_functions.len());
    for f in &report.verified_functions {
        if f.vaddr_start >= f.vaddr_end {
            return Err(PccElfError::new(
                "E_PCC_INVALID_COVERAGE_REPORT",
                format!(
                    "{label} verified_functions entry `{}` has empty/inverted range [0x{:x}, 0x{:x})",
                    f.fn_name, f.vaddr_start, f.vaddr_end
                ),
            ));
        }
        let range_in_file_backed_exec = |r_start: u64, r_end: u64| -> bool {
            let seg_pos = seg_file_ranges.partition_point(|&(start, _)| start <= r_start);
            seg_pos > 0 && {
                let (seg_start, seg_file_end) = seg_file_ranges[seg_pos - 1];
                r_start >= seg_start && r_end <= seg_file_end
            }
        };
        if !range_in_file_backed_exec(f.vaddr_start, f.vaddr_end) {
            return Err(PccElfError::new(
                "E_PCC_VERIFIED_RANGE_OUTSIDE_EXEC_SEGMENT",
                format!(
                    "{label} verified_functions entry `{}` [0x{:x}, 0x{:x}) does not lie inside any file-backed exec_segments interval",
                    f.fn_name, f.vaddr_start, f.vaddr_end
                ),
            ));
        }
        validate_verified_code_ranges(f, label)?;
        for (idx, r) in f.verified_code_ranges.iter().enumerate() {
            if !range_in_file_backed_exec(r.vaddr_start, r.vaddr_end) {
                return Err(PccElfError::new(
                    "E_PCC_VERIFIED_RANGE_OUTSIDE_EXEC_SEGMENT",
                    format!(
                        "{label} verified_functions entry `{}` verified_code_ranges[{idx}] [0x{:x}, 0x{:x}) does not lie inside any file-backed exec_segments interval",
                        f.fn_name, r.vaddr_start, r.vaddr_end
                    ),
                ));
            }
            raw_ranges.push(*r);
        }
    }
    let expected_merged = merge_vaddr_ranges(&raw_ranges);
    if report.merged_verified_ranges != expected_merged {
        return Err(PccElfError::new(
            "E_PCC_INVALID_COVERAGE_REPORT",
            format!(
                "{label} merged_verified_ranges disagrees with canonical union of verified_functions (unmerged adjacent or forged ranges)"
            ),
        ));
    }
    let expected_provenance = !report.verified_functions.is_empty()
        && report
            .verified_functions
            .iter()
            .all(|f| f.independent_kernel_verified);
    if report.provenance_verified != expected_provenance {
        return Err(PccElfError::new(
            "E_PCC_INVALID_COVERAGE_REPORT",
            format!(
                "{label} provenance_verified ({}) disagrees with verified_functions independent_kernel_verified recomputation ({expected_provenance})",
                report.provenance_verified
            ),
        ));
    }
    if !report.offline_receipt_consistency_only
        || report.cert_evidence_kind != CertEvidenceKind::OfflineReceiptConsistencyOnly
    {
        return Err(PccElfError::new(
            "E_PCC_INVALID_COVERAGE_REPORT",
            format!(
                "{label} coverage report claims non-offline certification evidence (`cert_evidence_kind={:?}`, `offline_receipt_consistency_only={}`) which offline coverage-report ingestion cannot establish",
                report.cert_evidence_kind, report.offline_receipt_consistency_only
            ),
        ));
    }

    let merged_intervals: Vec<HalfOpenInterval> = report
        .merged_verified_ranges
        .iter()
        .map(|r| HalfOpenInterval {
            lo: r.vaddr_start,
            hi: r.vaddr_end,
        })
        .collect();
    let merged_sum = core_validate_canonical_intervals(&merged_intervals).map_err(|err| {
        let msg = match err {
            IntervalCoreError::EmptyOrInvertedInterval => {
                format!("{label} merged_verified_ranges contains empty/inverted range")
            }
            IntervalCoreError::UnsortedOrUnmergedIntervals => {
                format!("{label} merged_verified_ranges is unsorted, overlapping, or unmerged adjacent")
            }
            IntervalCoreError::LengthSumOverflow => {
                format!("{label} merged_verified_ranges byte sum overflow")
            }
            _ => format!("{label} merged_verified_ranges failed canonical validation"),
        };
        PccElfError::new("E_PCC_INVALID_COVERAGE_REPORT", msg)
    })?;
    if merged_sum != report.verified_exec_bytes {
        return Err(PccElfError::new(
            "E_PCC_INVALID_COVERAGE_REPORT",
            format!(
                "{label} verified_exec_bytes ({}) disagrees with merged_verified_ranges sum ({merged_sum})",
                report.verified_exec_bytes
            ),
        ));
    }
    let expected_unverified =
        core_compute_unverified_exec_bytes(report.total_exec_bytes, report.verified_exec_bytes)
            .map_err(|_| {
                PccElfError::new(
                    "E_PCC_INVALID_COVERAGE_REPORT",
                    format!(
                        "{label} verified_exec_bytes ({}) exceeds total_exec_bytes ({})",
                        report.verified_exec_bytes, report.total_exec_bytes
                    ),
                )
            })?;
    if report.unverified_text_bytes != expected_unverified {
        return Err(PccElfError::new(
            "E_PCC_INVALID_COVERAGE_REPORT",
            format!(
                "{label} unverified_text_bytes ({}) != total_exec_bytes - verified_exec_bytes ({expected_unverified})",
                report.unverified_text_bytes
            ),
        ));
    }
    Ok(())
}

/// Evaluate the CI monotonicity gate: fail closed with `E_PCC_UNVERIFIED_BYTES_REGRESSION` if
/// `current.unverified_text_bytes > baseline.unverified_text_bytes`, or if verified coverage drops
/// to 0 bytes from a non-zero baseline (`E_PCC_ZERO_VERIFIED_BYTES_REGRESSION`).
pub fn check_coverage_gate(
    current: &CoverageReport,
    baseline: &CoverageReport,
) -> Result<CoverageGateReport, Box<CoverageGateFailure>> {
    check_coverage_gate_with_options(current, baseline, &CoverageGateOptions::default())
}

/// Evaluate the CI monotonicity gate with explicit verified-slot / verified-byte floors.
pub fn check_coverage_gate_with_options(
    current: &CoverageReport,
    baseline: &CoverageReport,
    options: &CoverageGateOptions,
) -> Result<CoverageGateReport, Box<CoverageGateFailure>> {
    validate_coverage_report_invariants(baseline, "baseline").map_err(|error| {
        Box::new(CoverageGateFailure {
            error,
            report: None,
        })
    })?;
    validate_coverage_report_invariants(current, "current").map_err(|error| {
        Box::new(CoverageGateFailure {
            error,
            report: None,
        })
    })?;

    let old_u = baseline.unverified_text_bytes;
    let new_u = current.unverified_text_bytes;
    let delta_i128 = i128::from(new_u) - i128::from(old_u);
    let delta_bytes = i64::try_from(delta_i128).map_err(|_| {
        Box::new(CoverageGateFailure {
            error: PccElfError::new(
                "E_PCC_INVALID_COVERAGE_REPORT",
                "unverified_text_bytes delta overflows i64",
            ),
            report: None,
        })
    })?;

    let added_verified_ranges =
        diff_vaddr_ranges(&current.merged_verified_ranges, &baseline.merged_verified_ranges);
    let removed_verified_ranges =
        diff_vaddr_ranges(&baseline.merged_verified_ranges, &current.merged_verified_ranges);

    let fail_with = |code: &str, msg: String| {
        let err = PccElfError::new(code, msg);
        let report = CoverageGateReport {
            schema: PCC_COVERAGE_GATE_SCHEMA.to_string(),
            status: "rejected".to_string(),
            passed: false,
            baseline_image_id: baseline.image_id.clone(),
            current_image_id: current.image_id.clone(),
            old_unverified_text_bytes: old_u,
            new_unverified_text_bytes: new_u,
            delta_bytes,
            added_verified_ranges: added_verified_ranges.clone(),
            removed_verified_ranges: removed_verified_ranges.clone(),
            error_code: Some(err.code.clone()),
            error: Some(err.message.clone()),
        };
        Err(Box::new(CoverageGateFailure {
            error: err,
            report: Some(report),
        }))
    };

    if options.require_provenance && !current.provenance_verified {
        return fail_with(
            "E_PCC_PROVENANCE_REQUIRED",
            "current report does not satisfy provenance_verified == true (requires --require-independent-kernel with pinned Lean 4.35 + strict 8 MiB nanoda_bin + leanchecker-paranoid --fresh)"
                .to_string(),
        );
    }

    if let Some(min_slots) = options.require_verified_slots {
        let distinct_slots = current.merged_verified_ranges.len();
        if distinct_slots < min_slots {
            return fail_with(
                "E_PCC_VERIFIED_SLOTS_BELOW_MIN",
                format!(
                    "current report has {distinct_slots} distinct merged non-overlapping verified slots, below required minimum {min_slots}"
                ),
            );
        }
    }

    if let Some(min_bytes) = options.min_verified_exec_bytes {
        if current.verified_exec_bytes < min_bytes {
            return fail_with(
                "E_PCC_VERIFIED_BYTES_BELOW_MIN",
                format!(
                    "current report has {} verified_exec_bytes, below required minimum {min_bytes}",
                    current.verified_exec_bytes
                ),
            );
        }
    }

    if baseline.verified_exec_bytes > 0 && current.verified_exec_bytes == 0 {
        return fail_with(
            "E_PCC_ZERO_VERIFIED_BYTES_REGRESSION",
            format!(
                "current report has 0 verified_exec_bytes (omitted receipts or deleted verified code) against baseline with {} verified_exec_bytes",
                baseline.verified_exec_bytes
            ),
        );
    }

    if !core_check_monotonic_unverified_gate(old_u, new_u) {
        return fail_with(
            "E_PCC_UNVERIFIED_BYTES_REGRESSION",
            format!(
                "absolute unverified_text_bytes regressed by +{delta_bytes} bytes ({old_u} -> {new_u})"
            ),
        );
    }

    Ok(CoverageGateReport {
        schema: PCC_COVERAGE_GATE_SCHEMA.to_string(),
        status: "ok".to_string(),
        passed: true,
        baseline_image_id: baseline.image_id.clone(),
        current_image_id: current.image_id.clone(),
        old_unverified_text_bytes: old_u,
        new_unverified_text_bytes: new_u,
        delta_bytes,
        added_verified_ranges,
        removed_verified_ranges,
        error_code: None,
        error: None,
    })
}

/// CLI entrypoint for `noble-pcc check-coverage-gate`.
pub fn run_check_coverage_gate(
    current_path: &Path,
    baseline_path: &Path,
) -> Result<CoverageGateReport, Box<CoverageGateFailure>> {
    run_check_coverage_gate_with_options(
        current_path,
        baseline_path,
        &CoverageGateOptions::default(),
    )
}

/// CLI entrypoint for `noble-pcc check-coverage-gate` with optional verified slot/byte floors.
pub fn run_check_coverage_gate_with_options(
    current_path: &Path,
    baseline_path: &Path,
    options: &CoverageGateOptions,
) -> Result<CoverageGateReport, Box<CoverageGateFailure>> {
    let current_raw = fs::read_to_string(current_path).map_err(|e| {
        Box::new(CoverageGateFailure {
            error: PccElfError::new(
                "E_PCC_REPORT_IO",
                format!("failed reading current report {}: {e}", current_path.display()),
            ),
            report: None,
        })
    })?;
    let baseline_raw = fs::read_to_string(baseline_path).map_err(|e| {
        Box::new(CoverageGateFailure {
            error: PccElfError::new(
                "E_PCC_REPORT_IO",
                format!("failed reading baseline report {}: {e}", baseline_path.display()),
            ),
            report: None,
        })
    })?;
    let current_val = parse_strict_json_object(&current_raw).map_err(|e| {
        let err = match e {
            StrictJsonError::DuplicateKey(k) => PccElfError::new(
                "E_PCC_DUPLICATE_JSON_KEY",
                format!("current coverage report contains duplicate JSON object key `{k}`"),
            ),
            other => PccElfError::new(
                "E_PCC_INVALID_COVERAGE_REPORT",
                format!("invalid JSON in current coverage report: {other}"),
            ),
        };
        Box::new(CoverageGateFailure {
            error: err,
            report: None,
        })
    })?;
    let current: CoverageReport = serde_json::from_value(current_val).map_err(|e| {
        Box::new(CoverageGateFailure {
            error: PccElfError::new(
                "E_PCC_INVALID_COVERAGE_REPORT",
                format!("invalid JSON in current coverage report: {e}"),
            ),
            report: None,
        })
    })?;
    let baseline_val = parse_strict_json_object(&baseline_raw).map_err(|e| {
        let err = match e {
            StrictJsonError::DuplicateKey(k) => PccElfError::new(
                "E_PCC_DUPLICATE_JSON_KEY",
                format!("baseline coverage report contains duplicate JSON object key `{k}`"),
            ),
            other => PccElfError::new(
                "E_PCC_INVALID_COVERAGE_REPORT",
                format!("invalid JSON in baseline coverage report: {other}"),
            ),
        };
        Box::new(CoverageGateFailure {
            error: err,
            report: None,
        })
    })?;
    let baseline: CoverageReport = serde_json::from_value(baseline_val).map_err(|e| {
        Box::new(CoverageGateFailure {
            error: PccElfError::new(
                "E_PCC_INVALID_COVERAGE_REPORT",
                format!("invalid JSON in baseline coverage report: {e}"),
            ),
            report: None,
        })
    })?;
    check_coverage_gate_with_options(&current, &baseline, options)
}

/// Schema tag for `verify-static-pvh-entry` canonical JSON reports.
pub const PCC_STATIC_PVH_ENTRY_SCHEMA: &str = "noble-pcc-static-pvh-entry/v1";

/// Error code when a verified `LoaderImage<StaticPvh>` RX range BLAKE3 digest disagrees with
/// `--expected-blake3`.
pub const E_LOADER_RANGE_BLAKE3_MISMATCH: &str = "E_LOADER_RANGE_BLAKE3_MISMATCH";

/// Schema tag for `check-claim-registry` / `evaluate_release_claim_bundle` reports.
pub const PCC_CLAIM_BUNDLE_REPORT_SCHEMA: &str = "noble-pcc-claim-bundle-report/v1";

/// CLI/library arguments for `noble-pcc verify-static-pvh-entry`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifyStaticPvhEntryArgs {
    pub elf_path: PathBuf,
    pub vaddr: u64,
    pub len: u64,
    pub expected_blake3: Option<String>,
    pub generation: u64,
}

/// Canonical JSON report emitted by `noble-pcc verify-static-pvh-entry`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct StaticPvhEntryReport {
    pub schema: String,
    pub status: String,
    pub verified: bool,
    pub image_blake3: String,
    pub image_generation: u64,
    pub vaddr: u64,
    pub file_offset: u64,
    pub len: u64,
    pub range_blake3: String,
    pub file_backed: bool,
    pub wx_enforced: bool,
}

/// Validate a static bare-metal PVH ELF64 image via [`LoaderImage<StaticPvh>`] and verify a
/// strictly file-backed, W^X-compliant (`PF_R | PF_X`, `!PF_W`) executable range `[vaddr, vaddr + len)`.
pub fn run_verify_static_pvh_entry(
    args: &VerifyStaticPvhEntryArgs,
) -> Result<StaticPvhEntryReport, PccElfError> {
    let VerifyStaticPvhEntryArgs {
        elf_path,
        vaddr,
        len,
        expected_blake3,
        generation,
    } = args;

    let expected_hex = match expected_blake3 {
        Some(raw) => Some(Blake3Hex::parse(raw).map_err(|_| {
            PccElfError::new(
                "E_USAGE",
                format!("invalid --expected-blake3 `{raw}` (expected 64-hex BLAKE3 digest)"),
            )
        })?),
        None => None,
    };

    let bytes = fs::read(elf_path).map_err(|e| {
        PccElfError::new(
            "E_IO",
            format!("failed reading ELF `{}`: {e}", elf_path.display()),
        )
    })?;

    let img = LoaderImage::<StaticPvh>::from_bytes(bytes, *generation)
        .map_err(|e| PccElfError::new(e.code, e.message))?;
    let rx = img
        .rx_range(*vaddr, *len)
        .map_err(|e| PccElfError::new(e.code, e.message))?;

    let range_blake3 = bytes_to_hex(&rx.range_blake3());
    if let Some(expected) = expected_hex {
        if range_blake3 != expected.as_str() {
            return Err(PccElfError::new(
                E_LOADER_RANGE_BLAKE3_MISMATCH,
                format!(
                    "static PVH RX range [0x{:x}..+0x{:x}) BLAKE3 `{range_blake3}` disagrees with --expected-blake3 `{}`",
                    rx.vaddr(),
                    rx.len(),
                    expected.as_str()
                ),
            ));
        }
    }

    Ok(StaticPvhEntryReport {
        schema: PCC_STATIC_PVH_ENTRY_SCHEMA.to_string(),
        status: "verified".to_string(),
        verified: true,
        image_blake3: bytes_to_hex(&rx.image_blake3()),
        image_generation: rx.image_generation(),
        vaddr: rx.vaddr(),
        file_offset: rx.file_offset(),
        len: rx.len(),
        range_blake3,
        file_backed: true,
        wx_enforced: true,
    })
}

/// Required release-kernel 4-tuple checked against a closed [`ClaimRegistry`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReleaseKernelQuery {
    pub spec_id: [u8; 32],
    pub contract_id: [u8; 32],
    pub canonical_ssa_blake3: [u8; 32],
    pub artifact_blake3: [u8; 32],
}

/// Hex-formatted summary of a verified joined (`SourceProperty` + `ByteRefinement`) kernel claim
/// keeping `source_observation_model` and `target_observation_model` distinct and explicitly bound
/// by `composition_theorem`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct JoinedKernelClaimSummary {
    pub source_property_claim_id: String,
    pub byte_refinement_claim_id: String,
    pub entry_symbol: String,
    pub spec_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub canonical_ssa_blake3: String,
    pub artifact_blake3: String,
    pub source_observation_model: String,
    pub target_observation_model: String,
    pub composition_theorem: String,
    pub provenance: String,
}

/// Packager-gate report produced from a closed [`ClaimRegistry`], reading typed counts directly
/// from `ClaimRegistry::kind_counts()` and disclosing provenance honestly.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReleaseClaimBundleReport {
    pub schema: String,
    pub status: String,
    pub passed: bool,
    pub provenance: String,
    pub total_records: usize,
    pub model_theorem_count: usize,
    pub source_property_count: usize,
    pub byte_refinement_count: usize,
    pub image_composition_count: usize,
    pub observed_run_count: usize,
    pub joined_kernels: Vec<JoinedKernelClaimSummary>,
    pub vault_claim_table: String,
}

/// Evaluate a release claim bundle against a closed [`ClaimRegistry`].
///
/// Fails closed if any required kernel lacks a joined (`SourceProperty` + `ByteRefinement`) pair
/// with identical `(entry_symbol, spec_id, contract_id, abi_id, canonical_ssa_blake3)`, explicit
/// non-empty `composition_theorem`, and identical `assumptions`.
pub fn evaluate_release_claim_bundle(
    registry: &ClaimRegistry,
    required_kernels: &[ReleaseKernelQuery],
) -> Result<ReleaseClaimBundleReport, PccElfError> {
    if required_kernels.is_empty() {
        return Err(PccElfError::new(
            "E_CLAIM_NO_REQUIRED_KERNELS",
            "evaluate_release_claim_bundle requires at least one required kernel (0 joins cannot pass)",
        ));
    }
    let mut joined_kernels = Vec::with_capacity(required_kernels.len());
    let mut all_replayed = true;
    for query in required_kernels {
        let ReleaseKernelQuery {
            spec_id,
            contract_id,
            canonical_ssa_blake3,
            artifact_blake3,
        } = query;
        let joined = registry
            .require_release_kernel(
                *spec_id,
                *contract_id,
                *canonical_ssa_blake3,
                *artifact_blake3,
            )
            .map_err(|e| PccElfError::new(e.code, e.message))?;
        if joined.provenance != ClaimProvenance::CheckerReplayed {
            all_replayed = false;
        }
        joined_kernels.push(JoinedKernelClaimSummary {
            source_property_claim_id: bytes_to_hex(&joined.source_property_claim_id),
            byte_refinement_claim_id: bytes_to_hex(&joined.byte_refinement_claim_id),
            entry_symbol: joined.entry_symbol,
            spec_id: bytes_to_hex(&joined.spec_id),
            contract_id: bytes_to_hex(&joined.contract_id),
            abi_id: bytes_to_hex(&joined.abi_id),
            canonical_ssa_blake3: bytes_to_hex(&joined.canonical_ssa_blake3),
            artifact_blake3: bytes_to_hex(&joined.artifact_blake3),
            source_observation_model: joined.source_observation_model,
            target_observation_model: joined.target_observation_model,
            composition_theorem: joined.composition_theorem,
            provenance: joined.provenance.tag().to_string(),
        });
    }

    let vault_claim_table = registry.render_vault_claim_table();
    let ClaimKindCounts {
        total: total_records,
        model_theorem: model_theorem_count,
        source_property: source_property_count,
        byte_refinement: byte_refinement_count,
        image_composition: image_composition_count,
        observed_run: observed_run_count,
    } = registry.kind_counts();

    let bundle_provenance = if all_replayed {
        ClaimProvenance::CheckerReplayed
    } else {
        ClaimProvenance::DeclarativeDisplayOnly
    };

    Ok(ReleaseClaimBundleReport {
        schema: PCC_CLAIM_BUNDLE_REPORT_SCHEMA.to_string(),
        status: "passed".to_string(),
        passed: true,
        provenance: bundle_provenance.tag().to_string(),
        total_records,
        model_theorem_count,
        source_property_count,
        byte_refinement_count,
        image_composition_count,
        observed_run_count,
        joined_kernels,
        vault_claim_table,
    })
}

fn parse_blake3_32(raw: &str, field: &str) -> Result<[u8; 32], PccElfError> {
    let parsed = Blake3Hex::parse(raw).map_err(|_| {
        PccElfError::new(
            "E_USAGE",
            format!("invalid 64-hex BLAKE3 digest for `{field}`: `{raw}`"),
        )
    })?;
    let bytes = hex_to_bytes(parsed.as_str()).map_err(|_| {
        PccElfError::new(
            "E_USAGE",
            format!("failed decoding 64-hex BLAKE3 digest for `{field}`: `{raw}`"),
        )
    })?;
    let arr: [u8; 32] = bytes.try_into().map_err(|_| {
        PccElfError::new(
            "E_USAGE",
            format!("expected 32 bytes for `{field}`"),
        )
    })?;
    Ok(arr)
}

/// Parse `--require-kernel <spec_id:contract_id:ssa_b3:artifact_b3>` into a [`ReleaseKernelQuery`].
pub fn parse_require_kernel_spec(raw: &str) -> Result<ReleaseKernelQuery, PccElfError> {
    let parts: Vec<&str> = raw.split(':').collect();
    if parts.len() != 4 {
        return Err(PccElfError::new(
            "E_USAGE",
            format!(
                "--require-kernel expects `<spec_id:contract_id:ssa_b3:artifact_b3>` (4 colon-separated 64-hex digests), got `{raw}`"
            ),
        ));
    }
    Ok(ReleaseKernelQuery {
        spec_id: parse_blake3_32(parts[0], "require_kernel.spec_id")?,
        contract_id: parse_blake3_32(parts[1], "require_kernel.contract_id")?,
        canonical_ssa_blake3: parse_blake3_32(parts[2], "require_kernel.canonical_ssa_blake3")?,
        artifact_blake3: parse_blake3_32(parts[3], "require_kernel.artifact_blake3")?,
    })
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct ClaimRecordJson {
    claim_id: String,
    kind: String,
    proposition: String,
    artifact_blake3: String,
    entry_symbol: String,
    spec_id: String,
    contract_id: String,
    abi_id: String,
    canonical_ssa_blake3: String,
    observation_model: String,
    composition_theorem: Option<String>,
    assumptions: Vec<String>,
    checker_closure: String,
    dependencies: Vec<String>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct ClaimRegistryJsonFile {
    records: Vec<ClaimRecordJson>,
}

fn parse_claim_kind_str(raw: &str) -> Result<ClaimKind, PccElfError> {
    match raw {
        "ModelTheorem" => Ok(ClaimKind::ModelTheorem),
        "SourceProperty" => Ok(ClaimKind::SourceProperty),
        "ByteRefinement" => Ok(ClaimKind::ByteRefinement),
        "ImageComposition" => Ok(ClaimKind::ImageComposition),
        "ObservedRun" => Ok(ClaimKind::ObservedRun),
        other => Err(PccElfError::new(
            "E_CLAIM_INVALID_KIND",
            format!("unsupported ClaimKind `{other}`"),
        )),
    }
}

/// Load a closed [`ClaimRegistry`] from a strict JSON file (`{"records": [...]}`), validating
/// every record's `claim_id`, dependencies, and acyclicity fail-closed and explicitly tagging
/// every loaded record as [`ClaimProvenance::DeclarativeDisplayOnly`].
pub fn load_claim_registry_json(path: &Path) -> Result<ClaimRegistry, PccElfError> {
    let raw = fs::read_to_string(path).map_err(|e| {
        PccElfError::new(
            "E_IO",
            format!("failed reading claim registry `{}`: {e}", path.display()),
        )
    })?;
    let val = parse_strict_json_object(&raw).map_err(|e| match e {
        StrictJsonError::DuplicateKey(k) => PccElfError::new(
            "E_PCC_DUPLICATE_JSON_KEY",
            format!("duplicate JSON key `{k}` in claim registry `{}`", path.display()),
        ),
        other => PccElfError::new(
            "E_CLAIM_REGISTRY_PARSE",
            format!("invalid JSON in claim registry `{}`: {other}", path.display()),
        ),
    })?;
    let file: ClaimRegistryJsonFile = serde_json::from_value(val).map_err(|e| {
        PccElfError::new(
            "E_CLAIM_REGISTRY_PARSE",
            format!("invalid claim registry schema in `{}`: {e}", path.display()),
        )
    })?;

    let mut registry = ClaimRegistry::new();
    for rec in file.records {
        let ClaimRecordJson {
            claim_id,
            kind,
            proposition,
            artifact_blake3,
            entry_symbol,
            spec_id,
            contract_id,
            abi_id,
            canonical_ssa_blake3,
            observation_model,
            composition_theorem,
            assumptions,
            checker_closure,
            dependencies,
        } = rec;
        let mut dep_ids = Vec::with_capacity(dependencies.len());
        for d in &dependencies {
            dep_ids.push(parse_blake3_32(d, "claim.dependency")?);
        }
        let record = ClaimRecord {
            claim_id: parse_blake3_32(&claim_id, "claim.claim_id")?,
            kind: parse_claim_kind_str(&kind)?,
            proposition,
            artifact_blake3: parse_blake3_32(&artifact_blake3, "claim.artifact_blake3")?,
            entry_symbol,
            spec_id: parse_blake3_32(&spec_id, "claim.spec_id")?,
            contract_id: parse_blake3_32(&contract_id, "claim.contract_id")?,
            abi_id: parse_blake3_32(&abi_id, "claim.abi_id")?,
            canonical_ssa_blake3: parse_blake3_32(
                &canonical_ssa_blake3,
                "claim.canonical_ssa_blake3",
            )?,
            observation_model,
            composition_theorem,
            assumptions,
            checker_closure,
            dependencies: dep_ids,
        };
        registry
            .register_declarative(record)
            .map_err(|e| PccElfError::new(e.code, e.message))?;
    }
    Ok(registry)
}

/// CLI/library arguments for `noble-pcc check-claim-registry`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckClaimRegistryArgs {
    pub registry_path: PathBuf,
    pub required_kernels: Vec<ReleaseKernelQuery>,
    pub out_adoc_path: Option<PathBuf>,
}

/// Execute `noble-pcc check-claim-registry`: load and verify the closed [`ClaimRegistry`],
/// evaluate all required release kernels, and optionally write the deterministic AsciiDoc claim
/// table to `out_adoc_path`.
pub fn run_check_claim_registry(
    args: &CheckClaimRegistryArgs,
) -> Result<ReleaseClaimBundleReport, PccElfError> {
    let CheckClaimRegistryArgs {
        registry_path,
        required_kernels,
        out_adoc_path,
    } = args;

    let registry = load_claim_registry_json(registry_path)?;
    let report = evaluate_release_claim_bundle(&registry, required_kernels)?;
    if let Some(out_path) = out_adoc_path {
        fs::write(out_path, &report.vault_claim_table).map_err(|e| {
            PccElfError::new(
                "E_IO",
                format!(
                    "failed writing vault claim table `{}`: {e}",
                    out_path.display()
                ),
            )
        })?;
    }
    Ok(report)
}

// ============================================================================
// Compiled-In Release Profiles (`R5HwNvmeConnected` vs `R5HwFull`)
// ============================================================================

/// Schema tag for `noble-pcc verify-release-profile` reports.
pub const PCC_RELEASE_PROFILE_REPORT_SCHEMA: &str = "noble-pcc-release-profile/v1";

/// Default SSA source path for live `--require-live-replay` on `os_nvme_queue_exec`.
pub const DEFAULT_R5_NVME_SSA_PATH: &str = "kernels/os/os_nvme_queue.nssa";

/// Canonical BLAKE3 digest of `kernels/os/os_nvme_queue.nssa`.
pub const R5_NVME_CANONICAL_SSA_BLAKE3: &str =
    "2d959111ddee38ad8775ae533dc5d61a453de1d99e3e48aa1310df1704667698";

/// Exact raw BLAKE3 digest of the 3,433-byte `os_nvme_queue_exec` body at `0x0020_d000` in R5-HW.
pub const R5_NVME_ARTIFACT_BLAKE3: &str =
    "b9d99c816340bf449765849a1f5cbdc52d58bc3d18d6dd8b896f65e09cb61c2c";

/// SHA-256 of `verification/gpu-lower/proofs/NobleNvmeConnectedE2E.lean`.
pub const R5_NVME_CONNECTED_SPEC_SHA256: &str =
    "cc2a9a0c51d307465d0286185e4425e7581226f2cedbba19a7f4984104cdf9c3";

/// Exact static stack bound (bytes) for `os_nvme_queue_exec` (`nx-nvme-connected-e2e`).
pub const R5_NVME_STATIC_STACK_BOUND_BYTES: usize = 856;

/// Canonical BLAKE3 digest of `os_gpu_compositor_exec` (`0x0020_e000`, `4,070 B`).
pub const R5_GPU_CANONICAL_SSA_BLAKE3: &str =
    "f6de613fb347c3a26710959f7ccb4821e01c4c902375d329e3d0525c395503c6";

/// Exact raw BLAKE3 digest of the 4,070-byte `os_gpu_compositor_exec` body at `0x0020_e000`.
pub const R5_GPU_ARTIFACT_BLAKE3: &str =
    "f538faa64e03f46d82b658e5f4bc0c7a42e6fa91a14c5e92b32cc0f251ff4010";

/// SHA-256 of `verification/gpu-lower/proofs/NobleGpuIpcNapiSpec.lean`.
pub const R5_GPU_SPEC_SHA256: &str =
    "a1f730c3540369ccaa0c9f7c91cc0163818cf71c490ad30eb1b0c3a9b2db1ddb";

/// Independently frozen Dual-Spec Dossier v2 BLAKE3 (`tools/noble-spec-dossier/dossiers/r5-nvme-queue-behavioral.v2.json`).
pub const R5_NVME_FROZEN_DOSSIER_BLAKE3: &str =
    "cbb80cca9347b220a33606cfdf9390f16c19405f34b5699667fc465fd5a2d1e8";

/// Independently frozen Layer 1 behavioral `spec_id` (`noble-spec/v1`, `noble-nvme-queue-behavioral-sem/v2`)
/// for `os_nvme_queue_exec` (exact 4 proved wrapping u64 `NvmeFrozenCase` theorems of `NobleNvmeConnectedE2E`).
/// Target-, ISA-, stack-, and candidate-SSA-agnostic.
pub const R5_NVME_FROZEN_SPEC_ID: &str =
    "c6ddf13168995553b55ae51849b2ed0fefacbdfde633349144968942e61e3d5d";

/// Independently frozen Layer 2 portable `contract_id` (`noble-contract/v1`) for `os_nvme_queue_exec` v2.
/// Zero candidate SSA hash and zero target/stack leakage.
pub const R5_NVME_FROZEN_CONTRACT_ID: &str =
    "47fca442e661624dec3463cad5589734e4177e0ce73fccc0d32692d0b2361b01";

/// Independently frozen Layer 3 target `abi_id` (`noble-abi/v1`) for `os_nvme_queue_exec` v2
/// (`x86_64-sysv-pvh`, `sysv_amd64_storeworld_4arg`, `max_stack_bytes = 856`).
pub const R5_NVME_FROZEN_ABI_ID: &str =
    "e9c879bbe3bf1d63deaa09833150caff745ad702b8083b63b2db3401d2106fae";

/// Exact static stack bound (bytes) for `os_gpu_compositor_exec` (`r4-gpu-display-receipt.json`).
/// Note: full GPU behavioral Dual-Spec Dossier is deferred until GPU connected `evalStoreWorldProg`
/// proof work begins.
pub const R5_GPU_STATIC_STACK_BOUND_BYTES: usize = 872;

/// Exact total mapped executable RX bytes of the R5-HW static PVH image (`15 * 4096 = 61,440 B`).
pub const R5_HW_TOTAL_RX_BYTES: u64 = R5_RX_PAGE_COUNT * PAGE_SIZE;

/// Frozen absolute uncovered RX byte ceiling for `ReleaseProfile::R5HwNvmeConnected`:
/// `61,440 - 3,433 = 58,007` bytes.
pub const R5_HW_NVME_CONNECTED_MAX_UNVERIFIED_RX_BYTES: u64 = R5_HW_TOTAL_RX_BYTES - R5_NVME_LEN;

/// Frozen absolute uncovered RX byte ceiling for `ReleaseProfile::R5HwFull`:
/// `61,440 - 3,433 - 4,070 = 53,937` bytes.
pub const R5_HW_FULL_MAX_UNVERIFIED_RX_BYTES: u64 =
    R5_HW_TOTAL_RX_BYTES - R5_NVME_LEN - R5_GPU_LEN;

fn decode_const_hex_32(hex: &str) -> [u8; 32] {
    let bytes = hex_to_bytes(hex).expect("compiled-in 64-hex BLAKE3 digest must decode");
    bytes
        .try_into()
        .expect("compiled-in BLAKE3 digest must be exactly 32 bytes")
}

/// Decoupled 3-layer behavioral identity derived via `noble_ssa::identity`
/// (`noble-spec/v1`, `noble-contract/v1`, `noble-abi/v1`) — strictly free of candidate SSA or
/// machine-byte hashes at Layers 1–3.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DerivedBehavioralIdentity {
    pub spec_id: [u8; 32],
    pub contract_id: [u8; 32],
    pub abi_id: [u8; 32],
    pub spec_canonical_json: String,
    pub contract_canonical_json: String,
    pub abi_canonical_json: String,
}

fn derive_r5_nvme_behavioral_identity_with(
    capabilities: Vec<String>,
    target: &str,
    max_stack_bytes: u64,
) -> DerivedBehavioralIdentity {
    // Layer 1: Pure behavioral spec AST matching `tools/noble-spec-dossier/freeze-r5-nvme-dossier-v2.mjs`
    // bit-for-bit (exact 4 proved wrapping u64 `NvmeFrozenCase` theorems of `NobleNvmeConnectedE2E`,
    // ZERO candidate SSA hash, ZERO target/ABI/stack fields).
    let pure_spec_ast = serde_json::json!({
        "entry_symbol": "os_nvme_queue_exec",
        "arithmetic_width_bits": 64,
        "counter_difference_semantics": "unsigned_wrapping_u64_sub",
        "queue_size": 16,
        "sq_entry_bytes": 64,
        "cq_entry_bytes": 16,
        "proved_cases": ["submit_full", "submit_accept", "poll_error_cqe", "poll_stale_cqe"],
        "out_of_scope_unproved_cases": ["bad_qsize", "bad_cmd", "bad_op", "poll_ok_sf_zero"],
        "cases": {
            "submit_full": {
                "precond": "Qsize16 && op == 1 && ValidSubmit && u64_sub(submitted, completed) >= 16",
                "return_i64": -97,
                "memory_effect": "unchanged",
            },
            "submit_accept": {
                "precond": "Qsize16 && op == 1 && ValidSubmit && u64_sub(submitted, completed) < 16",
                "return_i64": 0,
                "sq_slot": "sq_tail & 15",
                "cid_rule": "submitted & 0xFFFF",
                "sq_tail_update": "(sq_tail + 1) & 15",
                "submitted_update": "u64_add(submitted, 1)",
                "io_outputs": { "cid_off": 40, "new_tail_off": 48 },
            },
            "poll_error_cqe": {
                "precond": "Qsize16 && op == 2 && (cqe_status & 1) == cq_phase && (cqe_status & 0xFFFE) != 0",
                "return_i64": -96,
                "cq_head_update": "(cq_head + 1) & 15",
                "cq_phase_update": "cq_phase ^ (((cq_head + 1) & 15) == 0 ? 1 : 0)",
                "completed_update": "u64_add(completed, 1)",
                "io_outputs": { "cid_off": 32, "new_head_off": 40, "new_phase_off": 48 },
            },
            "poll_stale_cqe": {
                "precond": "Qsize16 && op == 2 && (cqe_status & 1) != cq_phase",
                "return_i64": 1,
                "memory_effect": "unchanged",
            },
        },
    });
    let spec_layer = compute_spec_id(&pure_spec_ast, "noble-nvme-queue-behavioral-sem/v2")
        .expect("compiled-in NVMe v2 behavioral spec must canonicalize");

    // Layer 2: Portable behavioral contract (ZERO candidate SSA hash, ZERO target/stack leakage).
    let contract_layer = compute_contract_id(&ContractInput {
        spec_id: spec_layer.spec_id.clone(),
        types: serde_json::json!({
            "entry_symbol": "os_nvme_queue_exec",
            "params": [
                { "index": 0, "name": "nvme", "kind": "buf.u8", "min_bytes": 4096, "access": "writable_ram" },
                { "index": 1, "name": "io", "kind": "buf.u8", "min_bytes": 64, "access": "writable_ram" },
                { "index": 2, "name": "op", "kind": "i64" },
                { "index": 3, "name": "arg", "kind": "i64" },
            ],
            "ret": "i64",
        }),
        ownership: serde_json::json!({
            "disjoint_buffers": [["nvme", "io"]],
            "frame_preserved_outside": ["nvme[0..4096)", "io[0..64)"],
            "memory_effect": "ram_only",
        }),
        capabilities,
        sparse_grades: serde_json::json!({
            "termination": "total_bounded_step",
            "mmio_direct": "forbidden",
        }),
        oom_success_region: serde_json::json!("no_dynamic_allocation"),
    })
    .expect("compiled-in NVMe portable contract must canonicalize");

    // Layer 3: Target ABI & stack ceiling bound strictly here (NOT in spec_id or contract_id).
    let abi_layer = compute_abi_id(&AbiInput {
        contract_id: contract_layer.contract_id.clone(),
        target: target.to_string(),
        calling_conv: "sysv_amd64_storeworld_4arg".to_string(),
        max_stack_bytes,
        allowed_clobbers: vec![
            "rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11", "rflags",
        ]
        .into_iter()
        .map(str::to_string)
        .collect(),
    })
    .expect("compiled-in NVMe target ABI must canonicalize");

    DerivedBehavioralIdentity {
        spec_id: decode_const_hex_32(&spec_layer.spec_id),
        contract_id: decode_const_hex_32(&contract_layer.contract_id),
        abi_id: decode_const_hex_32(&abi_layer.abi_id),
        spec_canonical_json: spec_layer.canonical_json,
        contract_canonical_json: contract_layer.canonical_json,
        abi_canonical_json: abi_layer.canonical_json,
    }
}

/// Derive the canonical 4-layer behavioral `(spec_id, contract_id, abi_id)` for
/// `os_nvme_queue_exec` aligned bit-for-bit with the independently frozen Dual-Spec Dossier v2
/// `tools/noble-spec-dossier/dossiers/r5-nvme-queue-behavioral.v2.json`.
pub fn derive_r5_nvme_behavioral_identity() -> DerivedBehavioralIdentity {
    derive_r5_nvme_behavioral_identity_with(
        vec![
            "nvme.queue.ram_state".to_string(),
            "nvme.queue.io_mailbox".to_string(),
        ],
        "x86_64-sysv-pvh",
        R5_NVME_STATIC_STACK_BOUND_BYTES as u64,
    )
}

fn derive_r5_gpu_pre_dossier_identity_with(
    capabilities: Vec<String>,
    target: &str,
    max_stack_bytes: u64,
) -> DerivedBehavioralIdentity {
    // Pre-dossier portable GPU identity (full GPU behavioral Dual-Spec Dossier is deferred until
    // GPU connected `evalStoreWorldProg` proof work begins). Strictly free of candidate SSA hash
    // (`R5_GPU_CANONICAL_SSA_BLAKE3`) and target/stack leakage at Layers 1–2.
    let pure_spec_ast = serde_json::json!({
        "entry_symbol": "os_gpu_compositor_exec",
        "dossier_status": "deferred_until_gpu_connected_proof",
        "model_module": "NobleGpuIpcNapiSpec",
        "model_proof_sha256": R5_GPU_SPEC_SHA256,
    });
    let spec_layer = compute_spec_id(&pure_spec_ast, "noble-gpu-compositor-pre-dossier-spec/v1")
        .expect("compiled-in GPU pre-dossier spec must canonicalize");

    let contract_layer = compute_contract_id(&ContractInput {
        spec_id: spec_layer.spec_id.clone(),
        types: serde_json::json!({
            "entry_symbol": "os_gpu_compositor_exec",
            "params": [
                { "index": 0, "name": "disp", "kind": "buf.u8", "min_bytes": 4096, "access": "writable_ram" },
                { "index": 1, "name": "io", "kind": "buf.u8", "min_bytes": 64, "access": "writable_ram" },
                { "index": 2, "name": "op", "kind": "i64" },
                { "index": 3, "name": "arg", "kind": "i64" },
            ],
            "ret": "i64",
        }),
        ownership: serde_json::json!({
            "disjoint_buffers": [["disp", "io"]],
            "frame_preserved_outside": ["disp[0..4096)", "io[0..64)"],
            "memory_effect": "ram_only",
        }),
        capabilities,
        sparse_grades: serde_json::json!({
            "termination": "total_bounded_step",
            "mmio_direct": "forbidden",
        }),
        oom_success_region: serde_json::json!("no_dynamic_allocation"),
    })
    .expect("compiled-in GPU pre-dossier portable contract must canonicalize");

    let abi_layer = compute_abi_id(&AbiInput {
        contract_id: contract_layer.contract_id.clone(),
        target: target.to_string(),
        calling_conv: "sysv_amd64_storeworld_4arg".to_string(),
        max_stack_bytes,
        allowed_clobbers: vec![
            "rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11", "rflags",
        ]
        .into_iter()
        .map(str::to_string)
        .collect(),
    })
    .expect("compiled-in GPU pre-dossier target ABI must canonicalize");

    DerivedBehavioralIdentity {
        spec_id: decode_const_hex_32(&spec_layer.spec_id),
        contract_id: decode_const_hex_32(&contract_layer.contract_id),
        abi_id: decode_const_hex_32(&abi_layer.abi_id),
        spec_canonical_json: spec_layer.canonical_json,
        contract_canonical_json: contract_layer.canonical_json,
        abi_canonical_json: abi_layer.canonical_json,
    }
}

/// Derive the candidate-agnostic pre-dossier 4-layer identity for `os_gpu_compositor_exec`.
///
/// Honest disclosure: the full GPU behavioral Dual-Spec Dossier is deferred until GPU connected
/// `evalStoreWorldProg` proof work begins; `ReleaseProfile::R5HwFull` remains honestly denied
/// with [`E_PROFILE_MISSING_CONNECTED_OBLIGATION`].
pub fn derive_r5_gpu_pre_dossier_identity() -> DerivedBehavioralIdentity {
    derive_r5_gpu_pre_dossier_identity_with(
        vec![
            "gpu.compositor.disp_state".to_string(),
            "gpu.compositor.io_mailbox".to_string(),
        ],
        "x86_64-sysv-pvh",
        R5_GPU_STATIC_STACK_BOUND_BYTES as u64,
    )
}

/// Compiled-in product release profiles enforced by `noble-pcc verify-release-profile`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ReleaseProfile {
    /// Connected NVMe R5-HW static PVH profile: Verus boot & page-table audit + connected
    /// `os_nvme_queue_exec` (`0x0020_d000`, `3,433 B`) + frozen `58,007 B` uncovered RX ceiling.
    /// Live admission replays `BoundObligation::for_store_world_connected_nvme` checking
    /// `consumer_sw_pcc_sound_connected_e2e`.
    R5HwNvmeConnected,
    /// Full R5-HW static PVH profile: requires BOTH connected NVMe AND connected GPU
    /// (`os_gpu_compositor_exec`, `0x0020_e000`, `4,070 B`) — honestly denies with
    /// `E_PROFILE_MISSING_CONNECTED_OBLIGATION` until GPU also has a connected proof!
    R5HwFull,
    /// Discriminating fail-closed negative-control profile: pairs the exact `R5HwNvmeConnected`
    /// requirement with ONLY generic `StoreWorld` byte-refinement evidence (`for_store_world_ssa`)
    /// on the identical 3,433 NVMe bytes — MUST ALWAYS DENY with
    /// `E_CLAIM_THEOREM_NOT_PROVED_IN_EVIDENCE`!
    R5HwNvmeGenericBytesOnly,
}

impl ReleaseProfile {
    pub fn parse_cli(raw: &str) -> Result<Self, PccElfError> {
        match raw.trim() {
            "r5-hw-nvme-connected" => Ok(Self::R5HwNvmeConnected),
            "r5-hw-full" => Ok(Self::R5HwFull),
            "r5-hw-nvme-generic-bytes-only" => Ok(Self::R5HwNvmeGenericBytesOnly),
            other => Err(PccElfError::new(
                "E_USAGE",
                format!(
                    "unsupported --profile `{other}` (expected `r5-hw-nvme-connected`, `r5-hw-full`, or `r5-hw-nvme-generic-bytes-only`)"
                ),
            )),
        }
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::R5HwNvmeConnected => "r5-hw-nvme-connected",
            Self::R5HwFull => "r5-hw-full",
            Self::R5HwNvmeGenericBytesOnly => "r5-hw-nvme-generic-bytes-only",
        }
    }

    /// Return the compiled-in, non-empty profile specification with fixed R5 boot geometry,
    /// required kernel entries (all strictly [`CandidatePinPolicy::PinnedCandidate`]), true
    /// 4-layer behavioral `(spec_id, contract_id, abi_id)`, and frozen absolute uncovered RX
    /// byte ceiling.
    pub fn compiled_spec(self) -> CompiledReleaseProfile {
        let nvme_id = derive_r5_nvme_behavioral_identity();
        let nvme_entry = ProfileEntry {
            entry_symbol: "os_nvme_queue_exec".to_string(),
            entry_vaddr: R5_NVME_VADDR,
            expected_len: R5_NVME_LEN,
            expected_spec_id: nvme_id.spec_id,
            expected_contract_id: nvme_id.contract_id,
            expected_abi_id: nvme_id.abi_id,
            candidate_pin: CandidatePinPolicy::PinnedCandidate {
                expected_canonical_ssa_blake3: decode_const_hex_32(R5_NVME_CANONICAL_SSA_BLAKE3),
                expected_artifact_blake3: decode_const_hex_32(R5_NVME_ARTIFACT_BLAKE3),
            },
            required_source_observation_model: "noble-storeworld-ssa".to_string(),
            required_target_observation_model: "x86_64-sysv-pvh".to_string(),
            required_composition_theorem: "consumer_sw_pcc_sound_connected_e2e".to_string(),
            required_assumptions: vec![
                "single-core-if=0".to_string(),
                "nvme-controller-phase-compliance".to_string(),
                "wx-4kib-pvh-loader".to_string(),
            ],
            connected_proof_available: true,
            missing_obligation_reason: None,
        };

        match self {
            Self::R5HwNvmeConnected | Self::R5HwNvmeGenericBytesOnly => CompiledReleaseProfile {
                profile: self,
                boot_entry_vaddr: R5_BOOT_ENTRY,
                pml4_vaddr: R5_PML4_VADDR,
                guard_vaddr: R5_GUARD_VADDR,
                max_unverified_rx_bytes: R5_HW_NVME_CONNECTED_MAX_UNVERIFIED_RX_BYTES,
                entries: vec![nvme_entry],
            },
            Self::R5HwFull => {
                // Pre-dossier portable GPU identity (ZERO candidate SSA hash, ZERO target/stack
                // leakage in `contract_id`). Full GPU behavioral Dual-Spec Dossier is deferred
                // until GPU connected `evalStoreWorldProg` proof work begins.
                let gpu_id = derive_r5_gpu_pre_dossier_identity();
                let gpu_entry = ProfileEntry {
                    entry_symbol: "os_gpu_compositor_exec".to_string(),
                    entry_vaddr: R5_GPU_VADDR,
                    expected_len: R5_GPU_LEN,
                    expected_spec_id: gpu_id.spec_id,
                    expected_contract_id: gpu_id.contract_id,
                    expected_abi_id: gpu_id.abi_id,
                    candidate_pin: CandidatePinPolicy::PinnedCandidate {
                        expected_canonical_ssa_blake3: decode_const_hex_32(
                            R5_GPU_CANONICAL_SSA_BLAKE3,
                        ),
                        expected_artifact_blake3: decode_const_hex_32(R5_GPU_ARTIFACT_BLAKE3),
                    },
                    required_source_observation_model: "noble-storeworld-ssa".to_string(),
                    required_target_observation_model: "x86_64-sysv-pvh".to_string(),
                    required_composition_theorem:
                        "os_gpu_compositor_exec_evalStoreWorldProg_connected_e2e".to_string(),
                    required_assumptions: vec![
                        "single-core-if=0".to_string(),
                        "ring0-authenticated-caller-cap".to_string(),
                        "wx-4kib-pvh-loader".to_string(),
                    ],
                    connected_proof_available: false,
                    missing_obligation_reason: Some(
                        "missing connected evalStoreWorldProg E2E proof for os_gpu_compositor_exec (0x0020e000, 4070 B); GPU behavioral Dual-Spec Dossier is deferred until GPU connected proof work begins, and os_gpu_compositor_auth_exec (4072 B) is a different slot/binary and cannot discharge this obligation".to_string(),
                    ),
                };
                CompiledReleaseProfile {
                    profile: self,
                    boot_entry_vaddr: R5_BOOT_ENTRY,
                    pml4_vaddr: R5_PML4_VADDR,
                    guard_vaddr: R5_GUARD_VADDR,
                    max_unverified_rx_bytes: R5_HW_FULL_MAX_UNVERIFIED_RX_BYTES,
                    entries: vec![nvme_entry, gpu_entry],
                }
            }
        }
    }
}

/// Compiled-in static PVH release profile specification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompiledReleaseProfile {
    pub profile: ReleaseProfile,
    pub boot_entry_vaddr: u64,
    pub pml4_vaddr: u64,
    pub guard_vaddr: u64,
    pub max_unverified_rx_bytes: u64,
    pub entries: Vec<ProfileEntry>,
}

/// CLI/library arguments for `noble-pcc verify-release-profile`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifyReleaseProfileArgs {
    pub profile: ReleaseProfile,
    pub elf_path: PathBuf,
    pub require_live_replay: bool,
    pub ssa_path: Option<PathBuf>,
    pub proof_dir: PathBuf,
    pub lean_bin: PathBuf,
    pub olean_dir: Option<PathBuf>,
    pub timeout_ms: u64,
    pub generation: u64,
    pub trust: LeanTrustOptions,
}

/// Verus-verified initial embedded page-table & boot facts reported by `verify-release-profile`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReleaseProfileBootAuditSummary {
    pub boot_entry_vaddr: u64,
    pub xen_phys32_entry: u32,
    pub pml4_vaddr: u64,
    pub guard_vaddr: u64,
    pub pt_load_count: u16,
    pub table_pages_visited: u16,
    pub present_2m_leaves: u16,
    pub present_4k_leaves: u16,
    pub exec_leaf_count: u16,
    pub writable_leaf_count: u16,
    pub initial_embedded_mappings_only: bool,
}

/// Per-slot verification summary inside [`ReleaseProfileReport`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReleaseProfileEntrySummary {
    pub entry_symbol: String,
    pub entry_vaddr: u64,
    pub file_offset: u64,
    pub len: u64,
    pub range_blake3: String,
    pub spec_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub canonical_ssa_blake3: String,
    pub source_observation_model: String,
    pub target_observation_model: String,
    pub composition_theorem: String,
    pub live_replayed: bool,
    pub release_receipt_blake3: Option<String>,
}

/// Canonical JSON report emitted by `noble-pcc verify-release-profile`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReleaseProfileReport {
    pub schema: String,
    pub profile: String,
    pub status: String,
    pub passed: bool,
    pub admitted: bool,
    pub live_replayed: bool,
    pub authority_mode: String,
    pub image_blake3: String,
    pub image_generation: u64,
    pub admitted_os_image_digest: Option<String>,
    pub boot_audit: ReleaseProfileBootAuditSummary,
    pub total_exec_rx_bytes: u64,
    pub covered_rx_bytes: u64,
    pub unverified_rx_bytes: u64,
    pub max_unverified_rx_bytes: u64,
    pub entries: Vec<ReleaseProfileEntrySummary>,
}

/// Execute `noble-pcc verify-release-profile`:
/// 1. Validates the static PVH ELF via [`LoaderImage<StaticPvh>::from_bytes`],
/// 2. Runs the Verus-verified fixed-profile R5 boot & initial embedded page-table auditor
///    (`audit_r5_boot_bound()`),
/// 3. Extracts every compiled-in [`ProfileEntry`] range and checks pinned artifact digests,
/// 4. Denies fail-closed with [`E_PROFILE_MISSING_CONNECTED_OBLIGATION`] if ANY required profile
///    entry lacks a connected source-to-bytes proof (e.g. `R5HwFull` missing GPU connected proof),
/// 5. Enforces exact deduplicated loader-view uncovered RX bytes `<= max_unverified_rx_bytes`,
/// 6. When `require_live_replay` is set, replays every entry live through `ReleaseChecker::certify`,
///    constructs sealed `ReplayedKernelClaim` + `AdmittedEntry` + `AdmittedOsImage`, and sets
///    `admitted = true`; otherwise honestly reports `admitted = false, live_replayed = false`!
pub fn run_verify_release_profile(
    args: &VerifyReleaseProfileArgs,
) -> Result<ReleaseProfileReport, PccElfError> {
    let spec = args.profile.compiled_spec();
    run_verify_release_profile_with_spec(args, &spec)
}

pub(crate) fn run_verify_release_profile_with_spec(
    args: &VerifyReleaseProfileArgs,
    spec: &CompiledReleaseProfile,
) -> Result<ReleaseProfileReport, PccElfError> {
    let VerifyReleaseProfileArgs {
        profile,
        elf_path,
        require_live_replay,
        ssa_path,
        proof_dir,
        lean_bin,
        olean_dir,
        timeout_ms,
        generation,
        trust,
    } = args;

    if spec.entries.is_empty() {
        return Err(PccElfError::new(
            crate::loader_image::E_PROFILE_EMPTY_SPEC,
            format!(
                "profile `{}` specification must contain at least one required entry",
                profile.as_str()
            ),
        ));
    }

    // Astra Amendment #1: unconditionally refuse `CandidatePinPolicy::BehavioralContractOnly`
    // before ANY extraction, replay, or reporting (in both static and `--require-live-replay`
    // modes). Zero `..` wildcards permitted.
    for entry in &spec.entries {
        let ProfileEntry {
            entry_symbol,
            entry_vaddr,
            expected_len,
            expected_spec_id: _,
            expected_contract_id: _,
            expected_abi_id: _,
            candidate_pin,
            required_source_observation_model: _,
            required_target_observation_model: _,
            required_composition_theorem: _,
            required_assumptions: _,
            connected_proof_available: _,
            missing_obligation_reason: _,
        } = entry;
        match candidate_pin {
            CandidatePinPolicy::PinnedCandidate {
                expected_canonical_ssa_blake3: _,
                expected_artifact_blake3: _,
            } => {}
            CandidatePinPolicy::BehavioralContractOnly => {
                return Err(PccElfError::new(
                    E_PROFILE_BEHAVIORAL_ONLY_UNSUPPORTED,
                    format!(
                        "profile `{}` denied: entry `{entry_symbol}` (0x{entry_vaddr:x}, {expected_len} B) uses CandidatePinPolicy::BehavioralContractOnly, which is unsupported until Step 3 candidate-parametric obligations land",
                        profile.as_str()
                    ),
                ));
            }
        }
    }

    let bytes = fs::read(elf_path).map_err(|e| {
        PccElfError::new(
            "E_IO",
            format!("failed reading ELF `{}`: {e}", elf_path.display()),
        )
    })?;

    let img = LoaderImage::<StaticPvh>::from_bytes(bytes, *generation)
        .map_err(|e| PccElfError::new(e.code, e.message))?;
    let boot_audit = img
        .audit_r5_boot_bound()
        .map_err(|e| PccElfError::new(e.code, e.message))?;
    let facts = boot_audit.facts();

    if facts.boot_entry_vaddr != spec.boot_entry_vaddr
        || u64::from(facts.xen_phys32_entry) != spec.boot_entry_vaddr
        || facts.pml4_vaddr != spec.pml4_vaddr
        || facts.guard_vaddr != spec.guard_vaddr
        || !facts.initial_embedded_mappings_only
    {
        return Err(PccElfError::new(
            crate::loader_image::E_PROFILE_BOOT_POLICY_MISMATCH,
            format!(
                "R5 boot audit facts disagree with compiled profile `{}`",
                profile.as_str()
            ),
        ));
    }

    let mut extracted_ranges = Vec::with_capacity(spec.entries.len());
    for entry in &spec.entries {
        let rx = img
            .rx_range(entry.entry_vaddr, entry.expected_len)
            .map_err(|e| PccElfError::new(e.code, e.message))?;
        extracted_ranges.push(rx);
    }

    // Fail closed immediately if ANY required profile entry lacks a connected proof obligation
    // (e.g., `R5HwFull` missing connected GPU `os_gpu_compositor_exec` proof).
    for entry in &spec.entries {
        if !entry.connected_proof_available {
            let detail = entry
                .missing_obligation_reason
                .as_deref()
                .unwrap_or("connected evalStoreWorldProg proof obligation is missing");
            return Err(PccElfError::new(
                E_PROFILE_MISSING_CONNECTED_OBLIGATION,
                format!(
                    "profile `{}` denied: required entry `{}` (0x{:x}, {} B) lacks a connected proof obligation — {detail}",
                    profile.as_str(),
                    entry.entry_symbol,
                    entry.entry_vaddr,
                    entry.expected_len
                ),
            ));
        }
    }

    for (entry, rx) in spec.entries.iter().zip(extracted_ranges.iter()) {
        let expected_art = match entry.candidate_pin {
            CandidatePinPolicy::PinnedCandidate {
                expected_canonical_ssa_blake3: _,
                expected_artifact_blake3,
            } => expected_artifact_blake3,
            CandidatePinPolicy::BehavioralContractOnly => {
                return Err(PccElfError::new(
                    E_PROFILE_BEHAVIORAL_ONLY_UNSUPPORTED,
                    format!(
                        "profile `{}` entry `{}` uses unsupported CandidatePinPolicy::BehavioralContractOnly",
                        profile.as_str(),
                        entry.entry_symbol
                    ),
                ));
            }
        };
        if rx.range_blake3() != expected_art {
            return Err(PccElfError::new(
                E_LOADER_RANGE_BLAKE3_MISMATCH,
                format!(
                    "profile `{}` entry `{}` [0x{:x}..+0x{:x}) BLAKE3 `{}` disagrees with compiled profile digest `{}`",
                    profile.as_str(),
                    entry.entry_symbol,
                    rx.vaddr(),
                    rx.len(),
                    bytes_to_hex(&rx.range_blake3()),
                    bytes_to_hex(&expected_art)
                ),
            ));
        }
    }

    let coverage = img
        .compute_rx_coverage(&extracted_ranges)
        .map_err(|e| PccElfError::new(e.code, e.message))?;
    if coverage.unverified_rx_bytes > spec.max_unverified_rx_bytes {
        return Err(PccElfError::new(
            E_PROFILE_UNVERIFIED_RX_CEILING_EXCEEDED,
            format!(
                "profile `{}` uncovered RX bytes ({}) exceed frozen ceiling ({}); total_exec_rx_bytes={}, covered_rx_bytes={}",
                profile.as_str(),
                coverage.unverified_rx_bytes,
                spec.max_unverified_rx_bytes,
                coverage.total_exec_rx_bytes,
                coverage.admitted_rx_union_bytes
            ),
        ));
    }

    let boot_summary = ReleaseProfileBootAuditSummary {
        boot_entry_vaddr: facts.boot_entry_vaddr,
        xen_phys32_entry: facts.xen_phys32_entry,
        pml4_vaddr: facts.pml4_vaddr,
        guard_vaddr: facts.guard_vaddr,
        pt_load_count: facts.pt_load_count,
        table_pages_visited: facts.table_pages_visited,
        present_2m_leaves: facts.present_2m_leaves,
        present_4k_leaves: facts.present_4k_leaves,
        exec_leaf_count: facts.exec_leaf_count,
        writable_leaf_count: facts.writable_leaf_count,
        initial_embedded_mappings_only: facts.initial_embedded_mappings_only,
    };

    if *require_live_replay {
        let verified_tc = resolve_and_verify_lean_toolchain(lean_bin, trust)?;
        let pinned_tc = match PinnedToolchain::classify(&verified_tc.lean_bin, trust)? {
            CustodyMode::PinnedRelease(tc) => tc,
            CustodyMode::DevUnpinned {
                reason,
                lean_bin: _,
                lean_binary_sha256: _,
            } => {
                return Err(PccElfError::new(
                    "E_RELEASE_UNPINNED_TOOLCHAIN",
                    format!(
                        "--require-live-replay demands pinned Lean 4.35 dual-kernel custody: {reason}"
                    ),
                ));
            }
        };
        let canonical_proof_dir = canonicalize_store_world_proof_dir(proof_dir)?;
        let checker = ReleaseChecker::new(pinned_tc, *timeout_ms, olean_dir.clone());
        let builtins = CalleeRegistry::with_builtin_proved_kernels();

        let mut admitted_entries: Vec<AdmittedEntry> = Vec::with_capacity(spec.entries.len());
        let mut entry_summaries = Vec::with_capacity(spec.entries.len());
        for (entry, rx) in spec.entries.iter().zip(extracted_ranges.iter()) {
            let ProfileEntry {
                entry_symbol,
                entry_vaddr,
                expected_len: _,
                expected_spec_id,
                expected_contract_id,
                expected_abi_id,
                candidate_pin,
                required_source_observation_model: _,
                required_target_observation_model: _,
                required_composition_theorem,
                required_assumptions: _,
                connected_proof_available: _,
                missing_obligation_reason: _,
            } = entry;
            let expected_canonical_ssa_blake3 = match candidate_pin {
                CandidatePinPolicy::PinnedCandidate {
                    expected_canonical_ssa_blake3,
                    expected_artifact_blake3: _,
                } => *expected_canonical_ssa_blake3,
                CandidatePinPolicy::BehavioralContractOnly => {
                    return Err(PccElfError::new(
                        E_PROFILE_BEHAVIORAL_ONLY_UNSUPPORTED,
                        format!(
                            "profile `{}` entry `{entry_symbol}` uses unsupported CandidatePinPolicy::BehavioralContractOnly",
                            profile.as_str()
                        ),
                    ));
                }
            };

            let ssa_file = ssa_path
                .clone()
                .unwrap_or_else(|| PathBuf::from(DEFAULT_R5_NVME_SSA_PATH));
            let ssa_src = fs::read_to_string(&ssa_file).map_err(|e| {
                PccElfError::new(
                    "E_IO",
                    format!("failed reading SSA `{}` for live replay: {e}", ssa_file.display()),
                )
            })?;
            let parsed = parse_store_world_ssa(&ssa_src, &builtins).map_err(|e| {
                PccElfError::new(
                    "E_PCC_SW_PARSE",
                    format!("failed parsing SSA `{}`: {e}", ssa_file.display()),
                )
            })?;
            let expected_ssa_hex = bytes_to_hex(&expected_canonical_ssa_blake3);
            if parsed.ssa_blake3() != expected_ssa_hex {
                return Err(PccElfError::new(
                    "E_PCC_SSA_HASH_MISMATCH",
                    format!(
                        "SSA `{}` canonical_ssa_blake3 `{}` disagrees with compiled profile `{expected_ssa_hex}`",
                        ssa_file.display(),
                        parsed.ssa_blake3()
                    ),
                ));
            }
            let slice = img
                .rx_slice(rx)
                .map_err(|e| PccElfError::new(e.code, e.message))?;
            let empty_bindings = BTreeMap::new();
            let obligation = match (*profile, entry_symbol.as_str()) {
                (ReleaseProfile::R5HwNvmeConnected, "os_nvme_queue_exec") => {
                    BoundObligation::for_store_world_connected_nvme(
                        StoreWorldConnectedNvmeObligationInput {
                            parsed: &parsed,
                            fn_name: entry_symbol,
                            extracted_bytes: slice,
                            static_stack_bound_bytes: R5_NVME_STATIC_STACK_BOUND_BYTES,
                            proof_dir: &canonical_proof_dir,
                        },
                    )?
                }
                (ReleaseProfile::R5HwNvmeGenericBytesOnly, "os_nvme_queue_exec") => {
                    BoundObligation::for_store_world_ssa(StoreWorldSsaObligationInput {
                        parsed: &parsed,
                        fn_name: entry_symbol,
                        caller_len: slice.len(),
                        linked_image_bytes: slice,
                        verified_callees: &[],
                        direct_sw_bindings: &empty_bindings,
                        sw_store: None,
                        admitted_sw_oleans: &[],
                        export_lifted: false,
                        static_stack_bound_bytes: R5_NVME_STATIC_STACK_BOUND_BYTES,
                        proof_dir: &canonical_proof_dir,
                    })?
                }
                _ => {
                    return Err(PccElfError::new(
                        E_PROFILE_MISSING_CONNECTED_OBLIGATION,
                        format!(
                            "no connected release obligation binder for profile `{}` entry `{entry_symbol}`",
                            profile.as_str(),
                        ),
                    ));
                }
            };
            let evidence = checker.certify(obligation)?;
            let receipt = ReleaseReceipt::from_evidence(&evidence);
            // Sealed authority gate (Astra Audit #4 Blocker #1):
            // `ReplayedKernelClaim::from_release_evidence` verifies `composition_theorem` is
            // ACTUALLY proved in `evidence.verified_theorem_names()` (failing closed with
            // `E_CLAIM_THEOREM_NOT_PROVED_IN_EVIDENCE` on generic byte-refinement evidence!)
            // and derives theorem identity, artifact digest, observation models, and assumptions
            // STRICTLY from checked `evidence` — NEVER from caller/profile metadata!
            let replayed_claim = ReplayedKernelClaim::from_release_evidence(
                &evidence,
                ConnectedEvidenceIdentity {
                    entry_symbol: entry_symbol.clone(),
                    slot_vaddr: Some(*entry_vaddr),
                    spec_id: *expected_spec_id,
                    contract_id: *expected_contract_id,
                    abi_id: *expected_abi_id,
                    canonical_ssa_blake3: expected_canonical_ssa_blake3,
                    composition_theorem: required_composition_theorem.clone(),
                },
            )
            .map_err(|e| PccElfError::new(e.code, e.message))?;
            let admitted = img
                .admit_entry(entry, &replayed_claim)
                .map_err(|e| PccElfError::new(e.code, e.message))?;
            entry_summaries.push(ReleaseProfileEntrySummary {
                entry_symbol: admitted.entry_symbol().to_string(),
                entry_vaddr: admitted.entry_vaddr(),
                file_offset: admitted.rx_range().file_offset(),
                len: admitted.rx_range().len(),
                range_blake3: bytes_to_hex(&admitted.rx_range().range_blake3()),
                spec_id: bytes_to_hex(&admitted.spec_id()),
                contract_id: bytes_to_hex(&admitted.contract_id()),
                abi_id: bytes_to_hex(&admitted.abi_id()),
                canonical_ssa_blake3: bytes_to_hex(&admitted.canonical_ssa_blake3()),
                source_observation_model: admitted.source_observation_model().to_string(),
                target_observation_model: admitted.target_observation_model().to_string(),
                composition_theorem: admitted.composition_theorem_name().to_string(),
                live_replayed: true,
                release_receipt_blake3: Some(receipt.receipt_blake3().to_string()),
            });
            admitted_entries.push(admitted);
        }

        let admitted_os = AdmittedOsImage::admit_static_pvh(
            &img,
            &StaticPvhProfileContract {
                profile_name: profile.as_str(),
                expected_boot_entry_vaddr: spec.boot_entry_vaddr,
                expected_pml4_vaddr: spec.pml4_vaddr,
                expected_guard_vaddr: spec.guard_vaddr,
                max_unverified_rx_bytes: spec.max_unverified_rx_bytes,
                required_entries: &spec.entries,
            },
            boot_audit,
            admitted_entries,
        )
        .map_err(|e| PccElfError::new(e.code, e.message))?;

        return Ok(ReleaseProfileReport {
            schema: PCC_RELEASE_PROFILE_REPORT_SCHEMA.to_string(),
            profile: profile.as_str().to_string(),
            status: "admitted".to_string(),
            passed: true,
            admitted: true,
            live_replayed: true,
            authority_mode: "live-replayed-admitted-os-image".to_string(),
            image_blake3: bytes_to_hex(&admitted_os.image_blake3()),
            image_generation: admitted_os.image_generation(),
            admitted_os_image_digest: Some(bytes_to_hex(&admitted_os.admitted_image_digest())),
            boot_audit: boot_summary,
            total_exec_rx_bytes: admitted_os.total_exec_rx_bytes(),
            covered_rx_bytes: admitted_os.admitted_rx_union_bytes(),
            unverified_rx_bytes: admitted_os.unverified_rx_bytes(),
            max_unverified_rx_bytes: admitted_os.max_unverified_rx_bytes(),
            entries: entry_summaries,
        });
    }

    if *profile == ReleaseProfile::R5HwNvmeGenericBytesOnly {
        return Err(PccElfError::new(
            E_CLAIM_THEOREM_NOT_PROVED_IN_EVIDENCE,
            "profile `r5-hw-nvme-generic-bytes-only` binds only generic StoreWorld byte-refinement (`sw_store_world_pcc_sound`), which does NOT prove required connected theorem `consumer_sw_pcc_sound_connected_e2e` for `os_nvme_queue_exec`",
        ));
    }

    let mut entry_summaries: Vec<ReleaseProfileEntrySummary> =
        Vec::with_capacity(spec.entries.len());
    for (entry, rx) in spec.entries.iter().zip(extracted_ranges.iter()) {
        let ProfileEntry {
            entry_symbol,
            entry_vaddr: _,
            expected_len: _,
            expected_spec_id,
            expected_contract_id,
            expected_abi_id,
            candidate_pin,
            required_source_observation_model,
            required_target_observation_model,
            required_composition_theorem,
            required_assumptions: _,
            connected_proof_available: _,
            missing_obligation_reason: _,
        } = entry;
        let expected_canonical_ssa_blake3 = match candidate_pin {
            CandidatePinPolicy::PinnedCandidate {
                expected_canonical_ssa_blake3,
                expected_artifact_blake3: _,
            } => *expected_canonical_ssa_blake3,
            CandidatePinPolicy::BehavioralContractOnly => {
                return Err(PccElfError::new(
                    E_PROFILE_BEHAVIORAL_ONLY_UNSUPPORTED,
                    format!(
                        "profile `{}` entry `{entry_symbol}` uses unsupported CandidatePinPolicy::BehavioralContractOnly",
                        profile.as_str()
                    ),
                ));
            }
        };
        entry_summaries.push(ReleaseProfileEntrySummary {
            entry_symbol: entry_symbol.clone(),
            entry_vaddr: rx.vaddr(),
            file_offset: rx.file_offset(),
            len: rx.len(),
            range_blake3: bytes_to_hex(&rx.range_blake3()),
            spec_id: bytes_to_hex(expected_spec_id),
            contract_id: bytes_to_hex(expected_contract_id),
            abi_id: bytes_to_hex(expected_abi_id),
            canonical_ssa_blake3: bytes_to_hex(&expected_canonical_ssa_blake3),
            source_observation_model: required_source_observation_model.clone(),
            target_observation_model: required_target_observation_model.clone(),
            composition_theorem: required_composition_theorem.clone(),
            live_replayed: false,
            release_receipt_blake3: None,
        });
    }

    Ok(ReleaseProfileReport {
        schema: PCC_RELEASE_PROFILE_REPORT_SCHEMA.to_string(),
        profile: profile.as_str().to_string(),
        status: "verified_static_unreplayed".to_string(),
        passed: true,
        admitted: false,
        live_replayed: false,
        authority_mode: "static-profile-check-unreplayed".to_string(),
        image_blake3: bytes_to_hex(&img.image_blake3()),
        image_generation: img.image_generation(),
        admitted_os_image_digest: None,
        boot_audit: boot_summary,
        total_exec_rx_bytes: coverage.total_exec_rx_bytes,
        covered_rx_bytes: coverage.admitted_rx_union_bytes,
        unverified_rx_bytes: coverage.unverified_rx_bytes,
        max_unverified_rx_bytes: spec.max_unverified_rx_bytes,
        entries: entry_summaries,
    })
}

#[cfg(test)]
pub(crate) use tests::{
    build_v2_release_receipt_json_for_test, recompute_v2_release_receipt_blake3_for_test,
};

#[cfg(test)]
mod tests {
    use super::*;
    use noble_ssa::pcc_ssa::bytes_to_hex;

    struct SynthPhdr {
        p_type: u32,
        p_flags: u32,
        p_offset: u64,
        p_vaddr: u64,
        p_filesz: u64,
        p_memsz: u64,
    }

    /// Synthesize a minimal stripped (`e_shoff == 0`, zero section headers!) ELF64 `ET_DYN`
    /// binary from explicit program headers and file payload bytes.
    fn build_stripped_elf64(phdrs: &[SynthPhdr], payload_segments: &[(u64, &[u8])]) -> Vec<u8> {
        let phoff = ELF64_EHDR_SIZE as u64;
        let phentsize = 56u16;
        let phnum = phdrs.len() as u16;
        let min_len = (phoff as usize) + (phnum as usize) * (phentsize as usize);
        let mut max_end = min_len;
        for &(off, data) in payload_segments {
            max_end = max_end.max((off as usize) + data.len());
        }
        let mut buf = vec![0u8; max_end];

        // ELF64 header (e_shoff == 0, e_shnum == 0 -> stripped!)
        buf[0..4].copy_from_slice(&ELF_MAGIC);
        buf[4] = ELFCLASS64;
        buf[5] = ELFDATA2LSB;
        buf[6] = EV_CURRENT;
        buf[16..18].copy_from_slice(&ET_DYN.to_le_bytes());
        buf[18..20].copy_from_slice(&EM_X86_64.to_le_bytes());
        buf[20..24].copy_from_slice(&1u32.to_le_bytes());
        buf[24..32].copy_from_slice(&0x1000u64.to_le_bytes()); // e_entry
        buf[32..40].copy_from_slice(&phoff.to_le_bytes());
        buf[52..54].copy_from_slice(&(ELF64_EHDR_SIZE as u16).to_le_bytes());
        buf[54..56].copy_from_slice(&phentsize.to_le_bytes());
        buf[56..58].copy_from_slice(&phnum.to_le_bytes());

        for (i, ph) in phdrs.iter().enumerate() {
            let base = (phoff as usize) + i * (phentsize as usize);
            buf[base..base + 4].copy_from_slice(&ph.p_type.to_le_bytes());
            buf[base + 4..base + 8].copy_from_slice(&ph.p_flags.to_le_bytes());
            buf[base + 8..base + 16].copy_from_slice(&ph.p_offset.to_le_bytes());
            buf[base + 16..base + 24].copy_from_slice(&ph.p_vaddr.to_le_bytes());
            buf[base + 24..base + 32].copy_from_slice(&ph.p_vaddr.to_le_bytes()); // p_paddr
            buf[base + 32..base + 40].copy_from_slice(&ph.p_filesz.to_le_bytes());
            buf[base + 40..base + 48].copy_from_slice(&ph.p_memsz.to_le_bytes());
            buf[base + 48..base + 56].copy_from_slice(&0x1000u64.to_le_bytes()); // p_align
        }

        for &(off, data) in payload_segments {
            let start = off as usize;
            buf[start..start + data.len()].copy_from_slice(data);
        }
        buf
    }

    fn make_standard_exec_elf(exec_bytes: &[u8]) -> Vec<u8> {
        let phdrs = [
            SynthPhdr {
                p_type: PT_LOAD,
                p_flags: 4, // R
                p_offset: 0,
                p_vaddr: 0x0,
                p_filesz: 0x200,
                p_memsz: 0x200,
            },
            SynthPhdr {
                p_type: PT_LOAD,
                p_flags: 4 | PF_X, // R+X
                p_offset: 0x1000,
                p_vaddr: 0x1000,
                p_filesz: exec_bytes.len() as u64,
                p_memsz: exec_bytes.len() as u64,
            },
            SynthPhdr {
                p_type: PT_GNU_STACK,
                p_flags: 4 | PF_W, // RW non-exec stack
                p_offset: 0,
                p_vaddr: 0,
                p_filesz: 0,
                p_memsz: 0,
            },
        ];
        build_stripped_elf64(&phdrs, &[(0x1000, exec_bytes)])
    }

    #[test]
    fn image_id_is_invariant_to_non_alloc_trailer_and_sensitive_to_pt_load_bytes() {
        let exec = vec![0x90u8; 128];
        let elf = make_standard_exec_elf(&exec);
        let lv1 = parse_elf64_loader_view(&elf).expect("parse stripped elf");
        assert_eq!(lv1.total_exec_bytes, 128);

        // Append arbitrary non-alloc trailer bytes (simulating debug/proof trailer outside PT_LOAD)
        let mut elf_with_trailer = elf.clone();
        elf_with_trailer.extend_from_slice(b"NON_ALLOC_TRAILER_BYTES_SHOULD_NOT_CHANGE_IMAGE_ID");
        let lv2 = parse_elf64_loader_view(&elf_with_trailer).expect("parse with trailer");
        assert_eq!(
            lv1.image_id, lv2.image_id,
            "appending a non-alloc trailer outside PT_LOAD must NOT change image_id"
        );

        // When PT_LOAD does not map file offset 0 (e.g. PVH kernel), mutating unconsumed
        // section-header fields (e_shoff/e_shnum) + appending a trailer also leaves image_id invariant.
        let pvh_phdrs = [SynthPhdr {
            p_type: PT_LOAD,
            p_flags: 4 | PF_X,
            p_offset: 0x1000,
            p_vaddr: 0x100000,
            p_filesz: exec.len() as u64,
            p_memsz: exec.len() as u64,
        }];
        let pvh_elf = build_stripped_elf64(&pvh_phdrs, &[(0x1000, &exec)]);
        let pvh1 = parse_elf64_loader_view(&pvh_elf).expect("parse pvh elf");
        let mut pvh_mut = pvh_elf.clone();
        pvh_mut[40..48].copy_from_slice(&0xdead_beefu64.to_le_bytes()); // e_shoff
        pvh_mut[60..62].copy_from_slice(&7u16.to_le_bytes()); // e_shnum
        pvh_mut.extend_from_slice(b"NON_ALLOC_TRAILER");
        let pvh2 = parse_elf64_loader_view(&pvh_mut).expect("parse pvh with trailer");
        assert_eq!(
            pvh1.image_id, pvh2.image_id,
            "mutating section-header fields and appending non-alloc trailer must NOT change image_id"
        );

        // Flip 1 byte inside PT_LOAD executable segment -> image_id MUST change!
        let mut elf_tampered = elf.clone();
        elf_tampered[0x1000 + 17] ^= 0x01;
        let lv3 = parse_elf64_loader_view(&elf_tampered).expect("parse tampered");
        assert_ne!(
            lv1.image_id, lv3.image_id,
            "flipping 1 byte inside PT_LOAD must change image_id"
        );
    }

    #[test]
    fn overlapping_pt_load_segments_rejected_fail_closed() {
        let exec = vec![0xc3u8; 64];
        let phdrs = [
            SynthPhdr {
                p_type: PT_LOAD,
                p_flags: 4 | PF_X,
                p_offset: 0x1000,
                p_vaddr: 0x1000,
                p_filesz: 64,
                p_memsz: 64,
            },
            SynthPhdr {
                p_type: PT_LOAD,
                p_flags: 4, // Overlaps [0x1020, 0x1060) with segment 0 [0x1000, 0x1040)
                p_offset: 0x1020,
                p_vaddr: 0x1020,
                p_filesz: 32,
                p_memsz: 64,
            },
        ];
        let elf = build_stripped_elf64(&phdrs, &[(0x1000, &exec)]);
        let err = parse_elf64_loader_view(&elf).expect_err("must reject overlapping PT_LOAD");
        assert_eq!(err.code, "E_PCC_OVERLAPPING_PT_LOAD");

        let err2 = compute_coverage_report(&elf, Vec::new())
            .expect_err("coverage report must reject overlapping PT_LOAD");
        assert_eq!(err2.code, "E_PCC_OVERLAPPING_PT_LOAD");
    }

    #[test]
    fn aliased_and_overlapping_verified_ranges_compute_exact_union_never_double_subtracted() {
        // 100 bytes of PF_X: [0x1000, 0x1064)
        // Imagine 3 overlapping/aliased verified records inside [0x1000, 0x1064):
        //   fn_a:       [0x1000, 0x1040) (64 bytes)
        //   fn_a_alias: [0x1000, 0x1040) (exact alias, 64 bytes — naive sum = 128 > 100!)
        //   fn_b_inner: [0x1020, 0x1050) (48 bytes overlapping fn_a by 32 bytes)
        //   fn_c_adj:   [0x1050, 0x1058) (8 bytes adjacent to fn_b_inner)
        // Exact deduplicated union = [0x1000, 0x1058) = 88 bytes!
        // Remaining 12 bytes [0x1058, 0x1064) = padding -> unverified_text_bytes = 12!
        let mut exec = vec![0x90u8; 100];
        for (i, b) in exec.iter_mut().enumerate() {
            *b = (i as u8).wrapping_mul(7).wrapping_add(1);
        }
        let elf = make_standard_exec_elf(&exec);

        let mk_rec = |name: &str, start: u64, end: u64| VerifiedFunctionRecord {
            fn_name: name.to_string(),
            vaddr_start: start,
            vaddr_end: end,
            verified_code_ranges: vec![VaddrRange {
                vaddr_start: start,
                vaddr_end: end,
            }],
            code_blake3: blake3::hash(&exec[(start - 0x1000) as usize..(end - 0x1000) as usize])
                .to_hex()
                .to_string(),
            ssa_blake3: blake3::hash(format!("ssa:{name}").as_bytes()).to_hex().to_string(),
            contract_hash: blake3::hash(format!("contract:{name}").as_bytes())
                .to_hex()
                .to_string(),
            stack_bound: Some(16),
            step_bound: Some(42),
            caller_step_bound: None,
            bounded_step_bound: None,
            proof_scope: None,
            callee_hashes: vec![blake3::hash(b"callee:fnv1a").to_hex().to_string()],
            independent_kernel_verified: true,
        };

        let report = compute_coverage_report(
            &elf,
            vec![
                mk_rec("fn_c_adj", 0x1050, 0x1058),
                mk_rec("fn_a_alias", 0x1000, 0x1040),
                mk_rec("fn_b_inner", 0x1020, 0x1050),
                mk_rec("fn_a", 0x1000, 0x1040),
            ],
        )
        .expect("exact union report");

        assert_eq!(report.total_exec_bytes, 100);
        assert_eq!(report.verified_exec_bytes, 88);
        assert_eq!(report.unverified_text_bytes, 12);
        assert_eq!(
            report.merged_verified_ranges,
            vec![VaddrRange {
                vaddr_start: 0x1000,
                vaddr_end: 0x1058,
            }]
        );
        // Verified functions are canonically sorted by (vaddr_start, vaddr_end, ...).
        assert_eq!(report.verified_functions.len(), 4);
        assert_eq!(report.verified_functions[0].fn_name, "fn_a");
        assert_eq!(report.verified_functions[1].fn_name, "fn_a_alias");
        assert_eq!(report.verified_functions[2].fn_name, "fn_b_inner");
        assert_eq!(report.verified_functions[3].fn_name, "fn_c_adj");
    }

    #[test]
    fn coverage_gate_rejects_one_byte_unverified_regression_and_reports_exact_delta() {
        let exec = vec![0x90u8; 100];
        let elf = make_standard_exec_elf(&exec);

        let rec_baseline = VerifiedFunctionRecord {
            fn_name: "f".to_string(),
            vaddr_start: 0x1000,
            vaddr_end: 0x1040, // 64 verified, 36 unverified
            verified_code_ranges: vec![VaddrRange {
                vaddr_start: 0x1000,
                vaddr_end: 0x1040,
            }],
            code_blake3: blake3::hash(&exec[0..64]).to_hex().to_string(),
            ssa_blake3: blake3::hash(b"ssa:f:baseline").to_hex().to_string(),
            contract_hash: blake3::hash(b"contract:f:baseline").to_hex().to_string(),
            stack_bound: Some(24),
            step_bound: None,
            caller_step_bound: None,
            bounded_step_bound: None,
            proof_scope: None,
            callee_hashes: Vec::new(),
            independent_kernel_verified: true,
        };
        let baseline = compute_coverage_report(&elf, vec![rec_baseline]).expect("baseline");
        assert_eq!(baseline.unverified_text_bytes, 36);

        // Regression by exactly 1 byte: 63 verified -> 37 unverified (+1 byte)!
        let rec_regressed = VerifiedFunctionRecord {
            fn_name: "f".to_string(),
            vaddr_start: 0x1000,
            vaddr_end: 0x103f, // 63 verified, 37 unverified
            verified_code_ranges: vec![VaddrRange {
                vaddr_start: 0x1000,
                vaddr_end: 0x103f,
            }],
            code_blake3: blake3::hash(&exec[0..63]).to_hex().to_string(),
            ssa_blake3: blake3::hash(b"ssa:f:regressed").to_hex().to_string(),
            contract_hash: blake3::hash(b"contract:f:regressed").to_hex().to_string(),
            stack_bound: Some(24),
            step_bound: None,
            caller_step_bound: None,
            bounded_step_bound: None,
            proof_scope: None,
            callee_hashes: Vec::new(),
            independent_kernel_verified: true,
        };
        let current_regressed =
            compute_coverage_report(&elf, vec![rec_regressed]).expect("current regressed");
        assert_eq!(current_regressed.unverified_text_bytes, 37);

        let fail = check_coverage_gate(&current_regressed, &baseline)
            .expect_err("must fail closed on +1 byte unverified regression");
        assert_eq!(fail.error.code, "E_PCC_UNVERIFIED_BYTES_REGRESSION");
        let gate_rep = fail.report.expect("failure carries exact delta report");
        assert!(!gate_rep.passed);
        assert_eq!(gate_rep.old_unverified_text_bytes, 36);
        assert_eq!(gate_rep.new_unverified_text_bytes, 37);
        assert_eq!(gate_rep.delta_bytes, 1);
        assert_eq!(
            gate_rep.removed_verified_ranges,
            vec![VaddrRange {
                vaddr_start: 0x103f,
                vaddr_end: 0x1040,
            }]
        );
        assert!(gate_rep.added_verified_ranges.is_empty());

        // Improvement by 16 bytes: 80 verified -> 20 unverified (-16 bytes) -> PASS!
        let rec_improved = VerifiedFunctionRecord {
            fn_name: "f".to_string(),
            vaddr_start: 0x1000,
            vaddr_end: 0x1050, // 80 verified, 20 unverified
            verified_code_ranges: vec![VaddrRange {
                vaddr_start: 0x1000,
                vaddr_end: 0x1050,
            }],
            code_blake3: blake3::hash(&exec[0..80]).to_hex().to_string(),
            ssa_blake3: blake3::hash(b"ssa:f:improved").to_hex().to_string(),
            contract_hash: blake3::hash(b"contract:f:improved").to_hex().to_string(),
            stack_bound: Some(24),
            step_bound: None,
            caller_step_bound: None,
            bounded_step_bound: None,
            proof_scope: None,
            callee_hashes: Vec::new(),
            independent_kernel_verified: true,
        };
        let current_improved =
            compute_coverage_report(&elf, vec![rec_improved]).expect("current improved");
        let pass = check_coverage_gate(&current_improved, &baseline).expect("improvement passes");
        assert!(pass.passed);
        assert_eq!(pass.old_unverified_text_bytes, 36);
        assert_eq!(pass.new_unverified_text_bytes, 20);
        assert_eq!(pass.delta_bytes, -16);
        assert_eq!(
            pass.added_verified_ranges,
            vec![VaddrRange {
                vaddr_start: 0x1040,
                vaddr_end: 0x1050,
            }]
        );
        assert!(pass.removed_verified_ranges.is_empty());
    }

    #[test]
    fn receipt_ingestion_rejects_unsigned_producer_manifests_and_binds_linked_receipt() {
        let mut exec = vec![0x90u8; 96];
        let fn_bytes = [0x48u8, 0x89, 0xf8, 0xc3, 0x90, 0x90, 0x90, 0x90];
        exec[16..24].copy_from_slice(&fn_bytes);
        let mut elf = make_standard_exec_elf(&exec);
        elf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
        let lv = parse_elf64_loader_view(&elf).expect("loader view");

        // Unsigned producer witness manifest MUST be rejected fail-closed!
        let producer_witness = r#"{
            "schema": "noble-linked-call-witness/v1",
            "fn_name": "untrusted",
            "caller_len": 8,
            "linked_text_len": 8,
            "frame_bytes": 16,
            "static_stack_bound_bytes": 24,
            "callees": []
        }"#;
        let err = extract_verified_record_from_receipt_json(&elf, &lv, producer_witness)
            .expect_err("must reject unsigned producer manifest");
        assert_eq!(err.code, "E_PCC_UNVERIFIED_RECEIPT");

        // Authentic VerifyLinkedPccReceipt JSON with realistic non-placeholder digests binds cleanly to [0x1010, 0x1018)
        // when anchored against a real hash-pinned `PinnedCalleeStore`.
        let (store_dir, id_fn_ssa, id_fn_stmt, authority) =
            pin_test_zero_callee_scalar("binds_linked_receipt", "id_fn", &fn_bytes, 24);
        let raw_hash = blake3::hash(&fn_bytes).to_hex().to_string();
        let dom_hash = hash_pcc_text_bytes(&fn_bytes);
        let receipt = VerifyLinkedPccReceipt {
            schema: PCC_LINKED_RECEIPT_SCHEMA.to_string(),
            status: "verified".to_string(),
            verified: true,
            trust_model: "lean4.35-only".to_string(),
            fn_name: "id_fn".to_string(),
            depth: 1,
            ssa_blake3: id_fn_ssa,
            stmt_blake3: id_fn_stmt,
            semantics_blake3: PINNED_CALL_LINK_SEMANTICS_BLAKE3.to_string(),
            caller_len: 8,
            linked_text_len: 8,
            frame_bytes: 16,
            static_stack_bound_bytes: 24,
            linked_text_blake3: dom_hash,
            raw_linked_text_blake3: raw_hash.clone(),
            verified_linked_text_hex: bytes_to_hex(&fn_bytes),
            vaddr_start: Some(0x1010),
            vaddr_end: Some(0x1018),
            static_step_bound: Some(10),
            callees: Vec::new(),
            call_sites: Vec::new(),
            transitive_isa_required: Vec::new(),
            lean_binary_sha256: blake3::hash(b"lean-4.35-bin").to_hex().to_string(),
            lean_ms: 10,
            axioms: vec!["propext".to_string()],
            inclusive_resource_verified: true,
            entry_pre_nonvacuous_verified: true,
            base_olean_pins: std::collections::BTreeMap::new(),
            authenticated_base_olean_pins: None,
            independent_kernel_recheck: None,
            registered_in_store: false,
            registered_lean_module: None,
            store_index_blake3: None,
            release_receipt_blake3: None,
            release_receipt: None,
        };
        let receipt_json = serde_json::to_string(&receipt).expect("serialize receipt");
        let rec = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            &receipt_json,
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect("bind linked receipt");
        assert_eq!(rec.vaddr_start, 0x1010);
        assert_eq!(rec.vaddr_end, 0x1018);
        assert_eq!(rec.code_blake3, raw_hash);
        assert_eq!(rec.stack_bound, Some(24));
        assert_eq!(rec.step_bound, Some(10));
        assert!(!rec.independent_kernel_verified);

        let report = compute_coverage_report(&elf, vec![rec]).expect("coverage report");
        assert_eq!(report.total_exec_bytes, 96);
        assert_eq!(report.verified_exec_bytes, 8);
        assert_eq!(report.unverified_text_bytes, 88);
        // Honest provenance: independent_kernel_recheck was None -> provenance_verified MUST be false!
        assert!(!report.provenance_verified);
        let _ = fs::remove_dir_all(&store_dir);
    }

    #[test]
    fn receipt_ingestion_rejects_placeholder_digests_and_enforces_independent_kernel_provenance() {
        let mut exec = vec![0x90u8; 96];
        let fn_bytes = [0x48u8, 0x89, 0xf8, 0xc3, 0x90, 0x90, 0x90, 0x90];
        exec[16..24].copy_from_slice(&fn_bytes);
        let mut elf = make_standard_exec_elf(&exec);
        elf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
        let lv = parse_elf64_loader_view(&elf).expect("loader view");
        let raw_hash = blake3::hash(&fn_bytes).to_hex().to_string();
        let dom_hash = hash_pcc_text_bytes(&fn_bytes);
        let exp_b3 = blake3::hash(b"export-ndjson").to_hex().to_string();
        let (store_dir, id_fn_ssa, id_fn_stmt, authority) =
            pin_test_zero_callee_scalar_with_export(
                "ind_kernel_provenance",
                "id_fn",
                &fn_bytes,
                24,
                Some(&exp_b3),
            );

        let mk_valid_receipt = || VerifyLinkedPccReceipt {
            schema: PCC_LINKED_RECEIPT_SCHEMA.to_string(),
            status: "verified".to_string(),
            verified: true,
            trust_model: "lean4.35+nanoda-8MB+leanchecker-paranoid".to_string(),
            fn_name: "id_fn".to_string(),
            depth: 1,
            ssa_blake3: id_fn_ssa.clone(),
            stmt_blake3: id_fn_stmt.clone(),
            semantics_blake3: PINNED_CALL_LINK_SEMANTICS_BLAKE3.to_string(),
            caller_len: 8,
            linked_text_len: 8,
            frame_bytes: 16,
            static_stack_bound_bytes: 24,
            linked_text_blake3: dom_hash.clone(),
            raw_linked_text_blake3: raw_hash.clone(),
            verified_linked_text_hex: bytes_to_hex(&fn_bytes),
            vaddr_start: Some(0x1010),
            vaddr_end: Some(0x1018),
            static_step_bound: Some(10),
            callees: Vec::new(),
            call_sites: Vec::new(),
            transitive_isa_required: Vec::new(),
            lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
            lean_ms: 10,
            axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
            inclusive_resource_verified: true,
            entry_pre_nonvacuous_verified: true,
            base_olean_pins: std::collections::BTreeMap::new(),
            authenticated_base_olean_pins: None,
            independent_kernel_recheck: Some(crate::pcc_linked::LinkedNanodaReport {
                nanoda_passed: true,
                nanoda_ms: 42,
                nanoda_declarations_checked: 3200,
                nanoda_stack_size_bytes: 8_388_608,
                leanchecker_paranoid_passed: true,
                leanchecker_paranoid_ms: 55,
                leanchecker_paranoid_sha256: PINNED_LEANCHECKER_PARANOID_435_SHA256.to_string(),
                leanexport_ms: 15,
                exported_bytes: 65536,
                export_blake3: blake3::hash(b"export-ndjson").to_hex().to_string(),
                export_format_version: "3.1.0".to_string(),
                axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
                leanexport_sha256: PINNED_LEANEXPORT_435_SHA256.to_string(),
                nanoda_sha256: PINNED_NANODA_435_SHA256.to_string(),
            }),
            registered_in_store: false,
            registered_lean_module: None,
            store_index_blake3: None,
            release_receipt_blake3: None,
            release_receipt: None,
        };

        // 1. Authentic receipt carrying compiled-in tool & semantics pins passes strict mode & sets provenance_verified=true!
        let ok_json = serde_json::to_string(&mk_valid_receipt()).unwrap();
        let rec_ok = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            &ok_json,
            true,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect("authentic compiled-in pinned independent-kernel receipt passes");
        assert!(rec_ok.independent_kernel_verified);
        let rep_ok = compute_coverage_report(&elf, vec![rec_ok]).unwrap();
        assert!(rep_ok.provenance_verified);

        // 1B. Without `--require-independent-kernel`, provenance_verified MUST remain false!
        let rec_nonstrict = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            &ok_json,
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect("non-strict ingestion succeeds");
        assert!(!rec_nonstrict.independent_kernel_verified);
        let rep_nonstrict = compute_coverage_report(&elf, vec![rec_nonstrict]).unwrap();
        assert!(!rep_nonstrict.provenance_verified);

        // 1C. Synthetic fake tool hashes (e.g. `blake3("lean-4.35-bin")`) MUST fail closed under
        //     `--require-independent-kernel` with `E_PCC_UNPINNED_TOOL_RECEIPT`!
        let mut fake_lean = mk_valid_receipt();
        fake_lean.lean_binary_sha256 = blake3::hash(b"lean-4.35-bin").to_hex().to_string();
        let err_fake_lean = extract_verified_record_from_receipt_json_with_options(
            &elf,
            &lv,
            &serde_json::to_string(&fake_lean).unwrap(),
            true,
        )
        .expect_err("synthetic fake lean_binary_sha256 must fail closed");
        assert_eq!(err_fake_lean.code, "E_PCC_UNPINNED_TOOL_RECEIPT");

        let mut fake_nanoda = mk_valid_receipt();
        fake_nanoda
            .independent_kernel_recheck
            .as_mut()
            .unwrap()
            .nanoda_sha256 = blake3::hash(b"nanoda-bin").to_hex().to_string();
        let err_fake_nanoda = extract_verified_record_from_receipt_json_with_options(
            &elf,
            &lv,
            &serde_json::to_string(&fake_nanoda).unwrap(),
            true,
        )
        .expect_err("synthetic fake nanoda_sha256 must fail closed");
        assert_eq!(err_fake_nanoda.code, "E_PCC_UNPINNED_TOOL_RECEIPT");

        let mut fake_leanexport = mk_valid_receipt();
        fake_leanexport
            .independent_kernel_recheck
            .as_mut()
            .unwrap()
            .leanexport_sha256 = blake3::hash(b"leanexport-bin").to_hex().to_string();
        let err_fake_exp = extract_verified_record_from_receipt_json_with_options(
            &elf,
            &lv,
            &serde_json::to_string(&fake_leanexport).unwrap(),
            true,
        )
        .expect_err("synthetic fake leanexport_sha256 must fail closed");
        assert_eq!(err_fake_exp.code, "E_PCC_UNPINNED_TOOL_RECEIPT");

        let mut fake_paranoid = mk_valid_receipt();
        fake_paranoid
            .independent_kernel_recheck
            .as_mut()
            .unwrap()
            .leanchecker_paranoid_sha256 =
            blake3::hash(b"leanchecker-paranoid-bin").to_hex().to_string();
        let err_fake_par = extract_verified_record_from_receipt_json_with_options(
            &elf,
            &lv,
            &serde_json::to_string(&fake_paranoid).unwrap(),
            true,
        )
        .expect_err("synthetic fake leanchecker_paranoid_sha256 must fail closed");
        assert_eq!(err_fake_par.code, "E_PCC_UNPINNED_TOOL_RECEIPT");

        // 1D. Unpinned `semantics_blake3` MUST fail closed under `--require-independent-kernel`
        //     with `E_PCC_UNPINNED_SEMANTICS_RECEIPT`!
        let mut fake_sem = mk_valid_receipt();
        fake_sem.semantics_blake3 = blake3::hash(b"id_fn:sem:unpinned").to_hex().to_string();
        let err_unpinned_sem = extract_verified_record_from_receipt_json_with_options(
            &elf,
            &lv,
            &serde_json::to_string(&fake_sem).unwrap(),
            true,
        )
        .expect_err("unpinned semantics_blake3 must fail closed");
        assert_eq!(err_unpinned_sem.code, "E_PCC_UNPINNED_SEMANTICS_RECEIPT");

        // 2. Placeholder digests ("0000...", "bbbb...", empty) MUST fail closed with E_PCC_PLACEHOLDER_DIGEST!
        for bad_digest in ["0".repeat(64), "b".repeat(64), "ab".repeat(32), String::new()] {
            let mut forged_sem = mk_valid_receipt();
            forged_sem.semantics_blake3 = bad_digest.clone();
            let err_sem = extract_verified_record_from_receipt_json_with_options(
                &elf,
                &lv,
                &serde_json::to_string(&forged_sem).unwrap(),
                false,
            )
            .expect_err("placeholder semantics_blake3 must fail closed");
            assert_eq!(err_sem.code, "E_PCC_PLACEHOLDER_DIGEST");

            let mut forged_stmt = mk_valid_receipt();
            forged_stmt.stmt_blake3 = bad_digest;
            let err_stmt = extract_verified_record_from_receipt_json_with_options(
                &elf,
                &lv,
                &serde_json::to_string(&forged_stmt).unwrap(),
                false,
            )
            .expect_err("placeholder stmt_blake3 must fail closed");
            assert_eq!(err_stmt.code, "E_PCC_PLACEHOLDER_DIGEST");
        }

        // 3. Missing independent_kernel_recheck MUST fail closed when require_independent_kernel=true!
        let mut no_ind = mk_valid_receipt();
        no_ind.independent_kernel_recheck = None;
        no_ind.trust_model = "lean4.35-only".to_string();
        let err_ind = extract_verified_record_from_receipt_json_with_options(
            &elf,
            &lv,
            &serde_json::to_string(&no_ind).unwrap(),
            true,
        )
        .expect_err("missing independent_kernel_recheck must reject in strict mode");
        assert_eq!(err_ind.code, "E_PCC_INDEPENDENT_KERNEL_REQUIRED");

        // 4. Receipt with nanoda_passed=true but leanchecker_paranoid_passed=false fails strict mode!
        let mut no_paranoid = mk_valid_receipt();
        no_paranoid
            .independent_kernel_recheck
            .as_mut()
            .unwrap()
            .leanchecker_paranoid_passed = false;
        let err_par = extract_verified_record_from_receipt_json_with_options(
            &elf,
            &lv,
            &serde_json::to_string(&no_paranoid).unwrap(),
            true,
        )
        .expect_err("missing leanchecker-paranoid pass must reject in strict mode");
        assert_eq!(err_par.code, "E_PCC_INDEPENDENT_KERNEL_REQUIRED");
        let _ = fs::remove_dir_all(&store_dir);
    }

    #[test]
    fn store_world_receipt_ingestion_binds_bytes_and_enforces_compiled_in_pins() {
        let mut exec = vec![0x90u8; 96];
        let fn_bytes = [0x53u8, 0x48, 0x83, 0xec, 0x60, 0x48, 0x83, 0xc4, 0x60, 0x5b, 0xc3, 0x90];
        exec[32..44].copy_from_slice(&fn_bytes);

        // 0. Impossible synthetic fixture: ET_DYN with NO PT_DYNAMIC / dynamic symbol table
        //    claiming `DynamicSymbol` MUST FAIL fail-closed (`E_PCC_REPORT_SYMBOL_MISMATCH`)!
        let synth_dyn_elf = make_standard_exec_elf(&exec);
        let synth_dyn_elf_blake3 = blake3::hash(&synth_dyn_elf).to_hex().to_string();
        let synth_dyn_lv = parse_elf64_loader_view(&synth_dyn_elf).expect("loader view");
        let raw_hash = blake3::hash(&fn_bytes).to_hex().to_string();
        let dom_hash = hash_pcc_text_bytes(&fn_bytes);
        let (store_dir_12b, authority_12b) = pin_test_sw_wire_echo("sw_ingest_12b", &fn_bytes);
        let lean_12b = render_store_world_pcc_lean_module(
            StoreWorldProgram::WireEchoBe,
            &fn_bytes,
            &fn_bytes,
            &[],
        )
        .expect("render 12b wire_echo_be lean statement");
        let stmt_12b = blake3_domain(PCC_STORE_WORLD_STMT_DOMAIN, lean_12b.as_bytes());

        let mk_sw_receipt_for = |target_elf_blake3: &str,
                                 mode: Option<StoreWorldExtractionMode>| {
            VerifyStoreWorldPccReceipt {
                schema: PCC_STORE_WORLD_RECEIPT_SCHEMA.to_string(),
                status: "verified".to_string(),
                verified: true,
                trust_model: "lean4.35+nanoda-8MB+leanchecker-paranoid".to_string(),
                program: "wire_echo_be".to_string(),
                fn_name: "wire_echo_be".to_string(),
                ssa_blake3: None,
                stmt_blake3: stmt_12b.clone(),
                semantics_blake3: PINNED_STORE_WORLD_SEMANTICS_BLAKE3.to_string(),
                elf_blake3: target_elf_blake3.to_string(),
                extraction_mode: mode,
                caller_len: fn_bytes.len(),
                linked_text_len: fn_bytes.len(),
                frame_bytes: 96,
                static_stack_bound_bytes: 104,
                linked_text_blake3: dom_hash.clone(),
                raw_linked_text_blake3: raw_hash.clone(),
                verified_linked_text_hex: bytes_to_hex(&fn_bytes),
                vaddr_start: 0x1020,
                vaddr_end: 0x102c,
                callees: Vec::new(),
                call_sites: Vec::new(),
                transitive_isa_required: Vec::new(),
                lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
                lean_ms: 42,
                axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
                inclusive_resource_verified: true,
                entry_pre_nonvacuous_verified: true,
                base_olean_pins: std::collections::BTreeMap::new(),
            authenticated_base_olean_pins: None,
                independent_kernel_recheck: Some(
                    crate::pcc_store_world::StoreWorldIndependentKernelReport {
                        nanoda_passed: true,
                        nanoda_ms: 120,
                        nanoda_declarations_checked: 4100,
                        nanoda_stack_size_bytes: 8_388_608,
                        leanexport_ms: 30,
                        exported_bytes: 131072,
                        export_blake3: blake3::hash(b"sw-export-ndjson").to_hex().to_string(),
                        export_format_version: "3.1.0".to_string(),
                        axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
                        leanexport_sha256: PINNED_LEANEXPORT_435_SHA256.to_string(),
                        nanoda_sha256: PINNED_NANODA_435_SHA256.to_string(),
                        leanchecker_paranoid_passed: true,
                        leanchecker_paranoid_ms: 210,
                        leanchecker_paranoid_sha256: PINNED_LEANCHECKER_PARANOID_435_SHA256
                            .to_string(),
                        exported_theorem_roots: Vec::new(),
                    },
                ),
                builtin_manifest_blake3: None,
            base_cert_blake3: None,
            release_receipt_blake3: None,
            release_receipt: None,
            }
        };

        let impossible_receipt = mk_sw_receipt_for(
            &synth_dyn_elf_blake3,
            Some(StoreWorldExtractionMode::DynamicSymbol),
        );
        let err_impossible = extract_verified_record_from_receipt_json_with_options(
            &synth_dyn_elf,
            &synth_dyn_lv,
            &serde_json::to_string(&impossible_receipt).unwrap(),
            true,
        )
        .expect_err("synthetic ET_DYN without PT_DYNAMIC claiming DynamicSymbol MUST fail closed");
        assert_eq!(err_impossible.code, "E_PCC_REPORT_SYMBOL_MISMATCH");

        // Build a genuine static PVH ET_EXEC ELF (p_paddr == p_vaddr, zero PT_DYNAMIC/PT_INTERP).
        let mut elf = synth_dyn_elf.clone();
        elf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
        let elf_blake3 = blake3::hash(&elf).to_hex().to_string();
        let lv = parse_elf64_loader_view(&elf).expect("loader view for static PVH ET_EXEC");
        let mk_sw_receipt_12b = || {
            mk_sw_receipt_for(
                &elf_blake3,
                Some(StoreWorldExtractionMode::StaticPvhVaddr),
            )
        };

        // 1a. Synthetic 12-byte `wire_echo_be` fixture:
        //     - Positive EXTRACTION CONSISTENCY under non-strict mode (`require_independent_kernel=false`)
        //       when anchored against a real hash-pinned `PinnedStoreWorldCalleeStore`, honestly
        //       marking `provenance_verified=false` and `offline_receipt_consistency_only=true`.
        let rec_extract_only = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            &serde_json::to_string(&mk_sw_receipt_12b()).unwrap(),
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority_12b,
        )
        .expect("12-byte synthetic fixture passes non-strict ELF extraction consistency");
        assert_eq!(rec_extract_only.fn_name, "wire_echo_be");
        assert_eq!(rec_extract_only.vaddr_start, 0x1020);
        assert_eq!(rec_extract_only.vaddr_end, 0x102c);
        assert_eq!(rec_extract_only.stack_bound, Some(104));
        assert!(!rec_extract_only.independent_kernel_verified);
        let rep_extract_only = compute_coverage_report(&elf, vec![rec_extract_only]).unwrap();
        assert_eq!(rep_extract_only.verified_exec_bytes, 12);
        assert!(!rep_extract_only.provenance_verified);
        assert_eq!(
            rep_extract_only.cert_evidence_kind,
            CertEvidenceKind::OfflineReceiptConsistencyOnly
        );
        assert!(rep_extract_only.offline_receipt_consistency_only);

        //     - NEGATIVE CERTIFICATION under strict mode (`require_independent_kernel=true`):
        //       impossible 12-byte stub for canonical `wire_echo_be` (real is 366 B) MUST fail closed!
        let err_stub = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            &serde_json::to_string(&mk_sw_receipt_12b()).unwrap(),
            true,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority_12b,
        )
        .expect_err("12-byte synthetic wire_echo_be fixture MUST NOT pass strict provenance");
        assert_eq!(err_stub.code, "E_PCC_REPORT_BUILTIN_CODE_TOO_SHORT");

        // Build a realistic 366-byte `wire_echo_be` static PVH fixture with consumer-recomputed
        // `stmt_blake3` and hash-pinned `PinnedStoreWorldCalleeStore` to exercise strict
        // provenance and all negative controls.
        let mut real_len_bytes = vec![0x90u8; 366];
        real_len_bytes[..fn_bytes.len()].copy_from_slice(&fn_bytes);
        let (store_dir_real, authority_real) =
            pin_test_sw_wire_echo("sw_ingest_366b", &real_len_bytes);
        let mut exec_real = vec![0x90u8; 512];
        exec_real[32..32 + real_len_bytes.len()].copy_from_slice(&real_len_bytes);
        let mut elf_real = make_standard_exec_elf(&exec_real);
        elf_real[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
        let elf_real_blake3 = blake3::hash(&elf_real).to_hex().to_string();
        let lv_real = parse_elf64_loader_view(&elf_real).expect("loader view for 366B PVH ELF");
        let real_lean_src = render_store_world_pcc_lean_module(
            StoreWorldProgram::WireEchoBe,
            &real_len_bytes,
            &real_len_bytes,
            &[],
        )
        .expect("render canonical wire_echo_be lean statement");
        let real_stmt_blake3 =
            blake3_domain(PCC_STORE_WORLD_STMT_DOMAIN, real_lean_src.as_bytes());
        let mk_sw_receipt = || {
            let mut r = mk_sw_receipt_for(
                &elf_real_blake3,
                Some(StoreWorldExtractionMode::StaticPvhVaddr),
            );
            r.stmt_blake3 = real_stmt_blake3.clone();
            r.caller_len = real_len_bytes.len();
            r.linked_text_len = real_len_bytes.len();
            r.linked_text_blake3 = hash_pcc_text_bytes(&real_len_bytes);
            r.raw_linked_text_blake3 = blake3::hash(&real_len_bytes).to_hex().to_string();
            r.verified_linked_text_hex = bytes_to_hex(&real_len_bytes);
            r.vaddr_start = 0x1020;
            r.vaddr_end = 0x1020 + real_len_bytes.len() as u64;
            r
        };

        // 1a-ii. Realistic-length `wire_echo_be` with forged `stmt_blake3` MUST fail closed with
        //        `E_PCC_REPORT_STMT_MISMATCH` AFTER pinned-store layout authority succeeds!
        let mut bad_stmt = mk_sw_receipt();
        bad_stmt.stmt_blake3 = blake3::hash(b"wire_echo_be:forged-stmt")
            .to_hex()
            .to_string();
        let err_stmt = extract_verified_record_from_receipt_json_with_authority(
            &elf_real,
            &lv_real,
            &serde_json::to_string(&bad_stmt).unwrap(),
            true,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority_real,
        )
        .expect_err("forged stmt_blake3 on built-in wire_echo_be must fail closed");
        assert_eq!(err_stmt.code, "E_PCC_REPORT_STMT_MISMATCH");

        // 1a-ii-b. Submitting `wire_echo_be` with `builtins_only()` (NO pinned store) MUST fail
        //          closed with `E_PCC_REPORT_UNPINNED_OUTER_LAYOUT` (`R31 P1-2`)!
        let err_unpinned_builtin = extract_verified_record_from_receipt_json_with_options(
            &elf_real,
            &lv_real,
            &serde_json::to_string(&mk_sw_receipt()).unwrap(),
            true,
        )
        .expect_err("built-in wire_echo_be without pinned StoreWorld store must fail closed");
        assert_eq!(
            err_unpinned_builtin.code,
            "E_PCC_REPORT_UNPINNED_OUTER_LAYOUT"
        );

        // 1a-iii. Realistic-length (366 B) pinned static PVH `wire_echo_be` receipt with matching
        //         pinned store AND consumer-recomputed `stmt_blake3` passes strict mode, while
        //         still honestly disclosing `offline_receipt_consistency_only == true`.
        let rec_ok = extract_verified_record_from_receipt_json_with_authority(
            &elf_real,
            &lv_real,
            &serde_json::to_string(&mk_sw_receipt()).unwrap(),
            true,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority_real,
        )
        .expect("realistic-length pinned static PVH StoreWorld receipt passes");
        assert_eq!(rec_ok.fn_name, "wire_echo_be");
        assert_eq!(rec_ok.vaddr_start, 0x1020);
        assert_eq!(rec_ok.vaddr_end, 0x1020 + 366);
        assert_eq!(rec_ok.stack_bound, Some(104));
        assert!(rec_ok.independent_kernel_verified);
        let rep = compute_coverage_report(&elf_real, vec![rec_ok]).unwrap();
        assert_eq!(rep.verified_exec_bytes, 366);
        assert!(rep.provenance_verified);
        assert_eq!(
            rep.cert_evidence_kind,
            CertEvidenceKind::OfflineReceiptConsistencyOnly
        );
        assert!(rep.offline_receipt_consistency_only);

        // 1b. Claiming `DynamicSymbol` on a static PVH ET_EXEC ELF MUST fail closed!
        let mut dyn_on_pvh = mk_sw_receipt();
        dyn_on_pvh.extraction_mode = Some(StoreWorldExtractionMode::DynamicSymbol);
        let err_dyn_on_pvh = extract_verified_record_from_receipt_json_with_options(
            &elf_real,
            &lv_real,
            &serde_json::to_string(&dyn_on_pvh).unwrap(),
            true,
        )
        .expect_err("DynamicSymbol on static PVH ELF must fail closed");
        assert_eq!(err_dyn_on_pvh.code, "E_PCC_REPORT_SYMBOL_MISMATCH");

        // 1c. Explicit consumer policy `RequireDynamicSymbol` rejects `StaticPvhVaddr`!
        let err_pol = extract_verified_record_from_receipt_json_with_policy(
            &elf_real,
            &lv_real,
            &serde_json::to_string(&mk_sw_receipt()).unwrap(),
            true,
            StoreWorldCoveragePolicy::RequireDynamicSymbol,
        )
        .expect_err("RequireDynamicSymbol must reject StaticPvhVaddr receipt");
        assert_eq!(err_pol.code, "E_PCC_REPORT_POLICY_MISMATCH");

        // 2. Unpinned semantics hash rejected fail-closed with E_PCC_UNPINNED_SEMANTICS_RECEIPT!
        let mut bad_sem = mk_sw_receipt();
        bad_sem.semantics_blake3 = PINNED_CALL_LINK_SEMANTICS_BLAKE3.to_string();
        let err_sem = extract_verified_record_from_receipt_json_with_options(
            &elf_real,
            &lv_real,
            &serde_json::to_string(&bad_sem).unwrap(),
            true,
        )
        .expect_err("wrong semantics pin for StoreWorld receipt must fail closed");
        assert_eq!(err_sem.code, "E_PCC_UNPINNED_SEMANTICS_RECEIPT");

        // 3. Synthetic fake tool hash rejected fail-closed with E_PCC_UNPINNED_TOOL_RECEIPT!
        let mut bad_tool = mk_sw_receipt();
        bad_tool
            .independent_kernel_recheck
            .as_mut()
            .unwrap()
            .nanoda_sha256 = blake3::hash(b"fake-nanoda").to_hex().to_string();
        let err_tool = extract_verified_record_from_receipt_json_with_options(
            &elf_real,
            &lv_real,
            &serde_json::to_string(&bad_tool).unwrap(),
            true,
        )
        .expect_err("fake tool hash for StoreWorld receipt must fail closed");
        assert_eq!(err_tool.code, "E_PCC_UNPINNED_TOOL_RECEIPT");

        // 4. Legacy status="ok" rejected fail-closed with E_PCC_UNVERIFIED_RECEIPT!
        let mut legacy_status = mk_sw_receipt();
        legacy_status.status = "ok".to_string();
        let err_status = extract_verified_record_from_receipt_json_with_options(
            &elf_real,
            &lv_real,
            &serde_json::to_string(&legacy_status).unwrap(),
            false,
        )
        .expect_err("status != verified must fail closed");
        assert_eq!(err_status.code, "E_PCC_UNVERIFIED_RECEIPT");

        // 5. Wrong `elf_blake3` MUST fail closed with E_PCC_REPORT_RECEIPT_ELF_MISMATCH!
        let mut wrong_elf = mk_sw_receipt();
        wrong_elf.elf_blake3 = blake3::hash(b"other-elf-image").to_hex().to_string();
        let err_elf = extract_verified_record_from_receipt_json_with_options(
            &elf_real,
            &lv_real,
            &serde_json::to_string(&wrong_elf).unwrap(),
            true,
        )
        .expect_err("mismatched elf_blake3 must fail closed");
        assert_eq!(err_elf.code, "E_PCC_REPORT_RECEIPT_ELF_MISMATCH");

        // 6. `static_pvh_vaddr` receipt applied to an ET_DYN ELF MUST fail closed even when
        //    the executable bytes AND elf_blake3 match!
        let mut dyn_elf = elf_real.clone();
        dyn_elf[16..18].copy_from_slice(&ET_DYN.to_le_bytes());
        let dyn_lv = parse_elf64_loader_view(&dyn_elf).expect("loader view for ET_DYN");
        let mut pvh_on_dyn = mk_sw_receipt();
        pvh_on_dyn.elf_blake3 = blake3::hash(&dyn_elf).to_hex().to_string();
        pvh_on_dyn.extraction_mode = Some(StoreWorldExtractionMode::StaticPvhVaddr);
        let err_dyn = extract_verified_record_from_receipt_json_with_options(
            &dyn_elf,
            &dyn_lv,
            &serde_json::to_string(&pvh_on_dyn).unwrap(),
            true,
        )
        .expect_err("static_pvh_vaddr receipt on ET_DYN ELF must fail closed");
        assert_eq!(err_dyn.code, "E_PCC_LEAF_DYNAMIC_VADDR_FORBIDDEN");

        // 7. `static_pvh_vaddr` receipt applied to an ET_EXEC ELF with `p_paddr != p_vaddr`
        //    MUST fail closed even when the executable bytes AND elf_blake3 match!
        let mut bad_paddr_elf = elf_real.clone();
        bad_paddr_elf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
        // PHDR 0 starts at offset 64; p_paddr is at PHDR+24 = offset 88.
        bad_paddr_elf[88..96].copy_from_slice(&0x9999_0000u64.to_le_bytes());
        let bad_paddr_lv =
            parse_elf64_loader_view(&bad_paddr_elf).expect("loader view for mismatched p_paddr");
        let mut pvh_on_bad_paddr = mk_sw_receipt();
        pvh_on_bad_paddr.elf_blake3 = blake3::hash(&bad_paddr_elf).to_hex().to_string();
        pvh_on_bad_paddr.extraction_mode = Some(StoreWorldExtractionMode::StaticPvhVaddr);
        let err_paddr = extract_verified_record_from_receipt_json_with_options(
            &bad_paddr_elf,
            &bad_paddr_lv,
            &serde_json::to_string(&pvh_on_bad_paddr).unwrap(),
            true,
        )
        .expect_err("static_pvh_vaddr receipt on p_paddr != p_vaddr ELF must fail closed");
        assert_eq!(err_paddr.code, "E_PCC_LEAF_PADDR_VADDR_MISMATCH");
        let _ = fs::remove_dir_all(&store_dir_12b);
        let _ = fs::remove_dir_all(&store_dir_real);
    }

    /// Build a genuine minimal loader-valid `ET_DYN` ELF64 with `PT_LOAD` (RO + RX), `PT_DYNAMIC`
    /// (`DT_SYMTAB`, `DT_STRTAB`, `DT_STRSZ`, `DT_SYMENT`, `DT_NULL`), `PT_GNU_STACK`, and
    /// matching `.dynsym`/`.dynstr`/`.text`/`.dynamic`/`.shstrtab` sections defining `sym_name`.
    fn build_valid_dynamic_symbol_elf(sym_name: &str, text_bytes: &[u8]) -> (Vec<u8>, u64) {
        let text_vaddr: u64 = 0x1000;
        let text_off: usize = 0x1000;

        let mut dynstr = vec![0u8];
        let sym_name_off = dynstr.len() as u32;
        dynstr.extend_from_slice(sym_name.as_bytes());
        dynstr.push(0);

        let mut dynsym = vec![0u8; 48]; // null sym + 1 STT_FUNC/STB_GLOBAL sym
        dynsym[24..28].copy_from_slice(&sym_name_off.to_le_bytes());
        dynsym[28] = (1 << 4) | 2; // STB_GLOBAL | STT_FUNC
        dynsym[29] = 0; // STV_DEFAULT
        dynsym[30..32].copy_from_slice(&3u16.to_le_bytes()); // shndx = 3 (.text)
        dynsym[32..40].copy_from_slice(&text_vaddr.to_le_bytes());
        dynsym[40..48].copy_from_slice(&(text_bytes.len() as u64).to_le_bytes());

        let dynsym_off: usize = 0x200;
        let hash_off: usize = 0x240;
        let dynstr_off: usize = 0x280;
        let dynamic_off: usize = 0x300;
        // SysV DT_HASH matching dynsym_count = 2 (nbucket = 1, nchain = 2, buckets = [1], chains = [0, 0]).
        let mut sysv_hash = Vec::with_capacity(20);
        for word in [1u32, 2u32, 1u32, 0u32, 0u32] {
            sysv_hash.extend_from_slice(&word.to_le_bytes());
        }
        let mut dyn_bytes = Vec::new();
        for (tag, val) in [
            (4u64, hash_off as u64),     // DT_HASH
            (6u64, dynsym_off as u64),   // DT_SYMTAB
            (5u64, dynstr_off as u64),   // DT_STRTAB
            (10u64, dynstr.len() as u64), // DT_STRSZ
            (11u64, 24u64),              // DT_SYMENT
            (0u64, 0u64),                // DT_NULL
        ] {
            dyn_bytes.extend_from_slice(&tag.to_le_bytes());
            dyn_bytes.extend_from_slice(&val.to_le_bytes());
        }

        let mut shstrtab = vec![0u8];
        let mut add_shstr = |s: &str| -> u32 {
            let o = shstrtab.len() as u32;
            shstrtab.extend_from_slice(s.as_bytes());
            shstrtab.push(0);
            o
        };
        let sh_dynsym_name = add_shstr(".dynsym");
        let sh_dynstr_name = add_shstr(".dynstr");
        let sh_text_name = add_shstr(".text");
        let sh_dynamic_name = add_shstr(".dynamic");
        let sh_shstrtab_name = add_shstr(".shstrtab");

        let shstrtab_off = (text_off + text_bytes.len() + 15) & !15;
        let shoff = (shstrtab_off + shstrtab.len() + 15) & !15;
        let num_shdrs = 6usize;
        let total_len = shoff + num_shdrs * 64;
        let mut elf = vec![0u8; total_len];

        // ELF64 header
        elf[0..4].copy_from_slice(&ELF_MAGIC);
        elf[4] = ELFCLASS64;
        elf[5] = ELFDATA2LSB;
        elf[6] = EV_CURRENT;
        elf[16..18].copy_from_slice(&ET_DYN.to_le_bytes());
        elf[18..20].copy_from_slice(&EM_X86_64.to_le_bytes());
        elf[20..24].copy_from_slice(&1u32.to_le_bytes());
        elf[32..40].copy_from_slice(&(ELF64_EHDR_SIZE as u64).to_le_bytes()); // e_phoff
        elf[40..48].copy_from_slice(&(shoff as u64).to_le_bytes()); // e_shoff
        elf[52..54].copy_from_slice(&(ELF64_EHDR_SIZE as u16).to_le_bytes());
        elf[54..56].copy_from_slice(&56u16.to_le_bytes());
        elf[56..58].copy_from_slice(&4u16.to_le_bytes()); // e_phnum = 4
        elf[58..60].copy_from_slice(&64u16.to_le_bytes());
        elf[60..62].copy_from_slice(&(num_shdrs as u16).to_le_bytes());
        elf[62..64].copy_from_slice(&5u16.to_le_bytes()); // e_shstrndx = 5

        // Program headers: RO PT_LOAD, RX PT_LOAD, PT_DYNAMIC, PT_GNU_STACK
        let phdrs = [
            (PT_LOAD, 4u32, 0u64, 0u64, 0x400u64, 0x400u64, 0x1000u64),
            (
                PT_LOAD,
                4u32 | PF_X,
                text_off as u64,
                text_vaddr,
                text_bytes.len() as u64,
                text_bytes.len() as u64,
                0x1000u64,
            ),
            (
                2u32, // PT_DYNAMIC
                4u32,
                dynamic_off as u64,
                dynamic_off as u64,
                dyn_bytes.len() as u64,
                dyn_bytes.len() as u64,
                8u64,
            ),
            (PT_GNU_STACK, 4u32 | PF_W, 0u64, 0u64, 0u64, 0u64, 0x10u64),
        ];
        for (i, (pt, pf, off, va, fsz, msz, align)) in phdrs.into_iter().enumerate() {
            let b = ELF64_EHDR_SIZE + i * 56;
            elf[b..b + 4].copy_from_slice(&pt.to_le_bytes());
            elf[b + 4..b + 8].copy_from_slice(&pf.to_le_bytes());
            elf[b + 8..b + 16].copy_from_slice(&off.to_le_bytes());
            elf[b + 16..b + 24].copy_from_slice(&va.to_le_bytes());
            elf[b + 24..b + 32].copy_from_slice(&va.to_le_bytes());
            elf[b + 32..b + 40].copy_from_slice(&fsz.to_le_bytes());
            elf[b + 40..b + 48].copy_from_slice(&msz.to_le_bytes());
            elf[b + 48..b + 56].copy_from_slice(&align.to_le_bytes());
        }

        elf[dynsym_off..dynsym_off + dynsym.len()].copy_from_slice(&dynsym);
        elf[hash_off..hash_off + sysv_hash.len()].copy_from_slice(&sysv_hash);
        elf[dynstr_off..dynstr_off + dynstr.len()].copy_from_slice(&dynstr);
        elf[dynamic_off..dynamic_off + dyn_bytes.len()].copy_from_slice(&dyn_bytes);
        elf[text_off..text_off + text_bytes.len()].copy_from_slice(text_bytes);
        elf[shstrtab_off..shstrtab_off + shstrtab.len()].copy_from_slice(&shstrtab);

        // Section headers
        let write_shdr = |elf: &mut [u8],
                          idx: usize,
                          sh_name: u32,
                          sh_type: u32,
                          sh_flags: u64,
                          sh_addr: u64,
                          sh_offset: u64,
                          sh_size: u64,
                          sh_link: u32,
                          sh_info: u32,
                          sh_addralign: u64,
                          sh_entsize: u64| {
            let b = shoff + idx * 64;
            elf[b..b + 4].copy_from_slice(&sh_name.to_le_bytes());
            elf[b + 4..b + 8].copy_from_slice(&sh_type.to_le_bytes());
            elf[b + 8..b + 16].copy_from_slice(&sh_flags.to_le_bytes());
            elf[b + 16..b + 24].copy_from_slice(&sh_addr.to_le_bytes());
            elf[b + 24..b + 32].copy_from_slice(&sh_offset.to_le_bytes());
            elf[b + 32..b + 40].copy_from_slice(&sh_size.to_le_bytes());
            elf[b + 40..b + 44].copy_from_slice(&sh_link.to_le_bytes());
            elf[b + 44..b + 48].copy_from_slice(&sh_info.to_le_bytes());
            elf[b + 48..b + 56].copy_from_slice(&sh_addralign.to_le_bytes());
            elf[b + 56..b + 64].copy_from_slice(&sh_entsize.to_le_bytes());
        };
        write_shdr(
            &mut elf,
            1,
            sh_dynsym_name,
            11, // SHT_DYNSYM
            0x2,
            dynsym_off as u64,
            dynsym_off as u64,
            dynsym.len() as u64,
            2,
            1,
            8,
            24,
        );
        write_shdr(
            &mut elf,
            2,
            sh_dynstr_name,
            3, // SHT_STRTAB
            0x2,
            dynstr_off as u64,
            dynstr_off as u64,
            dynstr.len() as u64,
            0,
            0,
            1,
            0,
        );
        write_shdr(
            &mut elf,
            3,
            sh_text_name,
            1, // SHT_PROGBITS
            0x6, // SHF_ALLOC | SHF_EXECINSTR
            text_vaddr,
            text_off as u64,
            text_bytes.len() as u64,
            0,
            0,
            16,
            0,
        );
        write_shdr(
            &mut elf,
            4,
            sh_dynamic_name,
            6, // SHT_DYNAMIC
            0x2,
            dynamic_off as u64,
            dynamic_off as u64,
            dyn_bytes.len() as u64,
            2,
            0,
            8,
            16,
        );
        write_shdr(
            &mut elf,
            5,
            sh_shstrtab_name,
            3, // SHT_STRTAB
            0,
            0,
            shstrtab_off as u64,
            shstrtab.len() as u64,
            0,
            0,
            1,
            0,
        );

        (elf, text_vaddr)
    }

    #[test]
    fn store_world_dynamic_symbol_mode_reextracts_and_checks_exact_interval() {
        let fn_bytes = [0x53u8, 0x48, 0x83, 0xec, 0x60, 0x48, 0x83, 0xc4, 0x60, 0x5b, 0xc3, 0x90];
        let (elf, vaddr) = build_valid_dynamic_symbol_elf("wire_echo_be", &fn_bytes);
        let elf_blake3 = blake3::hash(&elf).to_hex().to_string();
        let lv = parse_elf64_loader_view(&elf).expect("loader view for valid ET_DYN");
        let (store_dir, authority) = pin_test_sw_wire_echo("sw_dyn_12b", &fn_bytes);
        let lean_12b = render_store_world_pcc_lean_module(
            StoreWorldProgram::WireEchoBe,
            &fn_bytes,
            &fn_bytes,
            &[],
        )
        .expect("render 12b dynamic wire_echo_be lean statement");
        let stmt_12b = blake3_domain(PCC_STORE_WORLD_STMT_DOMAIN, lean_12b.as_bytes());

        let mk_dyn_receipt = || VerifyStoreWorldPccReceipt {
            schema: PCC_STORE_WORLD_RECEIPT_SCHEMA.to_string(),
            status: "verified".to_string(),
            verified: true,
            trust_model: "lean4.35+nanoda-8MB+leanchecker-paranoid".to_string(),
            program: "wire_echo_be".to_string(),
            fn_name: "wire_echo_be".to_string(),
            ssa_blake3: None,
            stmt_blake3: stmt_12b.clone(),
            semantics_blake3: PINNED_STORE_WORLD_SEMANTICS_BLAKE3.to_string(),
            elf_blake3: elf_blake3.clone(),
            extraction_mode: Some(StoreWorldExtractionMode::DynamicSymbol),
            caller_len: fn_bytes.len(),
            linked_text_len: fn_bytes.len(),
            frame_bytes: 96,
            static_stack_bound_bytes: 104,
            linked_text_blake3: hash_pcc_text_bytes(&fn_bytes),
            raw_linked_text_blake3: blake3::hash(&fn_bytes).to_hex().to_string(),
            verified_linked_text_hex: bytes_to_hex(&fn_bytes),
            vaddr_start: vaddr,
            vaddr_end: vaddr + fn_bytes.len() as u64,
            callees: Vec::new(),
            call_sites: Vec::new(),
            transitive_isa_required: Vec::new(),
            lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
            lean_ms: 42,
            axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
            inclusive_resource_verified: true,
            entry_pre_nonvacuous_verified: true,
            base_olean_pins: std::collections::BTreeMap::new(),
            authenticated_base_olean_pins: None,
            independent_kernel_recheck: Some(
                crate::pcc_store_world::StoreWorldIndependentKernelReport {
                    nanoda_passed: true,
                    nanoda_ms: 120,
                    nanoda_declarations_checked: 4100,
                    nanoda_stack_size_bytes: 8_388_608,
                    leanexport_ms: 30,
                    exported_bytes: 131072,
                    export_blake3: blake3::hash(b"sw-export-ndjson").to_hex().to_string(),
                    export_format_version: "3.1.0".to_string(),
                    axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
                    leanexport_sha256: PINNED_LEANEXPORT_435_SHA256.to_string(),
                    nanoda_sha256: PINNED_NANODA_435_SHA256.to_string(),
                    leanchecker_paranoid_passed: true,
                    leanchecker_paranoid_ms: 210,
                    leanchecker_paranoid_sha256: PINNED_LEANCHECKER_PARANOID_435_SHA256
                        .to_string(),
                    exported_theorem_roots: Vec::new(),
                },
            ),
            builtin_manifest_blake3: None,
            base_cert_blake3: None,
            release_receipt_blake3: None,
            release_receipt: None,
        };

        // 1a. Synthetic 12-byte DynamicSymbol fixture:
        //     - Positive EXTRACTION CONSISTENCY under non-strict mode (`require_independent_kernel=false`):
        //       symbol re-extraction succeeds, with `independent_kernel_verified=false` and
        //       `offline_receipt_consistency_only=true`.
        let rec = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            &serde_json::to_string(&mk_dyn_receipt()).unwrap(),
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect("12-byte DynamicSymbol fixture passes non-strict ELF symbol extraction consistency");
        assert_eq!(rec.fn_name, "wire_echo_be");
        assert_eq!(rec.vaddr_start, vaddr);
        assert_eq!(rec.vaddr_end, vaddr + fn_bytes.len() as u64);
        assert!(!rec.independent_kernel_verified);
        let rep = compute_coverage_report(&elf, vec![rec]).unwrap();
        assert!(!rep.provenance_verified);
        assert_eq!(
            rep.cert_evidence_kind,
            CertEvidenceKind::OfflineReceiptConsistencyOnly
        );
        assert!(rep.offline_receipt_consistency_only);

        // 1b. NEGATIVE CERTIFICATION under strict mode (`require_independent_kernel=true`):
        //     impossible 12-byte stub for built-in `wire_echo_be` MUST fail closed!
        let err_stub = extract_verified_record_from_receipt_json_with_options(
            &elf,
            &lv,
            &serde_json::to_string(&mk_dyn_receipt()).unwrap(),
            true,
        )
        .expect_err("12-byte synthetic DynamicSymbol wire_echo_be MUST fail strict provenance");
        assert_eq!(err_stub.code, "E_PCC_REPORT_BUILTIN_CODE_TOO_SHORT");

        // 2. Wrong symbol name rejects fail-closed with E_PCC_REPORT_SYMBOL_MISMATCH!
        let mut wrong_sym = mk_dyn_receipt();
        wrong_sym.fn_name = "other_missing_sym".to_string();
        let err_sym = extract_verified_record_from_receipt_json_with_options(
            &elf,
            &lv,
            &serde_json::to_string(&wrong_sym).unwrap(),
            true,
        )
        .expect_err("missing dynamic symbol must reject");
        assert_eq!(err_sym.code, "E_PCC_REPORT_SYMBOL_MISMATCH");

        // 3. Receipt claiming a shorter sub-slice of the symbol rejects with E_PCC_REPORT_SYMBOL_MISMATCH!
        let mut short_slice = mk_dyn_receipt();
        let sub = &fn_bytes[..8];
        short_slice.caller_len = sub.len();
        short_slice.linked_text_len = sub.len();
        short_slice.linked_text_blake3 = hash_pcc_text_bytes(sub);
        short_slice.raw_linked_text_blake3 = blake3::hash(sub).to_hex().to_string();
        short_slice.verified_linked_text_hex = bytes_to_hex(sub);
        short_slice.vaddr_end = vaddr + sub.len() as u64;
        let err_sub = extract_verified_record_from_receipt_json_with_options(
            &elf,
            &lv,
            &serde_json::to_string(&short_slice).unwrap(),
            true,
        )
        .expect_err("sub-slice disagreeing with dynamic symbol size must reject");
        assert_eq!(err_sub.code, "E_PCC_REPORT_SYMBOL_MISMATCH");

        // 4. Consumer policy `RequireStaticPvhVaddr` rejects DynamicSymbol with E_PCC_REPORT_POLICY_MISMATCH!
        let err_pol = extract_verified_record_from_receipt_json_with_policy(
            &elf,
            &lv,
            &serde_json::to_string(&mk_dyn_receipt()).unwrap(),
            true,
            StoreWorldCoveragePolicy::RequireStaticPvhVaddr,
        )
        .expect_err("RequireStaticPvhVaddr must reject DynamicSymbol receipt");
        assert_eq!(err_pol.code, "E_PCC_REPORT_POLICY_MISMATCH");
        let _ = fs::remove_dir_all(&store_dir);
    }

    #[test]
    fn store_world_static_extraction_rejects_oversized_262145_byte_interval() {
        let oversized_len = MAX_STATIC_STORE_WORLD_BYTES + 1;
        assert_eq!(oversized_len, 262_145);
        let exec = vec![0x90u8; oversized_len];
        let mut elf = make_standard_exec_elf(&exec);
        elf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
        let elf_blake3 = blake3::hash(&elf).to_hex().to_string();
        let lv = parse_elf64_loader_view(&elf).expect("loader view for oversized PVH ELF");

        let receipt = VerifyStoreWorldPccReceipt {
            schema: PCC_STORE_WORLD_RECEIPT_SCHEMA.to_string(),
            status: "verified".to_string(),
            verified: true,
            trust_model: "lean4.35+nanoda-8MB+leanchecker-paranoid".to_string(),
            program: "ssa:oversized_probe".to_string(),
            fn_name: "oversized_probe".to_string(),
            ssa_blake3: Some(blake3::hash(b"ssa:oversized_probe").to_hex().to_string()),
            stmt_blake3: blake3::hash(b"oversized_probe:stmt").to_hex().to_string(),
            semantics_blake3: PINNED_STORE_WORLD_SEMANTICS_BLAKE3.to_string(),
            elf_blake3,
            extraction_mode: Some(StoreWorldExtractionMode::StaticPvhVaddr),
            caller_len: oversized_len,
            linked_text_len: oversized_len,
            frame_bytes: 96,
            static_stack_bound_bytes: 104,
            linked_text_blake3: hash_pcc_text_bytes(&exec),
            raw_linked_text_blake3: blake3::hash(&exec).to_hex().to_string(),
            verified_linked_text_hex: bytes_to_hex(&exec),
            vaddr_start: 0x1000,
            vaddr_end: 0x1000 + oversized_len as u64,
            callees: Vec::new(),
            call_sites: Vec::new(),
            transitive_isa_required: Vec::new(),
            lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
            lean_ms: 42,
            axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
            inclusive_resource_verified: true,
            entry_pre_nonvacuous_verified: true,
            base_olean_pins: std::collections::BTreeMap::new(),
            authenticated_base_olean_pins: None,
            independent_kernel_recheck: Some(
                crate::pcc_store_world::StoreWorldIndependentKernelReport {
                    nanoda_passed: true,
                    nanoda_ms: 120,
                    nanoda_declarations_checked: 4100,
                    nanoda_stack_size_bytes: 8_388_608,
                    leanexport_ms: 30,
                    exported_bytes: 131072,
                    export_blake3: blake3::hash(b"sw-oversized-export").to_hex().to_string(),
                    export_format_version: "3.1.0".to_string(),
                    axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
                    leanexport_sha256: PINNED_LEANEXPORT_435_SHA256.to_string(),
                    nanoda_sha256: PINNED_NANODA_435_SHA256.to_string(),
                    leanchecker_paranoid_passed: true,
                    leanchecker_paranoid_ms: 210,
                    leanchecker_paranoid_sha256: PINNED_LEANCHECKER_PARANOID_435_SHA256
                        .to_string(),
                    exported_theorem_roots: Vec::new(),
                },
            ),
            builtin_manifest_blake3: None,
            base_cert_blake3: None,
            release_receipt_blake3: None,
            release_receipt: None,
        };
        let raw = serde_json::to_string(&receipt).unwrap();

        for strict in [false, true] {
            let err = extract_verified_record_from_receipt_json_with_policy(
                &elf,
                &lv,
                &raw,
                strict,
                StoreWorldCoveragePolicy::RequireStaticPvhVaddr,
            )
            .expect_err("262_145 B static StoreWorld interval MUST fail closed");
            assert_eq!(err.code, "E_PCC_REPORT_STATIC_LEN_EXCEEDED");
        }
    }

    #[test]
    fn committed_hw56_and_nssa2b_coverage_reports_remain_compatible() {
        let receipts_dir = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../verification/gpu-lower/receipts");

        // 1. Committed legacy hw56 v1 coverage report still deserializes cleanly with honest
        //    defaults, is rejected fail-closed as legacy v1 by the v2 coverage gate (R27 P1-C),
        //    and passes the gate once upgraded to v2 with explicit `verified_code_ranges`.
        let hw56_raw =
            fs::read_to_string(receipts_dir.join("hw56-6kernel-virtio-unikernel-receipt.json"))
                .expect("read hw56 receipt");
        let hw56_json: serde_json::Value = serde_json::from_str(&hw56_raw).unwrap();
        let legacy_baseline: CoverageReport = serde_json::from_value(
            hw56_json["monotonic_coverage_gate"]["baseline_4kernel_loader_view_report"].clone(),
        )
        .expect("deserialize committed hw56 baseline CoverageReport");
        assert_eq!(legacy_baseline.schema, "noble-pcc-coverage-report/v1");
        assert!(legacy_baseline.offline_receipt_consistency_only);
        assert_eq!(
            legacy_baseline.cert_evidence_kind,
            CertEvidenceKind::OfflineReceiptConsistencyOnly
        );
        assert!(legacy_baseline.provenance_verified);
        let gate_opts = CoverageGateOptions {
            require_verified_slots: Some(4),
            min_verified_exec_bytes: Some(587),
            require_provenance: true,
        };
        let err_legacy =
            check_coverage_gate_with_options(&legacy_baseline, &legacy_baseline, &gate_opts)
                .expect_err("legacy v1 committed hw56 report must fail closed under v2 gate");
        assert_eq!(err_legacy.error.code, "E_PCC_COVERAGE_SCHEMA_UNSUPPORTED");

        let mut migrated_v2 = legacy_baseline;
        migrated_v2.schema = PCC_COVERAGE_REPORT_SCHEMA.to_string();
        for f in &mut migrated_v2.verified_functions {
            f.verified_code_ranges = vec![VaddrRange {
                vaddr_start: f.vaddr_start,
                vaddr_end: f.vaddr_end,
            }];
        }
        let gate = check_coverage_gate_with_options(&migrated_v2, &migrated_v2, &gate_opts)
            .expect("migrated v2 hw56 baseline passes gate against itself");
        assert!(gate.passed);

        // 2. Committed nssa2b-7kernel-unikernel coverage report & StoreWorld SSA receipt schema parse cleanly.
        let nssa2b_raw =
            fs::read_to_string(receipts_dir.join("nssa2b-7kernel-unikernel-receipt.json"))
                .expect("read nssa2b receipt");
        let nssa2b_json: serde_json::Value = serde_json::from_str(&nssa2b_raw).unwrap();
        let sw_receipt: VerifyStoreWorldPccReceipt = serde_json::from_value(
            nssa2b_json["slot6_resp_cmd_router_pcc"]["cloud_hypervisor"]["receipt"].clone(),
        )
        .expect("deserialize committed nssa2b resp_cmd_router StoreWorld receipt");
        assert_eq!(sw_receipt.program, "ssa:resp_cmd_router");
        assert!(sw_receipt.ssa_blake3.is_some());
        assert_eq!(sw_receipt.linked_text_len, 3984);
        assert!(sw_receipt.linked_text_len <= MAX_STATIC_STORE_WORLD_BYTES);
    }

    #[test]
    fn pinned_hw56_leaf_semantics_digests_match_head() {
        let proof_dir = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../verification/gpu-lower/proofs");
        let resp_sem = crate::pcc_mem::compute_mem_semantics_blake3_for_mode(
            &proof_dir,
            crate::pcc_mem::ProofMode::RespIndexAvx512,
        )
        .expect("compute resp-index-avx512 semantics");
        assert_eq!(resp_sem, PINNED_RESP_INDEX_AVX512_SEMANTICS_BLAKE3);
        for &leaf in crate::pcc_leaf::LeafKernel::ALL {
            let closure = crate::pcc_leaf::compute_leaf_semantics_blake3(&proof_dir, leaf)
                .expect("compute leaf transitive closure");
            assert!(
                is_pinned_leaf_semantics(leaf.canonical_name(), &closure),
                "leaf transitive closure pin mismatch for `{}`",
                leaf.canonical_name()
            );
        }
    }

    #[test]
    fn coverage_gate_rejects_zero_verified_bytes_and_enforces_slot_and_byte_floors() {
        let exec_big = vec![0x90u8; 100];
        let elf_big = make_standard_exec_elf(&exec_big);
        let rec_base = VerifiedFunctionRecord {
            fn_name: "slot0".to_string(),
            vaddr_start: 0x1000,
            vaddr_end: 0x1040, // 64 verified, 36 unverified
            verified_code_ranges: vec![VaddrRange {
                vaddr_start: 0x1000,
                vaddr_end: 0x1040,
            }],
            code_blake3: blake3::hash(&exec_big[0..64]).to_hex().to_string(),
            ssa_blake3: blake3::hash(b"ssa:slot0").to_hex().to_string(),
            contract_hash: blake3::hash(b"contract:slot0").to_hex().to_string(),
            stack_bound: Some(16),
            step_bound: None,
            caller_step_bound: None,
            bounded_step_bound: None,
            proof_scope: None,
            callee_hashes: Vec::new(),
            independent_kernel_verified: true,
        };
        let baseline = compute_coverage_report(&elf_big, vec![rec_base.clone()]).unwrap();
        assert_eq!(baseline.verified_exec_bytes, 64);
        assert_eq!(baseline.unverified_text_bytes, 36);
        assert!(baseline.provenance_verified);

        // Attacker shrinks binary to 20 bytes AND omits all receipts (0 verified, 20 unverified <= 36!).
        let exec_small = vec![0x90u8; 20];
        let elf_small = make_standard_exec_elf(&exec_small);
        let current_zero = compute_coverage_report(&elf_small, Vec::new()).unwrap();
        assert_eq!(current_zero.verified_exec_bytes, 0);
        assert_eq!(current_zero.unverified_text_bytes, 20);
        assert!(!current_zero.provenance_verified);

        // Default gate MUST reject dropping to 0 verified_exec_bytes!
        let err_zero = check_coverage_gate(&current_zero, &baseline)
            .expect_err("dropping from 64 verified bytes to 0 MUST NOT silently pass gate");
        assert_eq!(err_zero.error.code, "E_PCC_ZERO_VERIFIED_BYTES_REGRESSION");

        // Explicit require_verified_slots floor rejects fail-closed!
        let err_slots = check_coverage_gate_with_options(
            &baseline,
            &baseline,
            &CoverageGateOptions {
                require_verified_slots: Some(2),
                min_verified_exec_bytes: None,
                require_provenance: false,
            },
        )
        .expect_err("fewer verified slots than floor must reject");
        assert_eq!(err_slots.error.code, "E_PCC_VERIFIED_SLOTS_BELOW_MIN");

        // Duplicate receipts for the SAME range MUST NOT satisfy require_verified_slots=2!
        let dup_rec = VerifiedFunctionRecord {
            fn_name: "slot0_dup".to_string(),
            ..rec_base.clone()
        };
        let dup_report = compute_coverage_report(&elf_big, vec![rec_base.clone(), dup_rec]).unwrap();
        assert_eq!(dup_report.verified_functions.len(), 2);
        assert_eq!(dup_report.merged_verified_ranges.len(), 1);
        let err_dup_slots = check_coverage_gate_with_options(
            &dup_report,
            &baseline,
            &CoverageGateOptions {
                require_verified_slots: Some(2),
                min_verified_exec_bytes: None,
                require_provenance: false,
            },
        )
        .expect_err("duplicate receipts for same range must NOT inflate verified slot count");
        assert_eq!(err_dup_slots.error.code, "E_PCC_VERIFIED_SLOTS_BELOW_MIN");

        // require_provenance rejects provenance_verified == false fail-closed!
        let unverified_prov_rec = VerifiedFunctionRecord {
            independent_kernel_verified: false,
            ..rec_base
        };
        let unprov_report =
            compute_coverage_report(&elf_big, vec![unverified_prov_rec]).unwrap();
        assert!(!unprov_report.provenance_verified);
        let err_prov = check_coverage_gate_with_options(
            &unprov_report,
            &baseline,
            &CoverageGateOptions {
                require_verified_slots: Some(1),
                min_verified_exec_bytes: Some(64),
                require_provenance: true,
            },
        )
        .expect_err("unprovenanced report must reject under --require-provenance");
        assert_eq!(err_prov.error.code, "E_PCC_PROVENANCE_REQUIRED");

        // Explicit min_verified_exec_bytes floor rejects fail-closed!
        let err_bytes = check_coverage_gate_with_options(
            &baseline,
            &baseline,
            &CoverageGateOptions {
                require_verified_slots: Some(1),
                min_verified_exec_bytes: Some(128),
                require_provenance: false,
            },
        )
        .expect_err("fewer verified bytes than floor must reject");
        assert_eq!(err_bytes.error.code, "E_PCC_VERIFIED_BYTES_BELOW_MIN");

        // Meeting all floors including require_provenance passes cleanly!
        let ok = check_coverage_gate_with_options(
            &baseline,
            &baseline,
            &CoverageGateOptions {
                require_verified_slots: Some(1),
                min_verified_exec_bytes: Some(64),
                require_provenance: true,
            },
        )
        .expect("meeting slot, byte, and provenance floors passes");
        assert!(ok.passed);
    }

    #[test]
    fn native_mem_leaf_and_elf_receipts_round_trip_and_enforce_strict_8mib_stack() {
        let mut exec = vec![0x90u8; 160];
        let fn_bytes = [0x48u8, 0x89, 0xf8, 0xc3, 0x90, 0x90, 0x90, 0x90];
        exec[16..24].copy_from_slice(&fn_bytes);
        // Exact real 47-byte proved `X86_64Fnv1aSem.fnv1aHashU8Bytes` at [0x1020, 0x104f)
        let fnv1a_bytes: [u8; 47] = [
            0x48, 0xB8, 0x25, 0x23, 0x22, 0x84, 0xE4, 0x9C, 0xF2, 0xCB, // movabs rax, 0xcbf29ce484222325
            0x48, 0x85, 0xF6, // test rsi, rsi
            0x7E, 0x1F, // jle +31
            0x49, 0xB8, 0xB3, 0x01, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, // movabs r8, 0x100000001b3
            0x31, 0xC9, // xor ecx, ecx
            0x0F, 0xB6, 0x14, 0x0F, // movzx edx, byte ptr [rdi + rcx]
            0x48, 0x31, 0xD0, // xor rax, rdx
            0x49, 0x0F, 0xAF, 0xC0, // imul rax, r8
            0x48, 0xFF, 0xC1, // inc rcx
            0x48, 0x39, 0xF1, // cmp rcx, rsi
            0x72, 0xED, // jb -19
            0xC3, // ret
        ];
        exec[32..79].copy_from_slice(&fnv1a_bytes);
        let mut elf = make_standard_exec_elf(&exec);
        elf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
        let lv = parse_elf64_loader_view(&elf).expect("loader view");
        let elf_blake3 = blake3::hash(&elf).to_hex().to_string();
        let dom_hash = hash_pcc_text_bytes(&fn_bytes);
        let fnv1a_dom_hash = hash_pcc_text_bytes(&fnv1a_bytes);

        // (a) Native VerifyMemPccReceipt (status="verified", nanoda_stack_size_bytes=8_388_608)
        //     anchored against a real hash-pinned `PinnedMemProofManifest` (`R32 P1-B` / `R33 P1-3`)!
        let mem_ssa_src = test_mem_ssa_looping("resp_index_lf_avx512");
        let mem_export_b3 = blake3::hash(b"mem:export").to_hex().to_string();
        let (mem_entry, mem_ssa_b3, mem_stmt_b3) = build_test_pinned_mem_entry(TestMemEntrySpec {
            fn_name: "resp_index_lf_avx512",
            ssa_source: &mem_ssa_src,
            proof_mode: crate::pcc_mem::ProofMode::RespIndexAvx512,
            bytes: &fn_bytes,
            bounded_lengths: &[],
            max_unroll: 0,
            fuel: 0,
            semantics_blake3: PINNED_RESP_INDEX_AVX512_SEMANTICS_BLAKE3,
            independent_kernel_verified: true,
            export_blake3: Some(&mem_export_b3),
        });
        let (mem_manifest_dir, pinned_mem_manifest) =
            pin_test_mem_manifest("native_mem_roundtrip", vec![mem_entry]);
        let scalar_ssa_src = "fn id_scalar(%x: i64) -> i64 {\n  ret %x\n}\n";
        let (scalar_entry, scalar_ssa_b3, scalar_cache_key) = build_test_pinned_scalar_entry(
            "id_scalar",
            scalar_ssa_src,
            &fn_bytes,
            crate::pcc_elf::PINNED_SCALAR_SEMANTICS_BLAKE3,
            "Lean 4.35.0",
        );
        let (scalar_store_dir, pinned_scalar_manifest) =
            pin_test_scalar_manifest("native_elf_roundtrip", vec![scalar_entry]);
        let authority = PinnedLayoutAuthority::builtins_only()
            .with_mem_manifest(Some(pinned_mem_manifest))
            .with_scalar_manifest(Some(pinned_scalar_manifest));

        let mk_mem_receipt = |stack_bytes: u64| VerifyMemPccReceipt {
            status: "verified".to_string(),
            verified: true,
            schema: PCC_MEM_PROOF_SCHEMA_V3.to_string(),
            proof_mode: crate::pcc_mem::ProofMode::RespIndexAvx512,
            proof_scope: crate::refinement_store::ProofScope::Unbounded {
                max_admissible_len: crate::refinement_store::DEFAULT_UNBOUNDED_MAX_ADMISSIBLE_LEN,
            },
            max_admissible_len_str: None,
            error_code: None,
            error: None,
            fn_name: "resp_index_lf_avx512".to_string(),
            elf_path: "test.so".to_string(),
            text_section: ".text".to_string(),
            text_file_offset: 0x1010,
            text_size_bytes: fn_bytes.len(),
            text_bytes_hex: bytes_to_hex(&fn_bytes),
            verified_text_bytes_hex: bytes_to_hex(&fn_bytes),
            text_blake3: dom_hash.clone(),
            ssa_blake3: mem_ssa_b3.clone(),
            semantics_blake3: PINNED_RESP_INDEX_AVX512_SEMANTICS_BLAKE3.to_string(),
            proof_cache_key: blake3::hash(b"mem:cache").to_hex().to_string(),
            assurance_tier: "Tier A".to_string(),
            bounded_lengths: Vec::new(),
            max_unroll: 0,
            fuel: 0,
            symbolic_step_bound: Some("600 + 10*n".to_string()),
            writable_buf_params: Vec::new(),
            frame_condition_proved: true,
            requires_avx2_popcnt: true,
            requires_avx512bw: true,
            lean_version: "Lean 4.35.0".to_string(),
            lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
            libleanshared_sha256: String::new(),
            libinit_shared_sha256: String::new(),
            nix_store_anchored: true,
            source_closure_anchored: true,
            olean_manifest_pinned: true,
            olean_module_blake3: std::collections::BTreeMap::new(),
            lean_ms: 100,
            axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
            standard_axioms_count: 2,
            consumer_native_axioms_count: 0,
            library_native_axioms_count: 0,
            total_axioms_count: 2,
            audit_nonce: "deadbeef".to_string(),
            stmt_blake3: mem_stmt_b3.clone(),
            olean_cache_mode: "authenticated".to_string(),
            independent_kernel_recheck: Some(crate::pcc_mem::IndependentKernelRecheckReport {
                nanoda_passed: true,
                nanoda_ms: 50,
                nanoda_declarations_checked: 2000,
                nanoda_stack_size_bytes: stack_bytes,
                leanchecker_paranoid_passed: true,
                leanchecker_paranoid_ms: 70,
                leanexport_ms: 20,
                exported_bytes: 32768,
                export_blake3: blake3::hash(b"mem:export").to_hex().to_string(),
                export_format_version: "3.1.0".to_string(),
                axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
                leanexport_sha256: PINNED_LEANEXPORT_435_SHA256.to_string(),
                nanoda_sha256: PINNED_NANODA_435_SHA256.to_string(),
                leanchecker_paranoid_sha256: PINNED_LEANCHECKER_PARANOID_435_SHA256.to_string(),
            }),
            tcb_disclosure: crate::pcc_elf::build_mem_tcb_disclosure(
                "Lean 4.35.0",
                PINNED_LEAN_435_BINARY_SHA256,
                "",
                "",
                true,
                true,
                true,
                false,
                true,
                false,
                true,
                true,
            ),
            trust_model: "lean4.35+nanoda-8MB+leanchecker-paranoid".to_string(),
        };

        // Unpinned VerifyMemPccReceipt (`builtins_only`) MUST fail closed with `E_PCC_REPORT_UNPINNED_MEM_PROOF`!
        let mem_unpinned = extract_verified_record_from_receipt_json_with_options(
            &elf,
            &lv,
            &serde_json::to_string(&mk_mem_receipt(REQUIRED_NANODA_STACK_BYTES)).unwrap(),
            true,
        )
        .expect_err("unpinned VerifyMemPccReceipt must fail closed");
        assert_eq!(mem_unpinned.code, "E_PCC_REPORT_UNPINNED_MEM_PROOF");

        let mem_rec = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            &serde_json::to_string(&mk_mem_receipt(REQUIRED_NANODA_STACK_BYTES)).unwrap(),
            true,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect("native VerifyMemPccReceipt must round-trip in strict mode with pinned manifest");
        assert!(mem_rec.independent_kernel_verified);
        let mem_cov = compute_coverage_report(&elf, vec![mem_rec]).unwrap();
        assert!(mem_cov.provenance_verified);
        assert_eq!(mem_cov.verified_exec_bytes, 8);

        // Wrong stack limit (256 MiB) in VerifyMemPccReceipt MUST fail with E_PCC_NANODA_STACK_LIMIT_MISMATCH!
        let mem_bad_stack = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            &serde_json::to_string(&mk_mem_receipt(268_435_456)).unwrap(),
            true,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect_err("256 MiB stack limit must fail closed in strict mode");
        assert_eq!(mem_bad_stack.code, "E_PCC_NANODA_STACK_LIMIT_MISMATCH");

        // (b) Native VerifyLeafPccReceipt (status="verified", genuine 47-byte fnv1a_hash_u8 with
        //     authentic recomputed elf_blake3, ssa_blake3, stmt_blake3, nanoda_stack_size_bytes=8_388_608)
        let mk_leaf_receipt = |stack_bytes: u64, sem: &str| {
            let expected_ssa = compute_leaf_ssa_blake3(LeafKernel::Fnv1aHashU8, sem);
            let expected_stmt = compute_leaf_stmt_blake3(&render_leaf_verification_lean(
                LeafKernel::Fnv1aHashU8,
                &fnv1a_bytes,
            ));
            VerifyLeafPccReceipt {
                schema: PCC_LEAF_RECEIPT_SCHEMA.to_string(),
                status: "verified".to_string(),
                verified: true,
                trust_model: "lean4.35+nanoda-8MB+leanchecker-paranoid".to_string(),
                leaf_name: "fnv1a_hash_u8".to_string(),
                fn_name: "fnv1a_hash_u8".to_string(),
                elf_path: "unikernel.elf".to_string(),
                elf_blake3: elf_blake3.clone(),
                extraction_mode: Some(LEAF_EXTRACTION_MODE_STATIC_PVH_VADDR.to_string()),
                vaddr_start: 0x1020,
                vaddr_end: 0x1020 + 47,
                text_size_bytes: fnv1a_bytes.len(),
                text_bytes_hex: bytes_to_hex(&fnv1a_bytes),
                text_blake3: fnv1a_dom_hash.clone(),
                ssa_blake3: expected_ssa,
                stmt_blake3: expected_stmt,
                semantics_blake3: sem.to_string(),
                lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
                lean_ms: 42,
                axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
                static_stack_bound_bytes: 0,
                base_olean_pins: std::collections::BTreeMap::new(),
                authenticated_base_olean_pins: None,
                independent_kernel_recheck: Some(crate::pcc_leaf::LeafIndependentKernelReport {
                    nanoda_passed: true,
                    nanoda_ms: 88,
                    nanoda_declarations_checked: 1500,
                    nanoda_stack_size_bytes: stack_bytes,
                    leanchecker_paranoid_passed: true,
                    leanchecker_paranoid_ms: 95,
                    leanchecker_paranoid_sha256: PINNED_LEANCHECKER_PARANOID_435_SHA256.to_string(),
                    leanexport_ms: 12,
                    exported_bytes: 40960,
                    export_blake3: blake3::hash(b"leaf:export").to_hex().to_string(),
                    export_format_version: "3.1.0".to_string(),
                    axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
                    leanexport_sha256: PINNED_LEANEXPORT_435_SHA256.to_string(),
                    nanoda_sha256: PINNED_NANODA_435_SHA256.to_string(),
                }),
                leaf_manifest_blake3: None,
                release_receipt_blake3: None,
                release_receipt: None,
            }
        };

        let fnv_leaf_stmt = compute_leaf_stmt_blake3(&render_leaf_verification_lean(
            LeafKernel::Fnv1aHashU8,
            &fnv1a_bytes,
        ));
        let (leaf_manifest_dir, pinned_leaf_manifest) = pin_test_leaf_manifest(
            "native_leaf_roundtrip",
            vec![PinnedLeafProvenanceEntry {
                leaf_name: LeafKernel::Fnv1aHashU8.canonical_name().to_string(),
                stmt_blake3: fnv_leaf_stmt,
                semantics_blake3: crate::pcc_leaf::PINNED_LEAF_CLOSURE_FNV1A_HASH_U8.to_string(),
                independent_kernel_verified: true,
                export_blake3: Some(blake3::hash(b"leaf:export").to_hex().to_string()),
            }],
        );
        let leaf_authority = PinnedLayoutAuthority::builtins_only()
            .with_leaf_manifest(Some(pinned_leaf_manifest));

        let leaf_rec = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            &serde_json::to_string(&mk_leaf_receipt(
                REQUIRED_NANODA_STACK_BYTES,
                crate::pcc_leaf::PINNED_LEAF_CLOSURE_FNV1A_HASH_U8,
            ))
            .unwrap(),
            true,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &leaf_authority,
        )
        .expect("native VerifyLeafPccReceipt must round-trip in strict mode");
        assert!(leaf_rec.independent_kernel_verified);
        let leaf_cov = compute_coverage_report(&elf, vec![leaf_rec]).unwrap();
        assert!(leaf_cov.provenance_verified);
        assert_eq!(leaf_cov.verified_exec_bytes, 47);
        let _ = fs::remove_dir_all(&leaf_manifest_dir);

        // Negative control: 8-byte `fnv1a_hash_u8` receipt MUST fail closed with E_PCC_UNVERIFIED_RECEIPT!
        let mut short_leaf = mk_leaf_receipt(
            REQUIRED_NANODA_STACK_BYTES,
            crate::pcc_leaf::PINNED_LEAF_CLOSURE_FNV1A_HASH_U8,
        );
        short_leaf.vaddr_start = 0x1010;
        short_leaf.vaddr_end = 0x1018;
        short_leaf.text_size_bytes = fn_bytes.len();
        short_leaf.text_bytes_hex = bytes_to_hex(&fn_bytes);
        short_leaf.text_blake3 = dom_hash.clone();
        short_leaf.stmt_blake3 = compute_leaf_stmt_blake3(&render_leaf_verification_lean(
            LeafKernel::Fnv1aHashU8,
            &fn_bytes,
        ));
        let err_short = extract_verified_record_from_receipt_json_with_options(
            &elf,
            &lv,
            &serde_json::to_string(&short_leaf).unwrap(),
            true,
        )
        .expect_err("8-byte fnv1a_hash_u8 leaf receipt must fail closed");
        assert_eq!(err_short.code, "E_PCC_UNVERIFIED_RECEIPT");

        // Negative control: mismatched elf_blake3 MUST fail closed with E_PCC_RECEIPT_ELF_MISMATCH!
        let mut bad_elf_hash = mk_leaf_receipt(
            REQUIRED_NANODA_STACK_BYTES,
            crate::pcc_leaf::PINNED_LEAF_CLOSURE_FNV1A_HASH_U8,
        );
        bad_elf_hash.elf_blake3 = blake3::hash(b"different-elf").to_hex().to_string();
        let err_elf_hash = extract_verified_record_from_receipt_json_with_options(
            &elf,
            &lv,
            &serde_json::to_string(&bad_elf_hash).unwrap(),
            true,
        )
        .expect_err("mismatched elf_blake3 in leaf receipt must fail closed");
        assert_eq!(err_elf_hash.code, "E_PCC_RECEIPT_ELF_MISMATCH");

        // Negative control: forged ssa_blake3 / stmt_blake3 MUST fail closed with E_PCC_UNVERIFIED_RECEIPT!
        let mut bad_ssa = mk_leaf_receipt(
            REQUIRED_NANODA_STACK_BYTES,
            crate::pcc_leaf::PINNED_LEAF_CLOSURE_FNV1A_HASH_U8,
        );
        bad_ssa.ssa_blake3 = blake3::hash(b"forged:leaf:ssa").to_hex().to_string();
        assert_eq!(
            extract_verified_record_from_receipt_json_with_options(
                &elf,
                &lv,
                &serde_json::to_string(&bad_ssa).unwrap(),
                true,
            )
            .unwrap_err()
            .code,
            "E_PCC_UNVERIFIED_RECEIPT"
        );

        let mut bad_stmt = mk_leaf_receipt(
            REQUIRED_NANODA_STACK_BYTES,
            crate::pcc_leaf::PINNED_LEAF_CLOSURE_FNV1A_HASH_U8,
        );
        bad_stmt.stmt_blake3 = blake3::hash(b"forged:leaf:stmt").to_hex().to_string();
        assert_eq!(
            extract_verified_record_from_receipt_json_with_options(
                &elf,
                &lv,
                &serde_json::to_string(&bad_stmt).unwrap(),
                true,
            )
            .unwrap_err()
            .code,
            "E_PCC_UNVERIFIED_RECEIPT"
        );

        // Wrong nanoda_stack_size_bytes (256 MiB or 0) MUST fail with E_PCC_NANODA_STACK_LIMIT_MISMATCH!
        for bad_stack in [268_435_456u64, 0u64] {
            let err_stack = extract_verified_record_from_receipt_json_with_options(
                &elf,
                &lv,
                &serde_json::to_string(&mk_leaf_receipt(
                    bad_stack,
                    crate::pcc_leaf::PINNED_LEAF_CLOSURE_FNV1A_HASH_U8,
                ))
                .unwrap(),
                true,
            )
            .expect_err("non-8MiB nanoda stack limit must fail closed");
            assert_eq!(err_stack.code, "E_PCC_NANODA_STACK_LIMIT_MISMATCH");
        }

        // Cross-leaf semantics hash MUST fail closed with E_PCC_UNPINNED_SEMANTICS_RECEIPT!
        let err_cross = extract_verified_record_from_receipt_json_with_options(
            &elf,
            &lv,
            &serde_json::to_string(&mk_leaf_receipt(
                REQUIRED_NANODA_STACK_BYTES,
                crate::pcc_leaf::PINNED_LEAF_CLOSURE_RFC1071_CKSUM_U8,
            ))
            .unwrap(),
            true,
        )
        .expect_err("cross-leaf semantics hash must fail closed");
        assert_eq!(err_cross.code, "E_PCC_UNPINNED_SEMANTICS_RECEIPT");

        // Fable F9: strict `--require-independent-kernel` MUST require exact
        // `trust_model == "lean4.35+nanoda-8MB+leanchecker-paranoid"` AND pinned Lean SHA-256,
        // rejecting `"lean4.35-only"`, `"custom-model"`, and `"unpinned-dev"` even when
        // `independent_kernel_recheck` is fully populated!
        for bad_trust_model in ["lean4.35-only", "custom-model", "unpinned-dev"] {
            let mut bad_tm = mk_leaf_receipt(
                REQUIRED_NANODA_STACK_BYTES,
                crate::pcc_leaf::PINNED_LEAF_CLOSURE_FNV1A_HASH_U8,
            );
            bad_tm.trust_model = bad_trust_model.to_string();
            let err_tm = extract_verified_record_from_receipt_json_with_options(
                &elf,
                &lv,
                &serde_json::to_string(&bad_tm).unwrap(),
                true,
            )
            .expect_err("non-pinned trust_model must fail closed in strict mode");
            assert_eq!(
                err_tm.code, "E_PCC_INDEPENDENT_KERNEL_REQUIRED",
                "expected E_PCC_INDEPENDENT_KERNEL_REQUIRED for trust_model={bad_trust_model}"
            );
        }
        let mut bad_lean_sha = mk_leaf_receipt(
            REQUIRED_NANODA_STACK_BYTES,
            crate::pcc_leaf::PINNED_LEAF_CLOSURE_FNV1A_HASH_U8,
        );
        bad_lean_sha.lean_binary_sha256 = blake3::hash(b"custom-lean-sha").to_hex().to_string();
        let err_lean_sha = extract_verified_record_from_receipt_json_with_options(
            &elf,
            &lv,
            &serde_json::to_string(&bad_lean_sha).unwrap(),
            true,
        )
        .expect_err("unpinned lean_binary_sha256 in leaf receipt must fail closed in strict mode");
        assert_eq!(err_lean_sha.code, "E_PCC_UNPINNED_TOOL_RECEIPT");

        // (c) Native VerifyElfPccReceipt (status="verified") requires a dedicated hash-pinned
        //     `PinnedScalarElfProofManifest` (`E_PCC_REPORT_UNPINNED_SCALAR_PROOF` when unpinned)
        //     and round-trips cleanly in non-strict mode when anchored (`R33 P1-1`).
        let elf_receipt = VerifyElfPccReceipt {
            status: "verified".to_string(),
            verified: true,
            schema: PCC_PROOF_SCHEMA.to_string(),
            error_code: None,
            error: None,
            fn_name: "id_scalar".to_string(),
            elf_path: "scalar.so".to_string(),
            text_section: ".text".to_string(),
            text_file_offset: 0x1010,
            text_size_bytes: fn_bytes.len(),
            verified_text_bytes_hex: bytes_to_hex(&fn_bytes),
            text_bytes_hex: bytes_to_hex(&fn_bytes),
            text_blake3: dom_hash,
            ssa_blake3: scalar_ssa_b3,
            semantics_blake3: crate::pcc_elf::PINNED_SCALAR_SEMANTICS_BLAKE3.to_string(),
            proof_cache_key: scalar_cache_key,
            assurance_tier: "Tier A".to_string(),
            lean_version: "Lean 4.35.0".to_string(),
            lean_ms: 12,
            axioms: vec!["propext".to_string()],
            base_oleans_authenticated: true,
            trust_model: "data_only_v2_loader_view_consumer_reconstructed_lean_kernel".to_string(),
        };
        let elf_json = serde_json::to_string(&elf_receipt).unwrap();
        let err_elf_unpinned =
            extract_verified_record_from_receipt_json_with_options(&elf, &lv, &elf_json, false)
                .expect_err("unpinned scalar VerifyElfPccReceipt must fail closed");
        assert_eq!(err_elf_unpinned.code, "E_PCC_REPORT_UNPINNED_SCALAR_PROOF");

        let elf_rec = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            &elf_json,
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect("native VerifyElfPccReceipt must round-trip in non-strict mode when pinned");
        assert!(!elf_rec.independent_kernel_verified);
        assert_eq!(elf_rec.vaddr_start, 0x1010);
        assert_eq!(elf_rec.vaddr_end, 0x1018);
        assert_eq!(
            elf_rec.stack_bound, None,
            "scalar VerifyElfPccReceipt does not prove 0 peak stack (balanced RSP != 0 pushes)"
        );
        assert_eq!(elf_rec.step_bound, None);
        assert_eq!(elf_rec.bounded_step_bound, None);

        let err_elf_strict = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            &elf_json,
            true,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect_err("scalar VerifyElfPccReceipt lacks independent_kernel_recheck");
        assert_eq!(err_elf_strict.code, "E_PCC_INDEPENDENT_KERNEL_REQUIRED");
        let _ = fs::remove_dir_all(&mem_manifest_dir);
        let _ = fs::remove_dir_all(&scalar_store_dir);
    }

    #[test]
    fn coverage_gate_recomputes_canonical_union_and_provenance_verified_invariants() {
        let exec = vec![0x90u8; 128];
        let elf = make_standard_exec_elf(&exec);
        let rec_a = VerifiedFunctionRecord {
            fn_name: "slot_a".to_string(),
            vaddr_start: 0x1000,
            vaddr_end: 0x1020,
            verified_code_ranges: vec![VaddrRange {
                vaddr_start: 0x1000,
                vaddr_end: 0x1020,
            }],
            code_blake3: blake3::hash(&exec[0..32]).to_hex().to_string(),
            ssa_blake3: blake3::hash(b"ssa:slot_a").to_hex().to_string(),
            contract_hash: blake3::hash(b"contract:slot_a").to_hex().to_string(),
            stack_bound: Some(0),
            step_bound: None,
            caller_step_bound: None,
            bounded_step_bound: None,
            proof_scope: None,
            callee_hashes: Vec::new(),
            independent_kernel_verified: true,
        };
        let rec_b = VerifiedFunctionRecord {
            fn_name: "slot_b".to_string(),
            vaddr_start: 0x1020,
            vaddr_end: 0x1040,
            verified_code_ranges: vec![VaddrRange {
                vaddr_start: 0x1020,
                vaddr_end: 0x1040,
            }],
            code_blake3: blake3::hash(&exec[32..64]).to_hex().to_string(),
            ssa_blake3: blake3::hash(b"ssa:slot_b").to_hex().to_string(),
            contract_hash: blake3::hash(b"contract:slot_b").to_hex().to_string(),
            stack_bound: Some(0),
            step_bound: None,
            caller_step_bound: None,
            bounded_step_bound: None,
            proof_scope: None,
            callee_hashes: Vec::new(),
            independent_kernel_verified: true,
        };
        let baseline =
            compute_coverage_report(&elf, vec![rec_a.clone(), rec_b.clone()]).expect("baseline");
        assert_eq!(baseline.merged_verified_ranges.len(), 1);
        assert!(baseline.provenance_verified);

        // 1. Unmerged adjacent ranges `[0x1000, 0x1020), [0x1020, 0x1040)` forged to inflate slot count -> REJECT!
        let mut unmerged_adj = baseline.clone();
        unmerged_adj.merged_verified_ranges = vec![
            VaddrRange {
                vaddr_start: 0x1000,
                vaddr_end: 0x1020,
            },
            VaddrRange {
                vaddr_start: 0x1020,
                vaddr_end: 0x1040,
            },
        ];
        let err_unmerged = check_coverage_gate_with_options(
            &unmerged_adj,
            &baseline,
            &CoverageGateOptions {
                require_verified_slots: Some(2),
                min_verified_exec_bytes: Some(64),
                require_provenance: true,
            },
        )
        .expect_err("unmerged adjacent ranges must be rejected fail-closed");
        assert_eq!(err_unmerged.error.code, "E_PCC_INVALID_COVERAGE_REPORT");

        // 2. Forged `merged_verified_ranges` with empty `verified_functions` -> REJECT!
        let mut forged_ranges = baseline.clone();
        forged_ranges.verified_functions.clear();
        forged_ranges.provenance_verified = false;
        let err_forged = check_coverage_gate(&forged_ranges, &baseline)
            .expect_err("forged merged_verified_ranges without verified_functions must reject");
        assert_eq!(err_forged.error.code, "E_PCC_INVALID_COVERAGE_REPORT");

        // 3. Forged `provenance_verified: true` on non-independent report -> REJECT!
        let rec_non_ind = VerifiedFunctionRecord {
            independent_kernel_verified: false,
            ..rec_a
        };
        let mut forged_prov =
            compute_coverage_report(&elf, vec![rec_non_ind, rec_b]).expect("non-ind report");
        assert!(!forged_prov.provenance_verified);
        forged_prov.provenance_verified = true;
        let err_prov = check_coverage_gate_with_options(
            &forged_prov,
            &baseline,
            &CoverageGateOptions {
                require_verified_slots: Some(1),
                min_verified_exec_bytes: Some(64),
                require_provenance: true,
            },
        )
        .expect_err("forged provenance_verified=true on non-independent report must reject");
        assert_eq!(err_prov.error.code, "E_PCC_INVALID_COVERAGE_REPORT");
    }

    #[test]
    fn r16_p1_4_unbounded_mem_receipt_never_publishes_constant_step_bound() {
        let mut exec = vec![0x90u8; 64];
        let fn_bytes = [0x48u8, 0x89, 0xF8, 0x48, 0x01, 0xF0, 0xC3, 0x90];
        exec[16..24].copy_from_slice(&fn_bytes);
        let mut elf = make_standard_exec_elf(&exec);
        elf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
        let lv = parse_elf64_loader_view(&elf).expect("loader view");
        let dom_hash = hash_pcc_text_bytes(&fn_bytes);

        let looping_src = test_mem_ssa_looping("resp_index_lf_avx512");
        let loop_free_src = test_mem_ssa_loop_free("resp_index_lf_avx512");
        let r16_mem_export = blake3::hash(b"r16:mem:export").to_hex().to_string();

        let (entry_unb, ssa_looping, stmt_unb) = build_test_pinned_mem_entry(TestMemEntrySpec {
            fn_name: "resp_index_lf_avx512",
            ssa_source: &looping_src,
            proof_mode: ProofMode::RespIndexAvx512,
            bytes: &fn_bytes,
            bounded_lengths: &[],
            max_unroll: 0,
            fuel: 2048,
            semantics_blake3: PINNED_RESP_INDEX_AVX512_SEMANTICS_BLAKE3,
            independent_kernel_verified: true,
            export_blake3: Some(&r16_mem_export),
        });
        let (entry_bounded_2048, _, stmt_bounded_2048) =
            build_test_pinned_mem_entry(TestMemEntrySpec {
                fn_name: "resp_index_lf_avx512",
                ssa_source: &looping_src,
                proof_mode: ProofMode::Bounded,
                bytes: &fn_bytes,
                bounded_lengths: &[0, 1, 2, 4],
                max_unroll: 4,
                fuel: 2048,
                semantics_blake3: PINNED_BOUNDED_MEM_SEMANTICS_BLAKE3,
                independent_kernel_verified: true,
                export_blake3: Some(&r16_mem_export),
            });
        let (entry_bounded_1024, _, stmt_bounded_1024) =
            build_test_pinned_mem_entry(TestMemEntrySpec {
                fn_name: "resp_index_lf_avx512",
                ssa_source: &looping_src,
                proof_mode: ProofMode::Bounded,
                bytes: &fn_bytes,
                bounded_lengths: &[0, 1, 2, 4],
                max_unroll: 4,
                fuel: 1024,
                semantics_blake3: PINNED_BOUNDED_MEM_SEMANTICS_BLAKE3,
                independent_kernel_verified: true,
                export_blake3: Some(&r16_mem_export),
            });
        let (entry_loop_free, ssa_loop_free, stmt_loop_free) =
            build_test_pinned_mem_entry(TestMemEntrySpec {
                fn_name: "resp_index_lf_avx512",
                ssa_source: &loop_free_src,
                proof_mode: ProofMode::Bounded,
                bytes: &fn_bytes,
                bounded_lengths: &[],
                max_unroll: 4,
                fuel: 512,
                semantics_blake3: PINNED_BOUNDED_MEM_SEMANTICS_BLAKE3,
                independent_kernel_verified: true,
                export_blake3: Some(&r16_mem_export),
            });
        let (mem_dir, pinned_mem_manifest) = pin_test_mem_manifest(
            "r16_p1_4",
            vec![
                entry_unb,
                entry_bounded_2048,
                entry_bounded_1024,
                entry_loop_free,
            ],
        );
        let (scalar_entry, scalar_ssa_b3, scalar_cache_key) = build_test_pinned_scalar_entry(
            "id_scalar",
            "fn id_scalar(%x: i64) -> i64 {\n  ret %x\n}\n",
            &fn_bytes,
            crate::pcc_elf::PINNED_SCALAR_SEMANTICS_BLAKE3,
            "Lean 4.35.0",
        );
        let (scalar_dir, pinned_scalar_manifest) =
            pin_test_scalar_manifest("r16_p1_4_scalar", vec![scalar_entry]);
        let authority = PinnedLayoutAuthority::builtins_only()
            .with_mem_manifest(Some(pinned_mem_manifest))
            .with_scalar_manifest(Some(pinned_scalar_manifest));

        let mk_receipt = |mode: ProofMode,
                          scope: ProofScope,
                          fuel: usize,
                          semantics: &str,
                          ssa_b3: &str,
                          stmt_b3: &str,
                          symbolic_step_bound: Option<String>| VerifyMemPccReceipt {
            status: "verified".to_string(),
            verified: true,
            schema: if mode.is_unbounded() {
                PCC_MEM_PROOF_SCHEMA_V3.to_string()
            } else {
                PCC_MEM_PROOF_SCHEMA.to_string()
            },
            proof_mode: mode,
            bounded_lengths: if mode == ProofMode::Bounded {
                match &scope {
                    ProofScope::Bounded { lengths } => lengths.clone(),
                    _ => Vec::new(),
                }
            } else {
                Vec::new()
            },
            proof_scope: scope,
            max_admissible_len_str: None,
            error_code: None,
            error: None,
            fn_name: "resp_index_lf_avx512".to_string(),
            elf_path: "test.so".to_string(),
            text_section: ".text".to_string(),
            text_file_offset: 0x1010,
            text_size_bytes: fn_bytes.len(),
            text_bytes_hex: bytes_to_hex(&fn_bytes),
            verified_text_bytes_hex: bytes_to_hex(&fn_bytes),
            text_blake3: dom_hash.clone(),
            ssa_blake3: ssa_b3.to_string(),
            semantics_blake3: semantics.to_string(),
            proof_cache_key: blake3::hash(b"r16:mem:cache").to_hex().to_string(),
            assurance_tier: "Tier A".to_string(),
            max_unroll: if mode == ProofMode::Bounded { 4 } else { 0 },
            fuel,
            symbolic_step_bound,
            writable_buf_params: Vec::new(),
            frame_condition_proved: true,
            requires_avx2_popcnt: mode.requires_avx2_popcnt(),
            requires_avx512bw: mode.requires_avx512bw(),
            lean_version: "Lean 4.35.0".to_string(),
            lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
            libleanshared_sha256: String::new(),
            libinit_shared_sha256: String::new(),
            nix_store_anchored: true,
            source_closure_anchored: true,
            olean_manifest_pinned: true,
            olean_module_blake3: std::collections::BTreeMap::new(),
            lean_ms: 42,
            axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
            standard_axioms_count: 2,
            consumer_native_axioms_count: 0,
            library_native_axioms_count: 0,
            total_axioms_count: 2,
            audit_nonce: "deadbeef".to_string(),
            stmt_blake3: stmt_b3.to_string(),
            olean_cache_mode: "authenticated".to_string(),
            independent_kernel_recheck: Some(crate::pcc_mem::IndependentKernelRecheckReport {
                nanoda_passed: true,
                nanoda_ms: 50,
                nanoda_declarations_checked: 2000,
                nanoda_stack_size_bytes: REQUIRED_NANODA_STACK_BYTES,
                leanchecker_paranoid_passed: true,
                leanchecker_paranoid_ms: 70,
                leanexport_ms: 20,
                exported_bytes: 32768,
                export_blake3: blake3::hash(b"r16:mem:export").to_hex().to_string(),
                export_format_version: "3.1.0".to_string(),
                axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
                leanexport_sha256: PINNED_LEANEXPORT_435_SHA256.to_string(),
                nanoda_sha256: PINNED_NANODA_435_SHA256.to_string(),
                leanchecker_paranoid_sha256: PINNED_LEANCHECKER_PARANOID_435_SHA256.to_string(),
            }),
            tcb_disclosure: crate::pcc_elf::build_mem_tcb_disclosure(
                "Lean 4.35.0",
                PINNED_LEAN_435_BINARY_SHA256,
                "",
                "",
                true,
                true,
                true,
                false,
                mode.is_unbounded(),
                mode == ProofMode::Avx2Unbounded,
                mode.requires_avx512bw(),
                true,
            ),
            trust_model: "lean4.35+nanoda-8MB+leanchecker-paranoid".to_string(),
        };

        // (a) Unbounded VerifyMemPccReceipt (even an older on-disk JSON carrying `fuel: 2048`)
        //     MUST yield `VerifiedFunctionRecord.step_bound == None`!
        let unbounded_legacy_fuel = mk_receipt(
            ProofMode::RespIndexAvx512,
            ProofScope::Unbounded {
                max_admissible_len: crate::refinement_store::DEFAULT_UNBOUNDED_MAX_ADMISSIBLE_LEN,
            },
            2048,
            PINNED_RESP_INDEX_AVX512_SEMANTICS_BLAKE3,
            &ssa_looping,
            &stmt_unb,
            Some("600 + 10*n".to_string()),
        );
        let rec_unbounded = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            &serde_json::to_string(&unbounded_legacy_fuel).unwrap(),
            true,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect("unbounded VerifyMemPccReceipt must ingest cleanly with pinned manifest");
        assert_eq!(
            rec_unbounded.step_bound, None,
            "unbounded memory receipt with legacy fuel: 2048 MUST publish step_bound == None"
        );
        assert_eq!(rec_unbounded.bounded_step_bound, None);
        assert_eq!(rec_unbounded.stack_bound, None);
        assert_eq!(
            rec_unbounded.proof_scope,
            Some(ProofScope::Unbounded {
                max_admissible_len: crate::refinement_store::DEFAULT_UNBOUNDED_MAX_ADMISSIBLE_LEN,
            })
        );

        // Contradictory Bounded mode claiming ProofScope::Unbounded MUST fail closed (`R32 P1-B`)!
        let bounded_mode_unbounded_scope = mk_receipt(
            ProofMode::Bounded,
            ProofScope::Unbounded {
                max_admissible_len: crate::refinement_store::DEFAULT_UNBOUNDED_MAX_ADMISSIBLE_LEN,
            },
            2048,
            PINNED_BOUNDED_MEM_SEMANTICS_BLAKE3,
            &ssa_looping,
            &stmt_bounded_2048,
            None,
        );
        let err_scope_unb = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            &serde_json::to_string(&bounded_mode_unbounded_scope).unwrap(),
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect_err("bounded-mode claiming ProofScope::Unbounded must fail closed");
        assert_eq!(err_scope_unb.code, "E_PCC_REPORT_MEM_SCOPE_MISMATCH");

        // (b) Bounded `{0, 1, 2, 4}` VerifyMemPccReceipt MUST NOT publish an unconditional
        //     `step_bound` — it publishes `step_bound == None`, `bounded_step_bound == Some(1024)`,
        //     `proof_scope == Some(ProofScope::Bounded { lengths: vec![0, 1, 2, 4] })`,
        //     and `stack_bound == None`!
        let bounded_receipt = mk_receipt(
            ProofMode::Bounded,
            ProofScope::Bounded {
                lengths: vec![0, 1, 2, 4],
            },
            1024,
            PINNED_BOUNDED_MEM_SEMANTICS_BLAKE3,
            &ssa_looping,
            &stmt_bounded_1024,
            None,
        );
        let rec_bounded = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            &serde_json::to_string(&bounded_receipt).unwrap(),
            true,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect("bounded VerifyMemPccReceipt with pinned bounded semantics must ingest cleanly");
        assert_eq!(
            rec_bounded.step_bound, None,
            "bounded-length mem receipt must NOT publish an unconditional step_bound"
        );
        assert_eq!(rec_bounded.bounded_step_bound, Some(1024));
        assert_eq!(
            rec_bounded.proof_scope,
            Some(ProofScope::Bounded {
                lengths: vec![0, 1, 2, 4],
            })
        );
        assert_eq!(
            rec_bounded.stack_bound, None,
            "mem receipt does not prove 0 peak stack (balanced RSP != 0 pushes)"
        );

        // (c) Loop-free bounded VerifyMemPccReceipt publishes unconditional `step_bound == Some(fuel)`,
        //     `bounded_step_bound == None`, `proof_scope == Some(ProofScope::LoopFree)`, and `stack_bound == None`.
        let loop_free_receipt = mk_receipt(
            ProofMode::Bounded,
            ProofScope::LoopFree,
            512,
            PINNED_BOUNDED_MEM_SEMANTICS_BLAKE3,
            &ssa_loop_free,
            &stmt_loop_free,
            None,
        );
        let rec_loop_free = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            &serde_json::to_string(&loop_free_receipt).unwrap(),
            true,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect("loop-free bounded VerifyMemPccReceipt must ingest cleanly");
        assert_eq!(rec_loop_free.step_bound, Some(512));
        assert_eq!(rec_loop_free.bounded_step_bound, None);
        assert_eq!(rec_loop_free.proof_scope, Some(ProofScope::LoopFree));
        assert_eq!(rec_loop_free.stack_bound, None);

        // (d) Scalar VerifyElfPccReceipt also publishes `stack_bound == None` (balanced RSP != 0 peak stack).
        let scalar_receipt = VerifyElfPccReceipt {
            status: "verified".to_string(),
            verified: true,
            schema: PCC_PROOF_SCHEMA.to_string(),
            error_code: None,
            error: None,
            fn_name: "id_scalar".to_string(),
            elf_path: "scalar.so".to_string(),
            text_section: ".text".to_string(),
            text_file_offset: 0x1010,
            text_size_bytes: fn_bytes.len(),
            verified_text_bytes_hex: bytes_to_hex(&fn_bytes),
            text_bytes_hex: bytes_to_hex(&fn_bytes),
            text_blake3: hash_pcc_text_bytes(&fn_bytes),
            ssa_blake3: scalar_ssa_b3,
            semantics_blake3: crate::pcc_elf::PINNED_SCALAR_SEMANTICS_BLAKE3.to_string(),
            proof_cache_key: scalar_cache_key,
            assurance_tier: "Tier A".to_string(),
            lean_version: "Lean 4.35.0".to_string(),
            lean_ms: 9,
            axioms: vec!["propext".to_string()],
            base_oleans_authenticated: true,
            trust_model: "data_only_v2_loader_view_consumer_reconstructed_lean_kernel".to_string(),
        };
        let rec_scalar = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            &serde_json::to_string(&scalar_receipt).unwrap(),
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect("scalar VerifyElfPccReceipt must ingest cleanly in non-strict mode when pinned");
        assert_eq!(rec_scalar.stack_bound, None);
        assert_eq!(rec_scalar.step_bound, None);
        assert_eq!(rec_scalar.bounded_step_bound, None);
        assert_eq!(rec_scalar.proof_scope, None);

        // (e) Cross-mode semantics pin substitution (bounded pin on Unbounded receipt) MUST fail closed!
        let cross_mode = mk_receipt(
            ProofMode::Unbounded,
            ProofScope::Unbounded {
                max_admissible_len: crate::refinement_store::DEFAULT_UNBOUNDED_MAX_ADMISSIBLE_LEN,
            },
            0,
            PINNED_BOUNDED_MEM_SEMANTICS_BLAKE3,
            &ssa_looping,
            &stmt_unb,
            Some("32 + 64*n".to_string()),
        );
        let err_cross = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            &serde_json::to_string(&cross_mode).unwrap(),
            true,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect_err("cross-mode semantics pin substitution must fail closed in strict mode");
        assert_eq!(err_cross.code, "E_PCC_UNPINNED_SEMANTICS_RECEIPT");
        let _ = fs::remove_dir_all(&mem_dir);
        let _ = fs::remove_dir_all(&scalar_dir);
    }

    #[test]
    fn r22_p1_1_parse_elf64_loader_view_rejects_zero_memsz_pt_load_headers() {
        let exec = vec![0x90u8; 64];
        for (label, p_offset, p_vaddr) in [
            ("page-aligned 0x2000", 0x2000u64, 0x2000u64),
            ("non-page-aligned 0x1080", 0x1080u64, 0x1080u64),
        ] {
            let phdrs = [
                SynthPhdr {
                    p_type: PT_LOAD,
                    p_flags: 4, // R
                    p_offset: 0,
                    p_vaddr: 0x0,
                    p_filesz: 0x200,
                    p_memsz: 0x200,
                },
                SynthPhdr {
                    p_type: PT_LOAD,
                    p_flags: 4 | PF_X, // R+X
                    p_offset: 0x1000,
                    p_vaddr: 0x1000,
                    p_filesz: exec.len() as u64,
                    p_memsz: exec.len() as u64,
                },
                SynthPhdr {
                    p_type: PT_LOAD,
                    p_flags: 4 | PF_W, // empty PT_LOAD
                    p_offset,
                    p_vaddr,
                    p_filesz: 0,
                    p_memsz: 0,
                },
            ];
            let elf = build_stripped_elf64(&phdrs, &[(0x1000, &exec)]);
            let err = parse_elf64_loader_view(&elf)
                .expect_err("zero-memsz PT_LOAD must fail closed in parse_elf64_loader_view");
            assert_eq!(
                err.code, "E_PCC_ELF_EMPTY_PT_LOAD",
                "expected E_PCC_ELF_EMPTY_PT_LOAD for {label}"
            );
        }
    }

    #[test]
    fn r23_p1_2_strict_coverage_rejects_same_length_noncanonical_fixed_leaf() {
        for &leaf in LeafKernel::ALL {
            let pinned_sem = leaf.pinned_semantics_blake3();
            let canonical_hex = canonical_leaf_text_hex(leaf);
            let canonical_bytes = hex_to_bytes(canonical_hex).expect("valid canonical hex");
            assert_eq!(canonical_bytes.len(), leaf.expected_len());

            // Build a same-length noncanonical payload (e.g. 47 bytes of NOP/RET for fnv1a_hash_u8,
            // and 1-byte flipped payloads for all 6 HW-56 leaves, including BOTH VirtIO leaves:
            // 119-byte `virtio_rx_consume_validate` and 84-byte `virtio_rx_recycle_avail`) with a
            // 100% internally self-consistent VerifyLeafPccReceipt (matching length, elf_blake3,
            // text_blake3, ssa_blake3, stmt_blake3 rendered from the noncanonical bytes, pinned
            // semantics/tool hashes, and 8 MiB stack).
            let mut noncanonical_bytes = canonical_bytes.clone();
            if leaf == LeafKernel::Fnv1aHashU8 {
                noncanonical_bytes.fill(0x90);
                noncanonical_bytes[46] = 0xc3;
            } else {
                noncanonical_bytes[0] ^= 0xff;
            }
            assert_ne!(noncanonical_bytes, canonical_bytes);
            assert_eq!(noncanonical_bytes.len(), leaf.expected_len());

            let offset = 0x20usize;
            let mut exec = vec![0x90u8; offset + noncanonical_bytes.len() + 32];
            exec[offset..offset + noncanonical_bytes.len()].copy_from_slice(&noncanonical_bytes);
            let mut elf = make_standard_exec_elf(&exec);
            elf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
            let lv = parse_elf64_loader_view(&elf).expect("loader view");
            let elf_blake3 = blake3::hash(&elf).to_hex().to_string();

            let vaddr_start = 0x1000u64 + offset as u64;
            let vaddr_end = vaddr_start + noncanonical_bytes.len() as u64;
            let expected_ssa = compute_leaf_ssa_blake3(leaf, pinned_sem);
            let expected_stmt =
                compute_leaf_stmt_blake3(&render_leaf_verification_lean(leaf, &noncanonical_bytes));

            let forged_receipt = VerifyLeafPccReceipt {
                schema: PCC_LEAF_RECEIPT_SCHEMA.to_string(),
                status: "verified".to_string(),
                verified: true,
                trust_model: "lean4.35+nanoda-8MB+leanchecker-paranoid".to_string(),
                leaf_name: leaf.canonical_name().to_string(),
                fn_name: leaf.canonical_name().to_string(),
                elf_path: "unikernel.elf".to_string(),
                elf_blake3,
                extraction_mode: Some(LEAF_EXTRACTION_MODE_STATIC_PVH_VADDR.to_string()),
                vaddr_start,
                vaddr_end,
                text_size_bytes: noncanonical_bytes.len(),
                text_bytes_hex: bytes_to_hex(&noncanonical_bytes),
                text_blake3: hash_pcc_text_bytes(&noncanonical_bytes),
                ssa_blake3: expected_ssa,
                stmt_blake3: expected_stmt,
                semantics_blake3: pinned_sem.to_string(),
                lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
                lean_ms: 42,
                axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
                static_stack_bound_bytes: 0,
                base_olean_pins: std::collections::BTreeMap::new(),
                authenticated_base_olean_pins: None,
                independent_kernel_recheck: Some(crate::pcc_leaf::LeafIndependentKernelReport {
                    nanoda_passed: true,
                    nanoda_ms: 88,
                    nanoda_declarations_checked: 1500,
                    nanoda_stack_size_bytes: REQUIRED_NANODA_STACK_BYTES,
                    leanchecker_paranoid_passed: true,
                    leanchecker_paranoid_ms: 95,
                    leanchecker_paranoid_sha256: PINNED_LEANCHECKER_PARANOID_435_SHA256.to_string(),
                    leanexport_ms: 12,
                    exported_bytes: 40960,
                    export_blake3: blake3::hash(b"leaf:forged-export").to_hex().to_string(),
                    export_format_version: "3.1.0".to_string(),
                    axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
                    leanexport_sha256: PINNED_LEANEXPORT_435_SHA256.to_string(),
                    nanoda_sha256: PINNED_NANODA_435_SHA256.to_string(),
                }),
                leaf_manifest_blake3: None,
                release_receipt_blake3: None,
                release_receipt: None,
            };
            let forged_json = serde_json::to_string(&forged_receipt).unwrap();

            for require_independent_kernel in [true, false] {
                let err = extract_verified_record_from_receipt_json_with_options(
                    &elf,
                    &lv,
                    &forged_json,
                    require_independent_kernel,
                )
                .expect_err("noncanonical fixed leaf receipt must fail closed");
                assert_eq!(
                    err.code,
                    "E_PCC_LEAF_NONCANONICAL_BYTES",
                    "expected E_PCC_LEAF_NONCANONICAL_BYTES for `{}` (strict={require_independent_kernel})",
                    leaf.canonical_name()
                );
            }
        }
    }

    struct TestScalarCallerSpec<'a> {
        src: &'a str,
        bytes: &'a [u8],
        body_subranges: Vec<CodeBodySubrange>,
        static_stack_bytes: usize,
        depth: usize,
        stmt_blake3: &'a str,
        semantics_blake3: &'a str,
    }

    /// Helper: build a real `CalleeRecord` for a `CertifiedCaller` with explicit
    /// `(stmt_blake3, semantics_blake3)` (`R33 P1-2`), register it into `reg`, and return
    /// its canonical `ssa_blake3`.
    fn register_test_scalar_caller_with_spec(
        reg: &mut CalleeRegistry,
        spec: TestScalarCallerSpec<'_>,
    ) -> String {
        let TestScalarCallerSpec {
            src,
            bytes,
            body_subranges,
            static_stack_bytes,
            depth,
            stmt_blake3,
            semantics_blake3,
        } = spec;
        let parsed = noble_ssa::nssa_call_ir::parse_nssa_call_fn(src, reg)
            .expect("parse test scalar caller");
        let ssa_blake3 = parsed.canonical_ssa_blake3.clone();
        let raw_text_blake3 = blake3::hash(bytes).to_hex().to_string();
        let text_blake3 = hash_pcc_text_bytes(bytes);
        let rec = CalleeRecord {
            origin: CalleeOrigin::CertifiedCaller {
                depth,
                lean_module: format!("NobleTest_{}", &ssa_blake3[..12]),
                lean_linked_callee_fn: format!("linked_{}", &ssa_blake3[..12]),
                lean_frame_theorem: format!("frame_{}", &ssa_blake3[..12]),
                lean_resource_theorem: None,
                olean_dir: None,
                olean_blake3: None,
                parsed_fn: Box::new(parsed.clone()),
            },
            canonical_name: parsed.fn_name.clone(),
            depth,
            ssa_blake3: ssa_blake3.clone(),
            stmt_blake3: stmt_blake3.to_string(),
            semantics_blake3: semantics_blake3.to_string(),
            raw_text_blake3,
            lean_contract_ident: format!("contract_{}", &ssa_blake3[..12]),
            lean_theorem: format!("thm_{}", &ssa_blake3[..12]),
            canonical_ssa_source: src.to_string(),
            text_bytes: bytes.to_vec(),
            text_hex: bytes_to_hex(bytes),
            text_blake3,
            body_subranges,
            arity: parsed.params.len(),
            static_stack_bytes,
            memory_effect: noble_ssa::nssa_call_ir::CalleeMemoryEffect::ReadOnly,
            precond_summary: "test".to_string(),
            isa_required: noble_ssa::nssa_call_ir::IsaRequirement::BaselineX86_64,
            independent_kernel_verified: false,
            export_blake3: None,
            trust_model: "lean4.35".to_string(),
        };
        reg.register_record(rec)
            .expect("register test scalar caller record");
        ssa_blake3
    }

    /// Helper: build a real `CalleeRecord` for a `CertifiedCaller` from valid `.nssa` source,
    /// register it into `reg` with canonical `PINNED_CALL_LINK_SEMANTICS_BLAKE3` and a
    /// deterministic `stmt_blake3`, and return `(ssa_blake3, stmt_blake3)`.
    fn register_test_scalar_caller(
        reg: &mut CalleeRegistry,
        src: &str,
        bytes: &[u8],
        body_subranges: Vec<CodeBodySubrange>,
        static_stack_bytes: usize,
        depth: usize,
    ) -> (String, String) {
        let parsed = noble_ssa::nssa_call_ir::parse_nssa_call_fn(src, reg)
            .expect("parse test scalar caller");
        let stmt_blake3 = blake3::hash(
            format!(
                "test-scalar-stmt:{}:{}",
                parsed.canonical_ssa_blake3,
                blake3::hash(bytes).to_hex()
            )
            .as_bytes(),
        )
        .to_hex()
        .to_string();
        let ssa_blake3 = register_test_scalar_caller_with_spec(
            reg,
            TestScalarCallerSpec {
                src,
                bytes,
                body_subranges,
                static_stack_bytes,
                depth,
                stmt_blake3: &stmt_blake3,
                semantics_blake3: PINNED_CALL_LINK_SEMANTICS_BLAKE3,
            },
        );
        (ssa_blake3, stmt_blake3)
    }

    /// Helper: commit a `CalleeRegistry` to a unique temp directory and load it back through
    /// `PinnedCalleeStore::load_pinned` using its exact committed BLAKE3 digest.
    fn pin_test_scalar_registry(tag: &str, reg: &CalleeRegistry) -> (PathBuf, PinnedCalleeStore) {
        let dir = std::env::temp_dir().join(format!(
            "noble-pcc-report-r30-scalar-{tag}-{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let store_b3 = reg
            .commit_atomic_cas(&dir, &noble_ssa::nssa_call_ir::CalleeStorePriorPin::Absent)
            .expect("commit test scalar callee store");
        let pinned = PinnedCalleeStore::load_pinned(&dir, &store_b3)
            .expect("load pinned test scalar callee store");
        (dir, pinned)
    }

    struct TestSwCallerSpec<'a> {
        src: &'a str,
        program: &'a str,
        stmt_blake3: &'a str,
        bytes: &'a [u8],
        callee_target_offsets: Vec<(usize, usize)>,
        body_subranges: Vec<CodeBodySubrange>,
        sem_b3: &'a str,
    }

    /// Helper: build and register a real `StoreWorldCalleeRecord` with explicit `program` and
    /// `stmt_blake3` (`R32 P1-C`).
    fn register_test_sw_caller_with_spec(
        sw_store: &mut StoreWorldCalleeStore,
        spec: TestSwCallerSpec<'_>,
    ) -> StoreWorldCalleeRecord {
        let TestSwCallerSpec {
            src,
            program,
            stmt_blake3,
            bytes,
            callee_target_offsets,
            body_subranges,
            sem_b3,
        } = spec;
        let builtin_reg = CalleeRegistry::with_builtin_proved_kernels();
        let prog = noble_ssa::nssa_store_world_ir::parse_store_world_ssa_with_sw_store(
            src,
            &builtin_reg,
            Some(sw_store),
        )
        .expect("parse test StoreWorld caller");
        let raw_text_blake3 = blake3::hash(bytes).to_hex().to_string();
        let text_blake3 = hash_pcc_text_bytes(bytes);
        let ssa_blake3 = prog.ssa_blake3().to_string();
        let dependency_sw_hashes: Vec<String> = prog
            .sw_callees()
            .iter()
            .map(|c| c.raw_text_blake3.as_str().to_string())
            .collect();
        let rec = StoreWorldCalleeRecord {
            origin: noble_ssa::nssa_store_world_ir::StoreWorldCalleeOrigin::CertifiedStoreWorld {
                depth: prog.depth(),
                lean_module: format!("NobleSwTest_{}", &raw_text_blake3[..12]),
                lean_callee_fn: format!("sw_callee_{}", &raw_text_blake3[..12]),
                lean_contract_theorem: format!("sw_contract_{}", &raw_text_blake3[..12]),
                lean_frame_theorem: format!("sw_frame_{}", &raw_text_blake3[..12]),
                lean_resource_theorem: format!("sw_res_{}", &raw_text_blake3[..12]),
                olean_dir: Some("test_oleans".to_string()),
                olean_blake3: Some(blake3::hash(bytes).to_hex().to_string()),
                callee_target_offsets,
                parsed_prog: Box::new(prog.clone()),
            },
            program: program.to_string(),
            canonical_name: prog.fn_name().to_string(),
            depth: prog.depth(),
            arity: prog.arity(),
            frame_bytes: prog.frame_bytes(),
            static_stack_bytes: prog.static_stack_bound_bytes(),
            isa_required: prog.derived_isa_required(),
            ssa_blake3: Blake3Hex::parse(&ssa_blake3).unwrap(),
            stmt_blake3: stmt_blake3.to_string(),
            raw_text_blake3: Blake3Hex::parse(&raw_text_blake3).unwrap(),
            text_blake3: Blake3Hex::parse(&text_blake3).unwrap(),
            text_bytes: bytes.to_vec(),
            text_hex: bytes_to_hex(bytes),
            body_subranges,
            entry_pre: prog.entry_pre().clone(),
            independent_kernel_verified: false,
            export_blake3: None,
            trust_model: "lean4.35".to_string(),
            semantics_closure_blake3: sem_b3.to_string(),
            dependency_sw_hashes,
        };
        sw_store
            .register_record(rec.clone())
            .expect("register test StoreWorld callee record");
        rec
    }

    /// Helper: build and register a real `ssa:*` `StoreWorldCalleeRecord` from valid StoreWorld
    /// `.nssa` source and return the registered record.
    fn register_test_sw_caller(
        sw_store: &mut StoreWorldCalleeStore,
        src: &str,
        bytes: &[u8],
        callee_target_offsets: Vec<(usize, usize)>,
        body_subranges: Vec<CodeBodySubrange>,
        sem_b3: &str,
        stmt_blake3: &str,
    ) -> StoreWorldCalleeRecord {
        let builtin_reg = CalleeRegistry::with_builtin_proved_kernels();
        let prog = noble_ssa::nssa_store_world_ir::parse_store_world_ssa_with_sw_store(
            src,
            &builtin_reg,
            Some(sw_store),
        )
        .expect("parse test StoreWorld caller");
        let program = format!("ssa:{}", prog.fn_name());
        register_test_sw_caller_with_spec(
            sw_store,
            TestSwCallerSpec {
                src,
                program: &program,
                stmt_blake3,
                bytes,
                callee_target_offsets,
                body_subranges,
                sem_b3,
            },
        )
    }

    /// Helper: canonical looping `.nssa` source accepted by `parse_mem_ssa_for_report` and all
    /// `recompute_mem_stmt_blake3` proof modes (`Bounded`, `Unbounded`, `Avx2Unbounded`,
    /// `Avx512Unbounded`, `RespIndexAvx512`).
    fn test_mem_ssa_looping(fn_name: &str) -> String {
        format!(
            "fn {fn_name}(buf.u8 %input, buf %out_stats, %n: i64) -> i64 {{\n\
             \x20 %sum = iterate %n (%i, %acc = 0) {{\n\
             \x20   %b = buf.load.u8 %input, %i\n\
             \x20   %next = i64.add %acc, %b\n\
             \x20   yield %next\n\
             \x20 }}\n\
             \x20 buf.store %out_stats, 0, %sum\n\
             \x20 ret %sum\n\
             }}\n"
        )
    }

    /// Helper: canonical loop-free `.nssa` source accepted by `parse_mem_ssa_for_report` and
    /// `recompute_mem_stmt_blake3(ProofMode::Bounded, ...)`.
    fn test_mem_ssa_loop_free(fn_name: &str) -> String {
        format!(
            "fn {fn_name}(buf.u8 %input, buf %out_stats) -> i64 {{\n\
             \x20 %b = buf.load.u8 %input, 0\n\
             \x20 buf.store %out_stats, 0, %b\n\
             \x20 ret %b\n\
             }}\n"
        )
    }

    struct TestMemEntrySpec<'a> {
        fn_name: &'a str,
        ssa_source: &'a str,
        proof_mode: ProofMode,
        bytes: &'a [u8],
        bounded_lengths: &'a [u64],
        max_unroll: usize,
        fuel: usize,
        semantics_blake3: &'a str,
        independent_kernel_verified: bool,
        export_blake3: Option<&'a str>,
    }

    /// Helper: construct an authentic `PinnedMemProofEntry` + its `(ssa_blake3, stmt_blake3)` from
    /// real `.nssa` source and target machine-code bytes (`R32 P1-B` / `R33 P1-3`).
    fn build_test_pinned_mem_entry(spec: TestMemEntrySpec<'_>) -> (PinnedMemProofEntry, String, String) {
        let parsed = parse_mem_ssa_for_report(spec.ssa_source, spec.fn_name)
            .expect("parse test mem ssa source");
        let ssa_b3 = compute_mem_ssa_blake3(spec.ssa_source);
        let stmt_b3 = recompute_mem_stmt_blake3(
            spec.proof_mode,
            spec.bytes,
            &parsed,
            spec.bounded_lengths,
            spec.max_unroll,
            spec.fuel,
        )
        .expect("recompute test mem stmt_blake3");
        let entry = PinnedMemProofEntry {
            fn_name: spec.fn_name.to_string(),
            ssa_source: spec.ssa_source.to_string(),
            proof_mode: spec.proof_mode,
            fuel: spec.fuel,
            text_blake3: hash_pcc_text_bytes(spec.bytes),
            stmt_blake3: stmt_b3.clone(),
            semantics_blake3: spec.semantics_blake3.to_string(),
            independent_kernel_verified: spec.independent_kernel_verified,
            export_blake3: spec.export_blake3.map(ToString::to_string),
        };
        (entry, ssa_b3, stmt_b3)
    }

    /// Helper: construct an authentic `PinnedScalarElfProofEntry` + its
    /// `(ssa_blake3, proof_cache_key)` from real `noble-ssa/0` source and target bytes (`R33 P1-1`).
    fn build_test_pinned_scalar_entry(
        fn_name: &str,
        ssa_source: &str,
        bytes: &[u8],
        semantics_blake3: &str,
        lean_version: &str,
    ) -> (PinnedScalarElfProofEntry, String, String) {
        let _parsed = crate::pcc_elf::parse_pcc_ssa_function(ssa_source, fn_name)
            .expect("parse test scalar ssa source");
        let ssa_b3 = hash_pcc_ssa_source(ssa_source);
        let text_b3 = hash_pcc_text_bytes(bytes);
        let cache_key =
            compute_proof_cache_key(&ssa_b3, &text_b3, semantics_blake3, lean_version);
        let entry = PinnedScalarElfProofEntry {
            fn_name: fn_name.to_string(),
            ssa_source: ssa_source.to_string(),
            text_blake3: text_b3,
            semantics_blake3: semantics_blake3.to_string(),
            lean_version: lean_version.to_string(),
            proof_cache_key: cache_key.clone(),
        };
        (entry, ssa_b3, cache_key)
    }

    /// Helper: commit a `PinnedScalarElfProofManifestFile` to a unique temp path and load it back
    /// through `PinnedScalarElfProofManifest::load_pinned` using its exact BLAKE3 digest (`R33 P1-1`).
    fn pin_test_scalar_manifest(
        tag: &str,
        entries: Vec<PinnedScalarElfProofEntry>,
    ) -> (PathBuf, PinnedScalarElfProofManifest) {
        let dir = std::env::temp_dir().join(format!(
            "noble-pcc-report-r33-scalar-manifest-{tag}-{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let path = dir.join("scalar-manifest.json");
        let file = PinnedScalarElfProofManifestFile {
            schema: PCC_SCALAR_ELF_MANIFEST_SCHEMA.to_string(),
            entries,
        };
        let payload = serde_json::to_vec_pretty(&file).expect("serialize test scalar manifest");
        fs::write(&path, &payload).expect("write test scalar manifest");
        let pin = blake3::hash(&payload).to_hex().to_string();
        let pinned = PinnedScalarElfProofManifest::load_pinned(&path, &pin)
            .expect("load pinned test scalar manifest");
        (dir, pinned)
    }

    /// Helper: commit a `PinnedMemProofManifestFile` to a unique temp path and load it back
    /// through `PinnedMemProofManifest::load_pinned` using its exact BLAKE3 digest (`R32 P1-B`).
    fn pin_test_mem_manifest(
        tag: &str,
        entries: Vec<PinnedMemProofEntry>,
    ) -> (PathBuf, PinnedMemProofManifest) {
        let dir = std::env::temp_dir().join(format!(
            "noble-pcc-report-r32-mem-{tag}-{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let path = dir.join("mem-manifest.json");
        let file = PinnedMemProofManifestFile {
            schema: PCC_MEM_MANIFEST_SCHEMA.to_string(),
            entries,
        };
        let payload = serde_json::to_vec_pretty(&file).expect("serialize test mem manifest");
        fs::write(&path, &payload).expect("write test mem manifest");
        let pin = blake3::hash(&payload).to_hex().to_string();
        let pinned = PinnedMemProofManifest::load_pinned(&path, &pin)
            .expect("load pinned test mem manifest");
        (dir, pinned)
    }

    fn pin_test_leaf_manifest(
        tag: &str,
        entries: Vec<PinnedLeafProvenanceEntry>,
    ) -> (PathBuf, PinnedLeafProvenanceManifest) {
        let dir = std::env::temp_dir().join(format!(
            "noble-pcc-report-r35-leaf-{tag}-{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let path = dir.join("leaf-manifest.json");
        let file = PinnedLeafProvenanceManifestFile {
            schema: PCC_LEAF_MANIFEST_SCHEMA.to_string(),
            entries,
        };
        let payload = serde_json::to_vec_pretty(&file).expect("serialize test leaf manifest");
        fs::write(&path, &payload).expect("write test leaf manifest");
        let pin = blake3::hash(&payload).to_hex().to_string();
        let pinned = PinnedLeafProvenanceManifest::load_pinned(&path, &pin)
            .expect("load pinned test leaf manifest");
        (dir, pinned)
    }

    /// Helper: commit a `StoreWorldCalleeStore` to a unique temp directory and load it back
    /// through `PinnedStoreWorldCalleeStore::load_pinned` using its exact committed BLAKE3 digest.
    fn pin_test_sw_store(
        tag: &str,
        sw_store: &StoreWorldCalleeStore,
    ) -> (PathBuf, PinnedStoreWorldCalleeStore) {
        let dir = std::env::temp_dir().join(format!(
            "noble-pcc-report-r30-sw-{tag}-{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let store_b3 = sw_store
            .commit_atomic_cas(
                &dir,
                &noble_ssa::nssa_store_world_ir::StoreWorldPriorPin::Absent,
            )
            .expect("commit test StoreWorld callee store");
        let pinned = PinnedStoreWorldCalleeStore::load_pinned(&dir, &store_b3)
            .expect("load pinned test StoreWorld callee store");
        (dir, pinned)
    }

    /// Helper: commit a `PinnedBuiltinStoreWorldManifestFile` to a unique temp directory and load
    /// it back through `PinnedBuiltinStoreWorldManifest::load_pinned` (`R34 P1-A`).
    fn pin_test_builtin_sw_manifest(
        tag: &str,
        entries: Vec<PinnedBuiltinStoreWorldEntry>,
    ) -> (PathBuf, PinnedBuiltinStoreWorldManifest) {
        let dir = std::env::temp_dir().join(format!(
            "noble-pcc-report-r34-builtin-sw-{tag}-{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let path = dir.join("builtin_sw_manifest.json");
        let file = PinnedBuiltinStoreWorldManifestFile {
            schema: PCC_BUILTIN_SW_MANIFEST_SCHEMA.to_string(),
            entries,
        };
        let raw = serde_json::to_vec_pretty(&file).unwrap();
        let b3 = blake3::hash(&raw).to_hex().to_string();
        fs::write(&path, &raw).unwrap();
        let pinned = PinnedBuiltinStoreWorldManifest::load_pinned(&path, &b3)
            .expect("load pinned test built-in StoreWorld manifest");
        (dir, pinned)
    }

    /// Helper: register a genuine 0-callee scalar function (`fn <fn_name>(%x: i64) -> i64 { ret %x }`)
    /// into a temp `PinnedCalleeStore` (optionally with pinned dual-kernel `export_blake3`, `R34 P1-B`)
    /// and return `(store_dir, ssa_blake3, stmt_blake3, PinnedLayoutAuthority)`.
    fn pin_test_zero_callee_scalar_with_export(
        tag: &str,
        fn_name: &str,
        bytes: &[u8],
        static_stack_bytes: usize,
        export_blake3: Option<&str>,
    ) -> (PathBuf, String, String, PinnedLayoutAuthority) {
        let mut reg = CalleeRegistry::with_builtin_proved_kernels();
        let src = format!("fn {fn_name}(%x: i64) -> i64 {{\n  ret %x\n}}");
        let parsed = noble_ssa::nssa_call_ir::parse_nssa_call_fn(&src, &reg)
            .expect("parse test scalar caller");
        let ssa_blake3 = parsed.canonical_ssa_blake3.clone();
        let stmt_blake3 = blake3::hash(
            format!(
                "test-scalar-stmt:{ssa_blake3}:{}",
                blake3::hash(bytes).to_hex()
            )
            .as_bytes(),
        )
        .to_hex()
        .to_string();
        let raw_text_blake3 = blake3::hash(bytes).to_hex().to_string();
        let text_blake3 = hash_pcc_text_bytes(bytes);
        let rec = CalleeRecord {
            origin: CalleeOrigin::CertifiedCaller {
                depth: 1,
                lean_module: format!("NobleTest_{}", &ssa_blake3[..12]),
                lean_linked_callee_fn: format!("linked_{}", &ssa_blake3[..12]),
                lean_frame_theorem: format!("frame_{}", &ssa_blake3[..12]),
                lean_resource_theorem: None,
                olean_dir: None,
                olean_blake3: None,
                parsed_fn: Box::new(parsed.clone()),
            },
            canonical_name: parsed.fn_name.clone(),
            depth: 1,
            ssa_blake3: ssa_blake3.clone(),
            stmt_blake3: stmt_blake3.clone(),
            semantics_blake3: PINNED_CALL_LINK_SEMANTICS_BLAKE3.to_string(),
            raw_text_blake3,
            lean_contract_ident: format!("contract_{}", &ssa_blake3[..12]),
            lean_theorem: format!("thm_{}", &ssa_blake3[..12]),
            canonical_ssa_source: src,
            text_bytes: bytes.to_vec(),
            text_hex: bytes_to_hex(bytes),
            text_blake3,
            body_subranges: vec![CodeBodySubrange {
                start_offset: 0,
                end_offset: bytes.len() as u64,
            }],
            arity: parsed.params.len(),
            static_stack_bytes,
            memory_effect: noble_ssa::nssa_call_ir::CalleeMemoryEffect::ReadOnly,
            precond_summary: "test".to_string(),
            isa_required: noble_ssa::nssa_call_ir::IsaRequirement::BaselineX86_64,
            independent_kernel_verified: export_blake3.is_some(),
            export_blake3: export_blake3.map(ToString::to_string),
            trust_model: if export_blake3.is_some() {
                "lean4.35+nanoda-8MB+leanchecker-paranoid".to_string()
            } else {
                "lean4.35".to_string()
            },
        };
        reg.register_record(rec)
            .expect("register test scalar caller record");
        let (dir, pinned) = pin_test_scalar_registry(tag, &reg);
        (dir, ssa_blake3, stmt_blake3, PinnedLayoutAuthority::new(Some(pinned), None))
    }

    fn pin_test_zero_callee_scalar(
        tag: &str,
        fn_name: &str,
        bytes: &[u8],
        static_stack_bytes: usize,
    ) -> (PathBuf, String, String, PinnedLayoutAuthority) {
        pin_test_zero_callee_scalar_with_export(tag, fn_name, bytes, static_stack_bytes, None)
    }

    /// Helper: valid StoreWorld `.nssa` source matching canonical built-in `wire_echo_be`
    /// (`frame_bytes == 96`, `static_stack_bound_bytes == 104`, 0 callees).
    fn test_sw_builtin_wire_echo_source(fn_name: &str) -> String {
        let mut src = format!(
            "fn {fn_name}(buf.u8 %a, %b: i64, buf.u8 %c, %d: i64) -> i64 {{\n"
        );
        for i in 0..8 {
            src.push_str(&format!("  %t{i} = const {i}\n"));
        }
        src.push_str("  ret %t7\n}\n");
        src
    }

    /// Helper: valid StoreWorld `.nssa` source matching canonical built-in `kv_wire_tx`
    /// (`frame_bytes == 352`, `static_stack_bound_bytes == 368`, callees `[fnv1a_hash_u8, bytes_eq_avx512]`).
    fn test_sw_builtin_kv_wire_tx_source(fn_name: &str, fnv_ssa: &str, beq_ssa: &str) -> String {
        let mut src = format!(
            "fn {fn_name}(buf.u8 %tbl, %mask: i64, buf.u8 %frm, %len: i64) -> i64 {{\n"
        );
        src.push_str(&format!("  %h = call @fnv1a_hash_u8#{fnv_ssa}(%frm, %len)\n"));
        src.push_str(&format!(
            "  %eq = call @bytes_eq_avx512#{beq_ssa}(%frm, %frm, %len)\n"
        ));
        for i in 0..38 {
            src.push_str(&format!("  %t{i} = const {i}\n"));
        }
        src.push_str("  ret %eq\n}\n");
        src
    }

    /// Helper: commit a non-callable built-in `wire_echo_be` authority entry into a temp
    /// `PinnedBuiltinStoreWorldManifest` (`R34 P1-A`) and return `(dir, PinnedLayoutAuthority)`.
    fn pin_test_sw_wire_echo(tag: &str, bytes: &[u8]) -> (PathBuf, PinnedLayoutAuthority) {
        let lean_src =
            render_store_world_pcc_lean_module(StoreWorldProgram::WireEchoBe, bytes, bytes, &[])
                .expect("render canonical wire_echo_be lean statement");
        let stmt_blake3 = blake3_domain(PCC_STORE_WORLD_STMT_DOMAIN, lean_src.as_bytes());
        let entry = PinnedBuiltinStoreWorldEntry {
            program: "wire_echo_be".to_string(),
            fn_name: "wire_echo_be".to_string(),
            code_blake3: hash_pcc_text_bytes(bytes),
            raw_text_blake3: blake3::hash(bytes).to_hex().to_string(),
            body_subranges: vec![CodeBodySubrange {
                start_offset: 0,
                end_offset: bytes.len() as u64,
            }],
            static_stack_bound_bytes: StoreWorldProgram::WireEchoBe
                .expected_static_stack_bound_bytes(),
            stmt_blake3,
            semantics_blake3: PINNED_STORE_WORLD_SEMANTICS_BLAKE3.to_string(),
            independent_kernel_verified: true,
            export_blake3: Some(blake3::hash(b"sw-export-ndjson").to_hex().to_string()),
        };
        let (dir, pinned_builtin) = pin_test_builtin_sw_manifest(tag, vec![entry]);
        (
            dir,
            PinnedLayoutAuthority::builtins_only().with_builtin_sw_manifest(Some(pinned_builtin)),
        )
    }

    #[test]
    fn r24_p1_1_coverage_report_does_not_publish_caller_only_steps_as_unconditional_step_bound() {
        let mut reg = CalleeRegistry::with_builtin_proved_kernels();
        let fnv = reg
            .get_builtin(noble_ssa::nssa_call_ir::BuiltinCalleeKind::Fnv1aHashU8)
            .clone();
        let caller_bytes = [0x48u8, 0x89, 0xf8, 0xe8, 0x03, 0x00, 0x00, 0x00];
        let mut fn_bytes = Vec::new();
        fn_bytes.extend_from_slice(&caller_bytes); // [0..8)
        fn_bytes.extend_from_slice(&[0x90, 0x90]); // 2-byte internal pad [8..10)
        fn_bytes.extend_from_slice(&fnv.text_bytes); // [10..57)
        let mut exec = vec![0x90u8; 128];
        exec[16..16 + fn_bytes.len()].copy_from_slice(&fn_bytes);
        let mut elf = make_standard_exec_elf(&exec);
        elf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
        let lv = parse_elf64_loader_view(&elf).expect("loader view");
        let raw_hash = blake3::hash(&fn_bytes).to_hex().to_string();
        let dom_hash = hash_pcc_text_bytes(&fn_bytes);

        let caller_src = format!(
            "fn linked_caller(buf.u8 %a, %n: i64) -> i64 {{\n  %h = call @fnv1a_hash_u8#{}(%a, %n)\n  ret %h\n}}",
            fnv.ssa_blake3
        );
        let (caller_ssa, caller_stmt) = register_test_scalar_caller(
            &mut reg,
            &caller_src,
            &fn_bytes,
            vec![
                CodeBodySubrange {
                    start_offset: 0,
                    end_offset: caller_bytes.len() as u64,
                },
                CodeBodySubrange {
                    start_offset: 10,
                    end_offset: fn_bytes.len() as u64,
                },
            ],
            24,
            2,
        );
        let (store_dir, pinned_scalar) = pin_test_scalar_registry("r24_p1_1", &reg);
        let authority = PinnedLayoutAuthority::new(Some(pinned_scalar), None);

        let mk_linked = |callees: Vec<crate::pcc_linked::VerifiedLinkedCalleeInfo>,
                         call_sites: Vec<crate::pcc_linked::VerifiedCallSiteInfo>,
                         inclusive_resource_verified: bool,
                         static_step_bound: Option<u64>| VerifyLinkedPccReceipt {
            schema: PCC_LINKED_RECEIPT_SCHEMA.to_string(),
            status: "verified".to_string(),
            verified: true,
            trust_model: "lean4.35-only".to_string(),
            fn_name: "linked_caller".to_string(),
            depth: 2,
            ssa_blake3: caller_ssa.clone(),
            stmt_blake3: caller_stmt.clone(),
            semantics_blake3: PINNED_CALL_LINK_SEMANTICS_BLAKE3.to_string(),
            caller_len: caller_bytes.len(),
            linked_text_len: fn_bytes.len(),
            frame_bytes: 16,
            static_stack_bound_bytes: 24,
            linked_text_blake3: dom_hash.clone(),
            raw_linked_text_blake3: raw_hash.clone(),
            verified_linked_text_hex: bytes_to_hex(&fn_bytes),
            vaddr_start: Some(0x1010),
            vaddr_end: Some(0x1010 + fn_bytes.len() as u64),
            static_step_bound,
            callees,
            call_sites,
            transitive_isa_required: Vec::new(),
            lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
            lean_ms: 10,
            axioms: vec!["propext".to_string()],
            inclusive_resource_verified,
            entry_pre_nonvacuous_verified: true,
            base_olean_pins: std::collections::BTreeMap::new(),
            authenticated_base_olean_pins: None,
            independent_kernel_recheck: None,
            registered_in_store: false,
            registered_lean_module: None,
            store_index_blake3: None,
            release_receipt_blake3: None,
            release_receipt: None,
        };

        // 1. Linked caller with non-empty callees: MUST NOT emit unconditional `step_bound`;
        //    emits `step_bound == None` and AST-derived `caller_step_bound == Some(14)`.
        let callee = crate::pcc_linked::VerifiedLinkedCalleeInfo {
            callee_idx: 0,
            name: fnv.canonical_name.clone(),
            depth: 1,
            ssa_blake3: fnv.ssa_blake3.clone(),
            raw_text_blake3: fnv.raw_text_blake3.clone(),
            text_blake3: fnv.text_blake3.clone(),
            target_offset: 10,
            byte_len: fnv.text_bytes.len(),
            arity: fnv.arity,
            static_stack_bytes: fnv.static_stack_bytes,
            contract_blake3: None,
            contract_max_stack_bytes: None,
            selected_impl_ssa_blake3: None,
            selected_impl_text_blake3: None,
            isa_required: fnv.isa_required,
            body_subranges: fnv.body_subranges.clone(),
        };
        let site0 = crate::pcc_linked::VerifiedCallSiteInfo {
            site_id: "site_0".to_string(),
            callee_index: 0,
            callee_fn: callee.name.clone(),
            callee_code_blake3: callee.raw_text_blake3.clone(),
            callee_ssa_blake3: callee.ssa_blake3.clone(),
            callee_contract_blake3: callee.contract_blake3.clone(),
        };
        let caller_rec = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            &serde_json::to_string(&mk_linked(
                vec![callee.clone()],
                vec![site0.clone()],
                true,
                Some(14),
            ))
            .unwrap(),
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect("linked caller with callees must ingest cleanly");
        assert_eq!(
            caller_rec.step_bound, None,
            "linked caller with non-empty callees must NEVER publish caller-only steps as unconditional step_bound"
        );
        assert_eq!(caller_rec.caller_step_bound, Some(14));

        // 1b. R32 P1-A: Forged `static_step_bound` in JSON (`Some(37)` vs AST-derived `Some(14)`)
        //     MUST fail closed with `E_PCC_REPORT_STEP_BOUND_MISMATCH`!
        let err_forged_step = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            &serde_json::to_string(&mk_linked(
                vec![callee.clone()],
                vec![site0.clone()],
                true,
                Some(37),
            ))
            .unwrap(),
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect_err("forged static_step_bound on pinned linked caller MUST fail closed");
        assert_eq!(err_forged_step.code, "E_PCC_REPORT_STEP_BOUND_MISMATCH");

        // 2a. R31 P1-1: Forging `callees: []`, `call_sites: []` on composite `linked_caller`
        //     (trying to bypass layout authority AND promote caller-only steps to whole-call
        //     `step_bound`) MUST fail closed against BOTH pinned store (`E_PCC_REPORT_LAYOUT_MISMATCH`)
        //     AND `builtins_only()` (`E_PCC_REPORT_UNPINNED_OUTER_LAYOUT`)!
        let mut forged_empty_caller = mk_linked(Vec::new(), Vec::new(), true, Some(14));
        forged_empty_caller.caller_len = fn_bytes.len();
        let err_forged_pinned = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            &serde_json::to_string(&forged_empty_caller).unwrap(),
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect_err("forged callees=[] on composite linked_caller MUST fail closed against pinned store");
        assert_eq!(err_forged_pinned.code, "E_PCC_REPORT_LAYOUT_MISMATCH");

        let err_forged_unpinned = extract_verified_record_from_receipt_json(
            &elf,
            &lv,
            &serde_json::to_string(&forged_empty_caller).unwrap(),
        )
        .expect_err("forged callees=[] on unpinned linked_caller MUST fail closed");
        assert_eq!(err_forged_unpinned.code, "E_PCC_REPORT_UNPINNED_OUTER_LAYOUT");

        // 2b. Genuinely zero-callee pinned linked function with `inclusive_resource_verified == true`:
        //     caller steps == whole-call steps -> AST-derived `step_bound == Some(10)`,
        //     `caller_step_bound == None`!
        let (zero_store_dir, zero_ssa, zero_stmt, zero_authority) =
            pin_test_zero_callee_scalar("r24_p1_1_zero", "linked_zero_callee", &fn_bytes, 24);
        let mut zero_receipt = mk_linked(Vec::new(), Vec::new(), true, Some(10));
        zero_receipt.fn_name = "linked_zero_callee".to_string();
        zero_receipt.depth = 1;
        zero_receipt.ssa_blake3 = zero_ssa;
        zero_receipt.stmt_blake3 = zero_stmt;
        zero_receipt.caller_len = fn_bytes.len();
        let leaf_linked_rec = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            &serde_json::to_string(&zero_receipt).unwrap(),
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &zero_authority,
        )
        .expect("genuine pinned zero-callee linked function must ingest cleanly");
        assert_eq!(leaf_linked_rec.step_bound, Some(10));
        assert_eq!(leaf_linked_rec.caller_step_bound, None);
        let _ = fs::remove_dir_all(&zero_store_dir);

        // 2c. R32 P1-A: Compiled-in atomic leaf (`fnv1a_hash_u8`, which loops over input length)
        //     passes under `builtins_only()`, and MUST ALWAYS publish `step_bound: None,
        //     caller_step_bound: None` (NEVER copying a constant `Some(37)` from JSON)!
        let mut exec_fnv = vec![0x90u8; 128];
        exec_fnv[16..16 + fnv.text_bytes.len()].copy_from_slice(&fnv.text_bytes);
        let mut elf_fnv = make_standard_exec_elf(&exec_fnv);
        elf_fnv[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
        let lv_fnv = parse_elf64_loader_view(&elf_fnv).expect("loader view for fnv1a");
        let builtin_leaf_receipt = VerifyLinkedPccReceipt {
            fn_name: fnv.canonical_name.clone(),
            depth: 1,
            ssa_blake3: fnv.ssa_blake3.clone(),
            stmt_blake3: fnv.stmt_blake3.clone(),
            semantics_blake3: fnv.semantics_blake3.clone(),
            caller_len: fnv.text_bytes.len(),
            linked_text_len: fnv.text_bytes.len(),
            frame_bytes: 0,
            static_stack_bound_bytes: fnv.static_stack_bytes,
            linked_text_blake3: fnv.text_blake3.clone(),
            raw_linked_text_blake3: fnv.raw_text_blake3.clone(),
            verified_linked_text_hex: fnv.text_hex.clone(),
            vaddr_start: Some(0x1010),
            vaddr_end: Some(0x1010 + fnv.text_bytes.len() as u64),
            callees: Vec::new(),
            call_sites: Vec::new(),
            ..mk_linked(Vec::new(), Vec::new(), true, Some(37))
        };
        let builtin_leaf_rec = extract_verified_record_from_receipt_json(
            &elf_fnv,
            &lv_fnv,
            &serde_json::to_string(&builtin_leaf_receipt).unwrap(),
        )
        .expect("compiled-in atomic leaf fnv1a_hash_u8 passes with builtins_only()");
        assert_eq!(
            builtin_leaf_rec.step_bound, None,
            "built-in atomic leaf fnv1a_hash_u8 MUST NEVER publish a constant step_bound from JSON"
        );
        assert_eq!(builtin_leaf_rec.caller_step_bound, None);

        // 3. When `inclusive_resource_verified == false`, neither step_bound nor caller_step_bound is published.
        let unverified_res_rec = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            &serde_json::to_string(&mk_linked(vec![callee], vec![site0], false, Some(37))).unwrap(),
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect("linked function without inclusive_resource_verified must ingest cleanly");
        assert_eq!(unverified_res_rec.step_bound, None);
        assert_eq!(unverified_res_rec.caller_step_bound, None);
        let _ = fs::remove_dir_all(&store_dir);
    }

    #[test]
    fn r24_p1_3_leaf_coverage_reapplies_static_pvh_and_dynamic_symbol_extraction_policies() {
        let leaf = LeafKernel::VirtioRxConsumeValidate;
        let canonical_bytes =
            hex_to_bytes(canonical_leaf_text_hex(leaf)).expect("valid 119-byte virtio leaf");
        assert_eq!(canonical_bytes.len(), 119);
        let pinned_sem = leaf.pinned_semantics_blake3();
        let expected_ssa = compute_leaf_ssa_blake3(leaf, pinned_sem);
        let expected_stmt =
            compute_leaf_stmt_blake3(&render_leaf_verification_lean(leaf, &canonical_bytes));

        let mk_receipt = |elf_bytes: &[u8],
                          vaddr_start: u64,
                          extraction_mode: Option<&str>| VerifyLeafPccReceipt {
            schema: PCC_LEAF_RECEIPT_SCHEMA.to_string(),
            status: "verified".to_string(),
            verified: true,
            trust_model: "lean4.35+nanoda-8MB+leanchecker-paranoid".to_string(),
            leaf_name: leaf.canonical_name().to_string(),
            fn_name: leaf.canonical_name().to_string(),
            elf_path: "test.elf".to_string(),
            elf_blake3: blake3::hash(elf_bytes).to_hex().to_string(),
            extraction_mode: extraction_mode.map(str::to_string),
            vaddr_start,
            vaddr_end: vaddr_start + canonical_bytes.len() as u64,
            text_size_bytes: canonical_bytes.len(),
            text_bytes_hex: bytes_to_hex(&canonical_bytes),
            text_blake3: hash_pcc_text_bytes(&canonical_bytes),
            ssa_blake3: expected_ssa.clone(),
            stmt_blake3: expected_stmt.clone(),
            semantics_blake3: pinned_sem.to_string(),
            lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
            lean_ms: 42,
            axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
            static_stack_bound_bytes: 0,
            base_olean_pins: std::collections::BTreeMap::new(),
            authenticated_base_olean_pins: None,
            independent_kernel_recheck: Some(crate::pcc_leaf::LeafIndependentKernelReport {
                nanoda_passed: true,
                nanoda_ms: 88,
                nanoda_declarations_checked: 1500,
                nanoda_stack_size_bytes: REQUIRED_NANODA_STACK_BYTES,
                leanchecker_paranoid_passed: true,
                leanchecker_paranoid_ms: 95,
                leanchecker_paranoid_sha256: PINNED_LEANCHECKER_PARANOID_435_SHA256.to_string(),
                leanexport_ms: 12,
                exported_bytes: 40960,
                export_blake3: blake3::hash(b"r24_p1_3:export").to_hex().to_string(),
                export_format_version: "3.1.0".to_string(),
                axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
                leanexport_sha256: PINNED_LEANEXPORT_435_SHA256.to_string(),
                nanoda_sha256: PINNED_NANODA_435_SHA256.to_string(),
            }),
            leaf_manifest_blake3: None,
            release_receipt_blake3: None,
            release_receipt: None,
        };

        // (a) Valid static PVH ET_EXEC ELF with `p_paddr == p_vaddr` PASSES; mutating `p_paddr != p_vaddr`
        //     FAILS CLOSED with `E_PCC_LEAF_PADDR_VADDR_MISMATCH`!
        let offset = 0x20usize;
        let mut exec = vec![0x90u8; offset + canonical_bytes.len() + 32];
        exec[offset..offset + canonical_bytes.len()].copy_from_slice(&canonical_bytes);
        let mut pvh_elf = make_standard_exec_elf(&exec);
        pvh_elf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
        let pvh_lv = parse_elf64_loader_view(&pvh_elf).expect("loader view for valid PVH ELF");
        let vaddr = 0x1000u64 + offset as u64;

        let (r24_leaf_dir, r24_leaf_manifest) = pin_test_leaf_manifest(
            "r24_p1_3_virtio",
            vec![PinnedLeafProvenanceEntry {
                leaf_name: leaf.canonical_name().to_string(),
                stmt_blake3: expected_stmt.clone(),
                semantics_blake3: pinned_sem.to_string(),
                independent_kernel_verified: true,
                export_blake3: Some(blake3::hash(b"r24_p1_3:export").to_hex().to_string()),
            }],
        );
        let r24_authority = PinnedLayoutAuthority::builtins_only()
            .with_leaf_manifest(Some(r24_leaf_manifest));

        let ok_pvh = extract_verified_record_from_receipt_json_with_authority(
            &pvh_elf,
            &pvh_lv,
            &serde_json::to_string(&mk_receipt(
                &pvh_elf,
                vaddr,
                Some(LEAF_EXTRACTION_MODE_STATIC_PVH_VADDR),
            ))
            .unwrap(),
            true,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &r24_authority,
        )
        .expect("authentic static_pvh_vaddr VirtIO leaf receipt must pass");
        assert!(ok_pvh.independent_kernel_verified);
        assert_eq!(ok_pvh.stack_bound, Some(0));

        // Corrupt PHDR[0].p_paddr (offset 64 + 24 = 88) so p_paddr != p_vaddr!
        let mut bad_paddr_elf = pvh_elf.clone();
        bad_paddr_elf[88..96].copy_from_slice(&0x9999_0000u64.to_le_bytes());
        let bad_paddr_lv =
            parse_elf64_loader_view(&bad_paddr_elf).expect("generic loader view allows bad paddr");
        let err_paddr = extract_verified_record_from_receipt_json_with_authority(
            &bad_paddr_elf,
            &bad_paddr_lv,
            &serde_json::to_string(&mk_receipt(
                &bad_paddr_elf,
                vaddr,
                Some(LEAF_EXTRACTION_MODE_STATIC_PVH_VADDR),
            ))
            .unwrap(),
            true,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &r24_authority,
        )
        .expect_err("static_pvh_vaddr leaf receipt on p_paddr != p_vaddr ELF must fail closed");
        assert_eq!(err_paddr.code, "E_PCC_LEAF_PADDR_VADDR_MISMATCH");

        // (b) `dynamic_symbol` leaf receipt PASSES on valid dynamic symbol ELF, and FAILS CLOSED
        //     when the symbol disagrees or when applied to a static PVH ELF!
        let (dyn_elf, sym_vaddr) =
            build_valid_dynamic_symbol_elf(leaf.canonical_name(), &canonical_bytes);
        let dyn_lv = parse_elf64_loader_view(&dyn_elf).expect("loader view for valid dyn ELF");
        let ok_dyn = extract_verified_record_from_receipt_json_with_authority(
            &dyn_elf,
            &dyn_lv,
            &serde_json::to_string(&mk_receipt(
                &dyn_elf,
                sym_vaddr,
                Some(LEAF_EXTRACTION_MODE_DYNAMIC_SYMBOL),
            ))
            .unwrap(),
            true,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &r24_authority,
        )
        .expect("authentic dynamic_symbol leaf receipt must pass");
        assert!(ok_dyn.independent_kernel_verified);
        let _ = fs::remove_dir_all(&r24_leaf_dir);

        let mut wrong_sym = mk_receipt(
            &dyn_elf,
            sym_vaddr,
            Some(LEAF_EXTRACTION_MODE_DYNAMIC_SYMBOL),
        );
        wrong_sym.fn_name = "nonexistent_symbol".to_string();
        let err_wrong_sym = extract_verified_record_from_receipt_json_with_options(
            &dyn_elf,
            &dyn_lv,
            &serde_json::to_string(&wrong_sym).unwrap(),
            true,
        )
        .expect_err("dynamic_symbol leaf receipt with mismatched symbol name must fail closed");
        assert_eq!(err_wrong_sym.code, "E_PCC_REPORT_SYMBOL_MISMATCH");

        let err_dyn_on_pvh = extract_verified_record_from_receipt_json_with_options(
            &pvh_elf,
            &pvh_lv,
            &serde_json::to_string(&mk_receipt(
                &pvh_elf,
                vaddr,
                Some(LEAF_EXTRACTION_MODE_DYNAMIC_SYMBOL),
            ))
            .unwrap(),
            true,
        )
        .expect_err("dynamic_symbol leaf receipt on static PVH ELF must fail closed");
        assert_eq!(err_dyn_on_pvh.code, "E_PCC_REPORT_SYMBOL_MISMATCH");

        // (c) Missing or unknown `extraction_mode` in strict coverage MUST fail closed!
        let err_missing = extract_verified_record_from_receipt_json_with_options(
            &pvh_elf,
            &pvh_lv,
            &serde_json::to_string(&mk_receipt(&pvh_elf, vaddr, None)).unwrap(),
            true,
        )
        .expect_err("missing extraction_mode in strict coverage must fail closed");
        assert_eq!(err_missing.code, "E_PCC_LEAF_MISSING_EXTRACTION_MODE");

        let err_unknown = extract_verified_record_from_receipt_json_with_options(
            &pvh_elf,
            &pvh_lv,
            &serde_json::to_string(&mk_receipt(&pvh_elf, vaddr, Some("forged_mode"))).unwrap(),
            true,
        )
        .expect_err("unknown extraction_mode must fail closed");
        assert_eq!(err_unknown.code, "E_PCC_LEAF_INVALID_EXTRACTION_MODE");

        // Even in non-strict mode, `extraction_mode: None` MUST NOT bypass p_paddr != p_vaddr!
        let err_nonstrict_bad_paddr = extract_verified_record_from_receipt_json_with_options(
            &bad_paddr_elf,
            &bad_paddr_lv,
            &serde_json::to_string(&mk_receipt(&bad_paddr_elf, vaddr, None)).unwrap(),
            false,
        )
        .expect_err("non-strict None extraction_mode must still enforce static PVH or dynamic symbol policy");
        assert_eq!(err_nonstrict_bad_paddr.code, "E_PCC_REPORT_SYMBOL_MISMATCH");
    }

    #[test]
    fn r24_p1_4_streaming_image_id_matches_reference_and_rejects_aliased_pt_load_amplification() {
        // (a) Verify streaming `blake3::Hasher` in `parse_elf64_loader_view` produces the EXACT
        //     bit-for-bit identical `image_id` as the reference `Vec<u8>` concatenation +
        //     `blake3_domain(PCC_IMAGE_ID_DOMAIN, &hash_buf)`!
        let exec = vec![0x48u8, 0x89, 0xf8, 0xc3, 0x90, 0x90, 0x90, 0x90];
        let elf = make_standard_exec_elf(&exec);
        let lv = parse_elf64_loader_view(&elf).expect("parse normal elf");

        let mut ref_buf = Vec::new();
        ref_buf.extend_from_slice(&elf[0..16]);
        ref_buf.extend_from_slice(&read_u16_le(&elf, 16).unwrap().to_le_bytes()); // e_type
        ref_buf.extend_from_slice(&read_u16_le(&elf, 18).unwrap().to_le_bytes()); // e_machine
        ref_buf.extend_from_slice(&read_u32_le(&elf, 20).unwrap().to_le_bytes()); // e_version
        ref_buf.extend_from_slice(&read_u64_le(&elf, 24).unwrap().to_le_bytes()); // e_entry
        ref_buf.extend_from_slice(&read_u32_le(&elf, 48).unwrap().to_le_bytes()); // e_flags
        ref_buf.extend_from_slice(&read_u16_le(&elf, 52).unwrap().to_le_bytes()); // e_ehsize
        ref_buf.extend_from_slice(&read_u16_le(&elf, 54).unwrap().to_le_bytes()); // e_phentsize
        let phoff = read_u64_le(&elf, 32).unwrap() as usize;
        let phentsize = read_u16_le(&elf, 54).unwrap() as usize;
        let phnum = read_u16_le(&elf, 56).unwrap() as usize;
        let mut load_and_note = Vec::new();
        let mut loads = Vec::new();
        for i in 0..phnum {
            let b = phoff + i * phentsize;
            let p_type = read_u32_le(&elf, b).unwrap();
            let entry = (
                p_type,
                read_u32_le(&elf, b + 4).unwrap(),
                read_u64_le(&elf, b + 8).unwrap(),
                read_u64_le(&elf, b + 16).unwrap(),
                read_u64_le(&elf, b + 24).unwrap(),
                read_u64_le(&elf, b + 32).unwrap(),
                read_u64_le(&elf, b + 40).unwrap(),
                read_u64_le(&elf, b + 48).unwrap(),
            );
            if matches!(p_type, PT_LOAD | PT_NOTE) {
                load_and_note.push(entry);
            }
            if p_type == PT_LOAD {
                loads.push(entry);
            }
        }
        ref_buf.extend_from_slice(&(load_and_note.len() as u64).to_le_bytes());
        for (ty, fl, off, va, pa, fsz, msz, al) in &load_and_note {
            ref_buf.extend_from_slice(&ty.to_le_bytes());
            ref_buf.extend_from_slice(&fl.to_le_bytes());
            ref_buf.extend_from_slice(&off.to_le_bytes());
            ref_buf.extend_from_slice(&va.to_le_bytes());
            ref_buf.extend_from_slice(&pa.to_le_bytes());
            ref_buf.extend_from_slice(&fsz.to_le_bytes());
            ref_buf.extend_from_slice(&msz.to_le_bytes());
            ref_buf.extend_from_slice(&al.to_le_bytes());
        }
        ref_buf.extend_from_slice(&(loads.len() as u64).to_le_bytes());
        for (_, _, off, va, _, fsz, _, _) in &loads {
            ref_buf.extend_from_slice(&va.to_le_bytes());
            ref_buf.extend_from_slice(&fsz.to_le_bytes());
            ref_buf.extend_from_slice(&elf[*off as usize..(*off + *fsz) as usize]);
        }
        let expected_image_id = blake3_domain(PCC_IMAGE_ID_DOMAIN, &ref_buf);
        assert_eq!(
            lv.image_id, expected_image_id,
            "streaming BLAKE3 image_id must be bit-for-bit identical to prior Vec-buffered digest"
        );

        // (b) An ELF with many non-overlapping virtual PT_LOAD segments all aliasing the SAME
        //     file bytes (exceeding 2x file size budget) MUST fail closed with
        //     `E_PCC_ELF_HASH_BUDGET_EXCEEDED` without large allocation!
        let payload = vec![0x90u8; 4096];
        let mut aliased_phdrs = Vec::new();
        for seg_idx in 0u64..8 {
            aliased_phdrs.push(SynthPhdr {
                p_type: PT_LOAD,
                p_flags: 4, // RO
                p_offset: 0x1000,
                p_vaddr: 0x10_0000 + seg_idx * 0x10_000,
                p_filesz: 4096,
                p_memsz: 4096,
            });
        }
        let aliased_elf = build_stripped_elf64(&aliased_phdrs, &[(0x1000, &payload)]);
        // 8 * 4096 = 32768 B mapped from an 8192 B file (4x amplification > 2x budget!).
        let err = parse_elf64_loader_view(&aliased_elf)
            .expect_err("aliased PT_LOAD memory amplification must fail closed");
        assert_eq!(err.code, "E_PCC_ELF_HASH_BUDGET_EXCEEDED");
    }

    #[test]
    fn r24_p2_2_leaf_coverage_rejects_tampered_static_stack_bound_bytes() {
        let leaf = LeafKernel::VirtioRxRecycleAvail;
        let canonical_bytes =
            hex_to_bytes(canonical_leaf_text_hex(leaf)).expect("valid 84-byte virtio leaf");
        assert_eq!(canonical_bytes.len(), 84);
        let offset = 0x20usize;
        let mut exec = vec![0x90u8; offset + canonical_bytes.len() + 32];
        exec[offset..offset + canonical_bytes.len()].copy_from_slice(&canonical_bytes);
        let mut elf = make_standard_exec_elf(&exec);
        elf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
        let lv = parse_elf64_loader_view(&elf).expect("loader view");

        let pinned_sem = leaf.pinned_semantics_blake3();
        let vaddr_start = 0x1000u64 + offset as u64;
        let tampered_receipt = VerifyLeafPccReceipt {
            schema: PCC_LEAF_RECEIPT_SCHEMA.to_string(),
            status: "verified".to_string(),
            verified: true,
            trust_model: "lean4.35+nanoda-8MB+leanchecker-paranoid".to_string(),
            leaf_name: leaf.canonical_name().to_string(),
            fn_name: leaf.canonical_name().to_string(),
            elf_path: "unikernel.elf".to_string(),
            elf_blake3: blake3::hash(&elf).to_hex().to_string(),
            extraction_mode: Some(LEAF_EXTRACTION_MODE_STATIC_PVH_VADDR.to_string()),
            vaddr_start,
            vaddr_end: vaddr_start + canonical_bytes.len() as u64,
            text_size_bytes: canonical_bytes.len(),
            text_bytes_hex: bytes_to_hex(&canonical_bytes),
            text_blake3: hash_pcc_text_bytes(&canonical_bytes),
            ssa_blake3: compute_leaf_ssa_blake3(leaf, pinned_sem),
            stmt_blake3: compute_leaf_stmt_blake3(&render_leaf_verification_lean(
                leaf,
                &canonical_bytes,
            )),
            semantics_blake3: pinned_sem.to_string(),
            lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
            lean_ms: 42,
            axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
            static_stack_bound_bytes: 64, // tampered: canonical bound is 0!
            base_olean_pins: std::collections::BTreeMap::new(),
            authenticated_base_olean_pins: None,
            independent_kernel_recheck: Some(crate::pcc_leaf::LeafIndependentKernelReport {
                nanoda_passed: true,
                nanoda_ms: 88,
                nanoda_declarations_checked: 1500,
                nanoda_stack_size_bytes: REQUIRED_NANODA_STACK_BYTES,
                leanchecker_paranoid_passed: true,
                leanchecker_paranoid_ms: 95,
                leanchecker_paranoid_sha256: PINNED_LEANCHECKER_PARANOID_435_SHA256.to_string(),
                leanexport_ms: 12,
                exported_bytes: 40960,
                export_blake3: blake3::hash(b"r24_p2_2:export").to_hex().to_string(),
                export_format_version: "3.1.0".to_string(),
                axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
                leanexport_sha256: PINNED_LEANEXPORT_435_SHA256.to_string(),
                nanoda_sha256: PINNED_NANODA_435_SHA256.to_string(),
            }),
            leaf_manifest_blake3: None,
            release_receipt_blake3: None,
            release_receipt: None,
        };
        let err = extract_verified_record_from_receipt_json_with_options(
            &elf,
            &lv,
            &serde_json::to_string(&tampered_receipt).unwrap(),
            true,
        )
        .expect_err("tampered leaf static_stack_bound_bytes must fail closed");
        assert_eq!(err.code, "E_PCC_UNVERIFIED_RECEIPT");
    }

    #[test]
    fn r22_validate_non_placeholder_digest_rejects_whitespace_and_uppercase() {
        let valid = blake3::hash(b"canonical-lowercase-digest").to_hex().to_string();
        assert_eq!(valid.len(), 64);
        validate_non_placeholder_digest(&valid, "test_digest")
            .expect("exact 64-lowercase-hex digest must pass");

        let leading_ws = format!(" {valid}");
        let trailing_ws = format!("{valid}\n");
        let uppercase = valid.to_ascii_uppercase();
        for bad in [&leading_ws, &trailing_ws, &uppercase] {
            let err = validate_non_placeholder_digest(bad, "test_digest")
                .expect_err("whitespace-padded or uppercase digest must fail closed");
            assert_eq!(err.code, "E_PCC_PLACEHOLDER_DIGEST");
        }
    }

    #[test]
    fn r25_p1_1_coverage_rejects_contradictory_empty_callees_with_nonempty_call_sites() {
        let mut exec = vec![0x90u8; 96];
        let fn_bytes = [0x48u8, 0x89, 0xf8, 0xc3, 0x90, 0x90, 0x90, 0x90];
        exec[16..24].copy_from_slice(&fn_bytes);
        let mut elf = make_standard_exec_elf(&exec);
        elf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
        let lv = parse_elf64_loader_view(&elf).expect("loader view");
        let raw_hash = blake3::hash(&fn_bytes).to_hex().to_string();
        let dom_hash = hash_pcc_text_bytes(&fn_bytes);

        let callee0 = VerifiedLinkedCalleeInfo {
            callee_idx: 0,
            name: "fnv1a_hash_u8".to_string(),
            depth: 1,
            ssa_blake3: blake3::hash(b"r25_p1_1:c0:ssa").to_hex().to_string(),
            raw_text_blake3: blake3::hash(b"r25_p1_1:c0:raw").to_hex().to_string(),
            text_blake3: blake3::hash(b"r25_p1_1:c0:text").to_hex().to_string(),
            target_offset: 8,
            byte_len: 47,
            arity: 2,
            static_stack_bytes: 0,
            contract_blake3: None,
            contract_max_stack_bytes: None,
            selected_impl_ssa_blake3: None,
            selected_impl_text_blake3: None,
            isa_required: noble_ssa::nssa_call_ir::IsaRequirement::BaselineX86_64,
            body_subranges: vec![CodeBodySubrange {
                start_offset: 0,
                end_offset: 47,
            }],
        };
        let callee1 = VerifiedLinkedCalleeInfo {
            callee_idx: 1,
            name: "bytes_eq_avx512".to_string(),
            depth: 1,
            ssa_blake3: blake3::hash(b"r25_p1_1:c1:ssa").to_hex().to_string(),
            raw_text_blake3: blake3::hash(b"r25_p1_1:c1:raw").to_hex().to_string(),
            text_blake3: blake3::hash(b"r25_p1_1:c1:text").to_hex().to_string(),
            target_offset: 64,
            byte_len: 134,
            arity: 3,
            static_stack_bytes: 0,
            contract_blake3: None,
            contract_max_stack_bytes: None,
            selected_impl_ssa_blake3: None,
            selected_impl_text_blake3: None,
            isa_required: noble_ssa::nssa_call_ir::IsaRequirement::BaselineX86_64,
            body_subranges: vec![CodeBodySubrange {
                start_offset: 0,
                end_offset: 134,
            }],
        };
        let site0 = VerifiedCallSiteInfo {
            site_id: "site_0".to_string(),
            callee_index: 0,
            callee_fn: callee0.name.clone(),
            callee_code_blake3: callee0.raw_text_blake3.clone(),
            callee_ssa_blake3: callee0.ssa_blake3.clone(),
            callee_contract_blake3: None,
        };

        let mk_receipt = |callees: Vec<VerifiedLinkedCalleeInfo>,
                          call_sites: Vec<VerifiedCallSiteInfo>| VerifyLinkedPccReceipt {
            schema: PCC_LINKED_RECEIPT_SCHEMA.to_string(),
            status: "verified".to_string(),
            verified: true,
            trust_model: "lean4.35-only".to_string(),
            fn_name: "linked_caller".to_string(),
            depth: 2,
            ssa_blake3: blake3::hash(b"r25_p1_1:ssa").to_hex().to_string(),
            stmt_blake3: blake3::hash(b"r25_p1_1:stmt").to_hex().to_string(),
            semantics_blake3: PINNED_CALL_LINK_SEMANTICS_BLAKE3.to_string(),
            caller_len: 8,
            linked_text_len: 8,
            frame_bytes: 16,
            static_stack_bound_bytes: 24,
            linked_text_blake3: dom_hash.clone(),
            raw_linked_text_blake3: raw_hash.clone(),
            verified_linked_text_hex: bytes_to_hex(&fn_bytes),
            vaddr_start: Some(0x1010),
            vaddr_end: Some(0x1018),
            static_step_bound: Some(37),
            callees,
            call_sites,
            transitive_isa_required: Vec::new(),
            lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
            lean_ms: 10,
            axioms: vec!["propext".to_string()],
            inclusive_resource_verified: true,
            entry_pre_nonvacuous_verified: true,
            base_olean_pins: std::collections::BTreeMap::new(),
            authenticated_base_olean_pins: None,
            independent_kernel_recheck: None,
            registered_in_store: false,
            registered_lean_module: None,
            store_index_blake3: None,
            release_receipt_blake3: None,
            release_receipt: None,
        };

        // 1. Contradictory `callees: []` with non-empty `call_sites` MUST fail closed!
        let err_empty_callees = extract_verified_record_from_receipt_json(
            &elf,
            &lv,
            &serde_json::to_string(&mk_receipt(Vec::new(), vec![site0.clone()])).unwrap(),
        )
        .expect_err("empty callees with non-empty call_sites must fail closed");
        assert_eq!(err_empty_callees.code, "E_PCC_REPORT_CALL_SITE_MISMATCH");

        // 2. Contradictory non-empty `callees` with empty `call_sites` MUST fail closed!
        let err_empty_sites = extract_verified_record_from_receipt_json(
            &elf,
            &lv,
            &serde_json::to_string(&mk_receipt(vec![callee0.clone()], Vec::new())).unwrap(),
        )
        .expect_err("non-empty callees with empty call_sites must fail closed");
        assert_eq!(err_empty_sites.code, "E_PCC_REPORT_CALL_SITE_MISMATCH");

        // 3. Non-sequential `site_1` ordinal MUST fail closed!
        let mut bad_ordinal = site0.clone();
        bad_ordinal.site_id = "site_1".to_string();
        let err_ord = extract_verified_record_from_receipt_json(
            &elf,
            &lv,
            &serde_json::to_string(&mk_receipt(vec![callee0.clone()], vec![bad_ordinal])).unwrap(),
        )
        .expect_err("non-sequential site_id ordinal must fail closed");
        assert_eq!(err_ord.code, "E_PCC_REPORT_CALL_SITE_MISMATCH");

        // 4. Out-of-bounds `callee_index` MUST fail closed!
        let mut bad_idx = site0.clone();
        bad_idx.callee_index = 1;
        let err_oob = extract_verified_record_from_receipt_json(
            &elf,
            &lv,
            &serde_json::to_string(&mk_receipt(vec![callee0.clone()], vec![bad_idx])).unwrap(),
        )
        .expect_err("out-of-bounds callee_index must fail closed");
        assert_eq!(err_oob.code, "E_PCC_REPORT_CALL_SITE_MISMATCH");

        // 5. Mismatched callee fn / code / SSA / contract hash MUST fail closed!
        let mut bad_code = site0.clone();
        bad_code.callee_code_blake3 = blake3::hash(b"wrong:code").to_hex().to_string();
        let err_code = extract_verified_record_from_receipt_json(
            &elf,
            &lv,
            &serde_json::to_string(&mk_receipt(vec![callee0.clone()], vec![bad_code])).unwrap(),
        )
        .expect_err("mismatched callee_code_blake3 must fail closed");
        assert_eq!(err_code.code, "E_PCC_REPORT_CALL_SITE_MISMATCH");

        let mut bad_contract = site0.clone();
        bad_contract.callee_contract_blake3 =
            Some(blake3::hash(b"wrong:contract").to_hex().to_string());
        let err_contract = extract_verified_record_from_receipt_json(
            &elf,
            &lv,
            &serde_json::to_string(&mk_receipt(vec![callee0.clone()], vec![bad_contract])).unwrap(),
        )
        .expect_err("mismatched callee_contract_blake3 must fail closed");
        assert_eq!(err_contract.code, "E_PCC_REPORT_CALL_SITE_MISMATCH");

        // 6. Unreferenced callee (callees=[c0, c1], call_sites=[site0 -> c0]) MUST fail closed!
        let err_unreferenced = extract_verified_record_from_receipt_json(
            &elf,
            &lv,
            &serde_json::to_string(&mk_receipt(vec![callee0.clone(), callee1], vec![site0.clone()]))
                .unwrap(),
        )
        .expect_err("unreferenced callee must fail closed");
        assert_eq!(err_unreferenced.code, "E_PCC_REPORT_CALL_SITE_MISMATCH");

        // 6b. R31 P2: Mismatched `callee.callee_idx != idx` on linked receipt MUST fail closed!
        let mut bad_callee_idx = callee0;
        bad_callee_idx.callee_idx = 7;
        let err_bad_callee_idx = extract_verified_record_from_receipt_json(
            &elf,
            &lv,
            &serde_json::to_string(&mk_receipt(vec![bad_callee_idx], vec![site0])).unwrap(),
        )
        .expect_err("mismatched linked callee.callee_idx must fail closed");
        assert_eq!(err_bad_callee_idx.code, "E_PCC_REPORT_CALL_SITE_MISMATCH");

        // 7. StoreWorld receipt call_sites/callees contradictions MUST ALSO fail closed with
        //    `E_PCC_REPORT_CALL_SITE_MISMATCH` (`R30 P2-B`)!
        let elf_b3 = blake3::hash(&elf).to_hex().to_string();
        let sw_c0 = VerifiedStoreWorldCalleeInfo {
            callee_idx: 0,
            name: "fnv1a_hash_u8".to_string(),
            builtin_kind: None,
            ssa_blake3: blake3::hash(b"r30_p2_b:sw:c0:ssa").to_hex().to_string(),
            raw_text_blake3: blake3::hash(b"r30_p2_b:sw:c0:raw").to_hex().to_string(),
            text_blake3: blake3::hash(b"r30_p2_b:sw:c0:text").to_hex().to_string(),
            target_offset: 8,
            byte_len: 47,
            arity: 2,
            static_stack_bytes: 0,
            isa_required: Vec::new(),
            body_subranges: vec![CodeBodySubrange {
                start_offset: 0,
                end_offset: 47,
            }],
        };
        let sw_site0 = VerifiedCallSiteInfo {
            site_id: "site_0".to_string(),
            callee_index: 0,
            callee_fn: sw_c0.name.clone(),
            callee_code_blake3: sw_c0.raw_text_blake3.clone(),
            callee_ssa_blake3: sw_c0.ssa_blake3.clone(),
            callee_contract_blake3: None,
        };
        let mk_sw = |callees: Vec<VerifiedStoreWorldCalleeInfo>,
                     call_sites: Vec<VerifiedCallSiteInfo>| VerifyStoreWorldPccReceipt {
            schema: PCC_STORE_WORLD_RECEIPT_SCHEMA.to_string(),
            status: "verified".to_string(),
            verified: true,
            trust_model: "lean4.35-only".to_string(),
            program: "ssa:sw_caller".to_string(),
            fn_name: "sw_caller".to_string(),
            ssa_blake3: Some(blake3::hash(b"r30_p2_b:sw:ssa").to_hex().to_string()),
            stmt_blake3: blake3::hash(b"r30_p2_b:sw:stmt").to_hex().to_string(),
            semantics_blake3: PINNED_STORE_WORLD_SEMANTICS_BLAKE3.to_string(),
            elf_blake3: elf_b3.clone(),
            extraction_mode: Some(StoreWorldExtractionMode::StaticPvhVaddr),
            caller_len: 8,
            linked_text_len: 8,
            frame_bytes: 96,
            static_stack_bound_bytes: 104,
            linked_text_blake3: dom_hash.clone(),
            raw_linked_text_blake3: raw_hash.clone(),
            verified_linked_text_hex: bytes_to_hex(&fn_bytes),
            vaddr_start: 0x1010,
            vaddr_end: 0x1018,
            callees,
            call_sites,
            transitive_isa_required: Vec::new(),
            lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
            lean_ms: 10,
            axioms: vec!["propext".to_string()],
            inclusive_resource_verified: true,
            entry_pre_nonvacuous_verified: true,
            base_olean_pins: std::collections::BTreeMap::new(),
            authenticated_base_olean_pins: None,
            independent_kernel_recheck: None,
            builtin_manifest_blake3: None,
            base_cert_blake3: None,
            release_receipt_blake3: None,
            release_receipt: None,
        };
        let err_sw_empty_callees = extract_verified_record_from_receipt_json(
            &elf,
            &lv,
            &serde_json::to_string(&mk_sw(Vec::new(), vec![sw_site0.clone()])).unwrap(),
        )
        .expect_err("StoreWorld empty callees with non-empty call_sites must fail closed");
        assert_eq!(err_sw_empty_callees.code, "E_PCC_REPORT_CALL_SITE_MISMATCH");

        let err_sw_empty_sites = extract_verified_record_from_receipt_json(
            &elf,
            &lv,
            &serde_json::to_string(&mk_sw(vec![sw_c0.clone()], Vec::new())).unwrap(),
        )
        .expect_err("StoreWorld non-empty callees with empty call_sites must fail closed");
        assert_eq!(err_sw_empty_sites.code, "E_PCC_REPORT_CALL_SITE_MISMATCH");

        let mut sw_bad_ssa = sw_site0.clone();
        sw_bad_ssa.callee_ssa_blake3 = blake3::hash(b"wrong:sw:ssa").to_hex().to_string();
        let err_sw_bad_ssa = extract_verified_record_from_receipt_json(
            &elf,
            &lv,
            &serde_json::to_string(&mk_sw(vec![sw_c0.clone()], vec![sw_bad_ssa])).unwrap(),
        )
        .expect_err("StoreWorld call_site referencing wrong callee_ssa_blake3 must fail closed");
        assert_eq!(err_sw_bad_ssa.code, "E_PCC_REPORT_CALL_SITE_MISMATCH");

        // R31 P2: Mismatched `callee.callee_idx != idx` on StoreWorld receipt MUST fail closed!
        let mut sw_bad_callee_idx = sw_c0;
        sw_bad_callee_idx.callee_idx = 3;
        let err_sw_bad_idx = extract_verified_record_from_receipt_json(
            &elf,
            &lv,
            &serde_json::to_string(&mk_sw(vec![sw_bad_callee_idx], vec![sw_site0])).unwrap(),
        )
        .expect_err("mismatched StoreWorld callee.callee_idx must fail closed");
        assert_eq!(err_sw_bad_idx.code, "E_PCC_REPORT_CALL_SITE_MISMATCH");
    }

    #[test]
    fn r25_p1_2_coverage_gate_rejects_total_exec_mismatch_and_out_of_segment_verified_range() {
        let exec = vec![0x90u8; 100];
        let elf = make_standard_exec_elf(&exec);
        let rec = VerifiedFunctionRecord {
            fn_name: "slot0".to_string(),
            vaddr_start: 0x1000,
            vaddr_end: 0x1040, // 64 verified, 36 unverified
            verified_code_ranges: vec![VaddrRange {
                vaddr_start: 0x1000,
                vaddr_end: 0x1040,
            }],
            code_blake3: blake3::hash(&exec[0..64]).to_hex().to_string(),
            ssa_blake3: blake3::hash(b"r25_p1_2:ssa").to_hex().to_string(),
            contract_hash: blake3::hash(b"r25_p1_2:contract").to_hex().to_string(),
            stack_bound: Some(16),
            step_bound: None,
            caller_step_bound: None,
            bounded_step_bound: None,
            proof_scope: None,
            callee_hashes: Vec::new(),
            independent_kernel_verified: true,
        };
        let baseline = compute_coverage_report(&elf, vec![rec]).expect("baseline");
        assert_eq!(baseline.total_exec_bytes, 100);
        assert_eq!(baseline.verified_exec_bytes, 64);
        assert_eq!(baseline.unverified_text_bytes, 36);

        // (a) Disk report where `exec_segments` sum (164) > `total_exec_bytes` (100) MUST fail closed
        //     with `E_PCC_COVERAGE_TOTAL_EXEC_MISMATCH`!
        let mut forged_total = baseline.clone();
        forged_total.exec_segments.push(ExecSegmentRange {
            p_vaddr: 0x2000,
            p_offset: 0x2000,
            p_filesz: 64,
            p_memsz: 64,
            p_flags: 4 | PF_X,
        });
        let err_total = check_coverage_gate(&forged_total, &baseline)
            .expect_err("exec_segments sum != total_exec_bytes must fail closed");
        assert_eq!(err_total.error.code, "E_PCC_COVERAGE_TOTAL_EXEC_MISMATCH");

        // Also check when `total_exec_bytes` is deflated relative to a single segment's `p_filesz`
        // (with `unverified_text_bytes` correspondingly deflated to cheat the monotonicity gate!).
        let mut deflated_total = baseline.clone();
        deflated_total.total_exec_bytes = 80;
        deflated_total.unverified_text_bytes = 16;
        let err_deflated = check_coverage_gate(&deflated_total, &baseline)
            .expect_err("deflated total_exec_bytes must fail closed");
        assert_eq!(err_deflated.error.code, "E_PCC_COVERAGE_TOTAL_EXEC_MISMATCH");

        // (b) Disk report where a `verified_functions` interval lies outside `exec_segments`
        //     (both completely outside AND extending past `p_filesz` into BSS `p_memsz`) MUST fail
        //     closed with `E_PCC_VERIFIED_RANGE_OUTSIDE_EXEC_SEGMENT`!
        let mut outside_seg = baseline.clone();
        outside_seg.verified_functions[0].vaddr_start = 0x9000;
        outside_seg.verified_functions[0].vaddr_end = 0x9040;
        outside_seg.merged_verified_ranges = vec![VaddrRange {
            vaddr_start: 0x9000,
            vaddr_end: 0x9040,
        }];
        let err_outside = check_coverage_gate(&outside_seg, &baseline)
            .expect_err("verified range outside exec_segments must fail closed");
        assert_eq!(
            err_outside.error.code,
            "E_PCC_VERIFIED_RANGE_OUTSIDE_EXEC_SEGMENT"
        );

        let mut into_bss = baseline.clone();
        into_bss.exec_segments[0].p_memsz = 256; // file-backed ends at 0x1064, mem ends at 0x1100
        into_bss.verified_functions[0].vaddr_start = 0x1040;
        into_bss.verified_functions[0].vaddr_end = 0x1080; // crosses past 0x1064 into BSS!
        into_bss.merged_verified_ranges = vec![VaddrRange {
            vaddr_start: 0x1040,
            vaddr_end: 0x1080,
        }];
        let err_bss = check_coverage_gate(&into_bss, &baseline)
            .expect_err("verified range spilling into non-file-backed BSS must fail closed");
        assert_eq!(
            err_bss.error.code,
            "E_PCC_VERIFIED_RANGE_OUTSIDE_EXEC_SEGMENT"
        );

        // (c) Overlapping `exec_segments` MUST fail closed with `E_PCC_INVALID_COVERAGE_REPORT`!
        let mut overlapping_segs = baseline.clone();
        overlapping_segs.exec_segments.push(ExecSegmentRange {
            p_vaddr: 0x1030,
            p_offset: 0x2000,
            p_filesz: 32,
            p_memsz: 32,
            p_flags: 4 | PF_X,
        });
        overlapping_segs.total_exec_bytes = 132;
        overlapping_segs.unverified_text_bytes = 68;
        let err_overlap = check_coverage_gate(&overlapping_segs, &baseline)
            .expect_err("overlapping exec_segments must fail closed");
        assert_eq!(err_overlap.error.code, "E_PCC_INVALID_COVERAGE_REPORT");
    }

    #[test]
    fn r25_p1_3_ambiguity_detection_and_half_vaddr_pair_rejection() {
        // (a) Repeated pattern inside PF_X returns `E_PCC_AMBIGUOUS_RECEIPT_VADDR` immediately
        //     in O(1) memory without accumulating matches.
        let pattern = [0x48u8, 0x89, 0xf8, 0xc3];
        let mut repeated_exec = vec![0x90u8; 4096];
        for chunk_off in (0..4096).step_by(16) {
            repeated_exec[chunk_off..chunk_off + 4].copy_from_slice(&pattern);
        }
        let elf_rep = make_standard_exec_elf(&repeated_exec);
        let lv_rep = parse_elf64_loader_view(&elf_rep).expect("loader view");
        let err_ambig =
            locate_unique_bytes_in_exec_segments(&elf_rep, &lv_rep.exec_segments, &pattern)
                .expect_err("repeated pattern must fail closed with E_PCC_AMBIGUOUS_RECEIPT_VADDR");
        assert_eq!(err_ambig.code, "E_PCC_AMBIGUOUS_RECEIPT_VADDR");
        assert!(
            err_ambig.message.contains("0x1000") && err_ambig.message.contains("0x1010"),
            "ambiguity error should report first two matches immediately: {}",
            err_ambig.message
        );

        // (b) Half-present vaddr pairs `(Some(_), None)` and `(None, Some(_))` MUST fail closed
        //     with `E_PCC_HALF_VADDR_PAIR` instead of silently falling back to byte search!
        let mut unique_exec = vec![0x90u8; 96];
        let fn_bytes = [0x48u8, 0x89, 0xf8, 0x48, 0x01, 0xf0, 0xc3, 0x90];
        unique_exec[16..24].copy_from_slice(&fn_bytes);
        let mut elf = make_standard_exec_elf(&unique_exec);
        elf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
        let lv = parse_elf64_loader_view(&elf).expect("loader view");
        let raw_hash = blake3::hash(&fn_bytes).to_hex().to_string();
        let dom_hash = hash_pcc_text_bytes(&fn_bytes);
        let (store_dir, half_vaddr_ssa, half_vaddr_stmt, authority) =
            pin_test_zero_callee_scalar("r25_p1_3_half_vaddr", "half_vaddr_fn", &fn_bytes, 0);

        let mk_vaddr_receipt = |vaddr_start: Option<u64>, vaddr_end: Option<u64>| {
            VerifyLinkedPccReceipt {
                schema: PCC_LINKED_RECEIPT_SCHEMA.to_string(),
                status: "verified".to_string(),
                verified: true,
                trust_model: "lean4.35-only".to_string(),
                fn_name: "half_vaddr_fn".to_string(),
                depth: 1,
                ssa_blake3: half_vaddr_ssa.clone(),
                stmt_blake3: half_vaddr_stmt.clone(),
                semantics_blake3: PINNED_CALL_LINK_SEMANTICS_BLAKE3.to_string(),
                caller_len: 8,
                linked_text_len: 8,
                frame_bytes: 0,
                static_stack_bound_bytes: 0,
                linked_text_blake3: dom_hash.clone(),
                raw_linked_text_blake3: raw_hash.clone(),
                verified_linked_text_hex: bytes_to_hex(&fn_bytes),
                vaddr_start,
                vaddr_end,
                static_step_bound: Some(10),
                callees: Vec::new(),
                call_sites: Vec::new(),
                transitive_isa_required: Vec::new(),
                lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
                lean_ms: 10,
                axioms: vec!["propext".to_string()],
                inclusive_resource_verified: true,
                entry_pre_nonvacuous_verified: true,
                base_olean_pins: std::collections::BTreeMap::new(),
                authenticated_base_olean_pins: None,
                independent_kernel_recheck: None,
                registered_in_store: false,
                registered_lean_module: None,
                store_index_blake3: None,
                release_receipt_blake3: None,
                release_receipt: None,
            }
        };

        // Sanity: `(None, None)` succeeds via unique byte search when anchored in pinned store.
        let rec_none = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            &serde_json::to_string(&mk_vaddr_receipt(None, None)).unwrap(),
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect("(None, None) with unique bytes should resolve via byte search");
        assert_eq!(rec_none.vaddr_start, 0x1010);
        assert_eq!(rec_none.vaddr_end, 0x1018);

        // `(Some(0x1000), None)` MUST fail closed with `E_PCC_HALF_VADDR_PAIR`!
        let err_start_only = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            &serde_json::to_string(&mk_vaddr_receipt(Some(0x1000), None)).unwrap(),
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect_err("(Some(0x1000), None) must fail closed");
        assert_eq!(err_start_only.code, "E_PCC_HALF_VADDR_PAIR");

        // `(None, Some(0x1020))` MUST fail closed with `E_PCC_HALF_VADDR_PAIR`!
        let err_end_only = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            &serde_json::to_string(&mk_vaddr_receipt(None, Some(0x1020))).unwrap(),
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect_err("(None, Some(0x1020)) must fail closed");
        assert_eq!(err_end_only.code, "E_PCC_HALF_VADDR_PAIR");
        let _ = fs::remove_dir_all(&store_dir);
    }

    /// Build a loader-valid `ET_DYN` ELF64 with optional `.rela.dyn` + `DT_RELA`/`DT_RELASZ`/`DT_RELAENT`
    /// entries so R26 P1-1 tests can inject intersecting relocations (`E_PCC_RELOC_IN_FUNC`).
    fn build_valid_dynamic_symbol_elf_with_rela(
        sym_name: &str,
        text_bytes: &[u8],
        rela_entries: &[(u64, u64)],
    ) -> (Vec<u8>, u64) {
        let text_vaddr: u64 = 0x1000;
        let text_off: usize = 0x1000;

        let mut dynstr = vec![0u8];
        let sym_name_off = dynstr.len() as u32;
        dynstr.extend_from_slice(sym_name.as_bytes());
        dynstr.push(0);

        let mut dynsym = vec![0u8; 48];
        dynsym[24..28].copy_from_slice(&sym_name_off.to_le_bytes());
        dynsym[28] = (1 << 4) | 2; // STB_GLOBAL | STT_FUNC
        dynsym[29] = 0; // STV_DEFAULT
        dynsym[30..32].copy_from_slice(&3u16.to_le_bytes()); // shndx = 3 (.text)
        dynsym[32..40].copy_from_slice(&text_vaddr.to_le_bytes());
        dynsym[40..48].copy_from_slice(&(text_bytes.len() as u64).to_le_bytes());

        let dynsym_off: usize = 0x200;
        let hash_off: usize = 0x240;
        let dynstr_off: usize = 0x280;
        let rela_off: usize = 0x300;
        // SysV DT_HASH matching dynsym_count = 2 (nbucket = 1, nchain = 2, buckets = [1], chains = [0, 0]).
        let mut sysv_hash = Vec::with_capacity(20);
        for word in [1u32, 2u32, 1u32, 0u32, 0u32] {
            sysv_hash.extend_from_slice(&word.to_le_bytes());
        }
        let mut rela_bytes = Vec::with_capacity(rela_entries.len() * 24);
        for &(r_offset, r_info) in rela_entries {
            rela_bytes.extend_from_slice(&r_offset.to_le_bytes());
            rela_bytes.extend_from_slice(&r_info.to_le_bytes());
            rela_bytes.extend_from_slice(&0i64.to_le_bytes()); // r_addend
        }

        let dynamic_off: usize = 0x380;
        let mut dyn_entries = vec![
            (4u64, hash_off as u64),      // DT_HASH
            (6u64, dynsym_off as u64),    // DT_SYMTAB
            (5u64, dynstr_off as u64),    // DT_STRTAB
            (10u64, dynstr.len() as u64), // DT_STRSZ
            (11u64, 24u64),               // DT_SYMENT
        ];
        if !rela_entries.is_empty() {
            dyn_entries.push((7u64, rela_off as u64)); // DT_RELA
            dyn_entries.push((8u64, rela_bytes.len() as u64)); // DT_RELASZ
            dyn_entries.push((9u64, 24u64)); // DT_RELAENT
        }
        dyn_entries.push((0u64, 0u64)); // DT_NULL
        let mut dyn_bytes = Vec::with_capacity(dyn_entries.len() * 16);
        for (tag, val) in dyn_entries {
            dyn_bytes.extend_from_slice(&tag.to_le_bytes());
            dyn_bytes.extend_from_slice(&val.to_le_bytes());
        }

        let mut shstrtab = vec![0u8];
        let mut add_shstr = |s: &str| -> u32 {
            let o = shstrtab.len() as u32;
            shstrtab.extend_from_slice(s.as_bytes());
            shstrtab.push(0);
            o
        };
        let sh_dynsym_name = add_shstr(".dynsym");
        let sh_dynstr_name = add_shstr(".dynstr");
        let sh_text_name = add_shstr(".text");
        let sh_dynamic_name = add_shstr(".dynamic");
        let sh_rela_name = if rela_entries.is_empty() {
            0
        } else {
            add_shstr(".rela.dyn")
        };
        let sh_shstrtab_name = add_shstr(".shstrtab");

        let shstrtab_off = (text_off + text_bytes.len() + 15) & !15;
        let shoff = (shstrtab_off + shstrtab.len() + 15) & !15;
        let num_shdrs = if rela_entries.is_empty() { 6usize } else { 7usize };
        let shstrtab_idx = (num_shdrs - 1) as u16;
        let total_len = shoff + num_shdrs * 64;
        let mut elf = vec![0u8; total_len];

        elf[0..4].copy_from_slice(&ELF_MAGIC);
        elf[4] = ELFCLASS64;
        elf[5] = ELFDATA2LSB;
        elf[6] = EV_CURRENT;
        elf[16..18].copy_from_slice(&ET_DYN.to_le_bytes());
        elf[18..20].copy_from_slice(&EM_X86_64.to_le_bytes());
        elf[20..24].copy_from_slice(&1u32.to_le_bytes());
        elf[32..40].copy_from_slice(&(ELF64_EHDR_SIZE as u64).to_le_bytes());
        elf[40..48].copy_from_slice(&(shoff as u64).to_le_bytes());
        elf[52..54].copy_from_slice(&(ELF64_EHDR_SIZE as u16).to_le_bytes());
        elf[54..56].copy_from_slice(&56u16.to_le_bytes());
        elf[56..58].copy_from_slice(&4u16.to_le_bytes());
        elf[58..60].copy_from_slice(&64u16.to_le_bytes());
        elf[60..62].copy_from_slice(&(num_shdrs as u16).to_le_bytes());
        elf[62..64].copy_from_slice(&shstrtab_idx.to_le_bytes());

        let phdrs = [
            (PT_LOAD, 4u32, 0u64, 0u64, 0x500u64, 0x500u64, 0x1000u64),
            (
                PT_LOAD,
                4u32 | PF_X,
                text_off as u64,
                text_vaddr,
                text_bytes.len() as u64,
                text_bytes.len() as u64,
                0x1000u64,
            ),
            (
                PT_DYNAMIC,
                4u32,
                dynamic_off as u64,
                dynamic_off as u64,
                dyn_bytes.len() as u64,
                dyn_bytes.len() as u64,
                8u64,
            ),
            (PT_GNU_STACK, 4u32 | PF_W, 0u64, 0u64, 0u64, 0u64, 0x10u64),
        ];
        for (i, (pt, pf, off, va, fsz, msz, align)) in phdrs.into_iter().enumerate() {
            let b = ELF64_EHDR_SIZE + i * 56;
            elf[b..b + 4].copy_from_slice(&pt.to_le_bytes());
            elf[b + 4..b + 8].copy_from_slice(&pf.to_le_bytes());
            elf[b + 8..b + 16].copy_from_slice(&off.to_le_bytes());
            elf[b + 16..b + 24].copy_from_slice(&va.to_le_bytes());
            elf[b + 24..b + 32].copy_from_slice(&va.to_le_bytes());
            elf[b + 32..b + 40].copy_from_slice(&fsz.to_le_bytes());
            elf[b + 40..b + 48].copy_from_slice(&msz.to_le_bytes());
            elf[b + 48..b + 56].copy_from_slice(&align.to_le_bytes());
        }

        elf[dynsym_off..dynsym_off + dynsym.len()].copy_from_slice(&dynsym);
        elf[hash_off..hash_off + sysv_hash.len()].copy_from_slice(&sysv_hash);
        elf[dynstr_off..dynstr_off + dynstr.len()].copy_from_slice(&dynstr);
        if !rela_bytes.is_empty() {
            elf[rela_off..rela_off + rela_bytes.len()].copy_from_slice(&rela_bytes);
        }
        elf[dynamic_off..dynamic_off + dyn_bytes.len()].copy_from_slice(&dyn_bytes);
        elf[text_off..text_off + text_bytes.len()].copy_from_slice(text_bytes);
        elf[shstrtab_off..shstrtab_off + shstrtab.len()].copy_from_slice(&shstrtab);

        let write_shdr = |elf: &mut [u8],
                          idx: usize,
                          sh_name: u32,
                          sh_type: u32,
                          sh_flags: u64,
                          sh_addr: u64,
                          sh_offset: u64,
                          sh_size: u64,
                          sh_link: u32,
                          sh_info: u32,
                          sh_addralign: u64,
                          sh_entsize: u64| {
            let b = shoff + idx * 64;
            elf[b..b + 4].copy_from_slice(&sh_name.to_le_bytes());
            elf[b + 4..b + 8].copy_from_slice(&sh_type.to_le_bytes());
            elf[b + 8..b + 16].copy_from_slice(&sh_flags.to_le_bytes());
            elf[b + 16..b + 24].copy_from_slice(&sh_addr.to_le_bytes());
            elf[b + 24..b + 32].copy_from_slice(&sh_offset.to_le_bytes());
            elf[b + 32..b + 40].copy_from_slice(&sh_size.to_le_bytes());
            elf[b + 40..b + 44].copy_from_slice(&sh_link.to_le_bytes());
            elf[b + 44..b + 48].copy_from_slice(&sh_info.to_le_bytes());
            elf[b + 48..b + 56].copy_from_slice(&sh_addralign.to_le_bytes());
            elf[b + 56..b + 64].copy_from_slice(&sh_entsize.to_le_bytes());
        };
        write_shdr(
            &mut elf,
            1,
            sh_dynsym_name,
            11, // SHT_DYNSYM
            0x2,
            dynsym_off as u64,
            dynsym_off as u64,
            dynsym.len() as u64,
            2,
            1,
            8,
            24,
        );
        write_shdr(
            &mut elf,
            2,
            sh_dynstr_name,
            3, // SHT_STRTAB
            0x2,
            dynstr_off as u64,
            dynstr_off as u64,
            dynstr.len() as u64,
            0,
            0,
            1,
            0,
        );
        write_shdr(
            &mut elf,
            3,
            sh_text_name,
            1, // SHT_PROGBITS
            0x6,
            text_vaddr,
            text_off as u64,
            text_bytes.len() as u64,
            0,
            0,
            16,
            0,
        );
        write_shdr(
            &mut elf,
            4,
            sh_dynamic_name,
            6, // SHT_DYNAMIC
            0x2,
            dynamic_off as u64,
            dynamic_off as u64,
            dyn_bytes.len() as u64,
            2,
            0,
            8,
            16,
        );
        if !rela_entries.is_empty() {
            write_shdr(
                &mut elf,
                5,
                sh_rela_name,
                4, // SHT_RELA
                0x2,
                rela_off as u64,
                rela_off as u64,
                rela_bytes.len() as u64,
                1,
                0,
                8,
                24,
            );
        }
        write_shdr(
            &mut elf,
            usize::from(shstrtab_idx),
            sh_shstrtab_name,
            3, // SHT_STRTAB
            0,
            0,
            shstrtab_off as u64,
            shstrtab.len() as u64,
            0,
            0,
            1,
            0,
        );

        (elf, text_vaddr)
    }

    #[test]
    fn r26_p1_1_linked_and_mem_coverage_reject_dynamic_elf_with_reloc_in_func() {
        let fn_name = "id_dyn_fn";
        let fn_bytes = [0x48u8, 0x89, 0xf8, 0x48, 0x01, 0xf0, 0xc3, 0x90];
        let raw_hash = blake3::hash(&fn_bytes).to_hex().to_string();
        let dom_hash = hash_pcc_text_bytes(&fn_bytes);
        let linked_exp_b3 = blake3::hash(b"r26_p1_1:linked:export").to_hex().to_string();
        let (store_dir, id_dyn_ssa, id_dyn_stmt, scalar_authority) =
            pin_test_zero_callee_scalar_with_export(
                "r26_p1_1_dyn",
                fn_name,
                &fn_bytes,
                0,
                Some(&linked_exp_b3),
            );
        let dyn_mem_src = test_mem_ssa_loop_free(fn_name);
        let dyn_mem_export = blake3::hash(b"r26_p1_1:mem:export").to_hex().to_string();
        let (dyn_mem_entry, dyn_mem_ssa, dyn_mem_stmt) =
            build_test_pinned_mem_entry(TestMemEntrySpec {
                fn_name,
                ssa_source: &dyn_mem_src,
                proof_mode: ProofMode::Bounded,
                bytes: &fn_bytes,
                bounded_lengths: &[],
                max_unroll: 1,
                fuel: 32,
                semantics_blake3: PINNED_BOUNDED_MEM_SEMANTICS_BLAKE3,
                independent_kernel_verified: true,
                export_blake3: Some(&dyn_mem_export),
            });
        let (mem_dir, pinned_mem_manifest) =
            pin_test_mem_manifest("r26_p1_1_dyn_mem", vec![dyn_mem_entry]);
        let authority = scalar_authority.with_mem_manifest(Some(pinned_mem_manifest));

        let (clean_elf, vaddr) = build_valid_dynamic_symbol_elf_with_rela(fn_name, &fn_bytes, &[]);
        let clean_lv = parse_elf64_loader_view(&clean_elf).expect("clean dynamic ELF loader view");

        // Dynamic ELF with an R_X86_64_RELATIVE (8) relocation writing right inside [vaddr, vaddr+8)!
        let (reloc_elf, reloc_vaddr) =
            build_valid_dynamic_symbol_elf_with_rela(fn_name, &fn_bytes, &[(vaddr, 8u64)]);
        assert_eq!(reloc_vaddr, vaddr);
        let reloc_lv = parse_elf64_loader_view(&reloc_elf).expect("reloc dynamic ELF loader view");

        let linked_receipt = VerifyLinkedPccReceipt {
            schema: PCC_LINKED_RECEIPT_SCHEMA.to_string(),
            status: "verified".to_string(),
            verified: true,
            trust_model: "lean4.35+nanoda-8MB+leanchecker-paranoid".to_string(),
            fn_name: fn_name.to_string(),
            depth: 1,
            ssa_blake3: id_dyn_ssa,
            stmt_blake3: id_dyn_stmt,
            semantics_blake3: PINNED_CALL_LINK_SEMANTICS_BLAKE3.to_string(),
            caller_len: fn_bytes.len(),
            linked_text_len: fn_bytes.len(),
            frame_bytes: 0,
            static_stack_bound_bytes: 0,
            linked_text_blake3: dom_hash.clone(),
            raw_linked_text_blake3: raw_hash,
            verified_linked_text_hex: bytes_to_hex(&fn_bytes),
            vaddr_start: Some(vaddr),
            vaddr_end: Some(vaddr + fn_bytes.len() as u64),
            static_step_bound: Some(10),
            callees: Vec::new(),
            call_sites: Vec::new(),
            transitive_isa_required: Vec::new(),
            lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
            lean_ms: 10,
            axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
            inclusive_resource_verified: true,
            entry_pre_nonvacuous_verified: true,
            base_olean_pins: std::collections::BTreeMap::new(),
            authenticated_base_olean_pins: None,
            independent_kernel_recheck: Some(crate::pcc_linked::LinkedNanodaReport {
                nanoda_passed: true,
                nanoda_ms: 40,
                nanoda_declarations_checked: 2000,
                nanoda_stack_size_bytes: REQUIRED_NANODA_STACK_BYTES,
                leanchecker_paranoid_passed: true,
                leanchecker_paranoid_ms: 50,
                leanchecker_paranoid_sha256: PINNED_LEANCHECKER_PARANOID_435_SHA256.to_string(),
                leanexport_ms: 10,
                exported_bytes: 40960,
                export_blake3: blake3::hash(b"r26_p1_1:linked:export").to_hex().to_string(),
                export_format_version: "3.1.0".to_string(),
                axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
                leanexport_sha256: PINNED_LEANEXPORT_435_SHA256.to_string(),
                nanoda_sha256: PINNED_NANODA_435_SHA256.to_string(),
            }),
            registered_in_store: false,
            registered_lean_module: None,
            store_index_blake3: None,
            release_receipt_blake3: None,
            release_receipt: None,
        };
        let linked_json = serde_json::to_string(&linked_receipt).unwrap();

        let mem_receipt = VerifyMemPccReceipt {
            status: "verified".to_string(),
            verified: true,
            schema: PCC_MEM_PROOF_SCHEMA.to_string(),
            proof_mode: ProofMode::Bounded,
            proof_scope: ProofScope::LoopFree,
            max_admissible_len_str: None,
            error_code: None,
            error: None,
            fn_name: fn_name.to_string(),
            elf_path: "dyn.so".to_string(),
            text_section: ".text".to_string(),
            text_file_offset: vaddr,
            text_size_bytes: fn_bytes.len(),
            text_bytes_hex: bytes_to_hex(&fn_bytes),
            verified_text_bytes_hex: bytes_to_hex(&fn_bytes),
            text_blake3: dom_hash,
            ssa_blake3: dyn_mem_ssa,
            semantics_blake3: PINNED_BOUNDED_MEM_SEMANTICS_BLAKE3.to_string(),
            proof_cache_key: blake3::hash(b"r26_p1_1:mem:cache").to_hex().to_string(),
            assurance_tier: "Tier A".to_string(),
            bounded_lengths: Vec::new(),
            max_unroll: 1,
            fuel: 32,
            symbolic_step_bound: None,
            writable_buf_params: Vec::new(),
            frame_condition_proved: true,
            requires_avx2_popcnt: false,
            requires_avx512bw: false,
            lean_version: "Lean 4.35.0".to_string(),
            lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
            libleanshared_sha256: String::new(),
            libinit_shared_sha256: String::new(),
            nix_store_anchored: true,
            source_closure_anchored: true,
            olean_manifest_pinned: true,
            olean_module_blake3: std::collections::BTreeMap::new(),
            lean_ms: 20,
            axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
            standard_axioms_count: 2,
            consumer_native_axioms_count: 0,
            library_native_axioms_count: 0,
            total_axioms_count: 2,
            audit_nonce: "deadbeef".to_string(),
            stmt_blake3: dyn_mem_stmt,
            olean_cache_mode: "authenticated".to_string(),
            independent_kernel_recheck: Some(crate::pcc_mem::IndependentKernelRecheckReport {
                nanoda_passed: true,
                nanoda_ms: 35,
                nanoda_declarations_checked: 1800,
                nanoda_stack_size_bytes: REQUIRED_NANODA_STACK_BYTES,
                leanchecker_paranoid_passed: true,
                leanchecker_paranoid_ms: 45,
                leanexport_ms: 10,
                exported_bytes: 32768,
                export_blake3: blake3::hash(b"r26_p1_1:mem:export").to_hex().to_string(),
                export_format_version: "3.1.0".to_string(),
                axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
                leanexport_sha256: PINNED_LEANEXPORT_435_SHA256.to_string(),
                nanoda_sha256: PINNED_NANODA_435_SHA256.to_string(),
                leanchecker_paranoid_sha256: PINNED_LEANCHECKER_PARANOID_435_SHA256.to_string(),
            }),
            tcb_disclosure: crate::pcc_elf::build_mem_tcb_disclosure(
                "Lean 4.35.0",
                PINNED_LEAN_435_BINARY_SHA256,
                "",
                "",
                true,
                true,
                true,
                false,
                false,
                false,
                false,
                true,
            ),
            trust_model: "lean4.35+nanoda-8MB+leanchecker-paranoid".to_string(),
        };
        let mem_json = serde_json::to_string(&mem_receipt).unwrap();

        // 1. Relocation-free dynamic ELF PASSES for both linked and mem receipts!
        let rec_linked_ok = extract_verified_record_from_receipt_json_with_authority(
            &clean_elf,
            &clean_lv,
            &linked_json,
            true,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect("relocation-free dynamic ELF must pass linked receipt ingestion");
        assert!(rec_linked_ok.independent_kernel_verified);
        assert_eq!(rec_linked_ok.vaddr_start, vaddr);
        assert_eq!(rec_linked_ok.vaddr_end, vaddr + fn_bytes.len() as u64);

        let rec_mem_ok = extract_verified_record_from_receipt_json_with_authority(
            &clean_elf,
            &clean_lv,
            &mem_json,
            true,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect("relocation-free dynamic ELF must pass mem receipt ingestion");
        assert!(rec_mem_ok.independent_kernel_verified);
        assert_eq!(rec_mem_ok.vaddr_start, vaddr);
        assert_eq!(rec_mem_ok.vaddr_end, vaddr + fn_bytes.len() as u64);

        // 2. Dynamic ELF with intersecting relocation MUST FAIL CLOSED with `E_PCC_RELOC_IN_FUNC`
        //    on BOTH linked and mem receipts (under both strict and non-strict modes)!
        for strict in [true, false] {
            let err_linked = extract_verified_record_from_receipt_json_with_authority(
                &reloc_elf,
                &reloc_lv,
                &linked_json,
                strict,
                StoreWorldCoveragePolicy::StrictMatchElf,
                &authority,
            )
            .expect_err("dynamic ELF with relocation in function must reject linked receipt");
            assert_eq!(err_linked.code, "E_PCC_RELOC_IN_FUNC");

            let err_mem = extract_verified_record_from_receipt_json_with_authority(
                &reloc_elf,
                &reloc_lv,
                &mem_json,
                strict,
                StoreWorldCoveragePolicy::StrictMatchElf,
                &authority,
            )
            .expect_err("dynamic ELF with relocation in function must reject mem receipt");
            assert_eq!(err_mem.code, "E_PCC_RELOC_IN_FUNC");
        }
        let _ = fs::remove_dir_all(&store_dir);
        let _ = fs::remove_dir_all(&mem_dir);
    }

    #[test]
    fn r26_p1_1_linked_and_mem_coverage_reject_static_pvh_paddr_mismatch() {
        let mut exec = vec![0x90u8; 96];
        let fn_bytes = [0x48u8, 0x89, 0xf8, 0x48, 0x01, 0xf0, 0xc3, 0x90];
        exec[16..24].copy_from_slice(&fn_bytes);

        let mut pvh_elf = make_standard_exec_elf(&exec);
        pvh_elf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
        let pvh_lv = parse_elf64_loader_view(&pvh_elf).expect("valid static PVH ELF loader view");

        // Mutate p_paddr of PT_LOAD[1] (PF_X at phoff + 56 + 24) so p_paddr != p_vaddr!
        let mut bad_paddr_elf = pvh_elf.clone();
        let ph1_paddr_off = ELF64_EHDR_SIZE + 56 + 24;
        bad_paddr_elf[ph1_paddr_off..ph1_paddr_off + 8].copy_from_slice(&0x9000u64.to_le_bytes());
        let bad_paddr_lv =
            parse_elf64_loader_view(&bad_paddr_elf).expect("loader view still parses phdrs");

        let raw_hash = blake3::hash(&fn_bytes).to_hex().to_string();
        let dom_hash = hash_pcc_text_bytes(&fn_bytes);
        let pvh_linked_exp_b3 = blake3::hash(b"r26_p1_1:pvh:linked:export")
            .to_hex()
            .to_string();
        let (store_dir, id_pvh_ssa, id_pvh_stmt, scalar_authority) =
            pin_test_zero_callee_scalar_with_export(
                "r26_p1_1_pvh",
                "id_pvh_fn",
                &fn_bytes,
                0,
                Some(&pvh_linked_exp_b3),
            );
        let pvh_mem_src = test_mem_ssa_loop_free("id_pvh_fn");
        let pvh_mem_export = blake3::hash(b"r26_p1_1:pvh:mem:export").to_hex().to_string();
        let (pvh_mem_entry, pvh_mem_ssa, pvh_mem_stmt) =
            build_test_pinned_mem_entry(TestMemEntrySpec {
                fn_name: "id_pvh_fn",
                ssa_source: &pvh_mem_src,
                proof_mode: ProofMode::Bounded,
                bytes: &fn_bytes,
                bounded_lengths: &[],
                max_unroll: 1,
                fuel: 32,
                semantics_blake3: PINNED_BOUNDED_MEM_SEMANTICS_BLAKE3,
                independent_kernel_verified: true,
                export_blake3: Some(&pvh_mem_export),
            });
        let (mem_dir, pinned_mem_manifest) =
            pin_test_mem_manifest("r26_p1_1_pvh_mem", vec![pvh_mem_entry]);
        let authority = scalar_authority.with_mem_manifest(Some(pinned_mem_manifest));

        let linked_receipt = VerifyLinkedPccReceipt {
            schema: PCC_LINKED_RECEIPT_SCHEMA.to_string(),
            status: "verified".to_string(),
            verified: true,
            trust_model: "lean4.35+nanoda-8MB+leanchecker-paranoid".to_string(),
            fn_name: "id_pvh_fn".to_string(),
            depth: 1,
            ssa_blake3: id_pvh_ssa,
            stmt_blake3: id_pvh_stmt,
            semantics_blake3: PINNED_CALL_LINK_SEMANTICS_BLAKE3.to_string(),
            caller_len: fn_bytes.len(),
            linked_text_len: fn_bytes.len(),
            frame_bytes: 0,
            static_stack_bound_bytes: 0,
            linked_text_blake3: dom_hash.clone(),
            raw_linked_text_blake3: raw_hash,
            verified_linked_text_hex: bytes_to_hex(&fn_bytes),
            vaddr_start: Some(0x1010),
            vaddr_end: Some(0x1018),
            static_step_bound: Some(10),
            callees: Vec::new(),
            call_sites: Vec::new(),
            transitive_isa_required: Vec::new(),
            lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
            lean_ms: 10,
            axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
            inclusive_resource_verified: true,
            entry_pre_nonvacuous_verified: true,
            base_olean_pins: std::collections::BTreeMap::new(),
            authenticated_base_olean_pins: None,
            independent_kernel_recheck: Some(crate::pcc_linked::LinkedNanodaReport {
                nanoda_passed: true,
                nanoda_ms: 40,
                nanoda_declarations_checked: 2000,
                nanoda_stack_size_bytes: REQUIRED_NANODA_STACK_BYTES,
                leanchecker_paranoid_passed: true,
                leanchecker_paranoid_ms: 50,
                leanchecker_paranoid_sha256: PINNED_LEANCHECKER_PARANOID_435_SHA256.to_string(),
                leanexport_ms: 10,
                exported_bytes: 40960,
                export_blake3: blake3::hash(b"r26_p1_1:pvh:linked:export")
                    .to_hex()
                    .to_string(),
                export_format_version: "3.1.0".to_string(),
                axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
                leanexport_sha256: PINNED_LEANEXPORT_435_SHA256.to_string(),
                nanoda_sha256: PINNED_NANODA_435_SHA256.to_string(),
            }),
            registered_in_store: false,
            registered_lean_module: None,
            store_index_blake3: None,
            release_receipt_blake3: None,
            release_receipt: None,
        };
        let linked_json = serde_json::to_string(&linked_receipt).unwrap();

        let mem_receipt = VerifyMemPccReceipt {
            status: "verified".to_string(),
            verified: true,
            schema: PCC_MEM_PROOF_SCHEMA.to_string(),
            proof_mode: ProofMode::Bounded,
            proof_scope: ProofScope::LoopFree,
            max_admissible_len_str: None,
            error_code: None,
            error: None,
            fn_name: "id_pvh_fn".to_string(),
            elf_path: "unikernel.elf".to_string(),
            text_section: ".text".to_string(),
            text_file_offset: 0x1010,
            text_size_bytes: fn_bytes.len(),
            text_bytes_hex: bytes_to_hex(&fn_bytes),
            verified_text_bytes_hex: bytes_to_hex(&fn_bytes),
            text_blake3: dom_hash,
            ssa_blake3: pvh_mem_ssa,
            semantics_blake3: PINNED_BOUNDED_MEM_SEMANTICS_BLAKE3.to_string(),
            proof_cache_key: blake3::hash(b"r26_p1_1:pvh:mem:cache").to_hex().to_string(),
            assurance_tier: "Tier A".to_string(),
            bounded_lengths: Vec::new(),
            max_unroll: 1,
            fuel: 32,
            symbolic_step_bound: None,
            writable_buf_params: Vec::new(),
            frame_condition_proved: true,
            requires_avx2_popcnt: false,
            requires_avx512bw: false,
            lean_version: "Lean 4.35.0".to_string(),
            lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
            libleanshared_sha256: String::new(),
            libinit_shared_sha256: String::new(),
            nix_store_anchored: true,
            source_closure_anchored: true,
            olean_manifest_pinned: true,
            olean_module_blake3: std::collections::BTreeMap::new(),
            lean_ms: 20,
            axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
            standard_axioms_count: 2,
            consumer_native_axioms_count: 0,
            library_native_axioms_count: 0,
            total_axioms_count: 2,
            audit_nonce: "deadbeef".to_string(),
            stmt_blake3: pvh_mem_stmt,
            olean_cache_mode: "authenticated".to_string(),
            independent_kernel_recheck: Some(crate::pcc_mem::IndependentKernelRecheckReport {
                nanoda_passed: true,
                nanoda_ms: 35,
                nanoda_declarations_checked: 1800,
                nanoda_stack_size_bytes: REQUIRED_NANODA_STACK_BYTES,
                leanchecker_paranoid_passed: true,
                leanchecker_paranoid_ms: 45,
                leanexport_ms: 10,
                exported_bytes: 32768,
                export_blake3: blake3::hash(b"r26_p1_1:pvh:mem:export").to_hex().to_string(),
                export_format_version: "3.1.0".to_string(),
                axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
                leanexport_sha256: PINNED_LEANEXPORT_435_SHA256.to_string(),
                nanoda_sha256: PINNED_NANODA_435_SHA256.to_string(),
                leanchecker_paranoid_sha256: PINNED_LEANCHECKER_PARANOID_435_SHA256.to_string(),
            }),
            tcb_disclosure: crate::pcc_elf::build_mem_tcb_disclosure(
                "Lean 4.35.0",
                PINNED_LEAN_435_BINARY_SHA256,
                "",
                "",
                true,
                true,
                true,
                false,
                false,
                false,
                false,
                true,
            ),
            trust_model: "lean4.35+nanoda-8MB+leanchecker-paranoid".to_string(),
        };
        let mem_json = serde_json::to_string(&mem_receipt).unwrap();

        // 1. Valid static PVH ELF (p_paddr == p_vaddr) PASSES both linked and mem receipts.
        let rec_linked_ok = extract_verified_record_from_receipt_json_with_authority(
            &pvh_elf,
            &pvh_lv,
            &linked_json,
            true,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect("valid static PVH ELF must pass linked receipt ingestion");
        assert!(rec_linked_ok.independent_kernel_verified);

        let rec_mem_ok = extract_verified_record_from_receipt_json_with_authority(
            &pvh_elf,
            &pvh_lv,
            &mem_json,
            true,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect("valid static PVH ELF must pass mem receipt ingestion");
        assert!(rec_mem_ok.independent_kernel_verified);

        // 2. Static PVH ELF with p_paddr != p_vaddr MUST FAIL CLOSED on BOTH linked and mem receipts!
        for strict in [true, false] {
            let err_linked = extract_verified_record_from_receipt_json_with_authority(
                &bad_paddr_elf,
                &bad_paddr_lv,
                &linked_json,
                strict,
                StoreWorldCoveragePolicy::StrictMatchElf,
                &authority,
            )
            .expect_err("static PVH p_paddr != p_vaddr must reject linked receipt");
            assert_eq!(err_linked.code, "E_PCC_LEAF_PADDR_VADDR_MISMATCH");

            let err_mem = extract_verified_record_from_receipt_json_with_authority(
                &bad_paddr_elf,
                &bad_paddr_lv,
                &mem_json,
                strict,
                StoreWorldCoveragePolicy::StrictMatchElf,
                &authority,
            )
            .expect_err("static PVH p_paddr != p_vaddr must reject mem receipt");
            assert_eq!(err_mem.code, "E_PCC_LEAF_PADDR_VADDR_MISMATCH");
        }
        let _ = fs::remove_dir_all(&store_dir);
        let _ = fs::remove_dir_all(&mem_dir);
    }

    #[test]
    fn r26_p1_2_internal_linker_padding_excluded_from_verified_exec_bytes() {
        // Concrete `kv_wire_tx` 3,030 B linked image layout:
        //   - Caller body:       [0..2846)     = 2,846 B
        //   - Alignment pad #1:  [2846..2848)  = 2 B (UNVERIFIED!)
        //   - Child 0 (fnv1a):   [2848..2895)  = 47 B
        //   - Alignment pad #2:  [2895..2896)  = 1 B (UNVERIFIED!)
        //   - Child 1 (bytes_eq):[2896..3030)  = 134 B
        // Exact verified machine-code bytes = 2,846 + 47 + 134 = 3,027 B (NOT 3,030 B!).
        let mut reg = CalleeRegistry::with_builtin_proved_kernels();
        let fnv_rec = reg
            .get_builtin(noble_ssa::nssa_call_ir::BuiltinCalleeKind::Fnv1aHashU8)
            .clone();
        let beq_rec = reg
            .get_builtin(noble_ssa::nssa_call_ir::BuiltinCalleeKind::BytesEqAvx512)
            .clone();

        let caller_len = 2_846usize;
        let child0_off = 2_848usize;
        let child0_bytes = fnv_rec.text_bytes.clone();
        assert_eq!(child0_bytes.len(), 47);
        let child1_off = 2_896usize;
        let child1_bytes = beq_rec.text_bytes.clone();
        assert_eq!(child1_bytes.len(), 134);
        let linked_len = 3_030usize;
        assert_eq!(child1_off + child1_bytes.len(), linked_len);

        let mut linked_image = vec![0x90u8; linked_len];
        for (i, b) in linked_image[..caller_len].iter_mut().enumerate() {
            *b = ((i % 251) as u8).wrapping_add(1);
        }
        linked_image[child0_off..child0_off + child0_bytes.len()].copy_from_slice(&child0_bytes);
        linked_image[child1_off..child1_off + child1_bytes.len()].copy_from_slice(&child1_bytes);

        let total_exec = 3_200usize;
        let img_offset = 0x20usize;
        let mut exec = vec![0xccu8; total_exec];
        exec[img_offset..img_offset + linked_len].copy_from_slice(&linked_image);

        let mut elf = make_standard_exec_elf(&exec);
        elf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
        let elf_blake3 = blake3::hash(&elf).to_hex().to_string();
        let vaddr_start = 0x1000u64 + img_offset as u64;
        let vaddr_end = vaddr_start + linked_len as u64;

        let child0_ssa = fnv_rec.ssa_blake3.clone();
        let child1_ssa = beq_rec.ssa_blake3.clone();
        let child0_raw = fnv_rec.raw_text_blake3.clone();
        let child0_dom = fnv_rec.text_blake3.clone();
        let child1_raw = beq_rec.raw_text_blake3.clone();
        let child1_dom = beq_rec.text_blake3.clone();

        let expected_ranges = vec![
            VaddrRange {
                vaddr_start,
                vaddr_end: vaddr_start + caller_len as u64,
            },
            VaddrRange {
                vaddr_start: vaddr_start + child0_off as u64,
                vaddr_end: vaddr_start + (child0_off + child0_bytes.len()) as u64,
            },
            VaddrRange {
                vaddr_start: vaddr_start + child1_off as u64,
                vaddr_end: vaddr_start + (child1_off + child1_bytes.len()) as u64,
            },
        ];

        // (a) VerifyStoreWorldPccReceipt (`kv_wire_tx` 3,030 B layout -> credits 3,027 B, 3 B pad unverified!)
        let sw_callees = vec![
            crate::pcc_store_world::VerifiedStoreWorldCalleeInfo {
                callee_idx: 0,
                name: "fnv1a_hash_u8".to_string(),
                builtin_kind: Some(noble_ssa::nssa_call_ir::BuiltinCalleeKind::Fnv1aHashU8),
                ssa_blake3: child0_ssa.clone(),
                raw_text_blake3: child0_raw.clone(),
                text_blake3: child0_dom.clone(),
                target_offset: child0_off,
                byte_len: child0_bytes.len(),
                arity: 2,
                static_stack_bytes: 0,
                isa_required: Vec::new(),
                body_subranges: vec![CodeBodySubrange {
                    start_offset: 0,
                    end_offset: child0_bytes.len() as u64,
                }],
            },
            crate::pcc_store_world::VerifiedStoreWorldCalleeInfo {
                callee_idx: 1,
                name: "bytes_eq_avx512".to_string(),
                builtin_kind: Some(noble_ssa::nssa_call_ir::BuiltinCalleeKind::BytesEqAvx512),
                ssa_blake3: child1_ssa.clone(),
                raw_text_blake3: child1_raw.clone(),
                text_blake3: child1_dom.clone(),
                target_offset: child1_off,
                byte_len: child1_bytes.len(),
                arity: 3,
                static_stack_bytes: 0,
                isa_required: Vec::new(),
                body_subranges: vec![CodeBodySubrange {
                    start_offset: 0,
                    end_offset: child1_bytes.len() as u64,
                }],
            },
        ];
        let sw_call_sites = crate::pcc_store_world::collect_verified_store_world_builtin_call_sites(
            StoreWorldProgram::KvWireTx,
            &sw_callees,
        )
        .expect("collect builtin kv_wire_tx call sites");
        let kv_lean_src = render_store_world_pcc_lean_module(
            StoreWorldProgram::KvWireTx,
            &linked_image[..caller_len],
            &linked_image,
            &sw_callees,
        )
        .expect("render canonical kv_wire_tx lean statement");
        let kv_stmt_blake3 = blake3_domain(PCC_STORE_WORLD_STMT_DOMAIN, kv_lean_src.as_bytes());
        let sw_receipt = VerifyStoreWorldPccReceipt {
            schema: PCC_STORE_WORLD_RECEIPT_SCHEMA.to_string(),
            status: "verified".to_string(),
            verified: true,
            trust_model: "lean4.35-only".to_string(),
            program: "kv_wire_tx".to_string(),
            fn_name: "kv_wire_tx".to_string(),
            ssa_blake3: None,
            stmt_blake3: kv_stmt_blake3,
            semantics_blake3: PINNED_STORE_WORLD_SEMANTICS_BLAKE3.to_string(),
            elf_blake3,
            extraction_mode: Some(StoreWorldExtractionMode::StaticPvhVaddr),
            caller_len,
            linked_text_len: linked_len,
            frame_bytes: 352,
            static_stack_bound_bytes: 368,
            linked_text_blake3: hash_pcc_text_bytes(&linked_image),
            raw_linked_text_blake3: blake3::hash(&linked_image).to_hex().to_string(),
            verified_linked_text_hex: bytes_to_hex(&linked_image),
            vaddr_start,
            vaddr_end,
            callees: sw_callees,
            call_sites: sw_call_sites,
            transitive_isa_required: Vec::new(),
            lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
            lean_ms: 42,
            axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
            inclusive_resource_verified: true,
            entry_pre_nonvacuous_verified: true,
            base_olean_pins: std::collections::BTreeMap::new(),
            authenticated_base_olean_pins: None,
            independent_kernel_recheck: None,
            builtin_manifest_blake3: None,
            base_cert_blake3: None,
            release_receipt_blake3: None,
            release_receipt: None,
        };
        let (kv_sw_store_dir, pinned_kv_builtin) = pin_test_builtin_sw_manifest(
            "r26_p1_2_kv",
            vec![PinnedBuiltinStoreWorldEntry {
                program: "kv_wire_tx".to_string(),
                fn_name: "kv_wire_tx".to_string(),
                code_blake3: hash_pcc_text_bytes(&linked_image),
                raw_text_blake3: blake3::hash(&linked_image).to_hex().to_string(),
                body_subranges: vec![
                    CodeBodySubrange {
                        start_offset: 0,
                        end_offset: caller_len as u64,
                    },
                    CodeBodySubrange {
                        start_offset: child0_off as u64,
                        end_offset: (child0_off + child0_bytes.len()) as u64,
                    },
                    CodeBodySubrange {
                        start_offset: child1_off as u64,
                        end_offset: (child1_off + child1_bytes.len()) as u64,
                    },
                ],
                static_stack_bound_bytes: StoreWorldProgram::KvWireTx
                    .expected_static_stack_bound_bytes(),
                stmt_blake3: sw_receipt.stmt_blake3.clone(),
                semantics_blake3: PINNED_STORE_WORLD_SEMANTICS_BLAKE3.to_string(),
                independent_kernel_verified: false,
                export_blake3: None,
            }],
        );
        let kv_sw_authority = PinnedLayoutAuthority::builtins_only()
            .with_builtin_sw_manifest(Some(pinned_kv_builtin));

        let sw_json = serde_json::to_string(&sw_receipt).unwrap();
        // R31 P1-2: Submitting built-in `kv_wire_tx` with `builtins_only()` (NO pinned store) MUST
        // fail closed with `E_PCC_REPORT_UNPINNED_OUTER_LAYOUT`!
        let err_sw_unpinned = build_coverage_report_with_policy(
            &elf,
            &[sw_json.as_str()],
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
        )
        .expect_err("built-in kv_wire_tx with builtins_only() MUST fail closed");
        assert_eq!(err_sw_unpinned.code, "E_PCC_REPORT_UNPINNED_OUTER_LAYOUT");

        let sw_report = build_coverage_report_with_authority(
            &elf,
            &[sw_json.as_str()],
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &kv_sw_authority,
        )
        .expect("StoreWorld kv_wire_tx coverage report");

        // Widening outer `caller_len` on built-in `kv_wire_tx` (2846 -> 2848) MUST fail closed
        // with `E_PCC_REPORT_LAYOUT_MISMATCH` EVEN WHEN the attacker recomputes a self-consistent
        // `stmt_blake3` matching the forged widened `caller_len` (`R31 P1-2`)!
        let mut sw_widened_outer = sw_receipt.clone();
        sw_widened_outer.caller_len = 2_848;
        let forged_widened_lean = render_store_world_pcc_lean_module(
            StoreWorldProgram::KvWireTx,
            &linked_image[..2_848],
            &linked_image,
            &sw_widened_outer.callees,
        )
        .expect("render forged self-consistent widened kv_wire_tx lean statement");
        sw_widened_outer.stmt_blake3 = blake3_domain(
            PCC_STORE_WORLD_STMT_DOMAIN,
            forged_widened_lean.as_bytes(),
        );
        let err_sw_widened = build_coverage_report_with_authority(
            &elf,
            &[serde_json::to_string(&sw_widened_outer).unwrap().as_str()],
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &kv_sw_authority,
        )
        .expect_err("widening kv_wire_tx caller_len with recomputed self-consistent stmt_blake3 MUST fail closed");
        assert_eq!(err_sw_widened.code, "E_PCC_REPORT_LAYOUT_MISMATCH");

        let err_sw_widened_unpinned = build_coverage_report_with_policy(
            &elf,
            &[serde_json::to_string(&sw_widened_outer).unwrap().as_str()],
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
        )
        .expect_err("forged self-consistent widened kv_wire_tx with builtins_only() MUST fail closed");
        assert_eq!(
            err_sw_widened_unpinned.code,
            "E_PCC_REPORT_UNPINNED_OUTER_LAYOUT"
        );

        // Defense-in-depth: valid pinned layout with stale/tampered `stmt_blake3` STILL fails with
        // `E_PCC_REPORT_STMT_MISMATCH`!
        let mut sw_stale_stmt = sw_receipt.clone();
        sw_stale_stmt.stmt_blake3 = blake3::hash(b"kv_wire_tx:stale-stmt").to_hex().to_string();
        let err_sw_stale = build_coverage_report_with_authority(
            &elf,
            &[serde_json::to_string(&sw_stale_stmt).unwrap().as_str()],
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &kv_sw_authority,
        )
        .expect_err("stale stmt_blake3 on pinned kv_wire_tx MUST fail closed");
        assert_eq!(err_sw_stale.code, "E_PCC_REPORT_STMT_MISMATCH");
        let _ = fs::remove_dir_all(&kv_sw_store_dir);

        assert_eq!(sw_report.total_exec_bytes, total_exec as u64);
        assert_eq!(
            sw_report.verified_exec_bytes, 3_027,
            "internal 3-byte linker padding (2 B + 1 B) MUST be excluded from verified_exec_bytes"
        );
        assert_eq!(
            sw_report.unverified_text_bytes,
            (total_exec - 3_027) as u64,
            "unverified_text_bytes must include the 3 internal linker padding bytes"
        );
        assert_eq!(sw_report.merged_verified_ranges, expected_ranges);
        assert_eq!(sw_report.verified_functions.len(), 1);
        assert_eq!(sw_report.verified_functions[0].vaddr_start, vaddr_start);
        assert_eq!(sw_report.verified_functions[0].vaddr_end, vaddr_end);
        assert_eq!(
            sw_report.verified_functions[0].verified_code_ranges,
            expected_ranges
        );
        check_coverage_gate(&sw_report, &sw_report)
            .expect("validate_coverage_report_invariants must accept non-padding verified_code_ranges");

        // (b) Forged report trying to credit the full 3,030 B span into `merged_verified_ranges`
        //     despite `verified_code_ranges` excluding the 3 padding bytes MUST fail closed!
        let mut forged_pad_credit = sw_report.clone();
        forged_pad_credit.merged_verified_ranges = vec![VaddrRange {
            vaddr_start,
            vaddr_end,
        }];
        forged_pad_credit.verified_exec_bytes = 3_030;
        forged_pad_credit.unverified_text_bytes = (total_exec - 3_030) as u64;
        let err_forged = check_coverage_gate(&forged_pad_credit, &sw_report)
            .expect_err("forged padding credit must fail validate_coverage_report_invariants");
        assert_eq!(err_forged.error.code, "E_PCC_INVALID_COVERAGE_REPORT");

        // (c) VerifyLinkedPccReceipt with the same 3,030 B layout also credits exact 3,027 B
        //     when anchored via a hash-pinned `PinnedCalleeStore` (and fails closed without one!).
        let linked_src = format!(
            "fn kv_wire_tx_linked(buf.u8 %a, buf.u8 %b, %n: i64) -> i64 {{\n  %h = call @fnv1a_hash_u8#{child0_ssa}(%a, %n)\n  %e = call @bytes_eq_avx512#{child1_ssa}(%a, %b, %n)\n  %r = i64.add %h, %e\n  ret %r\n}}"
        );
        let (linked_ssa, linked_stmt) = register_test_scalar_caller(
            &mut reg,
            &linked_src,
            &linked_image,
            vec![
                CodeBodySubrange {
                    start_offset: 0,
                    end_offset: caller_len as u64,
                },
                CodeBodySubrange {
                    start_offset: child0_off as u64,
                    end_offset: (child0_off + child0_bytes.len()) as u64,
                },
                CodeBodySubrange {
                    start_offset: child1_off as u64,
                    end_offset: (child1_off + child1_bytes.len()) as u64,
                },
            ],
            368,
            2,
        );
        let (store_dir, pinned_scalar) = pin_test_scalar_registry("r26_p1_2", &reg);
        let authority = PinnedLayoutAuthority::new(Some(pinned_scalar), None);

        let linked_receipt = VerifyLinkedPccReceipt {
            schema: PCC_LINKED_RECEIPT_SCHEMA.to_string(),
            status: "verified".to_string(),
            verified: true,
            trust_model: "lean4.35-only".to_string(),
            fn_name: "kv_wire_tx_linked".to_string(),
            depth: 2,
            ssa_blake3: linked_ssa,
            stmt_blake3: linked_stmt,
            semantics_blake3: PINNED_CALL_LINK_SEMANTICS_BLAKE3.to_string(),
            caller_len,
            linked_text_len: linked_len,
            frame_bytes: 352,
            static_stack_bound_bytes: 368,
            linked_text_blake3: hash_pcc_text_bytes(&linked_image),
            raw_linked_text_blake3: blake3::hash(&linked_image).to_hex().to_string(),
            verified_linked_text_hex: bytes_to_hex(&linked_image),
            vaddr_start: Some(vaddr_start),
            vaddr_end: Some(vaddr_end),
            static_step_bound: Some(23),
            callees: vec![
                VerifiedLinkedCalleeInfo {
                    callee_idx: 0,
                    name: "fnv1a_hash_u8".to_string(),
                    depth: 1,
                    ssa_blake3: child0_ssa.clone(),
                    raw_text_blake3: child0_raw.clone(),
                    text_blake3: child0_dom,
                    target_offset: child0_off,
                    byte_len: child0_bytes.len(),
                    arity: 2,
                    static_stack_bytes: 0,
                    contract_blake3: None,
                    selected_impl_ssa_blake3: None,
                    selected_impl_text_blake3: None,
                    isa_required: noble_ssa::nssa_call_ir::IsaRequirement::BaselineX86_64,
                    contract_max_stack_bytes: None,
                    body_subranges: vec![CodeBodySubrange {
                        start_offset: 0,
                        end_offset: child0_bytes.len() as u64,
                    }],
                },
                VerifiedLinkedCalleeInfo {
                    callee_idx: 1,
                    name: "bytes_eq_avx512".to_string(),
                    depth: 1,
                    ssa_blake3: child1_ssa.clone(),
                    raw_text_blake3: child1_raw.clone(),
                    text_blake3: child1_dom,
                    target_offset: child1_off,
                    byte_len: child1_bytes.len(),
                    arity: 3,
                    static_stack_bytes: 0,
                    contract_blake3: None,
                    selected_impl_ssa_blake3: None,
                    selected_impl_text_blake3: None,
                    isa_required: noble_ssa::nssa_call_ir::IsaRequirement::Avx512BwZmmXcr0,
                    contract_max_stack_bytes: None,
                    body_subranges: vec![CodeBodySubrange {
                        start_offset: 0,
                        end_offset: child1_bytes.len() as u64,
                    }],
                },
            ],
            call_sites: vec![
                VerifiedCallSiteInfo {
                    site_id: "site_0".to_string(),
                    callee_index: 0,
                    callee_fn: "fnv1a_hash_u8".to_string(),
                    callee_code_blake3: child0_raw,
                    callee_ssa_blake3: child0_ssa,
                    callee_contract_blake3: None,
                },
                VerifiedCallSiteInfo {
                    site_id: "site_1".to_string(),
                    callee_index: 1,
                    callee_fn: "bytes_eq_avx512".to_string(),
                    callee_code_blake3: child1_raw,
                    callee_ssa_blake3: child1_ssa,
                    callee_contract_blake3: None,
                },
            ],
            transitive_isa_required: Vec::new(),
            lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
            lean_ms: 42,
            axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
            inclusive_resource_verified: true,
            entry_pre_nonvacuous_verified: true,
            base_olean_pins: std::collections::BTreeMap::new(),
            authenticated_base_olean_pins: None,
            independent_kernel_recheck: None,
            registered_in_store: false,
            registered_lean_module: None,
            store_index_blake3: None,
            release_receipt_blake3: None,
            release_receipt: None,
        };
        let linked_json = serde_json::to_string(&linked_receipt).unwrap();
        let err_unpinned_outer = build_coverage_report_with_policy(
            &elf,
            &[linked_json.as_str()],
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
        )
        .expect_err("composite scalar linked receipt with builtins_only() MUST fail closed");
        assert_eq!(err_unpinned_outer.code, "E_PCC_REPORT_UNPINNED_OUTER_LAYOUT");

        let linked_report = build_coverage_report_with_authority(
            &elf,
            &[linked_json.as_str()],
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect("linked kv_wire_tx coverage report");
        assert_eq!(linked_report.verified_exec_bytes, 3_027);
        assert_eq!(
            linked_report.unverified_text_bytes,
            (total_exec - 3_027) as u64
        );
        assert_eq!(linked_report.merged_verified_ranges, expected_ranges);
        check_coverage_gate(&linked_report, &linked_report)
            .expect("linked coverage report with excluded padding passes invariants");
        let _ = fs::remove_dir_all(&store_dir);
    }

    #[test]
    fn r26_p2_1_zero_filesz_exec_segment_omitted_from_exec_segments_but_checked_for_overlap() {
        let exec = vec![0x90u8; 64];

        // 1. Disjoint PF_X segment with p_filesz == 0, p_memsz > 0 is omitted from `exec_segments`
        //    so `parse_elf64_loader_view` and `compute_coverage_report` never emit a report that
        //    `validate_coverage_report_invariants` rejects!
        let phdrs_disjoint = [
            SynthPhdr {
                p_type: PT_LOAD,
                p_flags: 4 | PF_X,
                p_offset: 0x1000,
                p_vaddr: 0x1000,
                p_filesz: exec.len() as u64,
                p_memsz: exec.len() as u64,
            },
            SynthPhdr {
                p_type: PT_LOAD,
                p_flags: 4 | PF_X,
                p_offset: 0x1040,
                p_vaddr: 0x2000,
                p_filesz: 0,
                p_memsz: 0x1000,
            },
        ];
        let elf_disjoint = build_stripped_elf64(&phdrs_disjoint, &[(0x1000, &exec)]);
        let lv = parse_elf64_loader_view(&elf_disjoint)
            .expect("disjoint p_filesz==0 PF_X segment must parse cleanly");
        assert_eq!(
            lv.exec_segments.len(),
            1,
            "p_filesz == 0 PF_X segment must be omitted from exec_segments"
        );
        assert_eq!(lv.exec_segments[0].p_vaddr, 0x1000);
        assert_eq!(lv.total_exec_bytes, 64);

        let report = compute_coverage_report(&elf_disjoint, Vec::new()).expect("coverage report");
        check_coverage_gate(&report, &report)
            .expect("coverage report with omitted p_filesz==0 PF_X segment must pass invariants");

        // 2. Overlapping PF_X segment with p_filesz == 0, p_memsz > 0 MUST STILL be caught by
        //    `load_vaddr_ranges` overlap checking (`E_PCC_OVERLAPPING_PT_LOAD`)!
        let phdrs_overlap = [
            SynthPhdr {
                p_type: PT_LOAD,
                p_flags: 4 | PF_X,
                p_offset: 0x1000,
                p_vaddr: 0x1000,
                p_filesz: exec.len() as u64,
                p_memsz: exec.len() as u64,
            },
            SynthPhdr {
                p_type: PT_LOAD,
                p_flags: 4 | PF_X,
                p_offset: 0x1040,
                p_vaddr: 0x1020, // overlaps [0x1000, 0x1040)!
                p_filesz: 0,
                p_memsz: 0x100,
            },
        ];
        let elf_overlap = build_stripped_elf64(&phdrs_overlap, &[(0x1000, &exec)]);
        let err = parse_elf64_loader_view(&elf_overlap)
            .expect_err("overlapping p_filesz==0 PF_X segment must still reject fail-closed");
        assert_eq!(err.code, "E_PCC_OVERLAPPING_PT_LOAD");
    }

    #[test]
    fn r26_p2_3_kmp_overlapping_needle_matches_trigger_ambiguous_vaddr() {
        // Overlapping match: needle [0x90, 0x90] in [0x90, 0x90, 0x90] matches at offsets 0 and 1!
        let exec_nops = [0x90u8, 0x90, 0x90];
        let elf_nops = make_standard_exec_elf(&exec_nops);
        let lv_nops = parse_elf64_loader_view(&elf_nops).expect("loader view");
        let err_nops = locate_unique_bytes_in_exec_segments(
            &elf_nops,
            &lv_nops.exec_segments,
            &[0x90, 0x90],
        )
        .expect_err("overlapping [0x90, 0x90] in [0x90, 0x90, 0x90] must fail closed");
        assert_eq!(err_nops.code, "E_PCC_AMBIGUOUS_RECEIPT_VADDR");
        assert!(
            err_nops.message.contains("0x1000") && err_nops.message.contains("0x1001"),
            "expected overlapping match vaddrs 0x1000 and 0x1001 in error: {}",
            err_nops.message
        );

        // Non-trivial LPS fallback overlap: needle [0xaa, 0xbb, 0xaa] in [0xaa, 0xbb, 0xaa, 0xbb, 0xaa]
        // matches at offsets 0 and 2!
        let exec_aba = [0xaau8, 0xbb, 0xaa, 0xbb, 0xaa];
        let elf_aba = make_standard_exec_elf(&exec_aba);
        let lv_aba = parse_elf64_loader_view(&elf_aba).expect("loader view");
        let err_aba = locate_unique_bytes_in_exec_segments(
            &elf_aba,
            &lv_aba.exec_segments,
            &[0xaa, 0xbb, 0xaa],
        )
        .expect_err("overlapping [0xaa, 0xbb, 0xaa] must fail closed");
        assert_eq!(err_aba.code, "E_PCC_AMBIGUOUS_RECEIPT_VADDR");
        assert!(
            err_aba.message.contains("0x1000") && err_aba.message.contains("0x1002"),
            "expected overlapping match vaddrs 0x1000 and 0x1002 in error: {}",
            err_aba.message
        );

        // Unique occurrence succeeds cleanly via KMP.
        let exec_unique = [0x00u8, 0xaa, 0xbb, 0xaa, 0x00];
        let elf_unique = make_standard_exec_elf(&exec_unique);
        let lv_unique = parse_elf64_loader_view(&elf_unique).expect("loader view");
        let hit = locate_unique_bytes_in_exec_segments(
            &elf_unique,
            &lv_unique.exec_segments,
            &[0xaa, 0xbb, 0xaa],
        )
        .expect("unique KMP match must succeed");
        assert_eq!(
            hit,
            VaddrRange {
                vaddr_start: 0x1001,
                vaddr_end: 0x1004,
            }
        );
    }

    #[test]
    fn r27_p1_b_depth3_nested_store_world_excludes_both_outer_and_inner_padding() {
        // Exact depth-3 StoreWorld geometry (`kv_batch_outer`, 906 B total):
        //   - Outer caller body:       [0..131)   = 131 B
        //   - Outer alignment pad:     [131..144) = 13 B  (UNVERIFIED!)
        //   - Middle composite child (`kv_batch_apply`) @ 144, byte_len = 762:
        //       - Middle caller body:  [0..263)   rel -> [144..407) = 263 B
        //       - Inner alignment pad: [263..272) rel -> [407..416) = 9 B   (UNVERIFIED!)
        //       - Inner leaf body:     [272..762) rel -> [416..906) = 490 B
        // Exact non-padding verified bytes = 131 + 263 + 490 = 884 B (NOT 893 B!),
        // with all 22 padding bytes (13 + 9) counted in unverified_text_bytes!
        let outer_caller_len = 131usize;
        let middle_offset = 144usize;
        let middle_caller_len = 263usize;
        let inner_rel_offset = 272usize;
        let inner_len = 490usize;
        let middle_total_len = inner_rel_offset + inner_len;
        assert_eq!(middle_total_len, 762);
        let outer_total_len = middle_offset + middle_total_len;
        assert_eq!(outer_total_len, 906);

        let mut inner_bytes = vec![0x90u8; inner_len];
        for (i, b) in inner_bytes.iter_mut().enumerate() {
            *b = ((i.wrapping_mul(13) + 3) % 251) as u8;
        }
        let mut middle_bytes = vec![0x90u8; middle_total_len];
        for (i, b) in middle_bytes[..middle_caller_len].iter_mut().enumerate() {
            *b = ((i.wrapping_mul(7) + 5) % 251) as u8;
        }
        middle_bytes[inner_rel_offset..inner_rel_offset + inner_len].copy_from_slice(&inner_bytes);

        let mut outer_bytes = vec![0x90u8; outer_total_len];
        for (i, b) in outer_bytes[..outer_caller_len].iter_mut().enumerate() {
            *b = ((i.wrapping_mul(11) + 1) % 251) as u8;
        }
        outer_bytes[middle_offset..middle_offset + middle_total_len].copy_from_slice(&middle_bytes);

        // Verify recursive `compute_store_world_body_subranges` across depth-1 -> depth-2 -> depth-3
        // AND anchor all three depths in a real hash-pinned `PinnedStoreWorldCalleeStore` (`R30 P1-F`)!
        let mut sw_store = StoreWorldCalleeStore::new();
        let depth1_subranges =
            crate::pcc_store_world::compute_store_world_body_subranges(inner_len, inner_len, &[])
                .expect("depth-1 atomic subranges");
        assert_eq!(
            depth1_subranges,
            vec![CodeBodySubrange {
                start_offset: 0,
                end_offset: 490,
            }]
        );
        let d1_src = r#"
@pre writable_const 0 16
@pre arg_bounds 1 0 1000
fn kv_slot_commit(buf.u8 %state, %delta: i64) -> i64 {
  %v = buf.load.u8 %state, 0
  %sum = i64.add %v, %delta
  buf.store.u8 %state, 0, %sum
  ret %sum
}
"#;
        let d1_rec = register_test_sw_caller(
            &mut sw_store,
            d1_src,
            &inner_bytes,
            Vec::new(),
            depth1_subranges.clone(),
            PINNED_STORE_WORLD_SEMANTICS_BLAKE3,
            blake3::hash(b"r27_p1_b:d1:stmt").to_hex().as_str(),
        );
        let depth1_callee_info = crate::pcc_store_world::VerifiedStoreWorldCalleeInfo {
            callee_idx: 0,
            name: d1_rec.canonical_name.clone(),
            builtin_kind: None,
            ssa_blake3: d1_rec.ssa_blake3.as_str().to_string(),
            raw_text_blake3: d1_rec.raw_text_blake3.as_str().to_string(),
            text_blake3: d1_rec.text_blake3.as_str().to_string(),
            target_offset: inner_rel_offset,
            byte_len: inner_len,
            arity: d1_rec.arity,
            static_stack_bytes: d1_rec.static_stack_bytes,
            isa_required: Vec::new(),
            body_subranges: depth1_subranges,
        };
        let depth2_subranges = crate::pcc_store_world::compute_store_world_body_subranges(
            middle_caller_len,
            middle_total_len,
            &[depth1_callee_info],
        )
        .expect("depth-2 composite subranges");
        assert_eq!(
            depth2_subranges,
            vec![
                CodeBodySubrange {
                    start_offset: 0,
                    end_offset: 263,
                },
                CodeBodySubrange {
                    start_offset: 272,
                    end_offset: 762,
                },
            ]
        );
        let d2_src = format!(
            r#"
@pre writable_const 0 16
@pre arg_bounds 1 0 1000
fn kv_batch_apply(buf.u8 %state, %delta: i64) -> i64 {{
  %r = call_sw @kv_slot_commit#{}(%state, %delta)
  ret %r
}}
"#,
            d1_rec.raw_text_blake3.as_str()
        );
        let d2_rec = register_test_sw_caller(
            &mut sw_store,
            &d2_src,
            &middle_bytes,
            vec![(0, inner_rel_offset)],
            depth2_subranges.clone(),
            PINNED_STORE_WORLD_SEMANTICS_BLAKE3,
            blake3::hash(b"r27_p1_b:d2:stmt").to_hex().as_str(),
        );

        let middle_callee_info = crate::pcc_store_world::VerifiedStoreWorldCalleeInfo {
            callee_idx: 0,
            name: d2_rec.canonical_name.clone(),
            builtin_kind: None,
            ssa_blake3: d2_rec.ssa_blake3.as_str().to_string(),
            raw_text_blake3: d2_rec.raw_text_blake3.as_str().to_string(),
            text_blake3: d2_rec.text_blake3.as_str().to_string(),
            target_offset: middle_offset,
            byte_len: middle_total_len,
            arity: d2_rec.arity,
            static_stack_bytes: d2_rec.static_stack_bytes,
            isa_required: Vec::new(),
            body_subranges: depth2_subranges.clone(),
        };
        let depth3_subranges = crate::pcc_store_world::compute_store_world_body_subranges(
            outer_caller_len,
            outer_total_len,
            std::slice::from_ref(&middle_callee_info),
        )
        .expect("depth-3 composite subranges");
        assert_eq!(
            depth3_subranges,
            vec![
                CodeBodySubrange {
                    start_offset: 0,
                    end_offset: 131,
                },
                CodeBodySubrange {
                    start_offset: 144,
                    end_offset: 407,
                },
                CodeBodySubrange {
                    start_offset: 416,
                    end_offset: 906,
                },
            ]
        );
        let d3_src = format!(
            r#"
@pre writable_const 0 16
@pre arg_bounds 1 0 1000
fn kv_batch_outer(buf.u8 %state, %delta: i64) -> i64 {{
  %r = call_sw @kv_batch_apply#{}(%state, %delta)
  ret %r
}}
"#,
            d2_rec.raw_text_blake3.as_str()
        );
        let d3_rec = register_test_sw_caller(
            &mut sw_store,
            &d3_src,
            &outer_bytes,
            vec![(0, middle_offset)],
            depth3_subranges,
            PINNED_STORE_WORLD_SEMANTICS_BLAKE3,
            blake3::hash(b"r27_p1_b:outer:stmt").to_hex().as_str(),
        );
        let (store_dir, pinned_sw) = pin_test_sw_store("r27_p1_b", &sw_store);
        let authority = PinnedLayoutAuthority::new(None, Some(pinned_sw));

        // Place the exact 906 B depth-3 image at `base = 0x1000` in a static PVH `ET_EXEC` ELF.
        let mut elf = make_standard_exec_elf(&outer_bytes);
        elf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
        let elf_blake3 = blake3::hash(&elf).to_hex().to_string();
        let base = 0x1000u64;
        let vaddr_end = base + outer_total_len as u64;

        let site0 = VerifiedCallSiteInfo {
            site_id: "site_0".to_string(),
            callee_index: 0,
            callee_fn: middle_callee_info.name.clone(),
            callee_code_blake3: middle_callee_info.raw_text_blake3.clone(),
            callee_ssa_blake3: middle_callee_info.ssa_blake3.clone(),
            callee_contract_blake3: None,
        };
        let mk_depth3_receipt = |caller_len_arg: usize, subranges: Vec<CodeBodySubrange>| {
            let mut callee = middle_callee_info.clone();
            callee.body_subranges = subranges;
            VerifyStoreWorldPccReceipt {
                schema: PCC_STORE_WORLD_RECEIPT_SCHEMA.to_string(),
                status: "verified".to_string(),
                verified: true,
                trust_model: "lean4.35-only".to_string(),
                program: "ssa:kv_batch_outer".to_string(),
                fn_name: "kv_batch_outer".to_string(),
                ssa_blake3: Some(d3_rec.ssa_blake3.as_str().to_string()),
                stmt_blake3: blake3::hash(b"r27_p1_b:outer:stmt").to_hex().to_string(),
                semantics_blake3: PINNED_STORE_WORLD_SEMANTICS_BLAKE3.to_string(),
                elf_blake3: elf_blake3.clone(),
                extraction_mode: Some(StoreWorldExtractionMode::StaticPvhVaddr),
                caller_len: caller_len_arg,
                linked_text_len: outer_total_len,
                frame_bytes: d3_rec.frame_bytes,
                static_stack_bound_bytes: d3_rec.static_stack_bytes,
                linked_text_blake3: hash_pcc_text_bytes(&outer_bytes),
                raw_linked_text_blake3: blake3::hash(&outer_bytes).to_hex().to_string(),
                verified_linked_text_hex: bytes_to_hex(&outer_bytes),
                vaddr_start: base,
                vaddr_end,
                callees: vec![callee],
                call_sites: vec![site0.clone()],
                transitive_isa_required: Vec::new(),
                lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
                lean_ms: 42,
                axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
                inclusive_resource_verified: true,
                entry_pre_nonvacuous_verified: true,
                base_olean_pins: std::collections::BTreeMap::new(),
                authenticated_base_olean_pins: None,
                independent_kernel_recheck: None,
                builtin_manifest_blake3: None,
            base_cert_blake3: None,
            release_receipt_blake3: None,
            release_receipt: None,
            }
        };

        let receipt = mk_depth3_receipt(outer_caller_len, depth2_subranges.clone());
        let receipt_json = serde_json::to_string(&receipt).unwrap();
        let report = build_coverage_report_with_authority(
            &elf,
            &[receipt_json.as_str()],
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect("depth-3 StoreWorld coverage report");

        let expected_ranges = vec![
            VaddrRange {
                vaddr_start: base,
                vaddr_end: base + 131,
            },
            VaddrRange {
                vaddr_start: base + 144,
                vaddr_end: base + 407,
            },
            VaddrRange {
                vaddr_start: base + 416,
                vaddr_end: base + 906,
            },
        ];
        assert_eq!(report.schema, PCC_COVERAGE_REPORT_SCHEMA);
        assert_eq!(report.total_exec_bytes, 906);
        assert_eq!(report.verified_functions.len(), 1);
        assert_eq!(
            report.verified_functions[0].verified_code_ranges, expected_ranges,
            "depth-3 verified_code_ranges must exclude BOTH outer (13 B) and inner (9 B) padding"
        );
        assert_eq!(report.merged_verified_ranges, expected_ranges);
        assert_eq!(
            report.verified_exec_bytes, 884,
            "depth-3 kv_batch_outer must credit exact 884 B (131 + 263 + 490), NOT 893 B!"
        );
        assert_eq!(
            report.unverified_text_bytes, 22,
            "unverified_text_bytes must account for all 22 padding bytes (13 outer + 9 inner)"
        );
        check_coverage_gate(&report, &report)
            .expect("depth-3 non-padding v2 coverage report passes gate");

        // R30 P1-F negative controls:
        // 1. Widening the 762 B depth-2 child's `body_subranges` from `[[0,263), [272,762)]` to
        //    `[[0,762)]` (trying to claim 893/13 instead of 884/22 with unchanged ELF & unchanged
        //    byte digests!) MUST fail closed with `E_PCC_REPORT_CHILD_LAYOUT_MISMATCH`!
        let widened_child_json = serde_json::to_string(&mk_depth3_receipt(
            outer_caller_len,
            vec![CodeBodySubrange {
                start_offset: 0,
                end_offset: 762,
            }],
        ))
        .unwrap();
        let err_widened_child = build_coverage_report_with_authority(
            &elf,
            &[widened_child_json.as_str()],
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect_err("widening depth-2 child body_subranges in JSON MUST fail closed");
        assert_eq!(
            err_widened_child.code,
            "E_PCC_REPORT_CHILD_LAYOUT_MISMATCH"
        );

        // 2. Widening outer `caller_len` from `131` to `144` (trying to claim 897/9 instead of
        //    884/22 with unchanged ELF & unchanged byte digests!) MUST fail closed with
        //    `E_PCC_REPORT_LAYOUT_MISMATCH`!
        let widened_outer_json =
            serde_json::to_string(&mk_depth3_receipt(144, depth2_subranges)).unwrap();
        let err_widened_outer = build_coverage_report_with_authority(
            &elf,
            &[widened_outer_json.as_str()],
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect_err("widening outer caller_len in JSON MUST fail closed");
        assert_eq!(err_widened_outer.code, "E_PCC_REPORT_LAYOUT_MISMATCH");

        // 3. Submitting composite depth-3 StoreWorld receipt with NO pinned store
        //    (`PinnedLayoutAuthority::builtins_only()`) MUST fail closed with
        //    `E_PCC_REPORT_UNPINNED_CHILD_LAYOUT`!
        let err_unpinned = build_coverage_report_with_policy(
            &elf,
            &[receipt_json.as_str()],
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
        )
        .expect_err("composite depth-3 StoreWorld receipt with builtins_only() MUST fail closed");
        assert_eq!(err_unpinned.code, "E_PCC_REPORT_UNPINNED_CHILD_LAYOUT");

        // 4. R31 P1-1 negative control (a): Forged depth-3 StoreWorld receipt claiming
        //    `callees: []`, `call_sites: []`, `caller_len == 906` (trying to bypass the pinned
        //    store and claim all 22 padding bytes!) MUST fail closed with
        //    `E_PCC_REPORT_LAYOUT_MISMATCH` against the real pinned store AND
        //    `E_PCC_REPORT_UNPINNED_OUTER_LAYOUT` with `builtins_only()`!
        let mut forged_empty_sw = receipt.clone();
        forged_empty_sw.callees.clear();
        forged_empty_sw.call_sites.clear();
        forged_empty_sw.caller_len = outer_total_len;
        let forged_empty_sw_json = serde_json::to_string(&forged_empty_sw).unwrap();
        let err_forged_empty_sw = build_coverage_report_with_authority(
            &elf,
            &[forged_empty_sw_json.as_str()],
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect_err("forged depth-3 StoreWorld receipt with callees=[] MUST fail closed");
        assert_eq!(err_forged_empty_sw.code, "E_PCC_REPORT_LAYOUT_MISMATCH");

        let err_forged_empty_sw_unpinned = build_coverage_report_with_policy(
            &elf,
            &[forged_empty_sw_json.as_str()],
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
        )
        .expect_err("forged depth-3 StoreWorld receipt with callees=[] and builtins_only() MUST fail closed");
        assert_eq!(
            err_forged_empty_sw_unpinned.code,
            "E_PCC_REPORT_UNPINNED_OUTER_LAYOUT"
        );

        // Negative controls: malformed `body_subranges` on a receipt MUST fail closed!
        let oob_json = serde_json::to_string(&mk_depth3_receipt(
            outer_caller_len,
            vec![CodeBodySubrange {
                start_offset: 0,
                end_offset: (middle_total_len as u64) + 1,
            }],
        ))
        .unwrap();
        let err_oob = build_coverage_report_with_authority(
            &elf,
            &[oob_json.as_str()],
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect_err("out-of-bounds body_subrange must fail closed");
        assert_eq!(err_oob.code, "E_PCC_INVALID_VERIFIED_RANGE");

        let overlap_json = serde_json::to_string(&mk_depth3_receipt(
            outer_caller_len,
            vec![
                CodeBodySubrange {
                    start_offset: 0,
                    end_offset: 300,
                },
                CodeBodySubrange {
                    start_offset: 272,
                    end_offset: 762,
                },
            ],
        ))
        .unwrap();
        let err_overlap = build_coverage_report_with_authority(
            &elf,
            &[overlap_json.as_str()],
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect_err("overlapping body_subranges must fail closed");
        assert_eq!(err_overlap.code, "E_PCC_INVALID_VERIFIED_RANGE");

        let inverted_json = serde_json::to_string(&mk_depth3_receipt(
            outer_caller_len,
            vec![CodeBodySubrange {
                start_offset: 100,
                end_offset: 100,
            }],
        ))
        .unwrap();
        let err_inv = build_coverage_report_with_authority(
            &elf,
            &[inverted_json.as_str()],
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect_err("empty/inverted body_subrange must fail closed");
        assert_eq!(err_inv.code, "E_PCC_INVALID_VERIFIED_RANGE");
        let _ = fs::remove_dir_all(&store_dir);
    }

    #[test]
    fn r27_p1_c_coverage_gate_rejects_legacy_v1_and_empty_verified_code_ranges() {
        let exec = vec![0x90u8; 128];
        let elf = make_standard_exec_elf(&exec);

        let rec = VerifiedFunctionRecord {
            fn_name: "composite_fn".to_string(),
            vaddr_start: 0x1000,
            vaddr_end: 0x1060,
            verified_code_ranges: vec![
                VaddrRange {
                    vaddr_start: 0x1000,
                    vaddr_end: 0x1020,
                },
                VaddrRange {
                    vaddr_start: 0x1030,
                    vaddr_end: 0x1060,
                },
            ],
            code_blake3: blake3::hash(&exec[0..0x60]).to_hex().to_string(),
            ssa_blake3: blake3::hash(b"r27_p1_c:ssa").to_hex().to_string(),
            contract_hash: blake3::hash(b"r27_p1_c:contract").to_hex().to_string(),
            stack_bound: Some(64),
            step_bound: None,
            caller_step_bound: None,
            bounded_step_bound: None,
            proof_scope: None,
            callee_hashes: Vec::new(),
            independent_kernel_verified: true,
        };
        let valid_v2 = compute_coverage_report(&elf, vec![rec.clone()]).expect("valid v2 report");
        assert_eq!(valid_v2.schema, "noble-pcc-coverage-report/v2");
        assert_eq!(valid_v2.verified_exec_bytes, 0x50);
        assert_eq!(valid_v2.unverified_text_bytes, 128 - 0x50);
        check_coverage_gate(&valid_v2, &valid_v2).expect("valid v2 report passes gate");

        // 1. Legacy v1 composite report (with inflated whole-span accounting and empty
        //    `verified_code_ranges`) MUST be rejected fail-closed as BOTH current and baseline
        //    with `E_PCC_COVERAGE_SCHEMA_UNSUPPORTED`!
        let mut legacy_v1 = valid_v2.clone();
        legacy_v1.schema = "noble-pcc-coverage-report/v1".to_string();
        legacy_v1.verified_functions[0].verified_code_ranges.clear();
        legacy_v1.merged_verified_ranges = vec![VaddrRange {
            vaddr_start: 0x1000,
            vaddr_end: 0x1060,
        }];
        legacy_v1.verified_exec_bytes = 0x60;
        legacy_v1.unverified_text_bytes = 128 - 0x60;

        let err_v1_cur = check_coverage_gate(&legacy_v1, &valid_v2)
            .expect_err("legacy v1 current report MUST fail closed");
        assert_eq!(err_v1_cur.error.code, "E_PCC_COVERAGE_SCHEMA_UNSUPPORTED");

        let err_v1_base = check_coverage_gate(&valid_v2, &legacy_v1)
            .expect_err("legacy v1 baseline report MUST fail closed");
        assert_eq!(err_v1_base.error.code, "E_PCC_COVERAGE_SCHEMA_UNSUPPORTED");

        // 2. A v2 report whose `VerifiedFunctionRecord` has empty `verified_code_ranges`
        //    (whether in-memory or deserialized from JSON omitting the field) MUST fail closed
        //    with `E_PCC_COVERAGE_MISSING_CODE_RANGES` in BOTH `check_coverage_gate` AND
        //    `compute_coverage_report`!
        let mut v2_empty = valid_v2.clone();
        v2_empty.verified_functions[0].verified_code_ranges.clear();
        v2_empty.merged_verified_ranges = vec![VaddrRange {
            vaddr_start: 0x1000,
            vaddr_end: 0x1060,
        }];
        v2_empty.verified_exec_bytes = 0x60;
        v2_empty.unverified_text_bytes = 128 - 0x60;

        let err_empty_cur = check_coverage_gate(&v2_empty, &valid_v2)
            .expect_err("v2 report with empty verified_code_ranges MUST fail closed");
        assert_eq!(
            err_empty_cur.error.code,
            "E_PCC_COVERAGE_MISSING_CODE_RANGES"
        );
        let err_empty_base = check_coverage_gate(&valid_v2, &v2_empty)
            .expect_err("v2 baseline with empty verified_code_ranges MUST fail closed");
        assert_eq!(
            err_empty_base.error.code,
            "E_PCC_COVERAGE_MISSING_CODE_RANGES"
        );

        // Also check JSON omitting `verified_code_ranges` deserializes and fails closed with
        // `E_PCC_COVERAGE_MISSING_CODE_RANGES`!
        let mut v2_json_val = serde_json::to_value(&v2_empty).unwrap();
        v2_json_val["verified_functions"][0]
            .as_object_mut()
            .unwrap()
            .remove("verified_code_ranges");
        let deserialized_missing: CoverageReport =
            serde_json::from_value(v2_json_val).expect("deserialize missing verified_code_ranges");
        let err_deser_missing = check_coverage_gate(&deserialized_missing, &valid_v2)
            .expect_err("JSON omitting verified_code_ranges MUST fail closed");
        assert_eq!(
            err_deser_missing.error.code,
            "E_PCC_COVERAGE_MISSING_CODE_RANGES"
        );

        let mut rec_empty = rec;
        rec_empty.verified_code_ranges.clear();
        let err_compute = compute_coverage_report(&elf, vec![rec_empty])
            .expect_err("compute_coverage_report MUST reject empty verified_code_ranges");
        assert_eq!(err_compute.code, "E_PCC_COVERAGE_MISSING_CODE_RANGES");

        // 3. Single-body scalar/leaf records produced by receipt ingestion MUST populate explicit
        //    non-empty `verified_code_ranges == vec![[vaddr_start, vaddr_end)]`!
        let fnv_bytes = hex_to_bytes(canonical_leaf_text_hex(LeafKernel::Fnv1aHashU8))
            .expect("canonical fnv1a_hash_u8 bytes");
        let mut leaf_elf = make_standard_exec_elf(&fnv_bytes);
        leaf_elf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
        let leaf_lv = parse_elf64_loader_view(&leaf_elf).expect("leaf loader view");
        let leaf_sem = crate::pcc_leaf::PINNED_LEAF_CLOSURE_FNV1A_HASH_U8;
        let leaf_receipt = VerifyLeafPccReceipt {
            schema: PCC_LEAF_RECEIPT_SCHEMA.to_string(),
            status: "verified".to_string(),
            verified: true,
            trust_model: "lean4.35-only".to_string(),
            leaf_name: "fnv1a_hash_u8".to_string(),
            fn_name: "fnv1a_hash_u8".to_string(),
            elf_path: "r27_p1_c_leaf.elf".to_string(),
            elf_blake3: blake3::hash(&leaf_elf).to_hex().to_string(),
            vaddr_start: 0x1000,
            vaddr_end: 0x1000 + fnv_bytes.len() as u64,
            extraction_mode: Some(LEAF_EXTRACTION_MODE_STATIC_PVH_VADDR.to_string()),
            text_size_bytes: fnv_bytes.len(),
            text_blake3: hash_pcc_text_bytes(&fnv_bytes),
            text_bytes_hex: bytes_to_hex(&fnv_bytes),
            static_stack_bound_bytes: LeafKernel::Fnv1aHashU8.static_stack_bound_bytes(),
            ssa_blake3: compute_leaf_ssa_blake3(LeafKernel::Fnv1aHashU8, leaf_sem),
            stmt_blake3: compute_leaf_stmt_blake3(&render_leaf_verification_lean(
                LeafKernel::Fnv1aHashU8,
                &fnv_bytes,
            )),
            semantics_blake3: leaf_sem.to_string(),
            lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
            lean_ms: 10,
            axioms: vec!["propext".to_string()],
            base_olean_pins: std::collections::BTreeMap::new(),
            authenticated_base_olean_pins: None,
            independent_kernel_recheck: None,
            leaf_manifest_blake3: None,
            release_receipt_blake3: None,
            release_receipt: None,
        };
        let leaf_rec = extract_verified_record_from_receipt_json(
            &leaf_elf,
            &leaf_lv,
            &serde_json::to_string(&leaf_receipt).unwrap(),
        )
        .expect("leaf receipt ingestion");
        assert_eq!(
            leaf_rec.verified_code_ranges,
            vec![VaddrRange {
                vaddr_start: 0x1000,
                vaddr_end: 0x1000 + fnv_bytes.len() as u64,
            }]
        );
    }

    #[test]
    fn r27_p2_stale_loader_view_returns_error_without_panicking() {
        let mut exec = vec![0x90u8; 64];
        let fn_bytes = [0x48u8, 0x89, 0xf8, 0xc3, 0x0f, 0x1f, 0x40, 0x00];
        exec[16..24].copy_from_slice(&fn_bytes);
        let mut full_elf = make_standard_exec_elf(&exec);
        full_elf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());

        // Parse a valid `LoaderViewElf` from the full ELF, then truncate `elf_bytes` so the
        // stale `LoaderViewElf` references `[0x1000, 0x1040)` past the shortened buffer end!
        let stale_lv = parse_elf64_loader_view(&full_elf).expect("parse full elf");
        let truncated_elf = &full_elf[..0x1010];

        // 1. Direct `locate_unique_bytes_in_exec_segments` returns `Err(E_PCC_LOADER_VIEW_BOUNDS)`
        //    with ZERO panic!
        let err_direct = locate_unique_bytes_in_exec_segments(
            truncated_elf,
            &stale_lv.exec_segments,
            &fn_bytes,
        )
        .expect_err("stale LoaderViewElf with truncated elf_bytes must return error");
        assert_eq!(err_direct.code, "E_PCC_LOADER_VIEW_BOUNDS");

        // 2. End-to-end receipt ingestion (`extract_verified_record_from_receipt_json` with a
        //    linked receipt omitting `vaddr_start`/`vaddr_end`) routes through
        //    `locate_unique_bytes_in_exec_segments` and returns `Err(E_PCC_LOADER_VIEW_BOUNDS)`
        //    with ZERO panic!
        let linked_no_vaddr = VerifyLinkedPccReceipt {
            schema: PCC_LINKED_RECEIPT_SCHEMA.to_string(),
            status: "verified".to_string(),
            verified: true,
            trust_model: "lean4.35-only".to_string(),
            fn_name: "stale_lv_test_fn".to_string(),
            depth: 1,
            ssa_blake3: blake3::hash(b"r27_p2:ssa").to_hex().to_string(),
            stmt_blake3: blake3::hash(b"r27_p2:stmt").to_hex().to_string(),
            semantics_blake3: PINNED_CALL_LINK_SEMANTICS_BLAKE3.to_string(),
            caller_len: fn_bytes.len(),
            linked_text_len: fn_bytes.len(),
            frame_bytes: 0,
            static_stack_bound_bytes: 8,
            linked_text_blake3: hash_pcc_text_bytes(&fn_bytes),
            raw_linked_text_blake3: blake3::hash(&fn_bytes).to_hex().to_string(),
            verified_linked_text_hex: bytes_to_hex(&fn_bytes),
            vaddr_start: None,
            vaddr_end: None,
            static_step_bound: Some(4),
            callees: Vec::new(),
            call_sites: Vec::new(),
            transitive_isa_required: Vec::new(),
            lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
            lean_ms: 5,
            axioms: vec!["propext".to_string()],
            inclusive_resource_verified: true,
            entry_pre_nonvacuous_verified: true,
            base_olean_pins: std::collections::BTreeMap::new(),
            authenticated_base_olean_pins: None,
            independent_kernel_recheck: None,
            registered_in_store: false,
            registered_lean_module: None,
            store_index_blake3: None,
            release_receipt_blake3: None,
            release_receipt: None,
        };
        let err_ingest = extract_verified_record_from_receipt_json(
            truncated_elf,
            &stale_lv,
            &serde_json::to_string(&linked_no_vaddr).unwrap(),
        )
        .expect_err("stale LoaderViewElf during receipt ingestion must not panic");
        assert_eq!(err_ingest.code, "E_PCC_LOADER_VIEW_BOUNDS");

        // 3. Overflowing `p_offset + p_filesz` also returns `Err(E_PCC_LOADER_VIEW_BOUNDS)` cleanly!
        let overflow_segs = vec![ExecSegmentRange {
            p_vaddr: 0x1000,
            p_offset: u64::MAX - 4,
            p_filesz: 16,
            p_memsz: 16,
            p_flags: 4 | PF_X,
        }];
        let err_ovf =
            locate_unique_bytes_in_exec_segments(truncated_elf, &overflow_segs, &fn_bytes)
                .expect_err("overflowing exec segment bounds must return error");
        assert_eq!(err_ovf.code, "E_PCC_LOADER_VIEW_BOUNDS");
    }

    #[test]
    fn r28_p1_1_depth3_nested_scalar_linked_excludes_child_padding() {
        // Exact `depth3_top` scalar linked geometry (`R28 P1 #1`):
        // - Depth-1 leaf (`fnv1a_hash_u8`): 47 B -> body_subranges = [[0, 47)]
        // - Depth-2 middle caller: 661 B caller + 11 B 0xCC padding [661, 672) + 47 B leaf @ 672 = 719 B
        //   -> body_subranges = [[0, 661), [672, 719)] (708 B verified, 11 B padding excluded)
        // - Depth-3 `depth3_top`: 395 B outer caller + 5 B 0xCC padding [395, 400) + 719 B child @ 400 = 1,119 B
        //   -> exact 3 intervals: [0, 395), [400, 1061), [1072, 1119) = 1,103 B verified (NOT 1,114 B!)
        //   -> 16 B unverified padding (5 B outer + 11 B inner)
        let mut reg = CalleeRegistry::with_builtin_proved_kernels();
        let fnv_rec = reg
            .get_builtin(noble_ssa::nssa_call_ir::BuiltinCalleeKind::Fnv1aHashU8)
            .clone();
        let leaf_len = fnv_rec.text_bytes.len();
        assert_eq!(leaf_len, 47);
        let mid_caller_len = 661usize;
        let mid_leaf_off = 672usize; // 11 B alignment padding [661, 672)
        let mid_total_len = mid_leaf_off + leaf_len; // 719 B
        let top_caller_len = 395usize;
        let top_child_off = 400usize; // 5 B alignment padding [395, 400)
        let top_total_len = top_child_off + mid_total_len; // 1,119 B
        assert_eq!(mid_total_len, 719);
        assert_eq!(top_total_len, 1119);

        let leaf_bytes = fnv_rec.text_bytes.clone();
        let mut mid_bytes = vec![0xCCu8; mid_total_len];
        mid_bytes[..mid_caller_len].fill(0x42);
        mid_bytes[mid_leaf_off..mid_total_len].copy_from_slice(&leaf_bytes);

        let mut top_bytes = vec![0xCCu8; top_total_len];
        top_bytes[..top_caller_len].fill(0x43);
        top_bytes[top_child_off..top_total_len].copy_from_slice(&mid_bytes);

        let depth1_subranges =
            crate::pcc_linked::compute_linked_body_subranges(leaf_len, leaf_len, &[])
                .expect("depth-1 leaf subranges");
        assert_eq!(
            depth1_subranges,
            vec![CodeBodySubrange {
                start_offset: 0,
                end_offset: 47,
            }]
        );

        let leaf_callee_info = VerifiedLinkedCalleeInfo {
            callee_idx: 0,
            name: fnv_rec.canonical_name.clone(),
            depth: 1,
            ssa_blake3: fnv_rec.ssa_blake3.clone(),
            raw_text_blake3: fnv_rec.raw_text_blake3.clone(),
            text_blake3: fnv_rec.text_blake3.clone(),
            target_offset: mid_leaf_off,
            byte_len: leaf_len,
            arity: 2,
            static_stack_bytes: 0,
            contract_blake3: None,
            selected_impl_ssa_blake3: None,
            selected_impl_text_blake3: None,
            isa_required: noble_ssa::nssa_call_ir::IsaRequirement::BaselineX86_64,
            contract_max_stack_bytes: None,
            body_subranges: depth1_subranges,
        };
        let depth2_subranges = crate::pcc_linked::compute_linked_body_subranges(
            mid_caller_len,
            mid_total_len,
            std::slice::from_ref(&leaf_callee_info),
        )
        .expect("depth-2 composite subranges");
        assert_eq!(
            depth2_subranges,
            vec![
                CodeBodySubrange {
                    start_offset: 0,
                    end_offset: 661,
                },
                CodeBodySubrange {
                    start_offset: 672,
                    end_offset: 719,
                },
            ]
        );
        let mid_src = format!(
            "fn depth2_mid(buf.u8 %a, %n: i64) -> i64 {{\n  %h = call @fnv1a_hash_u8#{}(%a, %n)\n  ret %h\n}}",
            fnv_rec.ssa_blake3
        );
        let (mid_ssa, _mid_stmt) = register_test_scalar_caller(
            &mut reg,
            &mid_src,
            &mid_bytes,
            depth2_subranges.clone(),
            64,
            2,
        );

        let mid_callee_info = VerifiedLinkedCalleeInfo {
            callee_idx: 0,
            name: "depth2_mid".to_string(),
            depth: 2,
            ssa_blake3: mid_ssa.clone(),
            raw_text_blake3: blake3::hash(&mid_bytes).to_hex().to_string(),
            text_blake3: hash_pcc_text_bytes(&mid_bytes),
            target_offset: top_child_off,
            byte_len: mid_total_len,
            arity: 2,
            static_stack_bytes: 64,
            contract_blake3: None,
            selected_impl_ssa_blake3: None,
            selected_impl_text_blake3: None,
            isa_required: noble_ssa::nssa_call_ir::IsaRequirement::BaselineX86_64,
            contract_max_stack_bytes: None,
            body_subranges: depth2_subranges.clone(),
        };
        let depth3_subranges = crate::pcc_linked::compute_linked_body_subranges(
            top_caller_len,
            top_total_len,
            std::slice::from_ref(&mid_callee_info),
        )
        .expect("depth-3 composite subranges");
        assert_eq!(
            depth3_subranges,
            vec![
                CodeBodySubrange {
                    start_offset: 0,
                    end_offset: 395,
                },
                CodeBodySubrange {
                    start_offset: 400,
                    end_offset: 1061,
                },
                CodeBodySubrange {
                    start_offset: 1072,
                    end_offset: 1119,
                },
            ],
            "compute_linked_body_subranges MUST emit exact 3 non-padding intervals"
        );
        let non_pad_sum: u64 = depth3_subranges
            .iter()
            .map(|r| r.end_offset - r.start_offset)
            .sum();
        assert_eq!(non_pad_sum, 1103);
        let top_src = format!(
            "fn depth3_top(buf.u8 %a, %n: i64) -> i64 {{\n  %h = call @depth2_mid#{mid_ssa}(%a, %n)\n  ret %h\n}}"
        );
        let (top_ssa, top_stmt) = register_test_scalar_caller(
            &mut reg,
            &top_src,
            &top_bytes,
            depth3_subranges,
            144,
            3,
        );
        let (store_dir, pinned_scalar) = pin_test_scalar_registry("r28_p1_1", &reg);
        let authority = PinnedLayoutAuthority::new(Some(pinned_scalar), None);

        // Place the 1,119 B `depth3_top` image at `base = 0x1000` in a static PVH `ET_EXEC` ELF.
        let mut elf = make_standard_exec_elf(&top_bytes);
        elf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
        let base = 0x1000u64;
        let vaddr_end = base + top_total_len as u64;
        let site0 = VerifiedCallSiteInfo {
            site_id: "site_0".to_string(),
            callee_index: 0,
            callee_fn: mid_callee_info.name.clone(),
            callee_code_blake3: mid_callee_info.raw_text_blake3.clone(),
            callee_ssa_blake3: mid_callee_info.ssa_blake3.clone(),
            callee_contract_blake3: None,
        };
        let receipt = VerifyLinkedPccReceipt {
            schema: PCC_LINKED_RECEIPT_SCHEMA.to_string(),
            status: "verified".to_string(),
            verified: true,
            trust_model: "lean4.35-only".to_string(),
            fn_name: "depth3_top".to_string(),
            depth: 3,
            ssa_blake3: top_ssa,
            stmt_blake3: top_stmt,
            semantics_blake3: PINNED_CALL_LINK_SEMANTICS_BLAKE3.to_string(),
            caller_len: top_caller_len,
            linked_text_len: top_total_len,
            frame_bytes: 64,
            static_stack_bound_bytes: 144,
            linked_text_blake3: hash_pcc_text_bytes(&top_bytes),
            raw_linked_text_blake3: blake3::hash(&top_bytes).to_hex().to_string(),
            verified_linked_text_hex: bytes_to_hex(&top_bytes),
            vaddr_start: Some(base),
            vaddr_end: Some(vaddr_end),
            static_step_bound: Some(14),
            callees: vec![mid_callee_info],
            call_sites: vec![site0],
            transitive_isa_required: Vec::new(),
            lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
            lean_ms: 21,
            axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
            inclusive_resource_verified: true,
            entry_pre_nonvacuous_verified: true,
            base_olean_pins: std::collections::BTreeMap::new(),
            authenticated_base_olean_pins: None,
            independent_kernel_recheck: None,
            registered_in_store: false,
            registered_lean_module: None,
            store_index_blake3: None,
            release_receipt_blake3: None,
            release_receipt: None,
        };

        let receipt_json = serde_json::to_string(&receipt).unwrap();
        let report = build_coverage_report_with_authority(
            &elf,
            &[receipt_json.as_str()],
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect("depth-3 scalar linked coverage report");

        let expected_ranges = vec![
            VaddrRange {
                vaddr_start: base,
                vaddr_end: base + 395,
            },
            VaddrRange {
                vaddr_start: base + 400,
                vaddr_end: base + 1061,
            },
            VaddrRange {
                vaddr_start: base + 1072,
                vaddr_end: base + 1119,
            },
        ];
        assert_eq!(report.schema, PCC_COVERAGE_REPORT_SCHEMA);
        assert_eq!(report.total_exec_bytes, 1119);
        assert_eq!(report.verified_functions.len(), 1);
        assert_eq!(
            report.verified_functions[0].verified_code_ranges, expected_ranges,
            "depth3_top verified_code_ranges MUST exclude BOTH outer (5 B) and inner (11 B) padding"
        );
        assert_eq!(report.merged_verified_ranges, expected_ranges);
        assert_eq!(
            report.verified_exec_bytes, 1103,
            "depth3_top MUST credit exact 1,103 B (395 + 661 + 47), NOT 1,114 B!"
        );
        assert_eq!(
            report.unverified_text_bytes, 16,
            "unverified_text_bytes MUST count all 16 padding bytes (5 outer + 11 inner)"
        );
        check_coverage_gate(&report, &report)
            .expect("depth3_top v2 non-padding coverage report passes gate");

        // R30 P1-F negative controls for depth-3 scalar linked (`depth3_top`, 1,103 vs 1,114 B):
        // 1. Widening depth-2 child `body_subranges` from `[[0, 661), [672, 719)]` to `[[0, 719)]`
        //    (trying to claim 1,114 B instead of 1,103 B!) MUST fail closed with
        //    `E_PCC_REPORT_CHILD_LAYOUT_MISMATCH`!
        let mut widened_child = receipt.clone();
        widened_child.callees[0].body_subranges = vec![CodeBodySubrange {
            start_offset: 0,
            end_offset: 719,
        }];
        let err_widened_child = build_coverage_report_with_authority(
            &elf,
            &[serde_json::to_string(&widened_child).unwrap().as_str()],
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect_err("widening depth-2 scalar child body_subranges MUST fail closed");
        assert_eq!(
            err_widened_child.code,
            "E_PCC_REPORT_CHILD_LAYOUT_MISMATCH"
        );

        // 2. Widening outer `caller_len` from `395` to `400` (claiming 5 B outer padding!) MUST
        //    fail closed with `E_PCC_REPORT_LAYOUT_MISMATCH`!
        let mut widened_outer = receipt.clone();
        widened_outer.caller_len = 400;
        let err_widened_outer = build_coverage_report_with_authority(
            &elf,
            &[serde_json::to_string(&widened_outer).unwrap().as_str()],
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect_err("widening depth3_top caller_len MUST fail closed");
        assert_eq!(err_widened_outer.code, "E_PCC_REPORT_LAYOUT_MISMATCH");

        // 3. Submitting depth3_top with NO pinned store (`PinnedLayoutAuthority::builtins_only()`)
        //    MUST fail closed with `E_PCC_REPORT_UNPINNED_CHILD_LAYOUT`!
        let err_unpinned = build_coverage_report_with_policy(
            &elf,
            &[receipt_json.as_str()],
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
        )
        .expect_err("depth3_top scalar linked receipt with builtins_only() MUST fail closed");
        assert_eq!(err_unpinned.code, "E_PCC_REPORT_UNPINNED_CHILD_LAYOUT");

        // 4. R31 P1-1 negative control (b): Forged depth-3 scalar linked receipt claiming
        //    `callees: []`, `call_sites: []`, `caller_len == 1119` (trying to eat the 16 B padding
        //    AND promote caller-only `static_step_bound` to unconditional whole-call `step_bound`!)
        //    MUST fail closed with `E_PCC_REPORT_LAYOUT_MISMATCH` against the real pinned store
        //    AND `E_PCC_REPORT_UNPINNED_OUTER_LAYOUT` with `builtins_only()`!
        let mut forged_empty_linked = receipt.clone();
        forged_empty_linked.callees.clear();
        forged_empty_linked.call_sites.clear();
        forged_empty_linked.caller_len = top_total_len;
        let forged_empty_linked_json = serde_json::to_string(&forged_empty_linked).unwrap();
        let err_forged_empty_linked = build_coverage_report_with_authority(
            &elf,
            &[forged_empty_linked_json.as_str()],
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect_err("forged depth-3 scalar linked receipt with callees=[] MUST fail closed");
        assert_eq!(err_forged_empty_linked.code, "E_PCC_REPORT_LAYOUT_MISMATCH");

        let err_forged_empty_linked_unpinned = build_coverage_report_with_policy(
            &elf,
            &[forged_empty_linked_json.as_str()],
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
        )
        .expect_err("forged depth-3 scalar linked receipt with callees=[] and builtins_only() MUST fail closed");
        assert_eq!(
            err_forged_empty_linked_unpinned.code,
            "E_PCC_REPORT_UNPINNED_OUTER_LAYOUT"
        );
        let _ = fs::remove_dir_all(&store_dir);
    }

    #[test]
    fn r28_p1_b_empty_child_body_subranges_fails_closed_for_both_store_world_and_scalar_linked() {
        // Part A: StoreWorld 906 B depth-3 layout (`131 B + 13 B pad + (263 B + 9 B pad + 490 B)`).
        // Empty `body_subranges: []` MUST fail closed with `E_PCC_MISSING_CHILD_BODY_SUBRANGES`
        // (NEVER silently crediting 893 B!), and omitted `"body_subranges"` JSON MUST fail deserialization!
        let mut sw_child_bytes = vec![0xCCu8; 762];
        sw_child_bytes[..263].fill(0x51);
        sw_child_bytes[272..762].fill(0x52);
        let mut sw_outer_bytes = vec![0xCCu8; 906];
        sw_outer_bytes[..131].fill(0x53);
        sw_outer_bytes[144..906].copy_from_slice(&sw_child_bytes);

        let mut sw_elf = make_standard_exec_elf(&sw_outer_bytes);
        sw_elf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
        let sw_elf_b3 = blake3::hash(&sw_elf).to_hex().to_string();
        let base = 0x1000u64;

        let sw_child_raw = blake3::hash(&sw_child_bytes).to_hex().to_string();
        let sw_child_ssa = blake3::hash(b"r28_p1_b:sw:mid:ssa").to_hex().to_string();
        let sw_receipt_empty = VerifyStoreWorldPccReceipt {
            schema: PCC_STORE_WORLD_RECEIPT_SCHEMA.to_string(),
            status: "verified".to_string(),
            verified: true,
            trust_model: "lean4.35-only".to_string(),
            program: "ssa:kv_batch_outer".to_string(),
            fn_name: "kv_batch_outer".to_string(),
            ssa_blake3: Some(blake3::hash(b"r28_p1_b:sw:outer:ssa").to_hex().to_string()),
            stmt_blake3: blake3::hash(b"r28_p1_b:sw:outer:stmt").to_hex().to_string(),
            semantics_blake3: PINNED_STORE_WORLD_SEMANTICS_BLAKE3.to_string(),
            elf_blake3: sw_elf_b3,
            extraction_mode: Some(StoreWorldExtractionMode::StaticPvhVaddr),
            caller_len: 131,
            linked_text_len: 906,
            frame_bytes: 128,
            static_stack_bound_bytes: 384,
            linked_text_blake3: hash_pcc_text_bytes(&sw_outer_bytes),
            raw_linked_text_blake3: blake3::hash(&sw_outer_bytes).to_hex().to_string(),
            verified_linked_text_hex: bytes_to_hex(&sw_outer_bytes),
            vaddr_start: base,
            vaddr_end: base + 906,
            callees: vec![crate::pcc_store_world::VerifiedStoreWorldCalleeInfo {
                callee_idx: 0,
                name: "kv_batch_apply".to_string(),
                builtin_kind: None,
                ssa_blake3: sw_child_ssa.clone(),
                raw_text_blake3: sw_child_raw.clone(),
                text_blake3: hash_pcc_text_bytes(&sw_child_bytes),
                target_offset: 144,
                byte_len: 762,
                arity: 4,
                static_stack_bytes: 248,
                isa_required: Vec::new(),
                body_subranges: Vec::new(),
            }],
            call_sites: vec![VerifiedCallSiteInfo {
                site_id: "site_0".to_string(),
                callee_index: 0,
                callee_fn: "kv_batch_apply".to_string(),
                callee_code_blake3: sw_child_raw,
                callee_ssa_blake3: sw_child_ssa,
                callee_contract_blake3: None,
            }],
            transitive_isa_required: Vec::new(),
            lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
            lean_ms: 15,
            axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
            inclusive_resource_verified: true,
            entry_pre_nonvacuous_verified: true,
            base_olean_pins: std::collections::BTreeMap::new(),
            authenticated_base_olean_pins: None,
            independent_kernel_recheck: None,
            builtin_manifest_blake3: None,
            base_cert_blake3: None,
            release_receipt_blake3: None,
            release_receipt: None,
        };
        let sw_empty_json = serde_json::to_string(&sw_receipt_empty).unwrap();
        let sw_err = build_coverage_report_with_policy(
            &sw_elf,
            &[sw_empty_json.as_str()],
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
        )
        .expect_err("StoreWorld empty child body_subranges MUST fail closed (never credit 893 B!)");
        assert_eq!(sw_err.code, "E_PCC_MISSING_CHILD_BODY_SUBRANGES");

        // Omitting `"body_subranges"` entirely from StoreWorld receipt JSON MUST fail serde deserialization!
        let mut sw_val: serde_json::Value = serde_json::to_value(&sw_receipt_empty).unwrap();
        sw_val["callees"][0]
            .as_object_mut()
            .unwrap()
            .remove("body_subranges");
        let sw_omitted_json = serde_json::to_string(&sw_val).unwrap();
        assert!(
            serde_json::from_str::<VerifyStoreWorldPccReceipt>(&sw_omitted_json).is_err(),
            "VerifyStoreWorldPccReceipt JSON omitting body_subranges MUST fail closed at deserialization"
        );
        let sw_omitted_err = build_coverage_report_with_policy(
            &sw_elf,
            &[sw_omitted_json.as_str()],
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
        )
        .expect_err("StoreWorld receipt omitting body_subranges MUST fail closed");
        assert_eq!(sw_omitted_err.code, "E_PCC_UNVERIFIED_RECEIPT");

        // Part B: Scalar linked 1,119 B depth-3 layout (`395 B + 5 B pad + (661 B + 11 B pad + 47 B)`).
        // Empty `body_subranges: []` MUST fail closed with `E_PCC_MISSING_CHILD_BODY_SUBRANGES`
        // (NEVER silently crediting 1,114 B!), and omitted `"body_subranges"` JSON MUST fail deserialization!
        let mut sc_child_bytes = vec![0xCCu8; 719];
        sc_child_bytes[..661].fill(0x61);
        sc_child_bytes[672..719].fill(0x62);
        let mut sc_outer_bytes = vec![0xCCu8; 1119];
        sc_outer_bytes[..395].fill(0x63);
        sc_outer_bytes[400..1119].copy_from_slice(&sc_child_bytes);

        let mut sc_elf = make_standard_exec_elf(&sc_outer_bytes);
        sc_elf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());

        let sc_child_raw = blake3::hash(&sc_child_bytes).to_hex().to_string();
        let sc_child_ssa = blake3::hash(b"r28_p1_b:sc:mid:ssa").to_hex().to_string();
        let sc_receipt_empty = VerifyLinkedPccReceipt {
            schema: PCC_LINKED_RECEIPT_SCHEMA.to_string(),
            status: "verified".to_string(),
            verified: true,
            trust_model: "lean4.35-only".to_string(),
            fn_name: "depth3_top".to_string(),
            depth: 3,
            ssa_blake3: blake3::hash(b"r28_p1_b:sc:top:ssa").to_hex().to_string(),
            stmt_blake3: blake3::hash(b"r28_p1_b:sc:top:stmt").to_hex().to_string(),
            semantics_blake3: PINNED_CALL_LINK_SEMANTICS_BLAKE3.to_string(),
            caller_len: 395,
            linked_text_len: 1119,
            frame_bytes: 64,
            static_stack_bound_bytes: 144,
            linked_text_blake3: hash_pcc_text_bytes(&sc_outer_bytes),
            raw_linked_text_blake3: blake3::hash(&sc_outer_bytes).to_hex().to_string(),
            verified_linked_text_hex: bytes_to_hex(&sc_outer_bytes),
            vaddr_start: Some(base),
            vaddr_end: Some(base + 1119),
            static_step_bound: Some(400),
            callees: vec![VerifiedLinkedCalleeInfo {
                callee_idx: 0,
                name: "depth2_mid".to_string(),
                depth: 2,
                ssa_blake3: sc_child_ssa.clone(),
                raw_text_blake3: sc_child_raw.clone(),
                text_blake3: hash_pcc_text_bytes(&sc_child_bytes),
                target_offset: 400,
                byte_len: 719,
                arity: 2,
                static_stack_bytes: 64,
                contract_blake3: None,
                selected_impl_ssa_blake3: None,
                selected_impl_text_blake3: None,
                isa_required: noble_ssa::nssa_call_ir::IsaRequirement::BaselineX86_64,
                contract_max_stack_bytes: None,
                body_subranges: Vec::new(),
            }],
            call_sites: vec![VerifiedCallSiteInfo {
                site_id: "site_0".to_string(),
                callee_index: 0,
                callee_fn: "depth2_mid".to_string(),
                callee_code_blake3: sc_child_raw,
                callee_ssa_blake3: sc_child_ssa,
                callee_contract_blake3: None,
            }],
            transitive_isa_required: Vec::new(),
            lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
            lean_ms: 15,
            axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
            inclusive_resource_verified: true,
            entry_pre_nonvacuous_verified: true,
            base_olean_pins: std::collections::BTreeMap::new(),
            authenticated_base_olean_pins: None,
            independent_kernel_recheck: None,
            registered_in_store: false,
            registered_lean_module: None,
            store_index_blake3: None,
            release_receipt_blake3: None,
            release_receipt: None,
        };
        let sc_empty_json = serde_json::to_string(&sc_receipt_empty).unwrap();
        let sc_err = build_coverage_report_with_policy(
            &sc_elf,
            &[sc_empty_json.as_str()],
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
        )
        .expect_err("Scalar linked empty child body_subranges MUST fail closed (never credit 1,114 B!)");
        assert_eq!(sc_err.code, "E_PCC_MISSING_CHILD_BODY_SUBRANGES");

        // Omitting `"body_subranges"` entirely from scalar linked receipt JSON MUST fail serde deserialization!
        let mut sc_val: serde_json::Value = serde_json::to_value(&sc_receipt_empty).unwrap();
        sc_val["callees"][0]
            .as_object_mut()
            .unwrap()
            .remove("body_subranges");
        let sc_omitted_json = serde_json::to_string(&sc_val).unwrap();
        assert!(
            serde_json::from_str::<VerifyLinkedPccReceipt>(&sc_omitted_json).is_err(),
            "VerifyLinkedPccReceipt JSON omitting body_subranges MUST fail closed at deserialization"
        );
        let sc_omitted_err = build_coverage_report_with_policy(
            &sc_elf,
            &[sc_omitted_json.as_str()],
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
        )
        .expect_err("Scalar linked receipt omitting body_subranges MUST fail closed");
        assert_eq!(sc_omitted_err.code, "E_PCC_UNVERIFIED_RECEIPT");
    }

    #[test]
    fn r31_p1_2_builtin_store_world_recomputed_stmt_cannot_bypass_pinned_store() {
        // Real 3,030 B `kv_wire_tx` layout (2846 B caller + 2 B pad + 47 B fnv1a + 1 B pad + 134 B bytes_eq)
        // under BOTH `require_independent_kernel = false` AND `require_independent_kernel = true`:
        // forging a widened `caller_len` (2846 -> 2848) AND recomputing a self-consistent
        // `stmt_blake3` MUST STILL fail closed with `E_PCC_REPORT_LAYOUT_MISMATCH` against the
        // hash-pinned `PinnedStoreWorldCalleeStore` and `E_PCC_REPORT_UNPINNED_OUTER_LAYOUT` with
        // `builtins_only()`!
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let fnv = reg
            .get_builtin(noble_ssa::nssa_call_ir::BuiltinCalleeKind::Fnv1aHashU8)
            .clone();
        let beq = reg
            .get_builtin(noble_ssa::nssa_call_ir::BuiltinCalleeKind::BytesEqAvx512)
            .clone();

        let caller_len = 2_846usize;
        let child0_off = 2_848usize;
        let child1_off = 2_896usize;
        let linked_len = 3_030usize;
        let mut linked_image = vec![0x90u8; linked_len];
        for (i, b) in linked_image[..caller_len].iter_mut().enumerate() {
            *b = ((i % 251) as u8).wrapping_add(1);
        }
        linked_image[child0_off..child0_off + fnv.text_bytes.len()]
            .copy_from_slice(&fnv.text_bytes);
        linked_image[child1_off..child1_off + beq.text_bytes.len()]
            .copy_from_slice(&beq.text_bytes);

        let mut elf = make_standard_exec_elf(&linked_image);
        elf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
        let elf_b3 = blake3::hash(&elf).to_hex().to_string();
        let base = 0x1000u64;

        let sw_callees = vec![
            VerifiedStoreWorldCalleeInfo {
                callee_idx: 0,
                name: "fnv1a_hash_u8".to_string(),
                builtin_kind: Some(noble_ssa::nssa_call_ir::BuiltinCalleeKind::Fnv1aHashU8),
                ssa_blake3: fnv.ssa_blake3.clone(),
                raw_text_blake3: fnv.raw_text_blake3.clone(),
                text_blake3: fnv.text_blake3.clone(),
                target_offset: child0_off,
                byte_len: fnv.text_bytes.len(),
                arity: 2,
                static_stack_bytes: 0,
                isa_required: Vec::new(),
                body_subranges: fnv.body_subranges.clone(),
            },
            VerifiedStoreWorldCalleeInfo {
                callee_idx: 1,
                name: "bytes_eq_avx512".to_string(),
                builtin_kind: Some(noble_ssa::nssa_call_ir::BuiltinCalleeKind::BytesEqAvx512),
                ssa_blake3: beq.ssa_blake3.clone(),
                raw_text_blake3: beq.raw_text_blake3.clone(),
                text_blake3: beq.text_blake3.clone(),
                target_offset: child1_off,
                byte_len: beq.text_bytes.len(),
                arity: 3,
                static_stack_bytes: 0,
                isa_required: Vec::new(),
                body_subranges: beq.body_subranges.clone(),
            },
        ];
        let kv_canonical_lean = render_store_world_pcc_lean_module(
            StoreWorldProgram::KvWireTx,
            &linked_image[..caller_len],
            &linked_image,
            &sw_callees,
        )
        .expect("render canonical kv_wire_tx lean statement");
        let kv_canonical_stmt =
            blake3_domain(PCC_STORE_WORLD_STMT_DOMAIN, kv_canonical_lean.as_bytes());

        let (store_dir, pinned_kv_builtin) = pin_test_builtin_sw_manifest(
            "r31_p1_2_builtin_kv",
            vec![PinnedBuiltinStoreWorldEntry {
                program: "kv_wire_tx".to_string(),
                fn_name: "kv_wire_tx".to_string(),
                code_blake3: hash_pcc_text_bytes(&linked_image),
                raw_text_blake3: blake3::hash(&linked_image).to_hex().to_string(),
                body_subranges: vec![
                    CodeBodySubrange {
                        start_offset: 0,
                        end_offset: caller_len as u64,
                    },
                    CodeBodySubrange {
                        start_offset: child0_off as u64,
                        end_offset: (child0_off + fnv.text_bytes.len()) as u64,
                    },
                    CodeBodySubrange {
                        start_offset: child1_off as u64,
                        end_offset: (child1_off + beq.text_bytes.len()) as u64,
                    },
                ],
                static_stack_bound_bytes: StoreWorldProgram::KvWireTx
                    .expected_static_stack_bound_bytes(),
                stmt_blake3: kv_canonical_stmt.clone(),
                semantics_blake3: PINNED_STORE_WORLD_SEMANTICS_BLAKE3.to_string(),
                independent_kernel_verified: true,
                export_blake3: Some(blake3::hash(b"r31-p1-2-export").to_hex().to_string()),
            }],
        );
        let authority = PinnedLayoutAuthority::builtins_only()
            .with_builtin_sw_manifest(Some(pinned_kv_builtin));
        let sw_call_sites = crate::pcc_store_world::collect_verified_store_world_builtin_call_sites(
            StoreWorldProgram::KvWireTx,
            &sw_callees,
        )
        .expect("collect kv_wire_tx call sites");

        let mk_kv_receipt = |clen: usize,
                             callees: Vec<VerifiedStoreWorldCalleeInfo>,
                             call_sites: Vec<VerifiedCallSiteInfo>,
                             stmt_override: Option<String>| {
            let stmt_blake3 = match stmt_override {
                Some(s) => s,
                None => {
                    let lean_src = render_store_world_pcc_lean_module(
                        StoreWorldProgram::KvWireTx,
                        &linked_image[..clen],
                        &linked_image,
                        &callees,
                    )
                    .expect("render kv_wire_tx lean statement");
                    blake3_domain(PCC_STORE_WORLD_STMT_DOMAIN, lean_src.as_bytes())
                }
            };
            VerifyStoreWorldPccReceipt {
                schema: PCC_STORE_WORLD_RECEIPT_SCHEMA.to_string(),
                status: "verified".to_string(),
                verified: true,
                trust_model: "lean4.35+nanoda-8MB+leanchecker-paranoid".to_string(),
                program: "kv_wire_tx".to_string(),
                fn_name: "kv_wire_tx".to_string(),
                ssa_blake3: None,
                stmt_blake3,
                semantics_blake3: PINNED_STORE_WORLD_SEMANTICS_BLAKE3.to_string(),
                elf_blake3: elf_b3.clone(),
                extraction_mode: Some(StoreWorldExtractionMode::StaticPvhVaddr),
                caller_len: clen,
                linked_text_len: linked_len,
                frame_bytes: 352,
                static_stack_bound_bytes: 368,
                linked_text_blake3: hash_pcc_text_bytes(&linked_image),
                raw_linked_text_blake3: blake3::hash(&linked_image).to_hex().to_string(),
                verified_linked_text_hex: bytes_to_hex(&linked_image),
                vaddr_start: base,
                vaddr_end: base + linked_len as u64,
                callees,
                call_sites,
                transitive_isa_required: Vec::new(),
                lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
                lean_ms: 42,
                axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
                inclusive_resource_verified: true,
                entry_pre_nonvacuous_verified: true,
                base_olean_pins: std::collections::BTreeMap::new(),
                authenticated_base_olean_pins: None,
                independent_kernel_recheck: Some(
                    crate::pcc_store_world::StoreWorldIndependentKernelReport {
                        nanoda_passed: true,
                        nanoda_ms: 120,
                        nanoda_declarations_checked: 4100,
                        nanoda_stack_size_bytes: REQUIRED_NANODA_STACK_BYTES,
                        leanexport_ms: 30,
                        exported_bytes: 131072,
                        export_blake3: blake3::hash(b"r31-p1-2-export").to_hex().to_string(),
                        export_format_version: "3.1.0".to_string(),
                        axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
                        leanexport_sha256: PINNED_LEANEXPORT_435_SHA256.to_string(),
                        nanoda_sha256: PINNED_NANODA_435_SHA256.to_string(),
                        leanchecker_paranoid_passed: true,
                        leanchecker_paranoid_ms: 210,
                        leanchecker_paranoid_sha256: PINNED_LEANCHECKER_PARANOID_435_SHA256
                            .to_string(),
                        exported_theorem_roots: Vec::new(),
                    },
                ),
                builtin_manifest_blake3: None,
            base_cert_blake3: None,
            release_receipt_blake3: None,
            release_receipt: None,
            }
        };

        let valid_json =
            serde_json::to_string(&mk_kv_receipt(caller_len, sw_callees.clone(), sw_call_sites.clone(), None))
                .unwrap();
        let widened_self_consistent_json =
            serde_json::to_string(&mk_kv_receipt(2_848, sw_callees.clone(), sw_call_sites.clone(), None))
                .unwrap();
        let forged_empty_callees_json = serde_json::to_string(&mk_kv_receipt(
            linked_len,
            Vec::new(),
            Vec::new(),
            Some(blake3::hash(b"r31-p1-2-forged-empty-stmt").to_hex().to_string()),
        ))
        .unwrap();
        let stale_stmt_json = serde_json::to_string(&mk_kv_receipt(
            caller_len,
            sw_callees,
            sw_call_sites,
            Some(blake3::hash(b"r31-p1-2-stale-stmt").to_hex().to_string()),
        ))
        .unwrap();

        for strict in [false, true] {
            // 1. Valid pinned receipt passes and credits exact 3,027 B (excluding 3 B padding).
            let rep = build_coverage_report_with_authority(
                &elf,
                &[valid_json.as_str()],
                strict,
                StoreWorldCoveragePolicy::StrictMatchElf,
                &authority,
            )
            .expect("pinned kv_wire_tx receipt must pass");
            assert_eq!(rep.verified_exec_bytes, 3_027);
            assert_eq!(rep.unverified_text_bytes, 3);
            assert_eq!(rep.provenance_verified, strict);

            // 2. Forged widened `caller_len` (2846 -> 2848) with RECOMPUTED self-consistent
            //    `stmt_blake3` MUST fail closed with `E_PCC_REPORT_LAYOUT_MISMATCH` against the
            //    pinned store AND `E_PCC_REPORT_UNPINNED_OUTER_LAYOUT` with `builtins_only()`!
            let err_widened = build_coverage_report_with_authority(
                &elf,
                &[widened_self_consistent_json.as_str()],
                strict,
                StoreWorldCoveragePolicy::StrictMatchElf,
                &authority,
            )
            .expect_err("widened kv_wire_tx with recomputed stmt_blake3 MUST fail closed");
            assert_eq!(err_widened.code, "E_PCC_REPORT_LAYOUT_MISMATCH");

            let err_widened_unpinned = build_coverage_report_with_policy(
                &elf,
                &[widened_self_consistent_json.as_str()],
                strict,
                StoreWorldCoveragePolicy::StrictMatchElf,
            )
            .expect_err("widened kv_wire_tx with builtins_only() MUST fail closed");
            assert_eq!(
                err_widened_unpinned.code,
                "E_PCC_REPORT_UNPINNED_OUTER_LAYOUT"
            );

            // 3. Forged `callees: []`, `call_sites: []`, `caller_len == 3030` MUST fail closed!
            let err_empty = build_coverage_report_with_authority(
                &elf,
                &[forged_empty_callees_json.as_str()],
                strict,
                StoreWorldCoveragePolicy::StrictMatchElf,
                &authority,
            )
            .expect_err("forged kv_wire_tx claiming callees=[] MUST fail closed");
            assert_eq!(err_empty.code, "E_PCC_REPORT_LAYOUT_MISMATCH");

            // 4. Valid pinned layout with stale/forged `stmt_blake3` STILL fails with
            //    `E_PCC_REPORT_STMT_MISMATCH`!
            let err_stale = build_coverage_report_with_authority(
                &elf,
                &[stale_stmt_json.as_str()],
                strict,
                StoreWorldCoveragePolicy::StrictMatchElf,
                &authority,
            )
            .expect_err("stale stmt_blake3 on pinned kv_wire_tx MUST fail closed");
            assert_eq!(err_stale.code, "E_PCC_REPORT_STMT_MISMATCH");
        }
        let _ = fs::remove_dir_all(&store_dir);
    }

    #[test]
    fn r32_p1_a_linked_step_bound_derived_from_pinned_ssa_and_builtin_leaf_is_none() {
        // 1. Pinned loop-free zero-callee scalar function (`fn r32_leaf_add(%x: i64, %y: i64) -> i64`):
        //    step_bound is derived exclusively from the pinned SSA AST (`compute_static_step_bound_opt`),
        //    and any disagreeing `receipt.static_step_bound` fails closed with `E_PCC_REPORT_STEP_BOUND_MISMATCH`.
        let fn_bytes = [0x48u8, 0x89, 0xf8, 0x48, 0x01, 0xf0, 0xc3, 0x90];
        let mut reg = CalleeRegistry::with_builtin_proved_kernels();
        let leaf_src = "fn r32_leaf_add(%x: i64, %y: i64) -> i64 {\n  %z = i64.add %x, %y\n  ret %z\n}\n";
        let leaf_prog = noble_ssa::nssa_call_ir::parse_nssa_call_fn(leaf_src, &reg)
            .expect("parse r32_leaf_add");
        let leaf_ast_bound = crate::pcc_linked::compute_static_step_bound_opt(&leaf_prog.prog)
            .expect("loop-free scalar function must have exact AST step bound");
        let (leaf_ssa_b3, leaf_stmt_b3) = register_test_scalar_caller(
            &mut reg,
            leaf_src,
            &fn_bytes,
            vec![CodeBodySubrange {
                start_offset: 0,
                end_offset: fn_bytes.len() as u64,
            }],
            0,
            1,
        );

        // 2. Pinned composite scalar caller calling `fnv1a_hash_u8`:
        let fnv_rec = reg
            .get_builtin(noble_ssa::nssa_call_ir::BuiltinCalleeKind::Fnv1aHashU8)
            .clone();
        let comp_caller_len = 24usize;
        let comp_child_off = 32usize;
        let comp_total_len = comp_child_off + fnv_rec.text_bytes.len();
        let mut comp_bytes = vec![0xCCu8; comp_total_len];
        comp_bytes[..comp_caller_len].fill(0x55);
        comp_bytes[comp_child_off..comp_total_len].copy_from_slice(&fnv_rec.text_bytes);
        let comp_src = format!(
            "fn r32_comp_caller(%p: i64, %n: i64) -> i64 {{\n  %h = call @fnv1a_hash_u8#{} (%p, %n)\n  ret %h\n}}\n",
            fnv_rec.ssa_blake3
        );
        let comp_prog = noble_ssa::nssa_call_ir::parse_nssa_call_fn(&comp_src, &reg)
            .expect("parse r32_comp_caller");
        let comp_ast_bound = crate::pcc_linked::compute_static_step_bound_opt(&comp_prog.prog)
            .expect("loop-free composite caller must have exact AST caller_step_bound");
        let comp_subranges = vec![
            CodeBodySubrange {
                start_offset: 0,
                end_offset: comp_caller_len as u64,
            },
            CodeBodySubrange {
                start_offset: comp_child_off as u64,
                end_offset: comp_total_len as u64,
            },
        ];
        let (comp_ssa_b3, comp_stmt_b3) = register_test_scalar_caller(
            &mut reg,
            &comp_src,
            &comp_bytes,
            comp_subranges,
            16,
            2,
        );

        let (store_dir, pinned_store) = pin_test_scalar_registry("r32_p1_a", &reg);
        let authority = PinnedLayoutAuthority::new(Some(pinned_store), None);

        // Build ELF containing:
        //   [0x1010..0x1018)       -> r32_leaf_add (8 B)
        //   [0x1020..0x1020+47)    -> fnv1a_hash_u8 (47 B)
        //   [0x1080..0x1080+79)    -> r32_comp_caller (79 B)
        let mut exec = vec![0x90u8; 256];
        exec[0x10..0x10 + fn_bytes.len()].copy_from_slice(&fn_bytes);
        exec[0x20..0x20 + fnv_rec.text_bytes.len()].copy_from_slice(&fnv_rec.text_bytes);
        exec[0x80..0x80 + comp_bytes.len()].copy_from_slice(&comp_bytes);
        let mut elf = make_standard_exec_elf(&exec);
        elf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
        let lv = parse_elf64_loader_view(&elf).expect("loader view");

        let mk_leaf_receipt = |step_bound: Option<u64>| VerifyLinkedPccReceipt {
            schema: PCC_LINKED_RECEIPT_SCHEMA.to_string(),
            status: "verified".to_string(),
            verified: true,
            trust_model: "lean4.35-only".to_string(),
            fn_name: "r32_leaf_add".to_string(),
            depth: 1,
            ssa_blake3: leaf_ssa_b3.clone(),
            stmt_blake3: leaf_stmt_b3.clone(),
            semantics_blake3: PINNED_CALL_LINK_SEMANTICS_BLAKE3.to_string(),
            caller_len: fn_bytes.len(),
            linked_text_len: fn_bytes.len(),
            frame_bytes: 0,
            static_stack_bound_bytes: 0,
            linked_text_blake3: hash_pcc_text_bytes(&fn_bytes),
            raw_linked_text_blake3: blake3::hash(&fn_bytes).to_hex().to_string(),
            verified_linked_text_hex: bytes_to_hex(&fn_bytes),
            vaddr_start: Some(0x1010),
            vaddr_end: Some(0x1010 + fn_bytes.len() as u64),
            static_step_bound: step_bound,
            callees: Vec::new(),
            call_sites: Vec::new(),
            transitive_isa_required: Vec::new(),
            lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
            lean_ms: 5,
            axioms: vec!["propext".to_string()],
            inclusive_resource_verified: true,
            entry_pre_nonvacuous_verified: true,
            base_olean_pins: std::collections::BTreeMap::new(),
            authenticated_base_olean_pins: None,
            independent_kernel_recheck: None,
            registered_in_store: false,
            registered_lean_module: None,
            store_index_blake3: None,
            release_receipt_blake3: None,
            release_receipt: None,
        };

        let ok_leaf = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            &serde_json::to_string(&mk_leaf_receipt(Some(leaf_ast_bound))).unwrap(),
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect("matching AST step bound passes");
        assert_eq!(ok_leaf.step_bound, Some(leaf_ast_bound));
        assert_eq!(ok_leaf.caller_step_bound, None);

        for forged in [Some(1u64), Some(leaf_ast_bound + 100), None] {
            let err = extract_verified_record_from_receipt_json_with_authority(
                &elf,
                &lv,
                &serde_json::to_string(&mk_leaf_receipt(forged)).unwrap(),
                false,
                StoreWorldCoveragePolicy::StrictMatchElf,
                &authority,
            )
            .expect_err("forged static_step_bound on pinned zero-callee scalar MUST fail closed");
            assert_eq!(err.code, "E_PCC_REPORT_STEP_BOUND_MISMATCH");
        }

        // Built-in atomic leaf (`fnv1a_hash_u8`) ALWAYS publishes `(step_bound: None, caller_step_bound: None)`
        // even if the offline receipt JSON tries to claim `static_step_bound: Some(42)`!
        let builtin_leaf_receipt = VerifyLinkedPccReceipt {
            fn_name: "fnv1a_hash_u8".to_string(),
            ssa_blake3: fnv_rec.ssa_blake3.clone(),
            stmt_blake3: fnv_rec.stmt_blake3.clone(),
            semantics_blake3: fnv_rec.semantics_blake3.clone(),
            caller_len: fnv_rec.text_bytes.len(),
            linked_text_len: fnv_rec.text_bytes.len(),
            linked_text_blake3: fnv_rec.text_blake3.clone(),
            raw_linked_text_blake3: fnv_rec.raw_text_blake3.clone(),
            verified_linked_text_hex: bytes_to_hex(&fnv_rec.text_bytes),
            vaddr_start: Some(0x1020),
            vaddr_end: Some(0x1020 + fnv_rec.text_bytes.len() as u64),
            static_step_bound: Some(42),
            ..mk_leaf_receipt(Some(42))
        };
        let rec_builtin = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            &serde_json::to_string(&builtin_leaf_receipt).unwrap(),
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect("built-in atomic leaf fnv1a_hash_u8 ingests cleanly");
        assert_eq!(rec_builtin.step_bound, None);
        assert_eq!(rec_builtin.caller_step_bound, None);

        // Composite caller: matching AST bound -> `(None, Some(comp_ast_bound))`; forged -> `E_PCC_REPORT_STEP_BOUND_MISMATCH`!
        let comp_callees = vec![VerifiedLinkedCalleeInfo {
            callee_idx: 0,
            name: "fnv1a_hash_u8".to_string(),
            depth: 1,
            ssa_blake3: fnv_rec.ssa_blake3.clone(),
            raw_text_blake3: fnv_rec.raw_text_blake3.clone(),
            text_blake3: fnv_rec.text_blake3.clone(),
            target_offset: comp_child_off,
            byte_len: fnv_rec.text_bytes.len(),
            arity: 2,
            static_stack_bytes: 0,
            contract_blake3: None,
            selected_impl_ssa_blake3: None,
            selected_impl_text_blake3: None,
            isa_required: noble_ssa::nssa_call_ir::IsaRequirement::BaselineX86_64,
            contract_max_stack_bytes: None,
            body_subranges: fnv_rec.body_subranges.clone(),
        }];
        let comp_call_sites = vec![VerifiedCallSiteInfo {
            site_id: "site_0".to_string(),
            callee_index: 0,
            callee_fn: "fnv1a_hash_u8".to_string(),
            callee_code_blake3: fnv_rec.raw_text_blake3.clone(),
            callee_ssa_blake3: fnv_rec.ssa_blake3.clone(),
            callee_contract_blake3: None,
        }];
        let mk_comp_receipt = |step_bound: Option<u64>| VerifyLinkedPccReceipt {
            fn_name: "r32_comp_caller".to_string(),
            depth: 2,
            ssa_blake3: comp_ssa_b3.clone(),
            stmt_blake3: comp_stmt_b3.clone(),
            caller_len: comp_caller_len,
            linked_text_len: comp_total_len,
            frame_bytes: 16,
            static_stack_bound_bytes: 16,
            linked_text_blake3: hash_pcc_text_bytes(&comp_bytes),
            raw_linked_text_blake3: blake3::hash(&comp_bytes).to_hex().to_string(),
            verified_linked_text_hex: bytes_to_hex(&comp_bytes),
            vaddr_start: Some(0x1080),
            vaddr_end: Some(0x1080 + comp_total_len as u64),
            static_step_bound: step_bound,
            callees: comp_callees.clone(),
            call_sites: comp_call_sites.clone(),
            ..mk_leaf_receipt(step_bound)
        };
        let ok_comp = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            &serde_json::to_string(&mk_comp_receipt(Some(comp_ast_bound))).unwrap(),
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect("matching AST step bound on composite caller passes");
        assert_eq!(ok_comp.step_bound, None);
        assert_eq!(ok_comp.caller_step_bound, Some(comp_ast_bound));

        let err_comp = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            &serde_json::to_string(&mk_comp_receipt(Some(comp_ast_bound + 7))).unwrap(),
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect_err("forged static_step_bound on composite caller MUST fail closed");
        assert_eq!(err_comp.code, "E_PCC_REPORT_STEP_BOUND_MISMATCH");
        let _ = fs::remove_dir_all(&store_dir);
    }

    #[test]
    fn r32_p1_b_mem_and_scalar_elf_receipts_require_hash_pinned_authorities() {
        let mut exec = vec![0x90u8; 256];
        let fn_bytes = [0x48u8, 0x89, 0xF8, 0x48, 0x01, 0xF0, 0xC3, 0x90];
        let comp_bytes = [0x55u8; 64];
        exec[0x10..0x18].copy_from_slice(&fn_bytes);
        exec[0x40..0x80].copy_from_slice(&comp_bytes);
        let mut elf = make_standard_exec_elf(&exec);
        elf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
        let lv = parse_elf64_loader_view(&elf).expect("loader view");
        let dom_hash = hash_pcc_text_bytes(&fn_bytes);

        let loop_src = test_mem_ssa_looping("r32_mem_fn");
        let lf_src = test_mem_ssa_loop_free("r32_mem_lf");
        let (entry_loop, ssa_loop, stmt_loop) = build_test_pinned_mem_entry(TestMemEntrySpec {
            fn_name: "r32_mem_fn",
            ssa_source: &loop_src,
            proof_mode: ProofMode::Bounded,
            bytes: &fn_bytes,
            bounded_lengths: &[0, 1, 2],
            max_unroll: 2,
            fuel: 256,
            semantics_blake3: PINNED_BOUNDED_MEM_SEMANTICS_BLAKE3,
            independent_kernel_verified: false,
            export_blake3: None,
        });
        let (entry_lf, ssa_lf, stmt_lf) = build_test_pinned_mem_entry(TestMemEntrySpec {
            fn_name: "r32_mem_lf",
            ssa_source: &lf_src,
            proof_mode: ProofMode::Bounded,
            bytes: &fn_bytes,
            bounded_lengths: &[],
            max_unroll: 1,
            fuel: 64,
            semantics_blake3: PINNED_BOUNDED_MEM_SEMANTICS_BLAKE3,
            independent_kernel_verified: false,
            export_blake3: None,
        });
        let (mem_dir, pinned_manifest) =
            pin_test_mem_manifest("r32_p1_b_mem", vec![entry_loop, entry_lf]);

        // Mismatched pin on `PinnedMemProofManifest::load_pinned` MUST fail with `E_PCC_REPORT_STORE_PIN_MISMATCH`!
        let bad_pin_err = PinnedMemProofManifest::load_pinned(
            &mem_dir.join("mem-manifest.json"),
            blake3::hash(b"wrong-mem-manifest-pin").to_hex().as_str(),
        )
        .expect_err("wrong expected_mem_manifest_blake3 must fail closed");
        assert_eq!(bad_pin_err.code, "E_PCC_REPORT_STORE_PIN_MISMATCH");

        // Register a composite (1-callee) scalar fn in `PinnedCalleeStore` AND pin an atomic
        // scalar ELF proof in dedicated `PinnedScalarElfProofManifest` (`R33 P1-1`)!
        let mut reg = CalleeRegistry::with_builtin_proved_kernels();
        let fnv = reg
            .get_builtin(noble_ssa::nssa_call_ir::BuiltinCalleeKind::Fnv1aHashU8)
            .clone();
        let atomic_src = "fn r32_atomic_scalar(%x: i64) -> i64 {\n  ret %x\n}\n";
        let (atomic_entry, atomic_ssa_b3, atomic_cache_key) = build_test_pinned_scalar_entry(
            "r32_atomic_scalar",
            atomic_src,
            &fn_bytes,
            crate::pcc_elf::PINNED_SCALAR_SEMANTICS_BLAKE3,
            "Lean 4.35.0",
        );
        let (scalar_manifest_dir, pinned_scalar_manifest) =
            pin_test_scalar_manifest("r32_p1_b_scalar_manifest", vec![atomic_entry]);
        let composite_src = format!(
            "fn r32_composite_masquerade(%p: i64, %n: i64) -> i64 {{\n  %h = call @fnv1a_hash_u8#{} (%p, %n)\n  ret %h\n}}\n",
            fnv.ssa_blake3
        );
        let (composite_ssa_b3, _composite_stmt_b3) = register_test_scalar_caller(
            &mut reg,
            &composite_src,
            &comp_bytes,
            vec![
                CodeBodySubrange {
                    start_offset: 0,
                    end_offset: 12,
                },
                CodeBodySubrange {
                    start_offset: 16,
                    end_offset: 64,
                },
            ],
            16,
            2,
        );
        let (scalar_dir, pinned_scalar) = pin_test_scalar_registry("r32_p1_b_scalar", &reg);
        let authority = PinnedLayoutAuthority::new(Some(pinned_scalar), None)
            .with_mem_manifest(Some(pinned_manifest))
            .with_scalar_manifest(Some(pinned_scalar_manifest));

        let mk_mem = |fn_name: &str,
                      scope: ProofScope,
                      lengths: Vec<u64>,
                      max_unroll: usize,
                      fuel: usize,
                      ssa_b3: &str,
                      stmt_b3: &str,
                      bytes: &[u8],
                      vaddr: u64| VerifyMemPccReceipt {
            status: "verified".to_string(),
            verified: true,
            schema: PCC_MEM_PROOF_SCHEMA.to_string(),
            proof_mode: ProofMode::Bounded,
            proof_scope: scope,
            max_admissible_len_str: None,
            error_code: None,
            error: None,
            fn_name: fn_name.to_string(),
            elf_path: "test.elf".to_string(),
            text_section: ".text".to_string(),
            text_file_offset: vaddr,
            text_size_bytes: bytes.len(),
            text_bytes_hex: bytes_to_hex(bytes),
            verified_text_bytes_hex: bytes_to_hex(bytes),
            text_blake3: hash_pcc_text_bytes(bytes),
            ssa_blake3: ssa_b3.to_string(),
            semantics_blake3: PINNED_BOUNDED_MEM_SEMANTICS_BLAKE3.to_string(),
            proof_cache_key: blake3::hash(b"r32:p1b:cache").to_hex().to_string(),
            assurance_tier: "Tier A".to_string(),
            bounded_lengths: lengths,
            max_unroll,
            fuel,
            symbolic_step_bound: None,
            writable_buf_params: Vec::new(),
            frame_condition_proved: true,
            requires_avx2_popcnt: false,
            requires_avx512bw: false,
            lean_version: "Lean 4.35.0".to_string(),
            lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
            libleanshared_sha256: String::new(),
            libinit_shared_sha256: String::new(),
            nix_store_anchored: true,
            source_closure_anchored: true,
            olean_manifest_pinned: true,
            olean_module_blake3: std::collections::BTreeMap::new(),
            lean_ms: 10,
            axioms: vec!["propext".to_string()],
            standard_axioms_count: 1,
            consumer_native_axioms_count: 0,
            library_native_axioms_count: 0,
            total_axioms_count: 1,
            audit_nonce: "deadbeef".to_string(),
            stmt_blake3: stmt_b3.to_string(),
            olean_cache_mode: "authenticated".to_string(),
            independent_kernel_recheck: None,
            tcb_disclosure: crate::pcc_elf::build_mem_tcb_disclosure(
                "Lean 4.35.0",
                PINNED_LEAN_435_BINARY_SHA256,
                "",
                "",
                true,
                true,
                true,
                false,
                false,
                false,
                false,
                false,
            ),
            trust_model: "lean4.35-only".to_string(),
        };

        // 1. Valid pinned loop-free & looping mem receipts pass with AST-derived bounds!
        let ok_lf = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            &serde_json::to_string(&mk_mem(
                "r32_mem_lf",
                ProofScope::LoopFree,
                Vec::new(),
                1,
                64,
                &ssa_lf,
                &stmt_lf,
                &fn_bytes,
                0x1010,
            ))
            .unwrap(),
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect("valid pinned loop-free mem receipt passes");
        assert_eq!(ok_lf.step_bound, Some(64));
        assert_eq!(ok_lf.bounded_step_bound, None);

        let ok_loop = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            &serde_json::to_string(&mk_mem(
                "r32_mem_fn",
                ProofScope::Bounded {
                    lengths: vec![0, 1, 2],
                },
                vec![0, 1, 2],
                2,
                256,
                &ssa_loop,
                &stmt_loop,
                &fn_bytes,
                0x1010,
            ))
            .unwrap(),
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect("valid pinned looping mem receipt passes");
        assert_eq!(ok_loop.step_bound, None);
        assert_eq!(ok_loop.bounded_step_bound, Some(256));

        // 2. Looping SSA claiming `ProofScope::LoopFree` -> `E_PCC_REPORT_MEM_SCOPE_MISMATCH`!
        let err_loop_as_lf = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            &serde_json::to_string(&mk_mem(
                "r32_mem_fn",
                ProofScope::LoopFree,
                vec![0, 1, 2],
                2,
                256,
                &ssa_loop,
                &stmt_loop,
                &fn_bytes,
                0x1010,
            ))
            .unwrap(),
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect_err("looping mem SSA claiming LoopFree must fail closed");
        assert_eq!(err_loop_as_lf.code, "E_PCC_REPORT_MEM_SCOPE_MISMATCH");

        // 3. Forged `stmt_blake3` against pinned entry -> `E_PCC_REPORT_STMT_MISMATCH`!
        let err_mem_stmt = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            &serde_json::to_string(&mk_mem(
                "r32_mem_lf",
                ProofScope::LoopFree,
                Vec::new(),
                1,
                64,
                &ssa_lf,
                blake3::hash(b"forged-mem-stmt").to_hex().as_str(),
                &fn_bytes,
                0x1010,
            ))
            .unwrap(),
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect_err("forged stmt_blake3 on pinned mem receipt must fail closed");
        assert_eq!(err_mem_stmt.code, "E_PCC_REPORT_STMT_MISMATCH");

        // 4. Forged `ssa_blake3` against pinned entry -> `E_PCC_REPORT_MEM_SPEC_MISMATCH`!
        let err_mem_spec = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            &serde_json::to_string(&mk_mem(
                "r32_mem_lf",
                ProofScope::LoopFree,
                Vec::new(),
                1,
                64,
                blake3::hash(b"forged-mem-ssa").to_hex().as_str(),
                &stmt_lf,
                &fn_bytes,
                0x1010,
            ))
            .unwrap(),
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect_err("forged ssa_blake3 on pinned mem receipt must fail closed");
        assert_eq!(err_mem_spec.code, "E_PCC_REPORT_MEM_SPEC_MISMATCH");

        // 5. Composite bytes masquerading under `PCC_MEM_PROOF_SCHEMA` -> `E_PCC_REPORT_UNPINNED_MEM_PROOF`!
        let err_comp_mem = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            &serde_json::to_string(&mk_mem(
                "r32_mem_lf",
                ProofScope::LoopFree,
                Vec::new(),
                1,
                64,
                &ssa_lf,
                &stmt_lf,
                &comp_bytes,
                0x1040,
            ))
            .unwrap(),
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect_err("composite bytes masquerading as mem proof must fail closed");
        assert_eq!(err_comp_mem.code, "E_PCC_REPORT_UNPINNED_MEM_PROOF");

        // 6. `VerifyElfPccReceipt` (`PCC_PROOF_SCHEMA`):
        //    - Unpinned -> `E_PCC_REPORT_UNPINNED_SCALAR_PROOF`
        //    - Composite record masquerading as scalar ELF proof -> `E_PCC_REPORT_UNPINNED_SCALAR_PROOF`
        //    - Valid atomic zero-callee pinned record -> passes!
        let atomic_elf_receipt = VerifyElfPccReceipt {
            status: "verified".to_string(),
            verified: true,
            schema: PCC_PROOF_SCHEMA.to_string(),
            error_code: None,
            error: None,
            fn_name: "r32_atomic_scalar".to_string(),
            elf_path: "scalar.elf".to_string(),
            text_section: ".text".to_string(),
            text_file_offset: 0x1010,
            text_size_bytes: fn_bytes.len(),
            verified_text_bytes_hex: bytes_to_hex(&fn_bytes),
            text_bytes_hex: bytes_to_hex(&fn_bytes),
            text_blake3: dom_hash,
            ssa_blake3: atomic_ssa_b3,
            semantics_blake3: crate::pcc_elf::PINNED_SCALAR_SEMANTICS_BLAKE3.to_string(),
            proof_cache_key: atomic_cache_key,
            assurance_tier: "Tier A".to_string(),
            lean_version: "Lean 4.35.0".to_string(),
            lean_ms: 8,
            axioms: vec!["propext".to_string()],
            base_oleans_authenticated: true,
            trust_model: "data_only_v2_loader_view_consumer_reconstructed_lean_kernel".to_string(),
        };
        let ok_scalar = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            &serde_json::to_string(&atomic_elf_receipt).unwrap(),
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect("pinned atomic scalar VerifyElfPccReceipt passes");
        assert_eq!(ok_scalar.fn_name, "r32_atomic_scalar");

        let composite_elf_receipt = VerifyElfPccReceipt {
            fn_name: "r32_composite_masquerade".to_string(),
            text_file_offset: 0x1040,
            text_size_bytes: comp_bytes.len(),
            verified_text_bytes_hex: bytes_to_hex(&comp_bytes),
            text_bytes_hex: bytes_to_hex(&comp_bytes),
            text_blake3: hash_pcc_text_bytes(&comp_bytes),
            ssa_blake3: composite_ssa_b3,
            ..atomic_elf_receipt
        };
        let err_comp_scalar = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            &serde_json::to_string(&composite_elf_receipt).unwrap(),
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect_err("composite record masquerading under PCC_PROOF_SCHEMA MUST fail closed");
        assert_eq!(err_comp_scalar.code, "E_PCC_REPORT_UNPINNED_SCALAR_PROOF");

        let _ = fs::remove_dir_all(&mem_dir);
        let _ = fs::remove_dir_all(&scalar_dir);
        let _ = fs::remove_dir_all(&scalar_manifest_dir);
    }

    #[test]
    fn r32_p1_c_store_world_blocks_builtin_wildcard_and_enforces_exact_program_and_stmt() {
        // 1. Register a dummy `ssa:wire_echo_be` store record (program="ssa:wire_echo_be",
        //    ssa_blake3=Some(...)) with identical bytes to a built-in `wire_echo_be` receipt
        //    (program="wire_echo_be", ssa_blake3=None).
        //    Under R32 P1-C, built-in `wire_echo_be` MUST NOT wildcard-match the `ssa:*` record —
        //    it MUST fail closed with `E_PCC_REPORT_SPEC_IDENTITY_MISMATCH`!
        let bytes = [0x48u8, 0x89, 0xF8, 0xC3, 0x90, 0x90, 0x90, 0x90];
        let mut elf = make_standard_exec_elf(&bytes);
        elf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
        let elf_b3 = blake3::hash(&elf).to_hex().to_string();

        let builtin_lean = render_store_world_pcc_lean_module(
            StoreWorldProgram::WireEchoBe,
            &bytes,
            &bytes,
            &[],
        )
        .expect("render wire_echo_be lean module");
        let builtin_stmt = blake3_domain(PCC_STORE_WORLD_STMT_DOMAIN, builtin_lean.as_bytes());

        let dummy_ssa_src = test_sw_builtin_wire_echo_source("wire_echo_be");
        let dummy_ssa_stmt = blake3::hash(b"r32:p1c:dummy:ssa:stmt").to_hex().to_string();

        let mut sw_store = StoreWorldCalleeStore::new();
        let dummy_rec = register_test_sw_caller_with_spec(
            &mut sw_store,
            TestSwCallerSpec {
                src: &dummy_ssa_src,
                program: "ssa:wire_echo_be",
                stmt_blake3: &dummy_ssa_stmt,
                bytes: &bytes,
                callee_target_offsets: Vec::new(),
                body_subranges: vec![CodeBodySubrange {
                    start_offset: 0,
                    end_offset: bytes.len() as u64,
                }],
                sem_b3: PINNED_STORE_WORLD_SEMANTICS_BLAKE3,
            },
        );
        let (sw_dir, pinned_sw) = pin_test_sw_store("r32_p1_c", &sw_store);
        let authority = PinnedLayoutAuthority::new(None, Some(pinned_sw));

        let mk_sw_receipt = |program: &str, ssa_b3: Option<String>, stmt_b3: &str| {
            VerifyStoreWorldPccReceipt {
                schema: PCC_STORE_WORLD_RECEIPT_SCHEMA.to_string(),
                status: "verified".to_string(),
                verified: true,
                trust_model: "lean4.35-only".to_string(),
                program: program.to_string(),
                fn_name: "wire_echo_be".to_string(),
                ssa_blake3: ssa_b3,
                stmt_blake3: stmt_b3.to_string(),
                semantics_blake3: PINNED_STORE_WORLD_SEMANTICS_BLAKE3.to_string(),
                elf_blake3: elf_b3.clone(),
                extraction_mode: Some(StoreWorldExtractionMode::StaticPvhVaddr),
                caller_len: bytes.len(),
                linked_text_len: bytes.len(),
                frame_bytes: StoreWorldProgram::WireEchoBe.expected_frame_bytes(),
                static_stack_bound_bytes: StoreWorldProgram::WireEchoBe
                    .expected_static_stack_bound_bytes(),
                linked_text_blake3: hash_pcc_text_bytes(&bytes),
                raw_linked_text_blake3: blake3::hash(&bytes).to_hex().to_string(),
                verified_linked_text_hex: bytes_to_hex(&bytes),
                vaddr_start: 0x1000,
                vaddr_end: 0x1000 + bytes.len() as u64,
                callees: Vec::new(),
                call_sites: Vec::new(),
                transitive_isa_required: Vec::new(),
                lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
                lean_ms: 10,
                axioms: vec!["propext".to_string()],
                inclusive_resource_verified: true,
                entry_pre_nonvacuous_verified: true,
                base_olean_pins: std::collections::BTreeMap::new(),
                authenticated_base_olean_pins: None,
                independent_kernel_recheck: None,
                builtin_manifest_blake3: None,
            base_cert_blake3: None,
            release_receipt_blake3: None,
            release_receipt: None,
            }
        };

        // Built-in `wire_echo_be` (ssa_blake3: None) against ONLY a callable `StoreWorldCalleeStore`
        // (`ssa:wire_echo_be`) -> MUST fail closed because built-in authority is physically disjoint
        // (`PinnedBuiltinStoreWorldManifest`, `R34 P1-A`)!
        let builtin_vs_dummy = mk_sw_receipt("wire_echo_be", None, &builtin_stmt);
        let err_wildcard = build_coverage_report_with_authority(
            &elf,
            &[serde_json::to_string(&builtin_vs_dummy).unwrap().as_str()],
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect_err("built-in wire_echo_be MUST NOT wildcard-match ssa:wire_echo_be record");
        assert_eq!(err_wildcard.code, "E_PCC_REPORT_UNPINNED_OUTER_LAYOUT");

        // Authentic `ssa:wire_echo_be` matching `program`, `ssa_blake3`, and `stmt_blake3` -> PASSES!
        let valid_ssa = mk_sw_receipt(
            "ssa:wire_echo_be",
            Some(dummy_rec.ssa_blake3.as_str().to_string()),
            &dummy_ssa_stmt,
        );
        let ok = build_coverage_report_with_authority(
            &elf,
            &[serde_json::to_string(&valid_ssa).unwrap().as_str()],
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect("matching ssa:wire_echo_be receipt passes");
        assert_eq!(ok.verified_exec_bytes, bytes.len() as u64);

        // Matching `ssa:wire_echo_be` with forged `stmt_blake3` -> `E_PCC_REPORT_STMT_MISMATCH`!
        let bad_stmt = mk_sw_receipt(
            "ssa:wire_echo_be",
            Some(dummy_rec.ssa_blake3.as_str().to_string()),
            blake3::hash(b"r32:p1c:forged:stmt").to_hex().as_str(),
        );
        let err_stmt = build_coverage_report_with_authority(
            &elf,
            &[serde_json::to_string(&bad_stmt).unwrap().as_str()],
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect_err("forged stmt_blake3 on ssa:* StoreWorld receipt MUST fail closed");
        assert_eq!(err_stmt.code, "E_PCC_REPORT_STMT_MISMATCH");

        let _ = fs::remove_dir_all(&sw_dir);
    }

    #[test]
    fn r32_p2_b_call_sites_authenticated_against_pinned_ssa_and_builtin_sequences() {
        let mut reg = CalleeRegistry::with_builtin_proved_kernels();
        let fnv = reg
            .get_builtin(noble_ssa::nssa_call_ir::BuiltinCalleeKind::Fnv1aHashU8)
            .clone();
        let beq = reg
            .get_builtin(noble_ssa::nssa_call_ir::BuiltinCalleeKind::BytesEqAvx512)
            .clone();

        // Build shared 2-callee image layout:
        //   [0..64)      caller (64 B)
        //   [64..111)    fnv1a_hash_u8 (47 B)
        //   [112..246)   bytes_eq_avx512 (134 B)
        let caller_len = 64usize;
        let child0_off = 64usize;
        let child1_off = 112usize;
        let total_len = child1_off + beq.text_bytes.len();
        let mut linked_bytes = vec![0xCCu8; total_len];
        linked_bytes[..caller_len].fill(0x41);
        linked_bytes[child0_off..child0_off + fnv.text_bytes.len()]
            .copy_from_slice(&fnv.text_bytes);
        linked_bytes[child1_off..child1_off + beq.text_bytes.len()]
            .copy_from_slice(&beq.text_bytes);

        let subranges = vec![
            CodeBodySubrange {
                start_offset: 0,
                end_offset: caller_len as u64,
            },
            CodeBodySubrange {
                start_offset: child0_off as u64,
                end_offset: (child0_off + fnv.text_bytes.len()) as u64,
            },
            CodeBodySubrange {
                start_offset: child1_off as u64,
                end_offset: (child1_off + beq.text_bytes.len()) as u64,
            },
        ];

        let mut elf = make_standard_exec_elf(&linked_bytes);
        elf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
        let elf_b3 = blake3::hash(&elf).to_hex().to_string();

        // (a) Linked scalar caller (`r32_scalar_2site`) calling fnv1a then bytes_eq
        let scalar_src = format!(
            "fn r32_scalar_2site(%a: i64, %b: i64, %n: i64) -> i64 {{\n\
             \x20 %h = call @fnv1a_hash_u8#{} (%a, %n)\n\
             \x20 %eq = call @bytes_eq_avx512#{} (%a, %b, %n)\n\
             \x20 %out = i64.add %h, %eq\n\
             \x20 ret %out\n\
             }}\n",
            fnv.ssa_blake3, beq.ssa_blake3
        );
        let scalar_parsed = noble_ssa::nssa_call_ir::parse_nssa_call_fn(&scalar_src, &reg)
            .expect("parse r32_scalar_2site");
        let scalar_step =
            crate::pcc_linked::compute_static_step_bound_opt(&scalar_parsed.prog).unwrap();
        let (scalar_ssa_b3, scalar_stmt_b3) = register_test_scalar_caller(
            &mut reg,
            &scalar_src,
            &linked_bytes,
            subranges.clone(),
            32,
            2,
        );
        let (scalar_dir, pinned_scalar) = pin_test_scalar_registry("r32_p2_b_scalar", &reg);

        // (b) StoreWorld `ssa:r32_sw_2site` caller calling fnv1a then bytes_eq
        // (c) StoreWorld built-in `kv_wire_tx` calling fnv1a then bytes_eq
        let sw_callees = vec![
            VerifiedStoreWorldCalleeInfo {
                callee_idx: 0,
                name: "fnv1a_hash_u8".to_string(),
                builtin_kind: Some(noble_ssa::nssa_call_ir::BuiltinCalleeKind::Fnv1aHashU8),
                ssa_blake3: fnv.ssa_blake3.clone(),
                raw_text_blake3: fnv.raw_text_blake3.clone(),
                text_blake3: fnv.text_blake3.clone(),
                target_offset: child0_off,
                byte_len: fnv.text_bytes.len(),
                arity: 2,
                static_stack_bytes: 0,
                isa_required: Vec::new(),
                body_subranges: fnv.body_subranges.clone(),
            },
            VerifiedStoreWorldCalleeInfo {
                callee_idx: 1,
                name: "bytes_eq_avx512".to_string(),
                builtin_kind: Some(noble_ssa::nssa_call_ir::BuiltinCalleeKind::BytesEqAvx512),
                ssa_blake3: beq.ssa_blake3.clone(),
                raw_text_blake3: beq.raw_text_blake3.clone(),
                text_blake3: beq.text_blake3.clone(),
                target_offset: child1_off,
                byte_len: beq.text_bytes.len(),
                arity: 3,
                static_stack_bytes: 0,
                isa_required: Vec::new(),
                body_subranges: beq.body_subranges.clone(),
            },
        ];

        let sw_ssa_src =
            test_sw_builtin_kv_wire_tx_source("r32_sw_2site", &fnv.ssa_blake3, &beq.ssa_blake3);
        let sw_ssa_stmt = blake3::hash(b"r32:p2b:sw_ssa:stmt").to_hex().to_string();

        let kv_lean = render_store_world_pcc_lean_module(
            StoreWorldProgram::KvWireTx,
            &linked_bytes[..caller_len],
            &linked_bytes,
            &sw_callees,
        )
        .expect("render kv_wire_tx lean");
        let kv_stmt = blake3_domain(PCC_STORE_WORLD_STMT_DOMAIN, kv_lean.as_bytes());

        let mut sw_store = StoreWorldCalleeStore::new();
        let sw_ssa_rec = register_test_sw_caller_with_spec(
            &mut sw_store,
            TestSwCallerSpec {
                src: &sw_ssa_src,
                program: "ssa:r32_sw_2site",
                stmt_blake3: &sw_ssa_stmt,
                bytes: &linked_bytes,
                callee_target_offsets: vec![(0, child0_off), (1, child1_off)],
                body_subranges: subranges.clone(),
                sem_b3: PINNED_STORE_WORLD_SEMANTICS_BLAKE3,
            },
        );
        let (sw_dir, pinned_sw) = pin_test_sw_store("r32_p2_b_sw", &sw_store);
        let (builtin_kv_dir, pinned_kv_builtin) = pin_test_builtin_sw_manifest(
            "r32_p2_b_kv",
            vec![PinnedBuiltinStoreWorldEntry {
                program: "kv_wire_tx".to_string(),
                fn_name: "kv_wire_tx".to_string(),
                code_blake3: hash_pcc_text_bytes(&linked_bytes),
                raw_text_blake3: blake3::hash(&linked_bytes).to_hex().to_string(),
                body_subranges: subranges,
                static_stack_bound_bytes: StoreWorldProgram::KvWireTx
                    .expected_static_stack_bound_bytes(),
                stmt_blake3: kv_stmt.clone(),
                semantics_blake3: PINNED_STORE_WORLD_SEMANTICS_BLAKE3.to_string(),
                independent_kernel_verified: false,
                export_blake3: None,
            }],
        );
        let authority = PinnedLayoutAuthority::new(Some(pinned_scalar), Some(pinned_sw))
            .with_builtin_sw_manifest(Some(pinned_kv_builtin));

        let good_sites = vec![
            VerifiedCallSiteInfo {
                site_id: "site_0".to_string(),
                callee_index: 0,
                callee_fn: "fnv1a_hash_u8".to_string(),
                callee_code_blake3: fnv.raw_text_blake3.clone(),
                callee_ssa_blake3: fnv.ssa_blake3.clone(),
                callee_contract_blake3: None,
            },
            VerifiedCallSiteInfo {
                site_id: "site_1".to_string(),
                callee_index: 1,
                callee_fn: "bytes_eq_avx512".to_string(),
                callee_code_blake3: beq.raw_text_blake3.clone(),
                callee_ssa_blake3: beq.ssa_blake3.clone(),
                callee_contract_blake3: None,
            },
        ];
        let swapped_sites = vec![
            VerifiedCallSiteInfo {
                site_id: "site_0".to_string(),
                callee_index: 1,
                callee_fn: "bytes_eq_avx512".to_string(),
                callee_code_blake3: beq.raw_text_blake3.clone(),
                callee_ssa_blake3: beq.ssa_blake3.clone(),
                callee_contract_blake3: None,
            },
            VerifiedCallSiteInfo {
                site_id: "site_1".to_string(),
                callee_index: 0,
                callee_fn: "fnv1a_hash_u8".to_string(),
                callee_code_blake3: fnv.raw_text_blake3.clone(),
                callee_ssa_blake3: fnv.ssa_blake3.clone(),
                callee_contract_blake3: None,
            },
        ];
        let duplicated_sites = vec![
            good_sites[0].clone(),
            good_sites[1].clone(),
            VerifiedCallSiteInfo {
                site_id: "site_2".to_string(),
                callee_index: 0,
                callee_fn: "fnv1a_hash_u8".to_string(),
                callee_code_blake3: fnv.raw_text_blake3.clone(),
                callee_ssa_blake3: fnv.ssa_blake3.clone(),
                callee_contract_blake3: None,
            },
        ];
        let dropped_sites = vec![good_sites[0].clone()];

        // Check (a): Linked scalar `r32_scalar_2site`
        let linked_callees = vec![
            VerifiedLinkedCalleeInfo {
                callee_idx: 0,
                name: "fnv1a_hash_u8".to_string(),
                depth: 1,
                ssa_blake3: fnv.ssa_blake3.clone(),
                raw_text_blake3: fnv.raw_text_blake3.clone(),
                text_blake3: fnv.text_blake3.clone(),
                target_offset: child0_off,
                byte_len: fnv.text_bytes.len(),
                arity: 2,
                static_stack_bytes: 0,
                contract_blake3: None,
                selected_impl_ssa_blake3: None,
                selected_impl_text_blake3: None,
                isa_required: fnv.isa_required,
                contract_max_stack_bytes: None,
                body_subranges: fnv.body_subranges.clone(),
            },
            VerifiedLinkedCalleeInfo {
                callee_idx: 1,
                name: "bytes_eq_avx512".to_string(),
                depth: 1,
                ssa_blake3: beq.ssa_blake3.clone(),
                raw_text_blake3: beq.raw_text_blake3.clone(),
                text_blake3: beq.text_blake3.clone(),
                target_offset: child1_off,
                byte_len: beq.text_bytes.len(),
                arity: 3,
                static_stack_bytes: 0,
                contract_blake3: None,
                selected_impl_ssa_blake3: None,
                selected_impl_text_blake3: None,
                isa_required: beq.isa_required,
                contract_max_stack_bytes: None,
                body_subranges: beq.body_subranges.clone(),
            },
        ];
        let mk_linked = |sites: Vec<VerifiedCallSiteInfo>| VerifyLinkedPccReceipt {
            schema: PCC_LINKED_RECEIPT_SCHEMA.to_string(),
            status: "verified".to_string(),
            verified: true,
            trust_model: "lean4.35-only".to_string(),
            fn_name: "r32_scalar_2site".to_string(),
            depth: 2,
            ssa_blake3: scalar_ssa_b3.clone(),
            stmt_blake3: scalar_stmt_b3.clone(),
            semantics_blake3: PINNED_CALL_LINK_SEMANTICS_BLAKE3.to_string(),
            caller_len,
            linked_text_len: total_len,
            frame_bytes: 32,
            static_stack_bound_bytes: 32,
            linked_text_blake3: hash_pcc_text_bytes(&linked_bytes),
            raw_linked_text_blake3: blake3::hash(&linked_bytes).to_hex().to_string(),
            verified_linked_text_hex: bytes_to_hex(&linked_bytes),
            vaddr_start: Some(0x1000),
            vaddr_end: Some(0x1000 + total_len as u64),
            static_step_bound: Some(scalar_step),
            callees: linked_callees.clone(),
            call_sites: sites,
            transitive_isa_required: Vec::new(),
            lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
            lean_ms: 10,
            axioms: vec!["propext".to_string()],
            inclusive_resource_verified: true,
            entry_pre_nonvacuous_verified: true,
            base_olean_pins: std::collections::BTreeMap::new(),
            authenticated_base_olean_pins: None,
            independent_kernel_recheck: None,
            registered_in_store: false,
            registered_lean_module: None,
            store_index_blake3: None,
            release_receipt_blake3: None,
            release_receipt: None,
        };
        build_coverage_report_with_authority(
            &elf,
            &[serde_json::to_string(&mk_linked(good_sites.clone())).unwrap().as_str()],
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect("authentic linked scalar call_sites passes");
        for bad_sites in [&swapped_sites, &duplicated_sites, &dropped_sites] {
            let err = build_coverage_report_with_authority(
                &elf,
                &[serde_json::to_string(&mk_linked(bad_sites.clone())).unwrap().as_str()],
                false,
                StoreWorldCoveragePolicy::StrictMatchElf,
                &authority,
            )
            .expect_err("forged linked scalar call_sites MUST fail closed");
            assert_eq!(err.code, "E_PCC_REPORT_CALL_SITE_MISMATCH");
        }

        // Check (b) StoreWorld `ssa:r32_sw_2site` and (c) StoreWorld built-in `kv_wire_tx`
        let mk_sw = |program: &str,
                     fn_name: &str,
                     ssa_b3: Option<String>,
                     stmt_b3: &str,
                     sites: Vec<VerifiedCallSiteInfo>| VerifyStoreWorldPccReceipt {
            schema: PCC_STORE_WORLD_RECEIPT_SCHEMA.to_string(),
            status: "verified".to_string(),
            verified: true,
            trust_model: "lean4.35-only".to_string(),
            program: program.to_string(),
            fn_name: fn_name.to_string(),
            ssa_blake3: ssa_b3,
            stmt_blake3: stmt_b3.to_string(),
            semantics_blake3: PINNED_STORE_WORLD_SEMANTICS_BLAKE3.to_string(),
            elf_blake3: elf_b3.clone(),
            extraction_mode: Some(StoreWorldExtractionMode::StaticPvhVaddr),
            caller_len,
            linked_text_len: total_len,
            frame_bytes: StoreWorldProgram::KvWireTx.expected_frame_bytes(),
            static_stack_bound_bytes: StoreWorldProgram::KvWireTx
                .expected_static_stack_bound_bytes(),
            linked_text_blake3: hash_pcc_text_bytes(&linked_bytes),
            raw_linked_text_blake3: blake3::hash(&linked_bytes).to_hex().to_string(),
            verified_linked_text_hex: bytes_to_hex(&linked_bytes),
            vaddr_start: 0x1000,
            vaddr_end: 0x1000 + total_len as u64,
            callees: sw_callees.clone(),
            call_sites: sites,
            transitive_isa_required: Vec::new(),
            lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
            lean_ms: 10,
            axioms: vec!["propext".to_string()],
            inclusive_resource_verified: true,
            entry_pre_nonvacuous_verified: true,
            base_olean_pins: std::collections::BTreeMap::new(),
            authenticated_base_olean_pins: None,
            independent_kernel_recheck: None,
            builtin_manifest_blake3: None,
            base_cert_blake3: None,
            release_receipt_blake3: None,
            release_receipt: None,
        };

        for (prog, fn_name, ssa_opt, stmt) in [
            (
                "ssa:r32_sw_2site",
                "r32_sw_2site",
                Some(sw_ssa_rec.ssa_blake3.as_str().to_string()),
                sw_ssa_stmt.as_str(),
            ),
            ("kv_wire_tx", "kv_wire_tx", None, kv_stmt.as_str()),
        ] {
            build_coverage_report_with_authority(
                &elf,
                &[serde_json::to_string(&mk_sw(
                    prog,
                    fn_name,
                    ssa_opt.clone(),
                    stmt,
                    good_sites.clone(),
                ))
                .unwrap()
                .as_str()],
                false,
                StoreWorldCoveragePolicy::StrictMatchElf,
                &authority,
            )
            .expect("authentic StoreWorld call_sites passes");

            for bad_sites in [&swapped_sites, &duplicated_sites, &dropped_sites] {
                let err = build_coverage_report_with_authority(
                    &elf,
                    &[serde_json::to_string(&mk_sw(
                        prog,
                        fn_name,
                        ssa_opt.clone(),
                        stmt,
                        bad_sites.clone(),
                    ))
                    .unwrap()
                    .as_str()],
                    false,
                    StoreWorldCoveragePolicy::StrictMatchElf,
                    &authority,
                )
                .expect_err("forged StoreWorld call_sites MUST fail closed");
                assert_eq!(err.code, "E_PCC_REPORT_CALL_SITE_MISMATCH");
            }
        }

        let _ = fs::remove_dir_all(&scalar_dir);
        let _ = fs::remove_dir_all(&sw_dir);
        let _ = fs::remove_dir_all(&builtin_kv_dir);
    }

    #[test]
    fn r33_p0_1_part_b_exact_e_phentsize_enforced_across_loader_view_and_classifier() {
        let exec = vec![0x90u8; 64];
        let mut exec_elf = make_standard_exec_elf(&exec);
        exec_elf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());

        let fn_bytes = [0x48u8, 0x89, 0xf8, 0xc3, 0x90, 0x90, 0x90, 0x90];
        let (dyn_elf, _) = build_valid_dynamic_symbol_elf_with_rela("id_r33_dyn", &fn_bytes, &[]);

        // Positive controls: exact e_phentsize == 56 passes BOTH parser and classifier.
        parse_elf64_loader_view(&exec_elf).expect("ET_EXEC with e_phentsize=56 parses");
        assert_eq!(
            classify_target_elf_loader_kind(&exec_elf).expect("ET_EXEC classifies"),
            TargetElfLoaderKind::StaticPvh
        );
        parse_elf64_loader_view(&dyn_elf).expect("ET_DYN with e_phentsize=56 parses");
        assert_eq!(
            classify_target_elf_loader_kind(&dyn_elf).expect("ET_DYN classifies"),
            TargetElfLoaderKind::Dynamic
        );

        // Negative controls: oversized (64, 128) and undersized (55, 48, 0) e_phentsize MUST fail
        // closed with `E_PCC_ELF_BAD_PHENTSIZE` in BOTH `parse_elf64_loader_view` AND
        // `classify_target_elf_loader_kind` for BOTH `ET_EXEC` and `ET_DYN`!
        for bad_phentsize in [0u16, 48, 55, 57, 64, 128] {
            for (label, base_elf) in [("ET_EXEC", &exec_elf), ("ET_DYN", &dyn_elf)] {
                let mut mutated = base_elf.clone();
                // Ensure the buffer is large enough so bounds checks don't mask E_PCC_ELF_BAD_PHENTSIZE.
                if mutated.len() < 4096 {
                    mutated.resize(4096, 0);
                }
                mutated[54..56].copy_from_slice(&bad_phentsize.to_le_bytes());

                let err_lv = parse_elf64_loader_view(&mutated).expect_err(
                    "parse_elf64_loader_view must reject non-56 e_phentsize",
                );
                assert_eq!(
                    err_lv.code, "E_PCC_ELF_BAD_PHENTSIZE",
                    "parse_elf64_loader_view {label} e_phentsize={bad_phentsize}"
                );

                let err_cls = classify_target_elf_loader_kind(&mutated).expect_err(
                    "classify_target_elf_loader_kind must reject non-56 e_phentsize",
                );
                assert_eq!(
                    err_cls.code, "E_PCC_ELF_BAD_PHENTSIZE",
                    "classify_target_elf_loader_kind {label} e_phentsize={bad_phentsize}"
                );
            }
        }
    }

    #[test]
    fn r33_p1_1_scalar_elf_receipt_requires_dedicated_manifest_and_recomputes_ssa_and_cache_key() {
        let mut exec = vec![0x90u8; 64];
        let fn_bytes = [0x48u8, 0x89, 0xF8, 0x48, 0x01, 0xF0, 0xC3, 0x90];
        exec[16..24].copy_from_slice(&fn_bytes);
        let mut elf = make_standard_exec_elf(&exec);
        elf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
        let lv = parse_elf64_loader_view(&elf).expect("loader view");
        let dom_hash = hash_pcc_text_bytes(&fn_bytes);

        let ssa_source = "fn r33_scalar_id(%x: i64) -> i64 {\n  ret %x\n}\n";
        let sem_b3 = crate::pcc_elf::PINNED_SCALAR_SEMANTICS_BLAKE3;
        let lean_ver = "Lean 4.35.0";
        let (entry, expected_ssa, expected_cache_key) =
            build_test_pinned_scalar_entry("r33_scalar_id", ssa_source, &fn_bytes, sem_b3, lean_ver);
        let (manifest_dir, pinned_manifest) =
            pin_test_scalar_manifest("r33_p1_1_ok", vec![entry.clone()]);
        let authority =
            PinnedLayoutAuthority::builtins_only().with_scalar_manifest(Some(pinned_manifest));

        let mk_receipt = |ssa_b3: &str, cache_key: &str, sem: &str| VerifyElfPccReceipt {
            status: "verified".to_string(),
            verified: true,
            schema: PCC_PROOF_SCHEMA.to_string(),
            error_code: None,
            error: None,
            fn_name: "r33_scalar_id".to_string(),
            elf_path: "scalar.elf".to_string(),
            text_section: ".text".to_string(),
            text_file_offset: 0x1010,
            text_size_bytes: fn_bytes.len(),
            verified_text_bytes_hex: bytes_to_hex(&fn_bytes),
            text_bytes_hex: bytes_to_hex(&fn_bytes),
            text_blake3: dom_hash.clone(),
            ssa_blake3: ssa_b3.to_string(),
            semantics_blake3: sem.to_string(),
            proof_cache_key: cache_key.to_string(),
            assurance_tier: "Tier A".to_string(),
            lean_version: lean_ver.to_string(),
            lean_ms: 11,
            axioms: vec!["propext".to_string()],
            base_oleans_authenticated: true,
            trust_model: "data_only_v2_loader_view_consumer_reconstructed_lean_kernel".to_string(),
        };
        let valid_json =
            serde_json::to_string(&mk_receipt(&expected_ssa, &expected_cache_key, sem_b3)).unwrap();

        // 1. Positive round-trip: authenticated contract_hash derived from consumer-recomputed digests.
        let rec = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            &valid_json,
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect("authenticated scalar ELF receipt passes");
        assert_eq!(rec.fn_name, "r33_scalar_id");
        assert_eq!(rec.ssa_blake3, expected_ssa);
        assert_eq!(
            rec.contract_hash,
            compute_contract_hash(&expected_ssa, &expected_cache_key, sem_b3)
        );
        assert!(!rec.independent_kernel_verified);

        // 2. Missing manifest (`builtins_only()`) -> `E_PCC_REPORT_UNPINNED_SCALAR_PROOF`.
        let err_no_manifest = extract_verified_record_from_receipt_json_with_options(
            &elf,
            &lv,
            &valid_json,
            false,
        )
        .expect_err("scalar receipt without scalar manifest must fail closed");
        assert_eq!(err_no_manifest.code, "E_PCC_REPORT_UNPINNED_SCALAR_PROOF");

        // 3. `PinnedCalleeStore` alone (even containing the exact same atomic 0-callee fn!) MUST NOT
        //    authenticate `PCC_PROOF_SCHEMA` (`E_PCC_REPORT_UNPINNED_SCALAR_PROOF`).
        let (callee_store_dir, _callee_ssa, _callee_stmt, callee_only_authority) =
            pin_test_zero_callee_scalar("r33_p1_1_callee_only", "r33_scalar_id", &fn_bytes, 0);
        let err_callee_only = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            &valid_json,
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &callee_only_authority,
        )
        .expect_err("PinnedCalleeStore alone must NOT authenticate PCC_PROOF_SCHEMA");
        assert_eq!(err_callee_only.code, "E_PCC_REPORT_UNPINNED_SCALAR_PROOF");

        // 4. Mismatched manifest BLAKE3 pin -> `E_PCC_REPORT_STORE_PIN_MISMATCH`.
        let err_bad_pin = PinnedScalarElfProofManifest::load_pinned(
            &manifest_dir.join("scalar-manifest.json"),
            blake3::hash(b"r33:wrong:scalar:pin").to_hex().as_str(),
        )
        .expect_err("wrong scalar manifest pin must fail closed");
        assert_eq!(err_bad_pin.code, "E_PCC_REPORT_STORE_PIN_MISMATCH");

        // 5. Tampered `receipt.ssa_blake3` -> `E_PCC_REPORT_SCALAR_SPEC_MISMATCH`.
        let bad_ssa = blake3::hash(b"r33:forged:scalar:ssa").to_hex().to_string();
        let err_bad_ssa = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            &serde_json::to_string(&mk_receipt(&bad_ssa, &expected_cache_key, sem_b3)).unwrap(),
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect_err("tampered scalar receipt ssa_blake3 must fail closed");
        assert_eq!(err_bad_ssa.code, "E_PCC_REPORT_SCALAR_SPEC_MISMATCH");

        // 6. Tampered `receipt.proof_cache_key` -> `E_PCC_REPORT_SCALAR_CACHE_KEY_MISMATCH`.
        let bad_cache = blake3::hash(b"r33:forged:scalar:cache").to_hex().to_string();
        let err_bad_cache = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            &serde_json::to_string(&mk_receipt(&expected_ssa, &bad_cache, sem_b3)).unwrap(),
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect_err("tampered scalar receipt proof_cache_key must fail closed");
        assert_eq!(
            err_bad_cache.code,
            "E_PCC_REPORT_SCALAR_CACHE_KEY_MISMATCH"
        );

        // 7. Forged `proof_cache_key` inside BOTH manifest AND receipt -> STILL fails closed with
        //    `E_PCC_REPORT_SCALAR_CACHE_KEY_MISMATCH` because consumer recomputes it!
        let mut forged_entry = entry.clone();
        forged_entry.proof_cache_key = bad_cache.clone();
        let (forged_dir, forged_manifest) =
            pin_test_scalar_manifest("r33_p1_1_forged_cache", vec![forged_entry]);
        let forged_authority =
            PinnedLayoutAuthority::builtins_only().with_scalar_manifest(Some(forged_manifest));
        let err_forged_both = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            &serde_json::to_string(&mk_receipt(&expected_ssa, &bad_cache, sem_b3)).unwrap(),
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &forged_authority,
        )
        .expect_err("forged proof_cache_key in both manifest and receipt must fail recomputation");
        assert_eq!(
            err_forged_both.code,
            "E_PCC_REPORT_SCALAR_CACHE_KEY_MISMATCH"
        );

        // 8. Tampered `receipt.semantics_blake3` -> `E_PCC_REPORT_UNPINNED_SCALAR_PROOF`.
        let bad_sem = blake3::hash(b"r33:forged:scalar:sem").to_hex().to_string();
        let err_bad_sem = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            &serde_json::to_string(&mk_receipt(&expected_ssa, &expected_cache_key, &bad_sem))
                .unwrap(),
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect_err("tampered scalar semantics_blake3 must fail closed");
        assert_eq!(err_bad_sem.code, "E_PCC_REPORT_UNPINNED_SCALAR_PROOF");

        // 9. Manifest entry with mismatched function name in `ssa_source` fails closed at load time.
        let mut bad_src_entry = entry;
        bad_src_entry.ssa_source = "fn other_name(%x: i64) -> i64 {\n  ret %x\n}\n".to_string();
        let bad_src_dir = std::env::temp_dir().join(format!(
            "noble-pcc-report-r33-scalar-badsrc-{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&bad_src_dir);
        fs::create_dir_all(&bad_src_dir).unwrap();
        let bad_src_path = bad_src_dir.join("scalar-manifest.json");
        let bad_payload = serde_json::to_vec_pretty(&PinnedScalarElfProofManifestFile {
            schema: PCC_SCALAR_ELF_MANIFEST_SCHEMA.to_string(),
            entries: vec![bad_src_entry],
        })
        .unwrap();
        fs::write(&bad_src_path, &bad_payload).unwrap();
        let bad_src_pin = blake3::hash(&bad_payload).to_hex().to_string();
        let err_bad_src = PinnedScalarElfProofManifest::load_pinned(&bad_src_path, &bad_src_pin)
            .expect_err("mismatched ssa_source function name must fail closed on load");
        assert_eq!(err_bad_src.code, "E_PCC_REPORT_STORE_LOAD");

        let _ = fs::remove_dir_all(&manifest_dir);
        let _ = fs::remove_dir_all(&callee_store_dir);
        let _ = fs::remove_dir_all(&forged_dir);
        let _ = fs::remove_dir_all(&bad_src_dir);
    }

    #[test]
    fn r33_p1_2_linked_and_builtin_leaf_receipts_authenticate_stmt_and_semantics_blake3() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();

        // 1. Cross-check ALL 4 compiled-in `LeafKernel` records in `CalleeRegistry` against
        //    `pcc_leaf`'s authoritative `render_leaf_verification_lean` + `pinned_semantics_blake3`.
        let leaf_pairs = [
            (
                noble_ssa::nssa_call_ir::BuiltinCalleeKind::Fnv1aHashU8,
                LeafKernel::Fnv1aHashU8,
            ),
            (
                noble_ssa::nssa_call_ir::BuiltinCalleeKind::BytesEqAvx512,
                LeafKernel::BytesEqAvx512,
            ),
            (
                noble_ssa::nssa_call_ir::BuiltinCalleeKind::RespIndexLfAvx512,
                LeafKernel::RespIndexLfAvx512,
            ),
            (
                noble_ssa::nssa_call_ir::BuiltinCalleeKind::Rfc1071CksumU8,
                LeafKernel::Rfc1071CksumU8,
            ),
        ];
        for (kind, leaf) in leaf_pairs {
            let rec = reg.get_builtin(kind);
            let expected_stmt =
                compute_leaf_stmt_blake3(&render_leaf_verification_lean(leaf, &rec.text_bytes));
            assert_eq!(
                rec.stmt_blake3, expected_stmt,
                "builtin `{}` stmt_blake3 must match rendered leaf Lean statement",
                rec.canonical_name
            );
            assert_eq!(
                rec.semantics_blake3,
                leaf.pinned_semantics_blake3(),
                "builtin `{}` semantics_blake3 must match pinned leaf closure",
                rec.canonical_name
            );
        }

        // 2. Pinned `PinnedCalleeStore` linked receipt: forged `stmt_blake3` ->
        //    `E_PCC_REPORT_STMT_MISMATCH`; forged `semantics_blake3` ->
        //    `E_PCC_REPORT_SEMANTICS_MISMATCH`.
        let fn_bytes = [0x48u8, 0x89, 0xF8, 0xC3, 0x90, 0x90, 0x90, 0x90];
        let fnv = reg
            .get_builtin(noble_ssa::nssa_call_ir::BuiltinCalleeKind::Fnv1aHashU8)
            .clone();
        let mut exec = vec![0x90u8; 160];
        exec[0x10..0x18].copy_from_slice(&fn_bytes);
        exec[0x40..0x40 + fnv.text_bytes.len()].copy_from_slice(&fnv.text_bytes);
        let mut elf = make_standard_exec_elf(&exec);
        elf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
        let lv = parse_elf64_loader_view(&elf).expect("loader view");

        let (store_dir, id_ssa, id_stmt, authority) =
            pin_test_zero_callee_scalar("r33_p1_2_pinned", "id_r33_p1_2", &fn_bytes, 0);
        let pinned_receipt = VerifyLinkedPccReceipt {
            schema: PCC_LINKED_RECEIPT_SCHEMA.to_string(),
            status: "verified".to_string(),
            verified: true,
            trust_model: "lean4.35-only".to_string(),
            fn_name: "id_r33_p1_2".to_string(),
            depth: 1,
            ssa_blake3: id_ssa,
            stmt_blake3: id_stmt,
            semantics_blake3: PINNED_CALL_LINK_SEMANTICS_BLAKE3.to_string(),
            caller_len: fn_bytes.len(),
            linked_text_len: fn_bytes.len(),
            frame_bytes: 0,
            static_stack_bound_bytes: 0,
            linked_text_blake3: hash_pcc_text_bytes(&fn_bytes),
            raw_linked_text_blake3: blake3::hash(&fn_bytes).to_hex().to_string(),
            verified_linked_text_hex: bytes_to_hex(&fn_bytes),
            vaddr_start: Some(0x1010),
            vaddr_end: Some(0x1018),
            static_step_bound: Some(10),
            callees: Vec::new(),
            call_sites: Vec::new(),
            transitive_isa_required: Vec::new(),
            lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
            lean_ms: 8,
            axioms: vec!["propext".to_string()],
            inclusive_resource_verified: true,
            entry_pre_nonvacuous_verified: true,
            base_olean_pins: std::collections::BTreeMap::new(),
            authenticated_base_olean_pins: None,
            independent_kernel_recheck: None,
            registered_in_store: false,
            registered_lean_module: None,
            store_index_blake3: None,
            release_receipt_blake3: None,
            release_receipt: None,
        };
        extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            &serde_json::to_string(&pinned_receipt).unwrap(),
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect("authentic pinned linked receipt passes");

        let mut forged_pinned_stmt = pinned_receipt.clone();
        forged_pinned_stmt.stmt_blake3 = blake3::hash(b"r33:forged:linked:stmt").to_hex().to_string();
        let err_p_stmt = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            &serde_json::to_string(&forged_pinned_stmt).unwrap(),
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect_err("forged stmt_blake3 on pinned linked receipt must fail closed");
        assert_eq!(err_p_stmt.code, "E_PCC_REPORT_STMT_MISMATCH");

        let mut forged_pinned_sem = pinned_receipt.clone();
        forged_pinned_sem.semantics_blake3 =
            blake3::hash(b"r33:forged:linked:sem").to_hex().to_string();
        let err_p_sem = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            &serde_json::to_string(&forged_pinned_sem).unwrap(),
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect_err("forged semantics_blake3 on pinned linked receipt must fail closed");
        assert_eq!(err_p_sem.code, "E_PCC_REPORT_SEMANTICS_MISMATCH");

        // 3. Built-in atomic leaf (`fnv1a_hash_u8`) linked receipt: authentic passes (in BOTH
        //    non-strict AND strict mode); forged `stmt_blake3` -> `E_PCC_REPORT_STMT_MISMATCH`;
        //    forged `semantics_blake3` -> `E_PCC_REPORT_SEMANTICS_MISMATCH`.
        let builtin_leaf_receipt = VerifyLinkedPccReceipt {
            trust_model: "lean4.35+nanoda-8MB+leanchecker-paranoid".to_string(),
            fn_name: "fnv1a_hash_u8".to_string(),
            ssa_blake3: fnv.ssa_blake3.clone(),
            stmt_blake3: fnv.stmt_blake3.clone(),
            semantics_blake3: fnv.semantics_blake3.clone(),
            caller_len: fnv.text_bytes.len(),
            linked_text_len: fnv.text_bytes.len(),
            linked_text_blake3: fnv.text_blake3.clone(),
            raw_linked_text_blake3: fnv.raw_text_blake3.clone(),
            verified_linked_text_hex: fnv.text_hex.clone(),
            vaddr_start: Some(0x1040),
            vaddr_end: Some(0x1040 + fnv.text_bytes.len() as u64),
            independent_kernel_recheck: Some(crate::pcc_linked::LinkedNanodaReport {
                nanoda_passed: true,
                nanoda_ms: 25,
                nanoda_declarations_checked: 1500,
                nanoda_stack_size_bytes: REQUIRED_NANODA_STACK_BYTES,
                leanchecker_paranoid_passed: true,
                leanchecker_paranoid_ms: 30,
                leanchecker_paranoid_sha256: PINNED_LEANCHECKER_PARANOID_435_SHA256.to_string(),
                leanexport_ms: 10,
                exported_bytes: 16384,
                export_blake3: blake3::hash(b"r33:fnv:leaf:export").to_hex().to_string(),
                export_format_version: "3.1.0".to_string(),
                axioms: vec!["propext".to_string()],
                leanexport_sha256: PINNED_LEANEXPORT_435_SHA256.to_string(),
                nanoda_sha256: PINNED_NANODA_435_SHA256.to_string(),
            }),
            ..pinned_receipt
        };
        let (r33_leaf_dir, r33_leaf_manifest) = pin_test_leaf_manifest(
            "r33_p1_2_fnv1a",
            vec![PinnedLeafProvenanceEntry {
                leaf_name: "fnv1a_hash_u8".to_string(),
                stmt_blake3: fnv.stmt_blake3.clone(),
                semantics_blake3: fnv.semantics_blake3.clone(),
                independent_kernel_verified: true,
                export_blake3: Some(blake3::hash(b"r33:fnv:leaf:export").to_hex().to_string()),
            }],
        );
        let r33_leaf_authority =
            PinnedLayoutAuthority::builtins_only().with_leaf_manifest(Some(r33_leaf_manifest));
        let strict_builtin = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            &serde_json::to_string(&builtin_leaf_receipt).unwrap(),
            true,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &r33_leaf_authority,
        )
        .expect("authentic built-in atomic leaf linked receipt passes in strict mode");
        assert!(strict_builtin.independent_kernel_verified);
        let _ = fs::remove_dir_all(&r33_leaf_dir);

        let mut forged_leaf_stmt = builtin_leaf_receipt.clone();
        forged_leaf_stmt.stmt_blake3 = blake3::hash(b"r33:forged:leaf:stmt").to_hex().to_string();
        let err_leaf_stmt = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            &serde_json::to_string(&forged_leaf_stmt).unwrap(),
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &PinnedLayoutAuthority::builtins_only(),
        )
        .expect_err("forged stmt_blake3 on built-in atomic leaf linked receipt must fail closed");
        assert_eq!(err_leaf_stmt.code, "E_PCC_REPORT_STMT_MISMATCH");

        let mut forged_leaf_sem = builtin_leaf_receipt;
        forged_leaf_sem.semantics_blake3 =
            blake3::hash(b"r33:forged:leaf:sem").to_hex().to_string();
        let err_leaf_sem = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            &serde_json::to_string(&forged_leaf_sem).unwrap(),
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &PinnedLayoutAuthority::builtins_only(),
        )
        .expect_err(
            "forged semantics_blake3 on built-in atomic leaf linked receipt must fail closed",
        );
        assert_eq!(err_leaf_sem.code, "E_PCC_REPORT_SEMANTICS_MISMATCH");

        let _ = fs::remove_dir_all(&store_dir);
    }

    #[test]
    fn r33_p1_3_mem_manifest_pins_independent_kernel_provenance_and_export_blake3() {
        let mut exec = vec![0x90u8; 64];
        let fn_bytes = [0x48u8, 0x89, 0xF8, 0x48, 0x01, 0xF0, 0xC3, 0x90];
        exec[16..24].copy_from_slice(&fn_bytes);
        let mut elf = make_standard_exec_elf(&exec);
        elf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
        let lv = parse_elf64_loader_view(&elf).expect("loader view");
        let lf_src = test_mem_ssa_loop_free("r33_mem_prov");

        let export_x = blake3::hash(b"r33:p1_3:export:x").to_hex().to_string();
        let export_y = blake3::hash(b"r33:p1_3:export:y").to_hex().to_string();

        // 1. Manifest load invariants (`E_PCC_REPORT_INVALID_MEM_MANIFEST`):
        let (base_entry, ssa_b3, stmt_b3) = build_test_pinned_mem_entry(TestMemEntrySpec {
            fn_name: "r33_mem_prov",
            ssa_source: &lf_src,
            proof_mode: ProofMode::Bounded,
            bytes: &fn_bytes,
            bounded_lengths: &[],
            max_unroll: 1,
            fuel: 64,
            semantics_blake3: PINNED_BOUNDED_MEM_SEMANTICS_BLAKE3,
            independent_kernel_verified: true,
            export_blake3: Some(&export_x),
        });
        let try_load_manifest = |tag: &str, entry: PinnedMemProofEntry| {
            let dir = std::env::temp_dir().join(format!(
                "noble-pcc-report-r33-p1-3-bad-{tag}-{}",
                std::process::id()
            ));
            let _ = fs::remove_dir_all(&dir);
            fs::create_dir_all(&dir).unwrap();
            let path = dir.join("mem-manifest.json");
            let payload = serde_json::to_vec_pretty(&PinnedMemProofManifestFile {
                schema: PCC_MEM_MANIFEST_SCHEMA.to_string(),
                entries: vec![entry],
            })
            .unwrap();
            fs::write(&path, &payload).unwrap();
            let pin = blake3::hash(&payload).to_hex().to_string();
            let res = PinnedMemProofManifest::load_pinned(&path, &pin);
            let _ = fs::remove_dir_all(&dir);
            res
        };

        let mut bad_true_none = base_entry.clone();
        bad_true_none.export_blake3 = None;
        assert_eq!(
            try_load_manifest("true_none", bad_true_none)
                .expect_err("true + None must fail")
                .code,
            "E_PCC_REPORT_INVALID_MEM_MANIFEST"
        );

        let mut bad_false_some = base_entry.clone();
        bad_false_some.independent_kernel_verified = false;
        assert_eq!(
            try_load_manifest("false_some", bad_false_some)
                .expect_err("false + Some must fail")
                .code,
            "E_PCC_REPORT_INVALID_MEM_MANIFEST"
        );

        let mut bad_placeholder = base_entry.clone();
        bad_placeholder.export_blake3 = Some("0".repeat(64));
        assert_eq!(
            try_load_manifest("placeholder", bad_placeholder)
                .expect_err("placeholder export_blake3 must fail")
                .code,
            "E_PCC_REPORT_INVALID_MEM_MANIFEST"
        );

        // Omitting `independent_kernel_verified` from JSON must fail deserialization (no serde default).
        let mut raw_val: serde_json::Value = serde_json::to_value(&base_entry).unwrap();
        raw_val
            .as_object_mut()
            .unwrap()
            .remove("independent_kernel_verified");
        assert!(
            serde_json::from_value::<PinnedMemProofEntry>(raw_val).is_err(),
            "PinnedMemProofEntry must require independent_kernel_verified without serde default"
        );

        let mk_mem_receipt = |recheck: Option<crate::pcc_mem::IndependentKernelRecheckReport>| {
            VerifyMemPccReceipt {
                status: "verified".to_string(),
                verified: true,
                schema: PCC_MEM_PROOF_SCHEMA.to_string(),
                proof_mode: ProofMode::Bounded,
                proof_scope: ProofScope::LoopFree,
                max_admissible_len_str: None,
                error_code: None,
                error: None,
                fn_name: "r33_mem_prov".to_string(),
                elf_path: "test.elf".to_string(),
                text_section: ".text".to_string(),
                text_file_offset: 0x1010,
                text_size_bytes: fn_bytes.len(),
                text_bytes_hex: bytes_to_hex(&fn_bytes),
                verified_text_bytes_hex: bytes_to_hex(&fn_bytes),
                text_blake3: hash_pcc_text_bytes(&fn_bytes),
                ssa_blake3: ssa_b3.clone(),
                semantics_blake3: PINNED_BOUNDED_MEM_SEMANTICS_BLAKE3.to_string(),
                proof_cache_key: blake3::hash(b"r33:p1_3:cache").to_hex().to_string(),
                assurance_tier: "Tier A".to_string(),
                bounded_lengths: Vec::new(),
                max_unroll: 1,
                fuel: 64,
                symbolic_step_bound: None,
                writable_buf_params: Vec::new(),
                frame_condition_proved: true,
                requires_avx2_popcnt: false,
                requires_avx512bw: false,
                lean_version: "Lean 4.35.0".to_string(),
                lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
                libleanshared_sha256: String::new(),
                libinit_shared_sha256: String::new(),
                nix_store_anchored: true,
                source_closure_anchored: true,
                olean_manifest_pinned: true,
                olean_module_blake3: std::collections::BTreeMap::new(),
                lean_ms: 12,
                axioms: vec!["propext".to_string()],
                standard_axioms_count: 1,
                consumer_native_axioms_count: 0,
                library_native_axioms_count: 0,
                total_axioms_count: 1,
                audit_nonce: "deadbeef".to_string(),
                stmt_blake3: stmt_b3.clone(),
                olean_cache_mode: "authenticated".to_string(),
                independent_kernel_recheck: recheck,
                tcb_disclosure: crate::pcc_elf::build_mem_tcb_disclosure(
                    "Lean 4.35.0",
                    PINNED_LEAN_435_BINARY_SHA256,
                    "",
                    "",
                    true,
                    true,
                    true,
                    false,
                    false,
                    false,
                    false,
                    true,
                ),
                trust_model: "lean4.35+nanoda-8MB+leanchecker-paranoid".to_string(),
            }
        };
        let mk_recheck = |exp: &str| crate::pcc_mem::IndependentKernelRecheckReport {
            nanoda_passed: true,
            nanoda_ms: 25,
            nanoda_declarations_checked: 1200,
            nanoda_stack_size_bytes: REQUIRED_NANODA_STACK_BYTES,
            leanchecker_paranoid_passed: true,
            leanchecker_paranoid_ms: 30,
            leanexport_ms: 8,
            exported_bytes: 16384,
            export_blake3: exp.to_string(),
            export_format_version: "3.1.0".to_string(),
            axioms: vec!["propext".to_string()],
            leanexport_sha256: PINNED_LEANEXPORT_435_SHA256.to_string(),
            nanoda_sha256: PINNED_NANODA_435_SHA256.to_string(),
            leanchecker_paranoid_sha256: PINNED_LEANCHECKER_PARANOID_435_SHA256.to_string(),
        };

        // 2. Unpinned provenance (`independent_kernel_verified: false, export_blake3: None`) with
        //    a receipt trying to fabricate a passing `independent_kernel_recheck`:
        let (unpinned_entry, _, _) = build_test_pinned_mem_entry(TestMemEntrySpec {
            fn_name: "r33_mem_prov",
            ssa_source: &lf_src,
            proof_mode: ProofMode::Bounded,
            bytes: &fn_bytes,
            bounded_lengths: &[],
            max_unroll: 1,
            fuel: 64,
            semantics_blake3: PINNED_BOUNDED_MEM_SEMANTICS_BLAKE3,
            independent_kernel_verified: false,
            export_blake3: None,
        });
        let (unp_dir, unp_manifest) =
            pin_test_mem_manifest("r33_p1_3_unpinned_prov", vec![unpinned_entry]);
        let unp_authority =
            PinnedLayoutAuthority::builtins_only().with_mem_manifest(Some(unp_manifest));
        let forged_recheck_json =
            serde_json::to_string(&mk_mem_receipt(Some(mk_recheck(&export_x)))).unwrap();

        let err_strict_unp = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            &forged_recheck_json,
            true,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &unp_authority,
        )
        .expect_err("forged recheck against independent_kernel_verified=false manifest must fail strict mode");
        assert_eq!(err_strict_unp.code, "E_PCC_REPORT_MEM_PROVENANCE_UNPINNED");

        let ok_nonstrict_unp = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            &forged_recheck_json,
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &unp_authority,
        )
        .expect("non-strict mode admits with independent_kernel_verified=false");
        assert!(
            !ok_nonstrict_unp.independent_kernel_verified,
            "MUST withhold independent_kernel_verified credit when manifest pins false"
        );

        // 3. Pinned provenance (`independent_kernel_verified: true, export_blake3: Some(X)`):
        let (pin_dir, pin_manifest) =
            pin_test_mem_manifest("r33_p1_3_pinned_prov", vec![base_entry]);
        let pin_authority =
            PinnedLayoutAuthority::builtins_only().with_mem_manifest(Some(pin_manifest));

        let ok_pinned = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            &forged_recheck_json,
            true,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &pin_authority,
        )
        .expect("matching export_blake3 passes strict mode");
        assert!(ok_pinned.independent_kernel_verified);

        let mismatched_json =
            serde_json::to_string(&mk_mem_receipt(Some(mk_recheck(&export_y)))).unwrap();
        for strict in [true, false] {
            let err_exp = extract_verified_record_from_receipt_json_with_authority(
                &elf,
                &lv,
                &mismatched_json,
                strict,
                StoreWorldCoveragePolicy::StrictMatchElf,
                &pin_authority,
            )
            .expect_err("mismatched export_blake3 must fail closed");
            assert_eq!(err_exp.code, "E_PCC_REPORT_MEM_EXPORT_MISMATCH");
        }

        let no_recheck_json = serde_json::to_string(&mk_mem_receipt(None)).unwrap();
        let err_missing_recheck = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            &no_recheck_json,
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &pin_authority,
        )
        .expect_err("missing independent_kernel_recheck against pinned true manifest must fail");
        assert_eq!(err_missing_recheck.code, "E_PCC_INDEPENDENT_KERNEL_REQUIRED");

        let _ = fs::remove_dir_all(&unp_dir);
        let _ = fs::remove_dir_all(&pin_dir);
    }

    #[test]
    fn r33_p2_2_p2_3_mem_report_rejects_empty_duplicate_and_over_budget_bounded_lengths() {
        let mut exec = vec![0x90u8; 64];
        let fn_bytes = [0x48u8, 0x89, 0xF8, 0x48, 0x01, 0xF0, 0xC3, 0x90];
        exec[16..24].copy_from_slice(&fn_bytes);
        let mut elf = make_standard_exec_elf(&exec);
        elf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
        let lv = parse_elf64_loader_view(&elf).expect("loader view");

        let loop_src = test_mem_ssa_looping("r33_bounded_loop");
        let max_valid_lengths: Vec<u64> = (0..crate::pcc_mem::MAX_MEM_BOUNDED_LENGTH_CASES as u64)
            .collect();
        let (entry_16, ssa_b3, stmt_16) = build_test_pinned_mem_entry(TestMemEntrySpec {
            fn_name: "r33_bounded_loop",
            ssa_source: &loop_src,
            proof_mode: ProofMode::Bounded,
            bytes: &fn_bytes,
            bounded_lengths: &max_valid_lengths,
            max_unroll: 16,
            fuel: 256,
            semantics_blake3: PINNED_BOUNDED_MEM_SEMANTICS_BLAKE3,
            independent_kernel_verified: false,
            export_blake3: None,
        });
        let (mem_dir, pinned_manifest) =
            pin_test_mem_manifest("r33_p2_2_p2_3", vec![entry_16]);
        let authority =
            PinnedLayoutAuthority::builtins_only().with_mem_manifest(Some(pinned_manifest));

        let mk_bounded = |lengths: Vec<u64>| VerifyMemPccReceipt {
            status: "verified".to_string(),
            verified: true,
            schema: PCC_MEM_PROOF_SCHEMA.to_string(),
            proof_mode: ProofMode::Bounded,
            proof_scope: ProofScope::Bounded {
                lengths: lengths.clone(),
            },
            max_admissible_len_str: None,
            error_code: None,
            error: None,
            fn_name: "r33_bounded_loop".to_string(),
            elf_path: "test.elf".to_string(),
            text_section: ".text".to_string(),
            text_file_offset: 0x1010,
            text_size_bytes: fn_bytes.len(),
            text_bytes_hex: bytes_to_hex(&fn_bytes),
            verified_text_bytes_hex: bytes_to_hex(&fn_bytes),
            text_blake3: hash_pcc_text_bytes(&fn_bytes),
            ssa_blake3: ssa_b3.clone(),
            semantics_blake3: PINNED_BOUNDED_MEM_SEMANTICS_BLAKE3.to_string(),
            proof_cache_key: blake3::hash(b"r33:p2_2:cache").to_hex().to_string(),
            assurance_tier: "Tier A".to_string(),
            bounded_lengths: lengths,
            max_unroll: 16,
            fuel: 256,
            symbolic_step_bound: None,
            writable_buf_params: Vec::new(),
            frame_condition_proved: true,
            requires_avx2_popcnt: false,
            requires_avx512bw: false,
            lean_version: "Lean 4.35.0".to_string(),
            lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
            libleanshared_sha256: String::new(),
            libinit_shared_sha256: String::new(),
            nix_store_anchored: true,
            source_closure_anchored: true,
            olean_manifest_pinned: true,
            olean_module_blake3: std::collections::BTreeMap::new(),
            lean_ms: 10,
            axioms: vec!["propext".to_string()],
            standard_axioms_count: 1,
            consumer_native_axioms_count: 0,
            library_native_axioms_count: 0,
            total_axioms_count: 1,
            audit_nonce: "deadbeef".to_string(),
            stmt_blake3: stmt_16.clone(),
            olean_cache_mode: "authenticated".to_string(),
            independent_kernel_recheck: None,
            tcb_disclosure: crate::pcc_elf::build_mem_tcb_disclosure(
                "Lean 4.35.0",
                PINNED_LEAN_435_BINARY_SHA256,
                "",
                "",
                true,
                true,
                true,
                false,
                false,
                false,
                false,
                false,
            ),
            trust_model: "lean4.35-only".to_string(),
        };

        // Positive control: exactly 16 unique bounded lengths passes!
        let ok_16 = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            &serde_json::to_string(&mk_bounded(max_valid_lengths)).unwrap(),
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect("16 unique bounded lengths must pass");
        assert_eq!(ok_16.bounded_step_bound, Some(256));

        // Negative controls: empty, duplicate, and >16 lengths MUST fail closed BEFORE rendering
        // with `E_PCC_MEM_BOUNDED_LENGTHS_INVALID`!
        let over_budget: Vec<u64> =
            (0..=(crate::pcc_mem::MAX_MEM_BOUNDED_LENGTH_CASES as u64)).collect();
        for (label, bad_lengths) in [
            ("empty", Vec::new()),
            ("duplicate", vec![0, 1, 1]),
            ("over_budget_17", over_budget),
        ] {
            let err = extract_verified_record_from_receipt_json_with_authority(
                &elf,
                &lv,
                &serde_json::to_string(&mk_bounded(bad_lengths)).unwrap(),
                false,
                StoreWorldCoveragePolicy::StrictMatchElf,
                &authority,
            )
            .expect_err("invalid bounded_lengths must fail closed");
            assert_eq!(
                err.code, "E_PCC_MEM_BOUNDED_LENGTHS_INVALID",
                "case `{label}` must return E_PCC_MEM_BOUNDED_LENGTHS_INVALID"
            );
        }

        let _ = fs::remove_dir_all(&mem_dir);
    }

    #[test]
    fn r34_p1_a_and_p2_1_builtin_sw_manifest_disjoint_and_omitted_export_blake3_rejected() {
        // 1. PinnedBuiltinStoreWorldManifestFile serialized JSON contains ZERO `ssa_source`,
        //    `parsed_prog`, or `entry_pre`, and omitting `"export_blake3"` fails closed (`R34 P2-1`).
        let mut real_len_bytes = vec![0x90u8; 366];
        real_len_bytes[..4].copy_from_slice(&[0x53, 0x48, 0x83, 0xec]);
        let lean_src = render_store_world_pcc_lean_module(
            StoreWorldProgram::WireEchoBe,
            &real_len_bytes,
            &real_len_bytes,
            &[],
        )
        .expect("render wire_echo_be lean");
        let stmt_b3 = blake3_domain(PCC_STORE_WORLD_STMT_DOMAIN, lean_src.as_bytes());
        let exp_b3 = blake3::hash(b"r34:p1a:builtin:export").to_hex().to_string();

        let valid_entry = PinnedBuiltinStoreWorldEntry {
            program: "wire_echo_be".to_string(),
            fn_name: "wire_echo_be".to_string(),
            code_blake3: hash_pcc_text_bytes(&real_len_bytes),
            raw_text_blake3: blake3::hash(&real_len_bytes).to_hex().to_string(),
            body_subranges: vec![CodeBodySubrange {
                start_offset: 0,
                end_offset: real_len_bytes.len() as u64,
            }],
            static_stack_bound_bytes: StoreWorldProgram::WireEchoBe
                .expected_static_stack_bound_bytes(),
            stmt_blake3: stmt_b3,
            semantics_blake3: PINNED_STORE_WORLD_SEMANTICS_BLAKE3.to_string(),
            independent_kernel_verified: true,
            export_blake3: Some(exp_b3),
        };
        let manifest_file = PinnedBuiltinStoreWorldManifestFile {
            schema: PCC_BUILTIN_SW_MANIFEST_SCHEMA.to_string(),
            entries: vec![valid_entry],
        };
        let serialized = serde_json::to_string_pretty(&manifest_file).unwrap();
        assert!(!serialized.contains("ssa_source"));
        assert!(!serialized.contains("parsed_prog"));
        assert!(!serialized.contains("entry_pre"));

        let tmp_dir = std::env::temp_dir().join(format!(
            "noble-pcc-r34-p2-1-missing-export-{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&tmp_dir);
        fs::create_dir_all(&tmp_dir).unwrap();

        // 1a. PinnedBuiltinStoreWorldManifest: omitting `"export_blake3"` key MUST fail closed!
        let mut builtin_val: serde_json::Value = serde_json::from_str(&serialized).unwrap();
        builtin_val["entries"][0]["independent_kernel_verified"] = serde_json::json!(false);
        builtin_val["entries"][0]
            .as_object_mut()
            .unwrap()
            .remove("export_blake3");
        let bad_builtin_bytes = serde_json::to_vec_pretty(&builtin_val).unwrap();
        let bad_builtin_b3 = blake3::hash(&bad_builtin_bytes).to_hex().to_string();
        let bad_builtin_path = tmp_dir.join("bad_builtin.json");
        fs::write(&bad_builtin_path, &bad_builtin_bytes).unwrap();
        let err_builtin_missing =
            PinnedBuiltinStoreWorldManifest::load_pinned(&bad_builtin_path, &bad_builtin_b3)
                .expect_err("omitted export_blake3 in builtin SW manifest must fail closed");
        assert_eq!(
            err_builtin_missing.code,
            "E_PCC_REPORT_INVALID_BUILTIN_SW_MANIFEST"
        );

        // 1b. PinnedMemProofManifest: omitting `"export_blake3"` key MUST fail closed!
        let mem_src = test_mem_ssa_loop_free("r34_mem_fn");
        let mem_bytes = [0x48u8, 0x89, 0xf8, 0xc3];
        let (mem_entry, _, _) = build_test_pinned_mem_entry(TestMemEntrySpec {
            fn_name: "r34_mem_fn",
            ssa_source: &mem_src,
            proof_mode: ProofMode::Bounded,
            bytes: &mem_bytes,
            bounded_lengths: &[],
            max_unroll: 1,
            fuel: 32,
            semantics_blake3: PINNED_BOUNDED_MEM_SEMANTICS_BLAKE3,
            independent_kernel_verified: false,
            export_blake3: None,
        });
        let mem_file = PinnedMemProofManifestFile {
            schema: PCC_MEM_MANIFEST_SCHEMA.to_string(),
            entries: vec![mem_entry],
        };
        let mut mem_val = serde_json::to_value(&mem_file).unwrap();
        mem_val["entries"][0]
            .as_object_mut()
            .unwrap()
            .remove("export_blake3");
        let bad_mem_bytes = serde_json::to_vec_pretty(&mem_val).unwrap();
        let bad_mem_b3 = blake3::hash(&bad_mem_bytes).to_hex().to_string();
        let bad_mem_path = tmp_dir.join("bad_mem.json");
        fs::write(&bad_mem_path, &bad_mem_bytes).unwrap();
        let err_mem_missing = PinnedMemProofManifest::load_pinned(&bad_mem_path, &bad_mem_b3)
            .expect_err("omitted export_blake3 in mem manifest must fail closed");
        assert_eq!(err_mem_missing.code, "E_PCC_REPORT_INVALID_MEM_MANIFEST");

        // 1c. CalleeRegistry store: omitting `"export_blake3"` key MUST fail closed!
        let mut reg = CalleeRegistry::with_builtin_proved_kernels();
        let scalar_src = "fn r34_sc_fn(%x: i64) -> i64 {\n  ret %x\n}";
        let _ = register_test_scalar_caller(
            &mut reg,
            scalar_src,
            &mem_bytes,
            vec![CodeBodySubrange {
                start_offset: 0,
                end_offset: mem_bytes.len() as u64,
            }],
            16,
            1,
        );
        let scalar_store_dir = tmp_dir.join("scalar_store");
        fs::create_dir_all(&scalar_store_dir).unwrap();
        let _ = reg
            .commit_atomic_cas(
                &scalar_store_dir,
                &noble_ssa::nssa_call_ir::CalleeStorePriorPin::Absent,
            )
            .unwrap();
        let idx_path = scalar_store_dir.join(CalleeRegistry::CALLEE_STORE_FILENAME);
        let mut sc_val: serde_json::Value =
            serde_json::from_slice(&fs::read(&idx_path).unwrap()).unwrap();
        sc_val["callees"][0]
            .as_object_mut()
            .unwrap()
            .remove("export_blake3");
        let bad_sc_bytes = serde_json::to_vec_pretty(&sc_val).unwrap();
        let bad_sc_b3 = blake3::hash(&bad_sc_bytes).to_hex().to_string();
        fs::write(&idx_path, &bad_sc_bytes).unwrap();
        let err_sc_missing = PinnedCalleeStore::load_pinned(&scalar_store_dir, &bad_sc_b3)
            .expect_err("omitted export_blake3 in CalleeStore must fail closed");
        assert_eq!(err_sc_missing.code, "E_PCC_REPORT_STORE_LOAD");

        // 1d. StoreWorldCalleeStore: omitting `"export_blake3"` key MUST fail closed!
        let mut sw_store = StoreWorldCalleeStore::new();
        let sw_src = "fn r34_sw_fn(buf.u8 %a, %b: i64) -> i64 {\n  %t0 = const 1\n  ret %t0\n}\n";
        let _ = register_test_sw_caller(
            &mut sw_store,
            sw_src,
            &mem_bytes,
            Vec::new(),
            vec![CodeBodySubrange {
                start_offset: 0,
                end_offset: mem_bytes.len() as u64,
            }],
            PINNED_STORE_WORLD_SEMANTICS_BLAKE3,
            &blake3::hash(b"r34:sw:stmt").to_hex(),
        );
        let sw_store_dir = tmp_dir.join("sw_store");
        fs::create_dir_all(&sw_store_dir).unwrap();
        let _ = sw_store
            .commit_atomic_cas(
                &sw_store_dir,
                &noble_ssa::nssa_store_world_ir::StoreWorldPriorPin::Absent,
            )
            .unwrap();
        let sw_idx_path =
            sw_store_dir.join(noble_ssa::nssa_store_world_ir::STORE_WORLD_CALLEE_STORE_FILENAME);
        let mut sw_val: serde_json::Value =
            serde_json::from_slice(&fs::read(&sw_idx_path).unwrap()).unwrap();
        sw_val["callees"][0]
            .as_object_mut()
            .unwrap()
            .remove("export_blake3");
        let bad_sw_bytes = serde_json::to_vec_pretty(&sw_val).unwrap();
        let bad_sw_b3 = blake3::hash(&bad_sw_bytes).to_hex().to_string();
        fs::write(&sw_idx_path, &bad_sw_bytes).unwrap();
        let err_sw_missing =
            PinnedStoreWorldCalleeStore::load_pinned(&sw_store_dir, &bad_sw_b3)
                .expect_err("omitted export_blake3 in StoreWorldCalleeStore must fail closed");
        assert_eq!(err_sw_missing.code, "E_PCC_REPORT_STORE_LOAD");

        let _ = fs::remove_dir_all(&tmp_dir);
    }

    #[test]
    fn r34_p1_b_linked_and_store_world_enforce_pinned_provenance_and_export_blake3() {
        let fn_bytes = [0x48u8, 0x89, 0xf8, 0xc3, 0x90, 0x90, 0x90, 0x90];
        let mut exec = vec![0x90u8; 512];
        exec[16..24].copy_from_slice(&fn_bytes);
        let mut real_builtin_bytes = vec![0x90u8; 366];
        real_builtin_bytes[..4].copy_from_slice(&[0x53, 0x48, 0x83, 0xec]);
        exec[64..64 + real_builtin_bytes.len()].copy_from_slice(&real_builtin_bytes);
        let mut elf = make_standard_exec_elf(&exec);
        elf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
        let elf_b3 = blake3::hash(&elf).to_hex().to_string();
        let lv = parse_elf64_loader_view(&elf).expect("loader view");

        let export_x = blake3::hash(b"r34:p1b:export:X").to_hex().to_string();
        let export_y = blake3::hash(b"r34:p1b:export:Y").to_hex().to_string();

        // (A) Linked scalar receipt (`CalleeRecord`):
        // - Unpinned provenance (`independent_kernel_verified=false, export_blake3=None`)
        let (dir_sc_unpinned, sc_ssa, sc_stmt, auth_sc_unpinned) =
            pin_test_zero_callee_scalar_with_export("r34_p1b_sc_unpinned", "r34_sc", &fn_bytes, 16, None);
        // - Pinned provenance (`independent_kernel_verified=true, export_blake3=Some(X)`)
        let (dir_sc_pinned, _, _, auth_sc_pinned) = pin_test_zero_callee_scalar_with_export(
            "r34_p1b_sc_pinned",
            "r34_sc",
            &fn_bytes,
            16,
            Some(&export_x),
        );
        let mk_linked = |exp: Option<&str>| VerifyLinkedPccReceipt {
            schema: PCC_LINKED_RECEIPT_SCHEMA.to_string(),
            status: "verified".to_string(),
            verified: true,
            trust_model: if exp.is_some() {
                "lean4.35+nanoda-8MB+leanchecker-paranoid".to_string()
            } else {
                "lean4.35-only".to_string()
            },
            fn_name: "r34_sc".to_string(),
            depth: 1,
            ssa_blake3: sc_ssa.clone(),
            stmt_blake3: sc_stmt.clone(),
            semantics_blake3: PINNED_CALL_LINK_SEMANTICS_BLAKE3.to_string(),
            caller_len: fn_bytes.len(),
            linked_text_len: fn_bytes.len(),
            frame_bytes: 8,
            static_stack_bound_bytes: 16,
            linked_text_blake3: hash_pcc_text_bytes(&fn_bytes),
            raw_linked_text_blake3: blake3::hash(&fn_bytes).to_hex().to_string(),
            verified_linked_text_hex: bytes_to_hex(&fn_bytes),
            vaddr_start: Some(0x1010),
            vaddr_end: Some(0x1018),
            static_step_bound: Some(10),
            callees: Vec::new(),
            call_sites: Vec::new(),
            transitive_isa_required: Vec::new(),
            lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
            lean_ms: 10,
            axioms: vec!["propext".to_string()],
            inclusive_resource_verified: true,
            entry_pre_nonvacuous_verified: true,
            base_olean_pins: std::collections::BTreeMap::new(),
            authenticated_base_olean_pins: None,
            independent_kernel_recheck: exp.map(|e| crate::pcc_linked::LinkedNanodaReport {
                nanoda_passed: true,
                nanoda_ms: 40,
                nanoda_declarations_checked: 2000,
                nanoda_stack_size_bytes: REQUIRED_NANODA_STACK_BYTES,
                leanchecker_paranoid_passed: true,
                leanchecker_paranoid_ms: 50,
                leanchecker_paranoid_sha256: PINNED_LEANCHECKER_PARANOID_435_SHA256.to_string(),
                leanexport_ms: 10,
                exported_bytes: 40960,
                export_blake3: e.to_string(),
                export_format_version: "3.1.0".to_string(),
                axioms: vec!["propext".to_string()],
                leanexport_sha256: PINNED_LEANEXPORT_435_SHA256.to_string(),
                nanoda_sha256: PINNED_NANODA_435_SHA256.to_string(),
            }),
            registered_in_store: false,
            registered_lean_module: None,
            store_index_blake3: None,
            release_receipt_blake3: None,
            release_receipt: None,
        };

        let sc_x_json = serde_json::to_string(&mk_linked(Some(&export_x))).unwrap();
        let sc_y_json = serde_json::to_string(&mk_linked(Some(&export_y))).unwrap();
        let sc_none_json = serde_json::to_string(&mk_linked(None)).unwrap();

        // Unpinned store + strict -> E_PCC_REPORT_PROVENANCE_UNPINNED
        let err = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            &sc_x_json,
            true,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &auth_sc_unpinned,
        )
        .expect_err("linked unpinned store must fail strict mode");
        assert_eq!(err.code, "E_PCC_REPORT_PROVENANCE_UNPINNED");

        // Unpinned store + non-strict -> passes with independent_kernel_verified=false
        let rec_unp = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            &sc_x_json,
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &auth_sc_unpinned,
        )
        .expect("linked unpinned store passes non-strict");
        assert!(!rec_unp.independent_kernel_verified);

        // Pinned store (X) + matching receipt (X) + strict -> passes with independent_kernel_verified=true
        let rec_ok = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            &sc_x_json,
            true,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &auth_sc_pinned,
        )
        .expect("linked pinned store matching export_blake3 passes strict");
        assert!(rec_ok.independent_kernel_verified);

        // Pinned store (X) + mismatched receipt (Y) -> E_PCC_REPORT_EXPORT_MISMATCH (strict AND non-strict!)
        for strict in [true, false] {
            let err_exp = extract_verified_record_from_receipt_json_with_authority(
                &elf,
                &lv,
                &sc_y_json,
                strict,
                StoreWorldCoveragePolicy::StrictMatchElf,
                &auth_sc_pinned,
            )
            .expect_err("linked mismatched export_blake3 must fail closed");
            assert_eq!(err_exp.code, "E_PCC_REPORT_EXPORT_MISMATCH");
        }

        // Pinned store (X) + receipt with None independent_kernel_recheck -> E_PCC_INDEPENDENT_KERNEL_REQUIRED
        let err_down = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            &sc_none_json,
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &auth_sc_pinned,
        )
        .expect_err("downgraded receipt against pinned dual-kernel store must fail closed");
        assert_eq!(err_down.code, "E_PCC_INDEPENDENT_KERNEL_REQUIRED");

        // (B) Built-in StoreWorld (`wire_echo_be`) via `PinnedBuiltinStoreWorldManifest`:
        let lean_sw = render_store_world_pcc_lean_module(
            StoreWorldProgram::WireEchoBe,
            &real_builtin_bytes,
            &real_builtin_bytes,
            &[],
        )
        .expect("render wire_echo_be lean");
        let stmt_sw = blake3_domain(PCC_STORE_WORLD_STMT_DOMAIN, lean_sw.as_bytes());
        let mk_builtin_entry = |exp: Option<&str>| PinnedBuiltinStoreWorldEntry {
            program: "wire_echo_be".to_string(),
            fn_name: "wire_echo_be".to_string(),
            code_blake3: hash_pcc_text_bytes(&real_builtin_bytes),
            raw_text_blake3: blake3::hash(&real_builtin_bytes).to_hex().to_string(),
            body_subranges: vec![CodeBodySubrange {
                start_offset: 0,
                end_offset: real_builtin_bytes.len() as u64,
            }],
            static_stack_bound_bytes: StoreWorldProgram::WireEchoBe
                .expected_static_stack_bound_bytes(),
            stmt_blake3: stmt_sw.clone(),
            semantics_blake3: PINNED_STORE_WORLD_SEMANTICS_BLAKE3.to_string(),
            independent_kernel_verified: exp.is_some(),
            export_blake3: exp.map(ToString::to_string),
        };
        let (dir_b_unp, pinned_b_unp) =
            pin_test_builtin_sw_manifest("r34_p1b_b_unp", vec![mk_builtin_entry(None)]);
        let (dir_b_pin, pinned_b_pin) =
            pin_test_builtin_sw_manifest("r34_p1b_b_pin", vec![mk_builtin_entry(Some(&export_x))]);
        let auth_b_unp = PinnedLayoutAuthority::builtins_only().with_builtin_sw_manifest(Some(pinned_b_unp));
        let auth_b_pin = PinnedLayoutAuthority::builtins_only().with_builtin_sw_manifest(Some(pinned_b_pin));

        let mk_sw_builtin = |exp: Option<&str>| VerifyStoreWorldPccReceipt {
            schema: PCC_STORE_WORLD_RECEIPT_SCHEMA.to_string(),
            status: "verified".to_string(),
            verified: true,
            trust_model: if exp.is_some() {
                "lean4.35+nanoda-8MB+leanchecker-paranoid".to_string()
            } else {
                "lean4.35-only".to_string()
            },
            program: "wire_echo_be".to_string(),
            fn_name: "wire_echo_be".to_string(),
            ssa_blake3: None,
            stmt_blake3: stmt_sw.clone(),
            semantics_blake3: PINNED_STORE_WORLD_SEMANTICS_BLAKE3.to_string(),
            elf_blake3: elf_b3.clone(),
            extraction_mode: Some(StoreWorldExtractionMode::StaticPvhVaddr),
            caller_len: real_builtin_bytes.len(),
            linked_text_len: real_builtin_bytes.len(),
            frame_bytes: StoreWorldProgram::WireEchoBe.expected_frame_bytes(),
            static_stack_bound_bytes: StoreWorldProgram::WireEchoBe
                .expected_static_stack_bound_bytes(),
            linked_text_blake3: hash_pcc_text_bytes(&real_builtin_bytes),
            raw_linked_text_blake3: blake3::hash(&real_builtin_bytes).to_hex().to_string(),
            verified_linked_text_hex: bytes_to_hex(&real_builtin_bytes),
            vaddr_start: 0x1040,
            vaddr_end: 0x1040 + real_builtin_bytes.len() as u64,
            callees: Vec::new(),
            call_sites: Vec::new(),
            transitive_isa_required: Vec::new(),
            lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
            lean_ms: 42,
            axioms: vec!["propext".to_string()],
            inclusive_resource_verified: true,
            entry_pre_nonvacuous_verified: true,
            base_olean_pins: std::collections::BTreeMap::new(),
            authenticated_base_olean_pins: None,
            independent_kernel_recheck: exp.map(|e| {
                crate::pcc_store_world::StoreWorldIndependentKernelReport {
                    nanoda_passed: true,
                    nanoda_ms: 120,
                    nanoda_declarations_checked: 4100,
                    nanoda_stack_size_bytes: REQUIRED_NANODA_STACK_BYTES,
                    leanexport_ms: 30,
                    exported_bytes: 131072,
                    export_blake3: e.to_string(),
                    export_format_version: "3.1.0".to_string(),
                    axioms: vec!["propext".to_string()],
                    leanexport_sha256: PINNED_LEANEXPORT_435_SHA256.to_string(),
                    nanoda_sha256: PINNED_NANODA_435_SHA256.to_string(),
                    leanchecker_paranoid_passed: true,
                    leanchecker_paranoid_ms: 210,
                    leanchecker_paranoid_sha256: PINNED_LEANCHECKER_PARANOID_435_SHA256.to_string(),
                    exported_theorem_roots: Vec::new(),
                }
            }),
            builtin_manifest_blake3: None,
            base_cert_blake3: None,
            release_receipt_blake3: None,
            release_receipt: None,
        };

        let sw_b_x = serde_json::to_string(&mk_sw_builtin(Some(&export_x))).unwrap();
        let sw_b_y = serde_json::to_string(&mk_sw_builtin(Some(&export_y))).unwrap();
        assert_eq!(
            extract_verified_record_from_receipt_json_with_authority(
                &elf,
                &lv,
                &sw_b_x,
                true,
                StoreWorldCoveragePolicy::StrictMatchElf,
                &auth_b_unp,
            )
            .unwrap_err()
            .code,
            "E_PCC_REPORT_PROVENANCE_UNPINNED"
        );
        assert!(
            extract_verified_record_from_receipt_json_with_authority(
                &elf,
                &lv,
                &sw_b_x,
                true,
                StoreWorldCoveragePolicy::StrictMatchElf,
                &auth_b_pin,
            )
            .expect("built-in SW matching export passes strict")
            .independent_kernel_verified
        );
        assert_eq!(
            extract_verified_record_from_receipt_json_with_authority(
                &elf,
                &lv,
                &sw_b_y,
                true,
                StoreWorldCoveragePolicy::StrictMatchElf,
                &auth_b_pin,
            )
            .unwrap_err()
            .code,
            "E_PCC_REPORT_EXPORT_MISMATCH"
        );

        // (C) `ssa:*` StoreWorldCalleeRecord via `PinnedStoreWorldCalleeStore`:
        let sw_ssa_src = "fn r34_p1b_sw(buf.u8 %a, %b: i64) -> i64 {\n  %t0 = const 1\n  ret %t0\n}\n";
        let sw_ssa_stmt = blake3::hash(b"r34:p1b:sw_ssa:stmt").to_hex().to_string();
        let mut sw_store_unp = StoreWorldCalleeStore::new();
        let sw_rec_unp = register_test_sw_caller(
            &mut sw_store_unp,
            sw_ssa_src,
            &fn_bytes,
            Vec::new(),
            vec![CodeBodySubrange {
                start_offset: 0,
                end_offset: fn_bytes.len() as u64,
            }],
            PINNED_STORE_WORLD_SEMANTICS_BLAKE3,
            &sw_ssa_stmt,
        );
        let (dir_sw_unp, pinned_sw_unp) = pin_test_sw_store("r34_p1b_sw_unp", &sw_store_unp);
        let auth_sw_unp = PinnedLayoutAuthority::new(None, Some(pinned_sw_unp));

        let mut sw_rec_pin = sw_rec_unp.clone();
        sw_rec_pin.independent_kernel_verified = true;
        sw_rec_pin.export_blake3 = Some(export_x.clone());
        sw_rec_pin.trust_model = "lean4.35+nanoda-8MB+leanchecker-paranoid".to_string();
        let mut sw_store_pin = StoreWorldCalleeStore::new();
        sw_store_pin.register_record(sw_rec_pin.clone()).unwrap();
        let (dir_sw_pin, pinned_sw_pin) = pin_test_sw_store("r34_p1b_sw_pin", &sw_store_pin);
        let auth_sw_pin = PinnedLayoutAuthority::new(None, Some(pinned_sw_pin));

        let mk_sw_ssa = |exp: Option<&str>| {
            let mut r = mk_sw_builtin(exp);
            r.program = "ssa:r34_p1b_sw".to_string();
            r.fn_name = "r34_p1b_sw".to_string();
            r.ssa_blake3 = Some(sw_rec_unp.ssa_blake3.as_str().to_string());
            r.stmt_blake3 = sw_ssa_stmt.clone();
            r.caller_len = fn_bytes.len();
            r.linked_text_len = fn_bytes.len();
            r.frame_bytes = sw_rec_unp.frame_bytes;
            r.static_stack_bound_bytes = sw_rec_unp.static_stack_bytes;
            r.linked_text_blake3 = hash_pcc_text_bytes(&fn_bytes);
            r.raw_linked_text_blake3 = blake3::hash(&fn_bytes).to_hex().to_string();
            r.verified_linked_text_hex = bytes_to_hex(&fn_bytes);
            r.vaddr_start = 0x1010;
            r.vaddr_end = 0x1018;
            r
        };
        let sw_ssa_x = serde_json::to_string(&mk_sw_ssa(Some(&export_x))).unwrap();
        let sw_ssa_y = serde_json::to_string(&mk_sw_ssa(Some(&export_y))).unwrap();
        assert_eq!(
            extract_verified_record_from_receipt_json_with_authority(
                &elf,
                &lv,
                &sw_ssa_x,
                true,
                StoreWorldCoveragePolicy::StrictMatchElf,
                &auth_sw_unp,
            )
            .unwrap_err()
            .code,
            "E_PCC_REPORT_PROVENANCE_UNPINNED"
        );
        assert!(
            extract_verified_record_from_receipt_json_with_authority(
                &elf,
                &lv,
                &sw_ssa_x,
                true,
                StoreWorldCoveragePolicy::StrictMatchElf,
                &auth_sw_pin,
            )
            .expect("SSA StoreWorld matching export passes strict")
            .independent_kernel_verified
        );
        assert_eq!(
            extract_verified_record_from_receipt_json_with_authority(
                &elf,
                &lv,
                &sw_ssa_y,
                true,
                StoreWorldCoveragePolicy::StrictMatchElf,
                &auth_sw_pin,
            )
            .unwrap_err()
            .code,
            "E_PCC_REPORT_EXPORT_MISMATCH"
        );

        let _ = fs::remove_dir_all(&dir_sc_unpinned);
        let _ = fs::remove_dir_all(&dir_sc_pinned);
        let _ = fs::remove_dir_all(&dir_b_unp);
        let _ = fs::remove_dir_all(&dir_b_pin);
        let _ = fs::remove_dir_all(&dir_sw_unp);
        let _ = fs::remove_dir_all(&dir_sw_pin);
    }

    #[test]
    fn r34_p1_c_and_p2_7_leaf_receipt_unconditional_pinned_semantics_and_static_pvh_name() {
        let leaf = LeafKernel::Fnv1aHashU8;
        let leaf_bytes = hex_to_bytes(canonical_leaf_text_hex(leaf)).unwrap();
        let pinned_sem = leaf.pinned_semantics_blake3();
        let forged_sem = blake3::hash(b"r34:p1c:forged:leaf:sem").to_hex().to_string();

        let mut exec = vec![0x90u8; 256];
        exec[16..16 + leaf_bytes.len()].copy_from_slice(&leaf_bytes);
        let mut pvh_elf = make_standard_exec_elf(&exec);
        pvh_elf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
        let pvh_elf_b3 = blake3::hash(&pvh_elf).to_hex().to_string();
        let pvh_lv = parse_elf64_loader_view(&pvh_elf).expect("pvh loader view");

        let mk_leaf_pvh = |fn_name: &str, sem: &str, mode: Option<&str>| VerifyLeafPccReceipt {
            schema: PCC_LEAF_RECEIPT_SCHEMA.to_string(),
            status: "verified".to_string(),
            verified: true,
            trust_model: "lean4.35-only".to_string(),
            leaf_name: leaf.canonical_name().to_string(),
            fn_name: fn_name.to_string(),
            elf_path: "unikernel.elf".to_string(),
            elf_blake3: pvh_elf_b3.clone(),
            extraction_mode: mode.map(ToString::to_string),
            vaddr_start: 0x1010,
            vaddr_end: 0x1010 + leaf_bytes.len() as u64,
            text_size_bytes: leaf_bytes.len(),
            text_blake3: hash_pcc_text_bytes(&leaf_bytes),
            text_bytes_hex: bytes_to_hex(&leaf_bytes),
            ssa_blake3: compute_leaf_ssa_blake3(leaf, sem),
            stmt_blake3: compute_leaf_stmt_blake3(&render_leaf_verification_lean(leaf, &leaf_bytes)),
            semantics_blake3: sem.to_string(),
            static_stack_bound_bytes: leaf.static_stack_bound_bytes(),
            lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
            lean_ms: 10,
            axioms: vec!["propext".to_string()],
            base_olean_pins: std::collections::BTreeMap::new(),
            authenticated_base_olean_pins: None,
            independent_kernel_recheck: None,
            leaf_manifest_blake3: None,
            release_receipt_blake3: None,
            release_receipt: None,
        };

        // 1. Positive control: canonical name + pinned semantics passes non-strict static PVH!
        let ok_rec = extract_verified_record_from_receipt_json_with_options(
            &pvh_elf,
            &pvh_lv,
            &serde_json::to_string(&mk_leaf_pvh(
                leaf.canonical_name(),
                pinned_sem,
                Some(LEAF_EXTRACTION_MODE_STATIC_PVH_VADDR),
            ))
            .unwrap(),
            false,
        )
        .expect("canonical leaf name + pinned semantics passes");
        assert_eq!(ok_rec.fn_name, leaf.canonical_name());
        assert_eq!(ok_rec.ssa_blake3, compute_leaf_ssa_blake3(leaf, pinned_sem));

        // 2. R34 P1-C: Forged/unpinned `semantics_blake3` (even with self-consistent forged
        //    `ssa_blake3`) MUST fail closed with `E_PCC_REPORT_SEMANTICS_MISMATCH` EVEN WHEN
        //    `require_independent_kernel == false`!
        let err_forged_sem = extract_verified_record_from_receipt_json_with_options(
            &pvh_elf,
            &pvh_lv,
            &serde_json::to_string(&mk_leaf_pvh(
                leaf.canonical_name(),
                &forged_sem,
                Some(LEAF_EXTRACTION_MODE_STATIC_PVH_VADDR),
            ))
            .unwrap(),
            false,
        )
        .expect_err("forged leaf semantics_blake3 must fail closed even in non-strict mode");
        assert_eq!(err_forged_sem.code, "E_PCC_REPORT_SEMANTICS_MISMATCH");

        // 3. R34 P2-7: Static PVH leaf receipt with non-canonical spoofed `fn_name` MUST fail
        //    closed with `E_PCC_REPORT_LEAF_NAME_MISMATCH` (both explicit static_pvh_vaddr and
        //    None fallback on a static PVH ELF)!
        for mode in [Some(LEAF_EXTRACTION_MODE_STATIC_PVH_VADDR), None] {
            let err_spoof_name = extract_verified_record_from_receipt_json_with_options(
                &pvh_elf,
                &pvh_lv,
                &serde_json::to_string(&mk_leaf_pvh("spoofed_leaf_alias", pinned_sem, mode))
                    .unwrap(),
                false,
            )
            .expect_err("spoofed non-canonical leaf fn_name on static PVH ELF must fail closed");
            assert_eq!(err_spoof_name.code, "E_PCC_REPORT_LEAF_NAME_MISMATCH");
        }

        // 4. DynamicSymbol leaf alias that actually exists in `.dynsym` with canonical bytes is
        //    still authenticated via ELF dynamic-symbol extraction!
        let (dyn_elf, dyn_vaddr) = build_valid_dynamic_symbol_elf("aliased_fnv1a", &leaf_bytes);
        let dyn_elf_b3 = blake3::hash(&dyn_elf).to_hex().to_string();
        let dyn_lv = parse_elf64_loader_view(&dyn_elf).expect("dyn loader view");
        let mut dyn_receipt = mk_leaf_pvh(
            "aliased_fnv1a",
            pinned_sem,
            Some(LEAF_EXTRACTION_MODE_DYNAMIC_SYMBOL),
        );
        dyn_receipt.elf_blake3 = dyn_elf_b3;
        dyn_receipt.vaddr_start = dyn_vaddr;
        dyn_receipt.vaddr_end = dyn_vaddr + leaf_bytes.len() as u64;
        let dyn_ok = extract_verified_record_from_receipt_json_with_options(
            &dyn_elf,
            &dyn_lv,
            &serde_json::to_string(&dyn_receipt).unwrap(),
            false,
        )
        .expect("dynamic symbol leaf alias verified via .dynsym passes");
        assert_eq!(dyn_ok.fn_name, "aliased_fnv1a");
    }

    #[test]
    fn r35_p1_2_leaf_provenance_manifest_enforced_on_both_leaf_and_linked_builtin_routes() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let fnv = reg.find_by_name("fnv1a_hash_u8").expect("fnv1a_hash_u8");
        let leaf = LeafKernel::Fnv1aHashU8;
        let leaf_bytes = &fnv.text_bytes;
        let pinned_sem = leaf.pinned_semantics_blake3();
        let expected_leaf_ssa = compute_leaf_ssa_blake3(leaf, pinned_sem);
        let expected_stmt =
            compute_leaf_stmt_blake3(&render_leaf_verification_lean(leaf, leaf_bytes));

        let mut exec = vec![0x90u8; 256];
        exec[0x20..0x20 + leaf_bytes.len()].copy_from_slice(leaf_bytes);
        let mut pvh_elf = make_standard_exec_elf(&exec);
        pvh_elf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
        let pvh_lv = parse_elf64_loader_view(&pvh_elf).expect("loader view");
        let elf_b3 = blake3::hash(&pvh_elf).to_hex().to_string();
        let vaddr = 0x1020u64;

        let exp_x = blake3::hash(b"r35:p1_2:export:x").to_hex().to_string();
        let exp_y = blake3::hash(b"r35:p1_2:export:y").to_hex().to_string();

        let mk_leaf_receipt = |exp: Option<&str>| VerifyLeafPccReceipt {
            schema: PCC_LEAF_RECEIPT_SCHEMA.to_string(),
            status: "verified".to_string(),
            verified: true,
            trust_model: if exp.is_some() {
                "lean4.35+nanoda-8MB+leanchecker-paranoid"
            } else {
                "lean4.35-only"
            }
            .to_string(),
            leaf_name: leaf.canonical_name().to_string(),
            fn_name: leaf.canonical_name().to_string(),
            elf_path: "pvh.elf".to_string(),
            elf_blake3: elf_b3.clone(),
            extraction_mode: Some(LEAF_EXTRACTION_MODE_STATIC_PVH_VADDR.to_string()),
            vaddr_start: vaddr,
            vaddr_end: vaddr + leaf_bytes.len() as u64,
            text_size_bytes: leaf_bytes.len(),
            text_bytes_hex: bytes_to_hex(leaf_bytes),
            text_blake3: hash_pcc_text_bytes(leaf_bytes),
            ssa_blake3: expected_leaf_ssa.clone(),
            stmt_blake3: expected_stmt.clone(),
            semantics_blake3: pinned_sem.to_string(),
            lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
            lean_ms: 42,
            axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
            static_stack_bound_bytes: 0,
            base_olean_pins: std::collections::BTreeMap::new(),
            authenticated_base_olean_pins: None,
            independent_kernel_recheck: exp.map(|e| crate::pcc_leaf::LeafIndependentKernelReport {
                nanoda_passed: true,
                nanoda_ms: 50,
                nanoda_declarations_checked: 1500,
                nanoda_stack_size_bytes: REQUIRED_NANODA_STACK_BYTES,
                leanchecker_paranoid_passed: true,
                leanchecker_paranoid_ms: 60,
                leanchecker_paranoid_sha256: PINNED_LEANCHECKER_PARANOID_435_SHA256.to_string(),
                leanexport_ms: 10,
                exported_bytes: 40960,
                export_blake3: e.to_string(),
                export_format_version: "3.1.0".to_string(),
                axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
                leanexport_sha256: PINNED_LEANEXPORT_435_SHA256.to_string(),
                nanoda_sha256: PINNED_NANODA_435_SHA256.to_string(),
            }),
            leaf_manifest_blake3: None,
            release_receipt_blake3: None,
            release_receipt: None,
        };

        let mk_linked_builtin_receipt = |exp: Option<&str>| VerifyLinkedPccReceipt {
            schema: PCC_LINKED_RECEIPT_SCHEMA.to_string(),
            status: "verified".to_string(),
            verified: true,
            trust_model: if exp.is_some() {
                "lean4.35+nanoda-8MB+leanchecker-paranoid"
            } else {
                "lean4.35-only"
            }
            .to_string(),
            fn_name: fnv.canonical_name.clone(),
            depth: 0,
            ssa_blake3: fnv.ssa_blake3.clone(),
            stmt_blake3: fnv.stmt_blake3.clone(),
            semantics_blake3: fnv.semantics_blake3.clone(),
            caller_len: leaf_bytes.len(),
            linked_text_len: leaf_bytes.len(),
            frame_bytes: 0,
            static_stack_bound_bytes: 0,
            linked_text_blake3: fnv.text_blake3.clone(),
            raw_linked_text_blake3: fnv.raw_text_blake3.clone(),
            verified_linked_text_hex: fnv.text_hex.clone(),
            vaddr_start: Some(vaddr),
            vaddr_end: Some(vaddr + leaf_bytes.len() as u64),
            static_step_bound: None,
            callees: Vec::new(),
            call_sites: Vec::new(),
            transitive_isa_required: Vec::new(),
            lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
            lean_ms: 40,
            axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
            inclusive_resource_verified: false,
            entry_pre_nonvacuous_verified: false,
            base_olean_pins: std::collections::BTreeMap::new(),
            authenticated_base_olean_pins: None,
            independent_kernel_recheck: exp.map(|e| crate::pcc_linked::LinkedNanodaReport {
                nanoda_passed: true,
                nanoda_ms: 50,
                nanoda_declarations_checked: 1500,
                nanoda_stack_size_bytes: REQUIRED_NANODA_STACK_BYTES,
                leanchecker_paranoid_passed: true,
                leanchecker_paranoid_ms: 60,
                leanchecker_paranoid_sha256: PINNED_LEANCHECKER_PARANOID_435_SHA256.to_string(),
                leanexport_ms: 10,
                exported_bytes: 40960,
                export_blake3: e.to_string(),
                export_format_version: "3.1.0".to_string(),
                axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
                leanexport_sha256: PINNED_LEANEXPORT_435_SHA256.to_string(),
                nanoda_sha256: PINNED_NANODA_435_SHA256.to_string(),
            }),
            registered_in_store: false,
            registered_lean_module: None,
            store_index_blake3: None,
            release_receipt_blake3: None,
            release_receipt: None,
        };

        let (dir_pin, man_pin) = pin_test_leaf_manifest(
            "r35_p1_2_pinned",
            vec![PinnedLeafProvenanceEntry {
                leaf_name: leaf.canonical_name().to_string(),
                stmt_blake3: expected_stmt.clone(),
                semantics_blake3: pinned_sem.to_string(),
                independent_kernel_verified: true,
                export_blake3: Some(exp_x.clone()),
            }],
        );
        let (dir_unp, man_unp) = pin_test_leaf_manifest(
            "r35_p1_2_unpinned_entry",
            vec![PinnedLeafProvenanceEntry {
                leaf_name: leaf.canonical_name().to_string(),
                stmt_blake3: expected_stmt.clone(),
                semantics_blake3: pinned_sem.to_string(),
                independent_kernel_verified: false,
                export_blake3: None,
            }],
        );
        let (dir_other, man_other) = pin_test_leaf_manifest(
            "r35_p1_2_other_leaf",
            vec![PinnedLeafProvenanceEntry {
                leaf_name: LeafKernel::BytesEqAvx512.canonical_name().to_string(),
                stmt_blake3: compute_leaf_stmt_blake3(&render_leaf_verification_lean(
                    LeafKernel::BytesEqAvx512,
                    &hex_to_bytes(canonical_leaf_text_hex(LeafKernel::BytesEqAvx512)).unwrap(),
                )),
                semantics_blake3: LeafKernel::BytesEqAvx512
                    .pinned_semantics_blake3()
                    .to_string(),
                independent_kernel_verified: true,
                export_blake3: Some(exp_x.clone()),
            }],
        );

        let auth_none = PinnedLayoutAuthority::builtins_only();
        let auth_other = PinnedLayoutAuthority::builtins_only().with_leaf_manifest(Some(man_other));
        let auth_unp = PinnedLayoutAuthority::builtins_only().with_leaf_manifest(Some(man_unp));
        let auth_pin = PinnedLayoutAuthority::builtins_only().with_leaf_manifest(Some(man_pin));

        let routes: Vec<(&str, String, String, String)> = vec![
            (
                "PCC_LEAF_RECEIPT_SCHEMA",
                serde_json::to_string(&mk_leaf_receipt(Some(&exp_x))).unwrap(),
                serde_json::to_string(&mk_leaf_receipt(Some(&exp_y))).unwrap(),
                serde_json::to_string(&mk_leaf_receipt(None)).unwrap(),
            ),
            (
                "LINKED_BUILTIN_ATOMIC_LEAF",
                serde_json::to_string(&mk_linked_builtin_receipt(Some(&exp_x))).unwrap(),
                serde_json::to_string(&mk_linked_builtin_receipt(Some(&exp_y))).unwrap(),
                serde_json::to_string(&mk_linked_builtin_receipt(None)).unwrap(),
            ),
        ];

        for (label, json_x, json_y, json_none) in routes {
            // (a) Strict leaf report without `PinnedLeafProvenanceManifest` (or missing leaf entry)
            //     MUST fail closed with `E_PCC_REPORT_LEAF_PROVENANCE_UNPINNED`!
            for (auth_lbl, auth) in [("no_manifest", &auth_none), ("missing_leaf", &auth_other)] {
                let err = extract_verified_record_from_receipt_json_with_authority(
                    &pvh_elf,
                    &pvh_lv,
                    &json_x,
                    true,
                    StoreWorldCoveragePolicy::StrictMatchElf,
                    auth,
                )
                .expect_err("strict leaf report without matching manifest entry must fail");
                assert_eq!(
                    err.code, "E_PCC_REPORT_LEAF_PROVENANCE_UNPINNED",
                    "{label} ({auth_lbl}): expected E_PCC_REPORT_LEAF_PROVENANCE_UNPINNED"
                );
            }

            // (b) Non-strict leaf report without `PinnedLeafProvenanceManifest` retains
            //     canonical-byte coverage with `independent_kernel_verified == false`!
            let rec_nonstrict = extract_verified_record_from_receipt_json_with_authority(
                &pvh_elf,
                &pvh_lv,
                &json_x,
                false,
                StoreWorldCoveragePolicy::StrictMatchElf,
                &auth_none,
            )
            .expect("non-strict leaf report without manifest retains canonical-byte coverage");
            assert_eq!(
                rec_nonstrict.vaddr_end - rec_nonstrict.vaddr_start,
                leaf_bytes.len() as u64,
                "{label}: canonical-byte coverage length preserved"
            );
            assert!(
                !rec_nonstrict.independent_kernel_verified,
                "{label}: strict export provenance MUST be withheld without manifest"
            );

            // (c) Mismatched `export_blake3` against `PinnedLeafProvenanceManifest` fails closed
            //     with `E_PCC_REPORT_EXPORT_MISMATCH` in BOTH strict AND non-strict modes!
            for strict in [true, false] {
                let err_exp = extract_verified_record_from_receipt_json_with_authority(
                    &pvh_elf,
                    &pvh_lv,
                    &json_y,
                    strict,
                    StoreWorldCoveragePolicy::StrictMatchElf,
                    &auth_pin,
                )
                .expect_err("mismatched export_blake3 must fail closed");
                assert_eq!(
                    err_exp.code, "E_PCC_REPORT_EXPORT_MISMATCH",
                    "{label} (strict={strict}): expected E_PCC_REPORT_EXPORT_MISMATCH"
                );
            }

            // Downgraded receipt (`independent_kernel_recheck: None`) against pinned `true` entry
            // MUST fail closed with `E_PCC_INDEPENDENT_KERNEL_REQUIRED`!
            let err_down = extract_verified_record_from_receipt_json_with_authority(
                &pvh_elf,
                &pvh_lv,
                &json_none,
                false,
                StoreWorldCoveragePolicy::StrictMatchElf,
                &auth_pin,
            )
            .expect_err("downgraded receipt against pinned true entry must fail");
            assert_eq!(
                err_down.code, "E_PCC_INDEPENDENT_KERNEL_REQUIRED",
                "{label}: expected E_PCC_INDEPENDENT_KERNEL_REQUIRED"
            );

            // (d) Manifest entry with `independent_kernel_verified: false` cannot be upgraded by a
            //     fabricated receipt (`E_PCC_REPORT_PROVENANCE_UNPINNED` in strict mode, clamped
            //     `false` in non-strict mode)!
            let err_unp_strict = extract_verified_record_from_receipt_json_with_authority(
                &pvh_elf,
                &pvh_lv,
                &json_x,
                true,
                StoreWorldCoveragePolicy::StrictMatchElf,
                &auth_unp,
            )
            .expect_err("manifest entry with independent_kernel_verified=false must fail strict");
            assert_eq!(
                err_unp_strict.code, "E_PCC_REPORT_PROVENANCE_UNPINNED",
                "{label}: expected E_PCC_REPORT_PROVENANCE_UNPINNED"
            );
            let rec_unp_nonstrict = extract_verified_record_from_receipt_json_with_authority(
                &pvh_elf,
                &pvh_lv,
                &json_x,
                false,
                StoreWorldCoveragePolicy::StrictMatchElf,
                &auth_unp,
            )
            .expect("non-strict unpinned manifest entry admits with false");
            assert!(
                !rec_unp_nonstrict.independent_kernel_verified,
                "{label}: MUST clamp independent_kernel_verified=false"
            );

            // (e) Matching `export_blake3` with `PinnedLeafProvenanceManifest` passes strict mode
            //     with `independent_kernel_verified == true`!
            let rec_strict_ok = extract_verified_record_from_receipt_json_with_authority(
                &pvh_elf,
                &pvh_lv,
                &json_x,
                true,
                StoreWorldCoveragePolicy::StrictMatchElf,
                &auth_pin,
            )
            .expect("matching leaf provenance manifest entry passes strict mode");
            assert!(
                rec_strict_ok.independent_kernel_verified,
                "{label}: matching export_blake3 must grant independent_kernel_verified=true"
            );
        }

        let _ = fs::remove_dir_all(&dir_pin);
        let _ = fs::remove_dir_all(&dir_unp);
        let _ = fs::remove_dir_all(&dir_other);
    }

    #[test]
    fn r35_p2_1_manifests_reject_positional_arrays_duplicate_keys_and_missing_export_key() {
        let dir = std::env::temp_dir().join(format!(
            "noble-pcc-r35-p2-1-manifests-{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let exp = blake3::hash(b"r35:p2_1:exp").to_hex().to_string();

        let write_and_pin = |name: &str, raw: &str| -> (PathBuf, String) {
            let p = dir.join(name);
            fs::write(&p, raw.as_bytes()).unwrap();
            let pin = blake3::hash(raw.as_bytes()).to_hex().to_string();
            (p, pin)
        };

        // 1. Positional array root (`["schema", []]`) rejected on all three manifests!
        let (p_bsw_arr, pin_bsw_arr) = write_and_pin(
            "bsw_arr.json",
            &format!(r#"["{PCC_BUILTIN_SW_MANIFEST_SCHEMA}", []]"#),
        );
        assert_eq!(
            PinnedBuiltinStoreWorldManifest::load_pinned(&p_bsw_arr, &pin_bsw_arr)
                .expect_err("positional array root on builtin SW manifest must fail")
                .code,
            "E_PCC_REPORT_INVALID_BUILTIN_SW_MANIFEST"
        );
        let (p_mem_arr, pin_mem_arr) = write_and_pin(
            "mem_arr.json",
            &format!(r#"["{PCC_MEM_MANIFEST_SCHEMA}", []]"#),
        );
        assert_eq!(
            PinnedMemProofManifest::load_pinned(&p_mem_arr, &pin_mem_arr)
                .expect_err("positional array root on mem manifest must fail")
                .code,
            "E_PCC_REPORT_INVALID_MEM_MANIFEST"
        );
        let (p_leaf_arr, pin_leaf_arr) = write_and_pin(
            "leaf_arr.json",
            &format!(r#"["{PCC_LEAF_MANIFEST_SCHEMA}", []]"#),
        );
        assert_eq!(
            PinnedLeafProvenanceManifest::load_pinned(&p_leaf_arr, &pin_leaf_arr)
                .expect_err("positional array root on leaf manifest must fail")
                .code,
            "E_PCC_REPORT_INVALID_LEAF_MANIFEST"
        );

        // 2. Positional array row inside `entries` rejected on all three manifests!
        let (p_bsw_row, pin_bsw_row) = write_and_pin(
            "bsw_row.json",
            &format!(r#"{{"schema":"{PCC_BUILTIN_SW_MANIFEST_SCHEMA}","entries":[["wire_echo_be"]]}}"#),
        );
        assert_eq!(
            PinnedBuiltinStoreWorldManifest::load_pinned(&p_bsw_row, &pin_bsw_row)
                .expect_err("positional array row on builtin SW manifest must fail")
                .code,
            "E_PCC_REPORT_INVALID_BUILTIN_SW_MANIFEST"
        );
        let (p_mem_row, pin_mem_row) = write_and_pin(
            "mem_row.json",
            &format!(r#"{{"schema":"{PCC_MEM_MANIFEST_SCHEMA}","entries":[["fn_a"]]}}"#),
        );
        assert_eq!(
            PinnedMemProofManifest::load_pinned(&p_mem_row, &pin_mem_row)
                .expect_err("positional array row on mem manifest must fail")
                .code,
            "E_PCC_REPORT_INVALID_MEM_MANIFEST"
        );
        let (p_leaf_row, pin_leaf_row) = write_and_pin(
            "leaf_row.json",
            &format!(r#"{{"schema":"{PCC_LEAF_MANIFEST_SCHEMA}","entries":[["fnv1a_hash_u8"]]}}"#),
        );
        assert_eq!(
            PinnedLeafProvenanceManifest::load_pinned(&p_leaf_row, &pin_leaf_row)
                .expect_err("positional array row on leaf manifest must fail")
                .code,
            "E_PCC_REPORT_INVALID_LEAF_MANIFEST"
        );

        // 3. Duplicate JSON object key (`{"export_blake3": null, "export_blake3": "..."}`) fails
        //    closed with `E_PCC_DUPLICATE_JSON_KEY` on all three manifests!
        let (p_bsw_dup, pin_bsw_dup) = write_and_pin(
            "bsw_dup.json",
            &format!(
                r#"{{"schema":"{PCC_BUILTIN_SW_MANIFEST_SCHEMA}","entries":[{{"export_blake3":null,"export_blake3":"{exp}"}}]}}"#
            ),
        );
        assert_eq!(
            PinnedBuiltinStoreWorldManifest::load_pinned(&p_bsw_dup, &pin_bsw_dup)
                .expect_err("duplicate key on builtin SW manifest must fail")
                .code,
            "E_PCC_DUPLICATE_JSON_KEY"
        );
        let (p_mem_dup, pin_mem_dup) = write_and_pin(
            "mem_dup.json",
            &format!(
                r#"{{"schema":"{PCC_MEM_MANIFEST_SCHEMA}","entries":[{{"export_blake3":null,"export_blake3":"{exp}"}}]}}"#
            ),
        );
        assert_eq!(
            PinnedMemProofManifest::load_pinned(&p_mem_dup, &pin_mem_dup)
                .expect_err("duplicate key on mem manifest must fail")
                .code,
            "E_PCC_DUPLICATE_JSON_KEY"
        );
        let (p_leaf_dup, pin_leaf_dup) = write_and_pin(
            "leaf_dup.json",
            &format!(
                r#"{{"schema":"{PCC_LEAF_MANIFEST_SCHEMA}","entries":[{{"export_blake3":null,"export_blake3":"{exp}"}}]}}"#
            ),
        );
        assert_eq!(
            PinnedLeafProvenanceManifest::load_pinned(&p_leaf_dup, &pin_leaf_dup)
                .expect_err("duplicate key on leaf manifest must fail")
                .code,
            "E_PCC_DUPLICATE_JSON_KEY"
        );

        // 4. Omitted `"export_blake3"` key on `PinnedLeafProvenanceManifest` fails closed!
        let fnv_bytes = hex_to_bytes(canonical_leaf_text_hex(LeafKernel::Fnv1aHashU8)).unwrap();
        let fnv_stmt = compute_leaf_stmt_blake3(&render_leaf_verification_lean(
            LeafKernel::Fnv1aHashU8,
            &fnv_bytes,
        ));
        let (p_leaf_omit, pin_leaf_omit) = write_and_pin(
            "leaf_omit_export.json",
            &serde_json::json!({
                "schema": PCC_LEAF_MANIFEST_SCHEMA,
                "entries": [{
                    "leaf_name": "fnv1a_hash_u8",
                    "stmt_blake3": fnv_stmt,
                    "semantics_blake3": LeafKernel::Fnv1aHashU8.pinned_semantics_blake3(),
                    "independent_kernel_verified": false,
                }]
            })
            .to_string(),
        );
        assert_eq!(
            PinnedLeafProvenanceManifest::load_pinned(&p_leaf_omit, &pin_leaf_omit)
                .expect_err("omitted export_blake3 key on leaf manifest must fail")
                .code,
            "E_PCC_REPORT_INVALID_LEAF_MANIFEST"
        );

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn r35_p2_4_elf_loader_view_and_classifier_reject_non_current_e_version() {
        let valid_elf = make_standard_exec_elf(&[0x90u8; 64]);
        parse_elf64_loader_view(&valid_elf).expect("e_version=1 loader view must pass");
        classify_target_elf_loader_kind(&valid_elf).expect("e_version=1 classifier must pass");

        for bad_ver in [0u32, 2u32, u32::MAX] {
            let mut bad_elf = valid_elf.clone();
            bad_elf[20..24].copy_from_slice(&bad_ver.to_le_bytes());

            let err_lv = parse_elf64_loader_view(&bad_elf)
                .expect_err("non-EV_CURRENT e_version MUST fail parse_elf64_loader_view");
            assert_eq!(
                err_lv.code, "E_PCC_ELF_BAD_VERSION",
                "parse_elf64_loader_view expected E_PCC_ELF_BAD_VERSION for e_version={bad_ver}"
            );

            let err_cls = classify_target_elf_loader_kind(&bad_elf)
                .expect_err("non-EV_CURRENT e_version MUST fail classify_target_elf_loader_kind");
            assert_eq!(
                err_cls.code, "E_PCC_ELF_BAD_VERSION",
                "classify_target_elf_loader_kind expected E_PCC_ELF_BAD_VERSION for e_version={bad_ver}"
            );
        }
    }

    #[test]
    fn r35_p1_1_report_rejects_vacuous_mem_frames_and_accepts_exact_2pow64_boundary() {
        let dir = std::env::temp_dir().join(format!(
            "noble-pcc-r35-p1-1-report-{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();

        let fn_bytes = vec![0x48u8, 0x89, 0xf8, 0xc3, 0x90, 0x90, 0x90, 0x90];
        let mut elf = make_standard_exec_elf(&fn_bytes);
        elf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
        let lv = parse_elf64_loader_view(&elf).expect("parse loader view");
        let fake_stmt = blake3::hash(b"r35-p1-1-fake-stmt").to_hex().to_string();

        // 1. Jointly impossible static frame: two BufWord64 params with max_const_elem_idx = 2^60
        //    (byte_len = 2^63 + 8 each -> sum = 2^64 + 16 > 2^64) MUST fail closed with
        //    `E_PCC_MEM_VACUOUS_ENTRY_FRAME` at manifest load!
        let idx_over = 1u64 << 60;
        let impossible_src = format!(
            "fn r35_rep_impossible(buf %a, buf %b) -> i64 {{\n\
             \x20 %v = buf.load %a, {idx_over}\n\
             \x20 buf.store %b, {idx_over}, %v\n\
             \x20 ret %v\n\
             }}\n"
        );
        let imp_manifest_file = PinnedMemProofManifestFile {
            schema: PCC_MEM_MANIFEST_SCHEMA.to_string(),
            entries: vec![PinnedMemProofEntry {
                fn_name: "r35_rep_impossible".to_string(),
                ssa_source: impossible_src.clone(),
                proof_mode: ProofMode::Bounded,
                fuel: 64,
                text_blake3: hash_pcc_text_bytes(&fn_bytes),
                stmt_blake3: fake_stmt.clone(),
                semantics_blake3: PINNED_BOUNDED_MEM_SEMANTICS_BLAKE3.to_string(),
                independent_kernel_verified: false,
                export_blake3: None,
            }],
        };
        let imp_path = dir.join("imp-mem-manifest.json");
        let imp_raw = serde_json::to_string_pretty(&imp_manifest_file).unwrap();
        fs::write(&imp_path, &imp_raw).unwrap();
        let imp_pin = blake3::hash(imp_raw.as_bytes()).to_hex().to_string();
        let err_imp_load = PinnedMemProofManifest::load_pinned(&imp_path, &imp_pin)
            .expect_err("vacuous loop-free manifest entry MUST fail closed");
        assert_eq!(err_imp_load.code, "E_PCC_MEM_VACUOUS_ENTRY_FRAME");

        // 2. Single-param overflowing index (`2^61` for BufWord64) MUST fail closed with
        //    `E_PCC_MEM_VACUOUS_ENTRY_FRAME`!
        let idx_single_over = 1u64 << 61;
        let single_over_src = format!(
            "fn r35_rep_single_over(buf %a) -> i64 {{\n\
             \x20 %v = buf.load %a, {idx_single_over}\n\
             \x20 ret %v\n\
             }}\n"
        );
        let single_manifest_file = PinnedMemProofManifestFile {
            schema: PCC_MEM_MANIFEST_SCHEMA.to_string(),
            entries: vec![PinnedMemProofEntry {
                fn_name: "r35_rep_single_over".to_string(),
                ssa_source: single_over_src,
                proof_mode: ProofMode::Bounded,
                fuel: 64,
                text_blake3: hash_pcc_text_bytes(&fn_bytes),
                stmt_blake3: fake_stmt.clone(),
                semantics_blake3: PINNED_BOUNDED_MEM_SEMANTICS_BLAKE3.to_string(),
                independent_kernel_verified: false,
                export_blake3: None,
            }],
        };
        let single_path = dir.join("single-over-mem-manifest.json");
        let single_raw = serde_json::to_string_pretty(&single_manifest_file).unwrap();
        fs::write(&single_path, &single_raw).unwrap();
        let single_pin = blake3::hash(single_raw.as_bytes()).to_hex().to_string();
        let err_single_load = PinnedMemProofManifest::load_pinned(&single_path, &single_pin)
            .expect_err("single-param overflowing manifest entry MUST fail closed");
        assert_eq!(err_single_load.code, "E_PCC_MEM_VACUOUS_ENTRY_FRAME");

        // 3. Exact boundary neighbor (`max_const_elem_idx = (2^60) - 1` on two BufWord64 params ->
        //    sum = 2^64) MUST load AND authenticate cleanly through report ingestion!
        let idx_exact = (1u64 << 60) - 1;
        let exact_src = format!(
            "fn r35_rep_exact(buf %a, buf %b) -> i64 {{\n\
             \x20 %v = buf.load %a, {idx_exact}\n\
             \x20 buf.store %b, {idx_exact}, %v\n\
             \x20 ret %v\n\
             }}\n"
        );
        let (exact_entry, exact_ssa_b3, exact_stmt_b3) =
            build_test_pinned_mem_entry(TestMemEntrySpec {
                fn_name: "r35_rep_exact",
                ssa_source: &exact_src,
                proof_mode: ProofMode::Bounded,
                bytes: &fn_bytes,
                bounded_lengths: &[],
                max_unroll: 0,
                fuel: 64,
                semantics_blake3: PINNED_BOUNDED_MEM_SEMANTICS_BLAKE3,
                independent_kernel_verified: false,
                export_blake3: None,
            });
        let (_exact_dir, exact_manifest) =
            pin_test_mem_manifest("r35_p1_1_exact", vec![exact_entry]);
        let exact_auth = PinnedLayoutAuthority::builtins_only()
            .with_mem_manifest(Some(exact_manifest));
        let make_mem_rec = |fn_name: &str,
                            scope: ProofScope,
                            lengths: Vec<u64>,
                            max_unroll: usize,
                            ssa_b3: &str,
                            stmt_b3: &str| {
            VerifyMemPccReceipt {
                status: "verified".to_string(),
                verified: true,
                schema: PCC_MEM_PROOF_SCHEMA.to_string(),
                trust_model: "lean4.35-pinned".to_string(),
                proof_mode: ProofMode::Bounded,
                proof_scope: scope,
                max_admissible_len_str: None,
                error_code: None,
                error: None,
                fn_name: fn_name.to_string(),
                elf_path: "test.elf".to_string(),
                text_section: ".text".to_string(),
                text_file_offset: 0x1000,
                text_size_bytes: fn_bytes.len(),
                text_bytes_hex: bytes_to_hex(&fn_bytes),
                verified_text_bytes_hex: bytes_to_hex(&fn_bytes),
                text_blake3: hash_pcc_text_bytes(&fn_bytes),
                ssa_blake3: ssa_b3.to_string(),
                semantics_blake3: PINNED_BOUNDED_MEM_SEMANTICS_BLAKE3.to_string(),
                proof_cache_key: blake3::hash(b"r35:p1:1:cache").to_hex().to_string(),
                assurance_tier: "Tier A".to_string(),
                bounded_lengths: lengths,
                max_unroll,
                fuel: 64,
                symbolic_step_bound: None,
                writable_buf_params: Vec::new(),
                frame_condition_proved: true,
                requires_avx2_popcnt: false,
                requires_avx512bw: false,
                lean_version: "Lean 4.35.0".to_string(),
                lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
                libleanshared_sha256: String::new(),
                libinit_shared_sha256: String::new(),
                nix_store_anchored: true,
                source_closure_anchored: true,
                olean_manifest_pinned: true,
                olean_module_blake3: std::collections::BTreeMap::new(),
                lean_ms: 10,
                axioms: vec!["propext".to_string()],
                standard_axioms_count: 1,
                consumer_native_axioms_count: 0,
                library_native_axioms_count: 0,
                total_axioms_count: 1,
                audit_nonce: "deadbeef".to_string(),
                stmt_blake3: stmt_b3.to_string(),
                olean_cache_mode: "authenticated".to_string(),
                independent_kernel_recheck: None,
                tcb_disclosure: crate::pcc_elf::build_mem_tcb_disclosure(
                    "Lean 4.35.0",
                    PINNED_LEAN_435_BINARY_SHA256,
                    "",
                    "",
                    true,
                    true,
                    true,
                    false,
                    false,
                    false,
                    false,
                    false,
                ),
            }
        };
        let exact_receipt_json = serde_json::to_string(&make_mem_rec(
            "r35_rep_exact",
            ProofScope::LoopFree,
            Vec::new(),
            0,
            &exact_ssa_b3,
            &exact_stmt_b3,
        ))
        .unwrap();
        let exact_verified = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            &exact_receipt_json,
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &exact_auth,
        )
        .expect("exact 2^64 boundary receipt MUST authenticate cleanly");
        assert_eq!(exact_verified.fn_name, "r35_rep_exact");

        // 4. Looping bounded case where `n = 1` dynamic buffer + two static 2^63-byte buffers
        //    yields total_bytes = 2^64 + 8 > 2^64 MUST fail closed during report ingestion with
        //    `E_PCC_MEM_VACUOUS_ENTRY_FRAME`!
        let loop_vac_src = format!(
            "fn r35_rep_loop_vac(buf %a, buf %b, buf %c, %n: i64) -> i64 {{\n\
             \x20 %v0 = buf.load %a, {idx_exact}\n\
             \x20 buf.store %b, {idx_exact}, %v0\n\
             \x20 %s = iterate %n (%i, %acc = 0) {{\n\
             \x20   %w = buf.load %c, %i\n\
             \x20   %nxt = i64.add %acc, %w\n\
             \x20   yield %nxt\n\
             \x20 }}\n\
             \x20 ret %s\n\
             }}\n"
        );
        let loop_vac_ssa_b3 = compute_mem_ssa_blake3(&loop_vac_src);
        let loop_vac_entry = PinnedMemProofEntry {
            fn_name: "r35_rep_loop_vac".to_string(),
            ssa_source: loop_vac_src,
            proof_mode: ProofMode::Bounded,
            fuel: 64,
            text_blake3: hash_pcc_text_bytes(&fn_bytes),
            stmt_blake3: fake_stmt.clone(),
            semantics_blake3: PINNED_BOUNDED_MEM_SEMANTICS_BLAKE3.to_string(),
            independent_kernel_verified: false,
            export_blake3: None,
        };
        let (_lv_dir, lv_manifest) =
            pin_test_mem_manifest("r35_p1_1_loop_vac", vec![loop_vac_entry]);
        let lv_auth = PinnedLayoutAuthority::builtins_only()
            .with_mem_manifest(Some(lv_manifest));
        let loop_vac_receipt_json = serde_json::to_string(&make_mem_rec(
            "r35_rep_loop_vac",
            ProofScope::Bounded { lengths: vec![0, 1] },
            vec![0, 1],
            1,
            &loop_vac_ssa_b3,
            &fake_stmt,
        ))
        .unwrap();
        let err_loop_vac = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            &loop_vac_receipt_json,
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &lv_auth,
        )
        .expect_err("looping vacuous frame (2^64 + 8 bytes at n=1) MUST fail closed during report ingestion");
        assert_eq!(err_loop_vac.code, "E_PCC_MEM_VACUOUS_ENTRY_FRAME");

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn r35_p2_4_receipt_json_rejects_duplicate_top_level_and_nested_keys() {
        let fn_bytes = vec![0x48u8, 0x89, 0xf8, 0xc3, 0x90, 0x90, 0x90, 0x90];
        let mut elf = make_standard_exec_elf(&fn_bytes);
        elf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
        let lv = parse_elf64_loader_view(&elf).expect("parse loader view");
        let auth = PinnedLayoutAuthority::builtins_only();

        // 1. Duplicate top-level key -> E_PCC_DUPLICATE_JSON_KEY
        let dup_top = r#"{"schema":"noble-pcc-leaf-verify/v1","schema":"noble-pcc-leaf-verify/v1","verified":true}"#;
        let err_top = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            dup_top,
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &auth,
        )
        .expect_err("duplicate top-level receipt JSON key MUST fail closed");
        assert_eq!(err_top.code, "E_PCC_DUPLICATE_JSON_KEY");

        // 2. Duplicate key inside nested `independent_kernel_recheck` -> E_PCC_DUPLICATE_JSON_KEY
        let dup_nested = r#"{
            "schema": "noble-pcc-leaf-verify/v1",
            "status": "verified",
            "verified": true,
            "independent_kernel_recheck": {
                "nanoda_passed": false,
                "nanoda_passed": true
            }
        }"#;
        let err_nested = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            dup_nested,
            true,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &auth,
        )
        .expect_err("duplicate nested key in independent_kernel_recheck MUST fail closed");
        assert_eq!(err_nested.code, "E_PCC_DUPLICATE_JSON_KEY");

        // 3. Non-object root (positional JSON array) -> E_PCC_UNVERIFIED_RECEIPT
        let err_arr = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            r#"["noble-pcc-leaf-verify/v1", true]"#,
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &auth,
        )
        .expect_err("non-object receipt root MUST fail closed");
        assert_eq!(err_arr.code, "E_PCC_UNVERIFIED_RECEIPT");
    }

    #[test]
    fn r35_p2_5_store_and_manifest_loaders_preserve_duplicate_json_key_code() {
        let dir = std::env::temp_dir().join(format!(
            "noble-pcc-r35-p2-5-dup-codes-{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();

        let write_and_pin = |name: &str, raw: &str| -> (PathBuf, String) {
            let p = dir.join(name);
            fs::write(&p, raw).unwrap();
            let pin = blake3::hash(raw.as_bytes()).to_hex().to_string();
            (p, pin)
        };

        let exp = blake3::hash(b"r35-p2-5-exp").to_hex().to_string();

        // 1. PinnedCalleeStore::load_pinned -> E_PCC_DUPLICATE_JSON_KEY
        let scalar_dir = dir.join("scalar_store");
        fs::create_dir_all(&scalar_dir).unwrap();
        let scalar_raw = format!(
            r#"{{"schema":"noble-callee-store/v1","callees":[{{"export_blake3":null,"export_blake3":"{exp}"}}]}}"#
        );
        fs::write(scalar_dir.join(CalleeRegistry::CALLEE_STORE_FILENAME), &scalar_raw).unwrap();
        let scalar_pin = blake3::hash(scalar_raw.as_bytes()).to_hex().to_string();
        assert_eq!(
            PinnedCalleeStore::load_pinned(&scalar_dir, &scalar_pin)
                .expect_err("PinnedCalleeStore duplicate key must fail closed")
                .code,
            "E_PCC_DUPLICATE_JSON_KEY"
        );

        // 2. PinnedStoreWorldCalleeStore::load_pinned -> E_PCC_DUPLICATE_JSON_KEY
        let sw_dir = dir.join("sw_store");
        fs::create_dir_all(&sw_dir).unwrap();
        let sw_raw = format!(
            r#"{{"schema":"noble-store-world-callee-store/v1","callees":[{{"export_blake3":null,"export_blake3":"{exp}"}}]}}"#
        );
        fs::write(
            sw_dir.join(noble_ssa::nssa_store_world_ir::STORE_WORLD_CALLEE_STORE_FILENAME),
            &sw_raw,
        )
        .unwrap();
        let sw_pin = blake3::hash(sw_raw.as_bytes()).to_hex().to_string();
        assert_eq!(
            PinnedStoreWorldCalleeStore::load_pinned(&sw_dir, &sw_pin)
                .expect_err("PinnedStoreWorldCalleeStore duplicate key must fail closed")
                .code,
            "E_PCC_DUPLICATE_JSON_KEY"
        );

        // 3. PinnedBuiltinStoreWorldManifest::load_pinned -> E_PCC_DUPLICATE_JSON_KEY
        let (p_b, pin_b) = write_and_pin(
            "dup_builtin.json",
            &format!(
                r#"{{"schema":"{PCC_BUILTIN_SW_MANIFEST_SCHEMA}","entries":[{{"export_blake3":null,"export_blake3":"{exp}"}}]}}"#
            ),
        );
        assert_eq!(
            PinnedBuiltinStoreWorldManifest::load_pinned(&p_b, &pin_b)
                .expect_err("PinnedBuiltinStoreWorldManifest duplicate key must fail closed")
                .code,
            "E_PCC_DUPLICATE_JSON_KEY"
        );

        // 4. PinnedMemProofManifest::load_pinned -> E_PCC_DUPLICATE_JSON_KEY
        let (p_m, pin_m) = write_and_pin(
            "dup_mem.json",
            &format!(
                r#"{{"schema":"{PCC_MEM_MANIFEST_SCHEMA}","entries":[{{"export_blake3":null,"export_blake3":"{exp}"}}]}}"#
            ),
        );
        assert_eq!(
            PinnedMemProofManifest::load_pinned(&p_m, &pin_m)
                .expect_err("PinnedMemProofManifest duplicate key must fail closed")
                .code,
            "E_PCC_DUPLICATE_JSON_KEY"
        );

        // 5. PinnedScalarElfProofManifest::load_pinned -> E_PCC_DUPLICATE_JSON_KEY
        let (p_s, pin_s) = write_and_pin(
            "dup_scalar.json",
            &format!(
                r#"{{"schema":"{PCC_SCALAR_ELF_MANIFEST_SCHEMA}","entries":[{{"fn_name":"a","fn_name":"b"}}]}}"#
            ),
        );
        assert_eq!(
            PinnedScalarElfProofManifest::load_pinned(&p_s, &pin_s)
                .expect_err("PinnedScalarElfProofManifest duplicate key must fail closed")
                .code,
            "E_PCC_DUPLICATE_JSON_KEY"
        );

        // 6. PinnedLeafProvenanceManifest::load_pinned -> E_PCC_DUPLICATE_JSON_KEY
        let (p_l, pin_l) = write_and_pin(
            "dup_leaf.json",
            &format!(
                r#"{{"schema":"{PCC_LEAF_MANIFEST_SCHEMA}","entries":[{{"export_blake3":null,"export_blake3":"{exp}"}}]}}"#
            ),
        );
        assert_eq!(
            PinnedLeafProvenanceManifest::load_pinned(&p_l, &pin_l)
                .expect_err("PinnedLeafProvenanceManifest duplicate key must fail closed")
                .code,
            "E_PCC_DUPLICATE_JSON_KEY"
        );

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn r37_p1_1_p1_2_p1_3_report_enforces_combined_extents_nested_loop_and_ret_slot_boundaries() {
        let dir = std::env::temp_dir().join(format!(
            "noble-pcc-r37-p1-all-report-{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();

        let fn_bytes = vec![0x48u8, 0x89, 0xf8, 0xc3, 0x90, 0x90, 0x90, 0x90];
        let mut elf = make_standard_exec_elf(&fn_bytes);
        elf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
        let lv = parse_elf64_loader_view(&elf).expect("parse loader view");
        let fake_stmt = blake3::hash(b"r37-p1-fake-stmt").to_hex().to_string();

        let load_single_entry = |tag: &str, entry: PinnedMemProofEntry| {
            let file = PinnedMemProofManifestFile {
                schema: PCC_MEM_MANIFEST_SCHEMA.to_string(),
                entries: vec![entry],
            };
            let path = dir.join(format!("{tag}.json"));
            let raw = serde_json::to_string_pretty(&file).unwrap();
            fs::write(&path, &raw).unwrap();
            let pin = blake3::hash(raw.as_bytes()).to_hex().to_string();
            PinnedMemProofManifest::load_pinned(&path, &pin)
        };

        // 1. R36-P1-1: Mixed dynamic + huge static constant access, high-bit hex literal on
        //    BufWord64, and slice-view large constant base displacement MUST all fail closed
        //    `E_PCC_MEM_VACUOUS_ENTRY_FRAME` at manifest load!
        for (tag, fn_name, ssa) in [
            (
                "mixed_huge",
                "r37_rep_mixed_huge",
                "fn r37_rep_mixed_huge(buf %b, %idx: i64) -> i64 {\n  %a = buf.load %b, %idx\n  %c = buf.load %b, 0x2000000000000000\n  %r = i64.add %a, %c\n  ret %r\n}\n",
            ),
            (
                "hi_bit_w64",
                "r37_rep_hi_w64",
                "fn r37_rep_hi_w64(buf %b) -> i64 {\n  %a = buf.load %b, 0x8000000000000000\n  ret %a\n}\n",
            ),
            (
                "slice_base_over",
                "r37_rep_slice_over",
                "fn r37_rep_slice_over(buf.u8 %b, %idx: i64) -> i64 {\n  %s = slice.view.u8 %b, 0xfffffffffffffff8, 16\n  %a = slice.load.u8 %s, %idx\n  ret %a\n}\n",
            ),
        ] {
            let err = load_single_entry(
                tag,
                PinnedMemProofEntry {
                    fn_name: fn_name.to_string(),
                    ssa_source: ssa.to_string(),
                    proof_mode: ProofMode::Bounded,
                    fuel: 64,
                    text_blake3: hash_pcc_text_bytes(&fn_bytes),
                    stmt_blake3: fake_stmt.clone(),
                    semantics_blake3: PINNED_BOUNDED_MEM_SEMANTICS_BLAKE3.to_string(),
                    independent_kernel_verified: false,
                    export_blake3: None,
                },
            )
            .expect_err("R36-P1-1 overflowing extent MUST fail closed at manifest load");
            assert_eq!(
                err.code, "E_PCC_MEM_VACUOUS_ENTRY_FRAME",
                "unexpected error for {tag}: {err:?}"
            );
        }

        // 2. R36-P1-2: Nested source loops in ALL unbounded modes MUST fail closed with
        //    `E_PCC_MEM_NESTED_LOOP_UNSUPPORTED` at `PinnedMemProofManifest::load_pinned`!
        let nested_ssa = r#"
fn r37_rep_nested(buf.u8 %input, buf %out_stats, %n: i64) -> i64 {
  %sum = iterate %n (%i, %acc = 0) {
    %b = buf.load.u8 %input, %i
    %in_s = iterate 2 (%j, %a = %acc) {
      buf.store %out_stats, 0, %a
      %nxt = i64.add %a, %b
      yield %nxt
    }
    yield %in_s
  }
  ret %sum
}
"#;
        for (idx, mode) in [
            ProofMode::Unbounded,
            ProofMode::Avx2Unbounded,
            ProofMode::Avx512Unbounded,
            ProofMode::RespIndexAvx512,
        ]
        .into_iter()
        .enumerate()
        {
            let err = load_single_entry(
                &format!("nested_{idx}"),
                PinnedMemProofEntry {
                    fn_name: "r37_rep_nested".to_string(),
                    ssa_source: nested_ssa.to_string(),
                    proof_mode: mode,
                    fuel: 0,
                    text_blake3: hash_pcc_text_bytes(&fn_bytes),
                    stmt_blake3: fake_stmt.clone(),
                    semantics_blake3: ANCHORED_SOURCE_CLOSURE.unwrap().to_string(),
                    independent_kernel_verified: false,
                    export_blake3: None,
                },
            )
            .expect_err("nested loop in unbounded mode MUST fail closed at manifest load");
            assert_eq!(err.code, "E_PCC_MEM_NESTED_LOOP_UNSUPPORTED");
        }

        // 3. R36-P1-3 exact-boundary regression pair:
        //    (a) Two WRITABLE BufWord64 buffers of 2^63 bytes each (sum = 2^64, leaving 0 bytes
        //        for `(init.rsp0, 8#64)`) MUST fail closed `E_PCC_MEM_VACUOUS_ENTRY_FRAME`!
        let idx_exact = (1u64 << 60) - 1;
        let idx_exact_minus_one = (1u64 << 60) - 2;
        let two_wr_full_ssa = format!(
            "fn r37_rep_two_wr_full(buf %a, buf %b) -> i64 {{\n  buf.store %a, {idx_exact}, 1\n  buf.store %b, {idx_exact}, 2\n  ret 0\n}}\n"
        );
        let err_wr_full = load_single_entry(
            "two_wr_full",
            PinnedMemProofEntry {
                fn_name: "r37_rep_two_wr_full".to_string(),
                ssa_source: two_wr_full_ssa,
                proof_mode: ProofMode::Bounded,
                fuel: 64,
                text_blake3: hash_pcc_text_bytes(&fn_bytes),
                stmt_blake3: fake_stmt.clone(),
                semantics_blake3: PINNED_BOUNDED_MEM_SEMANTICS_BLAKE3.to_string(),
                independent_kernel_verified: false,
                export_blake3: None,
            },
        )
        .expect_err("two writable 2^63 buffers MUST fail closed (no room for rsp0 return slot)");
        assert_eq!(err_wr_full.code, "E_PCC_MEM_VACUOUS_ENTRY_FRAME");

        //    (b) Two WRITABLE BufWord64 buffers of 2^63 and 2^63 - 8 bytes (sum = 2^64 - 8,
        //        leaving exact 8 bytes for `rsp0 = 0xffff_ffff_ffff_fff8#64`) AND
        //    (c) Two READ-ONLY BufWord64 buffers of 2^63 bytes each (no writable buffers!)
        //        MUST BOTH load AND authenticate cleanly through report ingestion!
        let two_wr_abi_ssa = format!(
            "fn r37_rep_two_wr_abi(buf %a, buf %b) -> i64 {{\n  buf.store %a, {idx_exact}, 1\n  buf.store %b, {idx_exact_minus_one}, 2\n  ret 0\n}}\n"
        );
        let two_ro_full_ssa = format!(
            "fn r37_rep_two_ro_full(buf %a, buf %b) -> i64 {{\n  %x = buf.load %a, {idx_exact}\n  %y = buf.load %b, {idx_exact}\n  %r = i64.add %x, %y\n  ret %r\n}}\n"
        );
        for (tag, fn_name, ssa, wr_params) in [
            (
                "two_wr_abi",
                "r37_rep_two_wr_abi",
                two_wr_abi_ssa,
                vec!["%a".to_string(), "%b".to_string()],
            ),
            (
                "two_ro_full",
                "r37_rep_two_ro_full",
                two_ro_full_ssa,
                Vec::new(),
            ),
        ] {
            let (entry, ssa_b3, stmt_b3) = build_test_pinned_mem_entry(TestMemEntrySpec {
                fn_name,
                ssa_source: &ssa,
                proof_mode: ProofMode::Bounded,
                bytes: &fn_bytes,
                bounded_lengths: &[],
                max_unroll: 0,
                fuel: 64,
                semantics_blake3: PINNED_BOUNDED_MEM_SEMANTICS_BLAKE3,
                independent_kernel_verified: false,
                export_blake3: None,
            });
            let (mdir, manifest) = pin_test_mem_manifest(&format!("r37_{tag}"), vec![entry]);
            let auth = PinnedLayoutAuthority::builtins_only().with_mem_manifest(Some(manifest));
            let receipt = VerifyMemPccReceipt {
                status: "verified".to_string(),
                verified: true,
                schema: PCC_MEM_PROOF_SCHEMA.to_string(),
                trust_model: "lean4.35-pinned".to_string(),
                proof_mode: ProofMode::Bounded,
                proof_scope: ProofScope::LoopFree,
                max_admissible_len_str: None,
                error_code: None,
                error: None,
                fn_name: fn_name.to_string(),
                elf_path: "test.elf".to_string(),
                text_section: ".text".to_string(),
                text_file_offset: 0x1000,
                text_size_bytes: fn_bytes.len(),
                text_bytes_hex: bytes_to_hex(&fn_bytes),
                verified_text_bytes_hex: bytes_to_hex(&fn_bytes),
                text_blake3: hash_pcc_text_bytes(&fn_bytes),
                ssa_blake3: ssa_b3,
                semantics_blake3: PINNED_BOUNDED_MEM_SEMANTICS_BLAKE3.to_string(),
                proof_cache_key: "r37-cache-key".to_string(),
                assurance_tier: "Tier A".to_string(),
                bounded_lengths: Vec::new(),
                max_unroll: 0,
                fuel: 64,
                symbolic_step_bound: None,
                writable_buf_params: wr_params,
                frame_condition_proved: true,
                requires_avx2_popcnt: false,
                requires_avx512bw: false,
                lean_version: "4.35.0".to_string(),
                lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
                libleanshared_sha256: String::new(),
                libinit_shared_sha256: String::new(),
                nix_store_anchored: true,
                source_closure_anchored: true,
                olean_manifest_pinned: true,
                olean_module_blake3: std::collections::BTreeMap::new(),
                lean_ms: 1,
                axioms: vec!["propext".to_string()],
                standard_axioms_count: 1,
                consumer_native_axioms_count: 0,
                library_native_axioms_count: 0,
                total_axioms_count: 1,
                audit_nonce: "0123456789abcdef0123456789abcdef".to_string(),
                stmt_blake3: stmt_b3,
                olean_cache_mode: "authenticated".to_string(),
                independent_kernel_recheck: None,
                tcb_disclosure: crate::pcc_elf::build_mem_tcb_disclosure(
                    "Lean 4.35.0",
                    PINNED_LEAN_435_BINARY_SHA256,
                    "",
                    "",
                    true,
                    true,
                    true,
                    false,
                    false,
                    false,
                    false,
                    false,
                ),
            };
            let rec = extract_verified_record_from_receipt_json_with_authority(
                &elf,
                &lv,
                &serde_json::to_string(&receipt).unwrap(),
                false,
                StoreWorldCoveragePolicy::StrictMatchElf,
                &auth,
            )
            .expect("realizable boundary MUST authenticate cleanly through report ingestion");
            assert_eq!(rec.fn_name, fn_name);
            let _ = fs::remove_dir_all(&mdir);
        }

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn r37_p2_4_loop_free_mem_receipt_with_non_empty_bounded_lengths_fails_closed() {
        let mut exec = vec![0x90u8; 64];
        let fn_bytes = [0x48u8, 0x89, 0xF8, 0x48, 0x01, 0xF0, 0xC3, 0x90];
        exec[16..24].copy_from_slice(&fn_bytes);
        let mut elf = make_standard_exec_elf(&exec);
        elf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
        let lv = parse_elf64_loader_view(&elf).expect("loader view");
        let lf_src = test_mem_ssa_loop_free("r37_p2_4_lf");
        let parsed_lf =
            crate::pcc_mem::parse_pcc_mem_ssa_function(&lf_src, "r37_p2_4_lf").unwrap();

        // 1. Direct `recompute_mem_stmt_blake3` MUST reject non-empty bounded_lengths on loop-free AST
        //    (never strip them via `compute_effective_bounded_lengths`!).
        let err_recompute = crate::pcc_mem::recompute_mem_stmt_blake3(
            ProofMode::Bounded,
            &fn_bytes,
            &parsed_lf,
            &[0, 1],
            4,
            64,
        )
        .expect_err("loop-free recompute_mem_stmt_blake3 with non-empty bounded_lengths MUST fail");
        assert_eq!(err_recompute.code, "E_PCC_MEM_BOUNDED_LENGTHS_INVALID");

        // 2. Offline report verification of a contradictory loop-free receipt carrying
        //    `proof_scope: LoopFree` + `bounded_lengths: [0, 1]` MUST fail closed with
        //    `E_PCC_MEM_BOUNDED_LENGTHS_INVALID` (even with a valid pinned loop-free manifest!).
        let (entry_lf, ssa_lf, stmt_lf) = build_test_pinned_mem_entry(TestMemEntrySpec {
            fn_name: "r37_p2_4_lf",
            ssa_source: &lf_src,
            proof_mode: ProofMode::Bounded,
            bytes: &fn_bytes,
            bounded_lengths: &[],
            max_unroll: 1,
            fuel: 64,
            semantics_blake3: PINNED_BOUNDED_MEM_SEMANTICS_BLAKE3,
            independent_kernel_verified: false,
            export_blake3: None,
        });
        let (mem_dir, pinned_manifest) =
            pin_test_mem_manifest("r37_p2_4_mem", vec![entry_lf]);
        let authority =
            PinnedLayoutAuthority::builtins_only().with_mem_manifest(Some(pinned_manifest));

        let contradictory_receipt = VerifyMemPccReceipt {
            status: "verified".to_string(),
            verified: true,
            schema: PCC_MEM_PROOF_SCHEMA.to_string(),
            proof_mode: ProofMode::Bounded,
            proof_scope: ProofScope::LoopFree,
            max_admissible_len_str: None,
            error_code: None,
            error: None,
            fn_name: "r37_p2_4_lf".to_string(),
            elf_path: "test.elf".to_string(),
            text_section: ".text".to_string(),
            text_file_offset: 0x1010,
            text_size_bytes: fn_bytes.len(),
            text_bytes_hex: bytes_to_hex(&fn_bytes),
            verified_text_bytes_hex: bytes_to_hex(&fn_bytes),
            text_blake3: hash_pcc_text_bytes(&fn_bytes),
            ssa_blake3: ssa_lf,
            semantics_blake3: PINNED_BOUNDED_MEM_SEMANTICS_BLAKE3.to_string(),
            proof_cache_key: blake3::hash(b"r37:p2_4:cache").to_hex().to_string(),
            assurance_tier: "Tier A".to_string(),
            bounded_lengths: vec![0, 1],
            max_unroll: 1,
            fuel: 64,
            symbolic_step_bound: None,
            writable_buf_params: Vec::new(),
            frame_condition_proved: true,
            requires_avx2_popcnt: false,
            requires_avx512bw: false,
            lean_version: "Lean 4.35.0".to_string(),
            lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
            libleanshared_sha256: String::new(),
            libinit_shared_sha256: String::new(),
            nix_store_anchored: true,
            source_closure_anchored: true,
            olean_manifest_pinned: true,
            olean_module_blake3: std::collections::BTreeMap::new(),
            lean_ms: 10,
            axioms: vec!["propext".to_string()],
            standard_axioms_count: 1,
            consumer_native_axioms_count: 0,
            library_native_axioms_count: 0,
            total_axioms_count: 1,
            audit_nonce: "0123456789abcdef0123456789abcdef".to_string(),
            stmt_blake3: stmt_lf,
            olean_cache_mode: "authenticated".to_string(),
            independent_kernel_recheck: None,
            tcb_disclosure: crate::pcc_elf::build_mem_tcb_disclosure(
                "Lean 4.35.0",
                PINNED_LEAN_435_BINARY_SHA256,
                "",
                "",
                true,
                true,
                true,
                false,
                false,
                false,
                false,
                false,
            ),
            trust_model: "lean4.35-pinned".to_string(),
        };
        let err = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            &serde_json::to_string(&contradictory_receipt).unwrap(),
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect_err("loop-free receipt with non-empty bounded_lengths MUST fail closed");
        assert_eq!(err.code, "E_PCC_MEM_BOUNDED_LENGTHS_INVALID");
        let _ = fs::remove_dir_all(&mem_dir);
    }

    #[test]
    fn r38_p2_3_unbounded_mem_receipt_with_non_empty_bounded_lengths_fails_closed() {
        let mut exec = vec![0x90u8; 64];
        let fn_bytes = [0x48u8, 0x89, 0xF8, 0x48, 0x01, 0xF0, 0xC3, 0x90];
        exec[16..24].copy_from_slice(&fn_bytes);
        let mut elf = make_standard_exec_elf(&exec);
        elf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
        let lv = parse_elf64_loader_view(&elf).expect("loader view");
        let loop_src = test_mem_ssa_looping("r38_p2_3_unb");

        let unb_sem = ANCHORED_SOURCE_CLOSURE.expect("anchored unbounded source closure");
        let (entry_unb, ssa_unb, stmt_unb) = build_test_pinned_mem_entry(TestMemEntrySpec {
            fn_name: "r38_p2_3_unb",
            ssa_source: &loop_src,
            proof_mode: ProofMode::Unbounded,
            bytes: &fn_bytes,
            bounded_lengths: &[],
            max_unroll: 0,
            fuel: 0,
            semantics_blake3: unb_sem,
            independent_kernel_verified: false,
            export_blake3: None,
        });
        let (mem_dir, pinned_manifest) =
            pin_test_mem_manifest("r38_p2_3_unb_mem", vec![entry_unb]);
        let authority =
            PinnedLayoutAuthority::builtins_only().with_mem_manifest(Some(pinned_manifest));

        let contradictory_unb_receipt = VerifyMemPccReceipt {
            status: "verified".to_string(),
            verified: true,
            schema: PCC_MEM_PROOF_SCHEMA_V3.to_string(),
            proof_mode: ProofMode::Unbounded,
            proof_scope: ProofScope::default_unbounded(),
            max_admissible_len_str: Some(DEFAULT_UNBOUNDED_MAX_ADMISSIBLE_LEN.to_string()),
            error_code: None,
            error: None,
            fn_name: "r38_p2_3_unb".to_string(),
            elf_path: "test.elf".to_string(),
            text_section: ".text".to_string(),
            text_file_offset: 0x1010,
            text_size_bytes: fn_bytes.len(),
            text_bytes_hex: bytes_to_hex(&fn_bytes),
            verified_text_bytes_hex: bytes_to_hex(&fn_bytes),
            text_blake3: hash_pcc_text_bytes(&fn_bytes),
            ssa_blake3: ssa_unb,
            semantics_blake3: unb_sem.to_string(),
            proof_cache_key: blake3::hash(b"r38:p2_3:unb:cache").to_hex().to_string(),
            assurance_tier: "Tier A".to_string(),
            bounded_lengths: vec![0, 1],
            max_unroll: 0,
            fuel: 0,
            symbolic_step_bound: ProofMode::Unbounded
                .proved_symbolic_step_bound()
                .map(str::to_string),
            writable_buf_params: vec!["%out_stats".to_string()],
            frame_condition_proved: true,
            requires_avx2_popcnt: false,
            requires_avx512bw: false,
            lean_version: "Lean 4.35.0".to_string(),
            lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
            libleanshared_sha256: String::new(),
            libinit_shared_sha256: String::new(),
            nix_store_anchored: true,
            source_closure_anchored: true,
            olean_manifest_pinned: true,
            olean_module_blake3: std::collections::BTreeMap::new(),
            lean_ms: 10,
            axioms: vec!["propext".to_string()],
            standard_axioms_count: 1,
            consumer_native_axioms_count: 0,
            library_native_axioms_count: 0,
            total_axioms_count: 1,
            audit_nonce: "0123456789abcdef0123456789abcdef".to_string(),
            stmt_blake3: stmt_unb,
            olean_cache_mode: "authenticated".to_string(),
            independent_kernel_recheck: None,
            tcb_disclosure: crate::pcc_elf::build_mem_tcb_disclosure(
                "Lean 4.35.0",
                PINNED_LEAN_435_BINARY_SHA256,
                "",
                "",
                true,
                true,
                true,
                false,
                false,
                false,
                false,
                false,
            ),
            trust_model: "lean4.35-pinned".to_string(),
        };
        let err = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            &serde_json::to_string(&contradictory_unb_receipt).unwrap(),
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect_err("unbounded receipt with non-empty bounded_lengths MUST fail closed");
        assert_eq!(err.code, "E_PCC_MEM_BOUNDED_LENGTHS_INVALID");
        let _ = fs::remove_dir_all(&mem_dir);
    }

    #[test]
    fn r40_p2_6_unbounded_mem_receipt_with_nonzero_max_unroll_fails_closed() {
        let mut exec = vec![0x90u8; 64];
        let fn_bytes = [0x48u8, 0x89, 0xF8, 0x48, 0x01, 0xF0, 0xC3, 0x90];
        exec[16..24].copy_from_slice(&fn_bytes);
        let mut elf = make_standard_exec_elf(&exec);
        elf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
        let lv = parse_elf64_loader_view(&elf).expect("loader view");
        let loop_src = test_mem_ssa_looping("r40_p2_6_unb");

        let unb_sem = ANCHORED_SOURCE_CLOSURE.expect("anchored unbounded source closure");
        let (entry_unb, ssa_unb, stmt_unb) = build_test_pinned_mem_entry(TestMemEntrySpec {
            fn_name: "r40_p2_6_unb",
            ssa_source: &loop_src,
            proof_mode: ProofMode::Unbounded,
            bytes: &fn_bytes,
            bounded_lengths: &[],
            max_unroll: 0,
            fuel: 0,
            semantics_blake3: unb_sem,
            independent_kernel_verified: false,
            export_blake3: None,
        });
        let (mem_dir, pinned_manifest) =
            pin_test_mem_manifest("r40_p2_6_unb_mem", vec![entry_unb]);
        let authority =
            PinnedLayoutAuthority::builtins_only().with_mem_manifest(Some(pinned_manifest));

        let nonzero_unroll_receipt = VerifyMemPccReceipt {
            status: "verified".to_string(),
            verified: true,
            schema: PCC_MEM_PROOF_SCHEMA_V3.to_string(),
            proof_mode: ProofMode::Unbounded,
            proof_scope: ProofScope::default_unbounded(),
            max_admissible_len_str: Some(DEFAULT_UNBOUNDED_MAX_ADMISSIBLE_LEN.to_string()),
            error_code: None,
            error: None,
            fn_name: "r40_p2_6_unb".to_string(),
            elf_path: "test.elf".to_string(),
            text_section: ".text".to_string(),
            text_file_offset: 0x1010,
            text_size_bytes: fn_bytes.len(),
            text_bytes_hex: bytes_to_hex(&fn_bytes),
            verified_text_bytes_hex: bytes_to_hex(&fn_bytes),
            text_blake3: hash_pcc_text_bytes(&fn_bytes),
            ssa_blake3: ssa_unb,
            semantics_blake3: unb_sem.to_string(),
            proof_cache_key: blake3::hash(b"r40:p2_6:unb:cache").to_hex().to_string(),
            assurance_tier: "Tier A".to_string(),
            bounded_lengths: Vec::new(),
            max_unroll: 4,
            fuel: 0,
            symbolic_step_bound: ProofMode::Unbounded
                .proved_symbolic_step_bound()
                .map(str::to_string),
            writable_buf_params: vec!["%out_stats".to_string()],
            frame_condition_proved: true,
            requires_avx2_popcnt: false,
            requires_avx512bw: false,
            lean_version: "Lean 4.35.0".to_string(),
            lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
            libleanshared_sha256: String::new(),
            libinit_shared_sha256: String::new(),
            nix_store_anchored: true,
            source_closure_anchored: true,
            olean_manifest_pinned: true,
            olean_module_blake3: std::collections::BTreeMap::new(),
            lean_ms: 10,
            axioms: vec!["propext".to_string()],
            standard_axioms_count: 1,
            consumer_native_axioms_count: 0,
            library_native_axioms_count: 0,
            total_axioms_count: 1,
            audit_nonce: "0123456789abcdef0123456789abcdef".to_string(),
            stmt_blake3: stmt_unb,
            olean_cache_mode: "authenticated".to_string(),
            independent_kernel_recheck: None,
            tcb_disclosure: crate::pcc_elf::build_mem_tcb_disclosure(
                "Lean 4.35.0",
                PINNED_LEAN_435_BINARY_SHA256,
                "",
                "",
                true,
                true,
                true,
                false,
                false,
                false,
                false,
                false,
            ),
            trust_model: "lean4.35-pinned".to_string(),
        };
        let err = extract_verified_record_from_receipt_json_with_authority(
            &elf,
            &lv,
            &serde_json::to_string(&nonzero_unroll_receipt).unwrap(),
            false,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect_err("unbounded receipt with max_unroll = 4 MUST fail closed");
        assert_eq!(err.code, "E_PCC_MEM_BOUNDED_LENGTHS_INVALID");
        let _ = fs::remove_dir_all(&mem_dir);
    }

    #[test]
    fn r45_p2_3_memory_report_rejects_contradictory_isa_disclosure() {
        let mut exec = vec![0x90u8; 64];
        let fn_bytes = [0x48u8, 0x89, 0xF8, 0x48, 0x01, 0xF0, 0xC3, 0x90];
        exec[16..24].copy_from_slice(&fn_bytes);
        let mut elf = make_standard_exec_elf(&exec);
        elf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
        let lv = parse_elf64_loader_view(&elf).expect("loader view");
        let loop_src = test_mem_ssa_looping("r45_p2_3_isa");

        struct IsaCase<'a> {
            mode: ProofMode,
            sem_b3: &'a str,
            scope: ProofScope,
            bounded_lengths: Vec<u64>,
            max_unroll: usize,
            fuel: usize,
        }

        let cases = [
            IsaCase {
                mode: ProofMode::Bounded,
                sem_b3: PINNED_BOUNDED_MEM_SEMANTICS_BLAKE3,
                scope: ProofScope::Bounded {
                    lengths: vec![0, 1, 2],
                },
                bounded_lengths: vec![0, 1, 2],
                max_unroll: 4,
                fuel: 256,
            },
            IsaCase {
                mode: ProofMode::Unbounded,
                sem_b3: ANCHORED_SOURCE_CLOSURE.expect("anchored unbounded source closure"),
                scope: ProofScope::default_unbounded(),
                bounded_lengths: Vec::new(),
                max_unroll: 0,
                fuel: 0,
            },
            IsaCase {
                mode: ProofMode::Avx2Unbounded,
                sem_b3: ANCHORED_AVX2_SOURCE_CLOSURE.expect("anchored avx2 source closure"),
                scope: ProofScope::default_unbounded(),
                bounded_lengths: Vec::new(),
                max_unroll: 0,
                fuel: 0,
            },
            IsaCase {
                mode: ProofMode::Avx512Unbounded,
                sem_b3: ANCHORED_AVX512_SOURCE_CLOSURE.expect("anchored avx512 source closure"),
                scope: ProofScope::default_unbounded(),
                bounded_lengths: Vec::new(),
                max_unroll: 0,
                fuel: 0,
            },
            IsaCase {
                mode: ProofMode::RespIndexAvx512,
                sem_b3: PINNED_RESP_INDEX_AVX512_SEMANTICS_BLAKE3,
                scope: ProofScope::default_unbounded(),
                bounded_lengths: Vec::new(),
                max_unroll: 0,
                fuel: 0,
            },
        ];

        for IsaCase {
            mode,
            sem_b3,
            scope,
            bounded_lengths,
            max_unroll,
            fuel,
        } in cases
        {
            let (entry, ssa_b3, stmt_b3) = build_test_pinned_mem_entry(TestMemEntrySpec {
                fn_name: "r45_p2_3_isa",
                ssa_source: &loop_src,
                proof_mode: mode,
                bytes: &fn_bytes,
                bounded_lengths: &bounded_lengths,
                max_unroll,
                fuel,
                semantics_blake3: sem_b3,
                independent_kernel_verified: false,
                export_blake3: None,
            });
            let (mem_dir, pinned_manifest) =
                pin_test_mem_manifest(&format!("r45_p2_3_{}", mode.as_str()), vec![entry]);
            let authority =
                PinnedLayoutAuthority::builtins_only().with_mem_manifest(Some(pinned_manifest));

            let mk_receipt = |requires_avx2_popcnt: bool, requires_avx512bw: bool| {
                VerifyMemPccReceipt {
                    status: "verified".to_string(),
                    verified: true,
                    schema: if mode.is_unbounded() {
                        PCC_MEM_PROOF_SCHEMA_V3.to_string()
                    } else {
                        PCC_MEM_PROOF_SCHEMA.to_string()
                    },
                    proof_mode: mode,
                    proof_scope: scope.clone(),
                    max_admissible_len_str: mode
                        .is_unbounded()
                        .then(|| DEFAULT_UNBOUNDED_MAX_ADMISSIBLE_LEN.to_string()),
                    error_code: None,
                    error: None,
                    fn_name: "r45_p2_3_isa".to_string(),
                    elf_path: "test.elf".to_string(),
                    text_section: ".text".to_string(),
                    text_file_offset: 0x1010,
                    text_size_bytes: fn_bytes.len(),
                    text_bytes_hex: bytes_to_hex(&fn_bytes),
                    verified_text_bytes_hex: bytes_to_hex(&fn_bytes),
                    text_blake3: hash_pcc_text_bytes(&fn_bytes),
                    ssa_blake3: ssa_b3.clone(),
                    semantics_blake3: sem_b3.to_string(),
                    proof_cache_key: blake3::hash(b"r45:p2_3:cache").to_hex().to_string(),
                    assurance_tier: "Tier A".to_string(),
                    bounded_lengths: bounded_lengths.clone(),
                    max_unroll,
                    fuel,
                    symbolic_step_bound: mode.proved_symbolic_step_bound().map(str::to_string),
                    writable_buf_params: vec!["%out_stats".to_string()],
                    frame_condition_proved: true,
                    requires_avx2_popcnt,
                    requires_avx512bw,
                    lean_version: "Lean 4.35.0".to_string(),
                    lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
                    libleanshared_sha256: String::new(),
                    libinit_shared_sha256: String::new(),
                    nix_store_anchored: true,
                    source_closure_anchored: true,
                    olean_manifest_pinned: true,
                    olean_module_blake3: std::collections::BTreeMap::new(),
                    lean_ms: 10,
                    axioms: vec!["propext".to_string()],
                    standard_axioms_count: 1,
                    consumer_native_axioms_count: 0,
                    library_native_axioms_count: 0,
                    total_axioms_count: 1,
                    audit_nonce: "0123456789abcdef0123456789abcdef".to_string(),
                    stmt_blake3: stmt_b3.clone(),
                    olean_cache_mode: "authenticated".to_string(),
                    independent_kernel_recheck: None,
                    tcb_disclosure: crate::pcc_elf::build_mem_tcb_disclosure(
                        "Lean 4.35.0",
                        PINNED_LEAN_435_BINARY_SHA256,
                        "",
                        "",
                        true,
                        true,
                        true,
                        false,
                        mode.is_unbounded(),
                        mode == ProofMode::Avx2Unbounded,
                        mode.requires_avx512bw(),
                        false,
                    ),
                    trust_model: "lean4.35-pinned".to_string(),
                }
            };

            let expected_avx2 = mode.requires_avx2_popcnt();
            let expected_avx512 = mode.requires_avx512bw();

            // Positive control: consistent ISA disclosure ingests cleanly.
            let valid = mk_receipt(expected_avx2, expected_avx512);
            extract_verified_record_from_receipt_json_with_authority(
                &elf,
                &lv,
                &serde_json::to_string(&valid).unwrap(),
                false,
                StoreWorldCoveragePolicy::StrictMatchElf,
                &authority,
            )
            .unwrap_or_else(|e| {
                panic!(
                    "consistent memory receipt for `{}` must ingest cleanly, got: {e}",
                    mode.as_str()
                )
            });

            // Negative controls: flipping either or both ISA booleans MUST fail closed with
            // `E_PCC_REPORT_ISA_MISMATCH`!
            for (bad_avx2, bad_avx512, label) in [
                (!expected_avx2, expected_avx512, "flipped requires_avx2_popcnt"),
                (expected_avx2, !expected_avx512, "flipped requires_avx512bw"),
                (!expected_avx2, !expected_avx512, "flipped both ISA booleans"),
            ] {
                let bad = mk_receipt(bad_avx2, bad_avx512);
                let err = extract_verified_record_from_receipt_json_with_authority(
                    &elf,
                    &lv,
                    &serde_json::to_string(&bad).unwrap(),
                    false,
                    StoreWorldCoveragePolicy::StrictMatchElf,
                    &authority,
                )
                .expect_err(&format!(
                    "contradictory ISA disclosure ({label}) for `{}` MUST fail closed",
                    mode.as_str()
                ));
                assert_eq!(
                    err.code,
                    "E_PCC_REPORT_ISA_MISMATCH",
                    "unexpected error for `{}` ({label}): {err}",
                    mode.as_str()
                );
            }

            let _ = fs::remove_dir_all(&mem_dir);
        }
    }

    fn build_synthetic_static_pvh_elf(
        p_flags: u32,
        p_filesz: u64,
        p_memsz: u64,
        code: &[u8],
    ) -> Vec<u8> {
        let total_len = 0x2000usize;
        let mut buf = vec![0u8; total_len];
        buf[0..4].copy_from_slice(&ELF_MAGIC);
        buf[4] = ELFCLASS64;
        buf[5] = ELFDATA2LSB;
        buf[6] = EV_CURRENT;
        buf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
        buf[18..20].copy_from_slice(&EM_X86_64.to_le_bytes());
        buf[20..24].copy_from_slice(&(EV_CURRENT as u32).to_le_bytes());
        buf[24..32].copy_from_slice(&0x10_0000u64.to_le_bytes());
        buf[32..40].copy_from_slice(&(ELF64_EHDR_SIZE as u64).to_le_bytes());
        buf[52..54].copy_from_slice(&(ELF64_EHDR_SIZE as u16).to_le_bytes());
        buf[54..56].copy_from_slice(&(ELF64_PHDR_SIZE as u16).to_le_bytes());
        buf[56..58].copy_from_slice(&1u16.to_le_bytes());

        let off = ELF64_EHDR_SIZE;
        buf[off..off + 4].copy_from_slice(&PT_LOAD.to_le_bytes());
        buf[off + 4..off + 8].copy_from_slice(&p_flags.to_le_bytes());
        buf[off + 8..off + 16].copy_from_slice(&0x1000u64.to_le_bytes());
        buf[off + 16..off + 24].copy_from_slice(&0x10_0000u64.to_le_bytes());
        buf[off + 24..off + 32].copy_from_slice(&0x10_0000u64.to_le_bytes());
        buf[off + 32..off + 40].copy_from_slice(&p_filesz.to_le_bytes());
        buf[off + 40..off + 48].copy_from_slice(&p_memsz.to_le_bytes());
        buf[off + 48..off + 56].copy_from_slice(&0x1000u64.to_le_bytes());

        buf[0x1000..0x1000 + code.len()].copy_from_slice(code);
        buf
    }

    #[test]
    fn p3_verify_static_pvh_entry_succeeds_and_fails_closed_on_tamper_bss_wx() {
        use crate::loader_image::{
            E_LOADER_NON_FILE_BACKED_RX, E_LOADER_PT_LOAD_GEOMETRY,
        };
        use noble_pcc_core::elf64_loader::PF_R;

        let dir = std::env::temp_dir().join(format!(
            "noble-p3-static-pvh-entry-{}",
            std::process::id()
        ));
        let _ = fs::create_dir_all(&dir);

        let code = [0x48u8, 0x31, 0xC0, 0xC3];
        let expected_b3 = blake3::hash(&code).to_hex().to_string();

        // 1. Valid static PVH ELF64 succeeds with exact range_blake3.
        let valid_path = dir.join("valid.elf");
        let valid_elf = build_synthetic_static_pvh_elf(PF_R | PF_X, 0x40, 0x40, &code);
        fs::write(&valid_path, &valid_elf).unwrap();

        let report = run_verify_static_pvh_entry(&VerifyStaticPvhEntryArgs {
            elf_path: valid_path.clone(),
            vaddr: 0x10_0000,
            len: 4,
            expected_blake3: Some(expected_b3.clone()),
            generation: 7,
        })
        .expect("valid static PVH entry must verify");
        assert_eq!(report.schema, PCC_STATIC_PVH_ENTRY_SCHEMA);
        assert!(report.verified);
        assert_eq!(report.image_generation, 7);
        assert_eq!(report.vaddr, 0x10_0000);
        assert_eq!(report.file_offset, 0x1000);
        assert_eq!(report.len, 4);
        assert_eq!(report.range_blake3, expected_b3);
        assert!(report.file_backed);
        assert!(report.wx_enforced);

        // 2. 1-bit tamper -> E_LOADER_RANGE_BLAKE3_MISMATCH.
        let mut tampered_elf = valid_elf;
        tampered_elf[0x1000] ^= 0x01;
        let tampered_path = dir.join("tampered.elf");
        fs::write(&tampered_path, &tampered_elf).unwrap();
        let err_tamper = run_verify_static_pvh_entry(&VerifyStaticPvhEntryArgs {
            elf_path: tampered_path,
            vaddr: 0x10_0000,
            len: 4,
            expected_blake3: Some(expected_b3),
            generation: 7,
        })
        .expect_err("1-bit tampered RX range MUST fail closed");
        assert_eq!(err_tamper.code, E_LOADER_RANGE_BLAKE3_MISMATCH);

        // 3. Non-file-backed p_memsz > p_filesz -> E_LOADER_NON_FILE_BACKED_RX.
        let bss_path = dir.join("bss.elf");
        let bss_elf = build_synthetic_static_pvh_elf(PF_R | PF_X, 0x40, 0x100, &code);
        fs::write(&bss_path, &bss_elf).unwrap();
        let err_bss = run_verify_static_pvh_entry(&VerifyStaticPvhEntryArgs {
            elf_path: bss_path,
            vaddr: 0x10_0000,
            len: 0x41,
            expected_blake3: None,
            generation: 1,
        })
        .expect_err("non-file-backed RX range extending into BSS MUST fail closed");
        assert_eq!(err_bss.code, E_LOADER_NON_FILE_BACKED_RX);

        // 4. W+X segment -> E_LOADER_PT_LOAD_GEOMETRY.
        let wx_path = dir.join("wx.elf");
        let wx_elf = build_synthetic_static_pvh_elf(PF_R | PF_W | PF_X, 0x40, 0x40, &code);
        fs::write(&wx_path, &wx_elf).unwrap();
        let err_wx = run_verify_static_pvh_entry(&VerifyStaticPvhEntryArgs {
            elf_path: wx_path,
            vaddr: 0x10_0000,
            len: 4,
            expected_blake3: None,
            generation: 1,
        })
        .expect_err("W+X segment MUST fail closed");
        assert_eq!(err_wx.code, E_LOADER_PT_LOAD_GEOMETRY);

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn p3_evaluate_release_claim_bundle_separates_kinds_and_fails_closed() {
        use crate::claim_registry::{
            compute_claim_id, E_CLAIM_ASSUMPTION_MISMATCH, E_CLAIM_MISSING_BYTE_REFINEMENT,
            E_CLAIM_MISSING_COMPOSITION_THEOREM, E_CLAIM_MISSING_SOURCE_PROPERTY,
        };

        let query = ReleaseKernelQuery {
            spec_id: [0x11u8; 32],
            contract_id: [0x22u8; 32],
            canonical_ssa_blake3: [0x33u8; 32],
            artifact_blake3: [0x44u8; 32],
        };

        let mk_rec = |kind: ClaimKind,
                      prop: &str,
                      artifact: [u8; 32],
                      observation_model: &str,
                      composition_theorem: Option<&str>,
                      assumptions: Vec<String>,
                      deps: Vec<[u8; 32]>| {
            let mut rec = ClaimRecord {
                claim_id: [0u8; 32],
                kind,
                proposition: prop.to_string(),
                artifact_blake3: artifact,
                entry_symbol: "os_nvme_queue_exec".to_string(),
                spec_id: query.spec_id,
                contract_id: query.contract_id,
                abi_id: [0xAAu8; 32],
                canonical_ssa_blake3: query.canonical_ssa_blake3,
                observation_model: observation_model.to_string(),
                composition_theorem: composition_theorem.map(str::to_string),
                assumptions,
                checker_closure: "lean-4.35.0+nanoda_bin-8mib+leanchecker-paranoid-fresh"
                    .to_string(),
                dependencies: deps,
            };
            rec.claim_id = compute_claim_id(&rec);
            rec
        };

        // 1. ObservedRun-only fails closed.
        let mut obs_only = ClaimRegistry::new();
        obs_only
            .register_declarative(mk_rec(
                ClaimKind::ObservedRun,
                "zen5 fuzz 5000",
                query.artifact_blake3,
                "live-zen5-silicon-observed",
                None,
                vec!["if=0".to_string()],
                vec![],
            ))
            .unwrap();
        let err_obs = evaluate_release_claim_bundle(&obs_only, std::slice::from_ref(&query))
            .expect_err("ObservedRun-only MUST fail closed");
        assert_eq!(err_obs.code, E_CLAIM_MISSING_BYTE_REFINEMENT);

        // 2. ByteRefinement without SourceProperty fails closed.
        let mut br_only = ClaimRegistry::new();
        br_only
            .register_declarative(mk_rec(
                ClaimKind::ByteRefinement,
                "bytes refine SSA",
                query.artifact_blake3,
                "x86_64-sysv-pvh",
                Some("consumer_sw_pcc_sound_connected_e2e"),
                vec!["if=0".to_string()],
                vec![],
            ))
            .unwrap();
        let err_br = evaluate_release_claim_bundle(&br_only, std::slice::from_ref(&query))
            .expect_err("ByteRefinement without SourceProperty MUST fail closed");
        assert_eq!(err_br.code, E_CLAIM_MISSING_SOURCE_PROPERTY);

        // 3. Separated observation models WITHOUT composition_theorem fail closed.
        let mut missing_thm = ClaimRegistry::new();
        let sp_nt = mk_rec(
            ClaimKind::SourceProperty,
            "SSA satisfies spec",
            [0u8; 32],
            "noble-storeworld-ssa",
            None,
            vec!["if=0".to_string()],
            vec![],
        );
        let br_nt = mk_rec(
            ClaimKind::ByteRefinement,
            "bytes refine SSA without composition theorem",
            query.artifact_blake3,
            "x86_64-sysv-pvh",
            None,
            vec!["if=0".to_string()],
            vec![sp_nt.claim_id],
        );
        missing_thm.register_declarative(sp_nt).unwrap();
        missing_thm.register_declarative(br_nt).unwrap();
        let err_nt = evaluate_release_claim_bundle(&missing_thm, std::slice::from_ref(&query))
            .expect_err("missing composition_theorem MUST fail closed");
        assert_eq!(err_nt.code, E_CLAIM_MISSING_COMPOSITION_THEOREM);

        // 4. Mismatched assumptions fail closed.
        let mut mismatch = ClaimRegistry::new();
        let sp_bad = mk_rec(
            ClaimKind::SourceProperty,
            "SSA satisfies spec",
            [0u8; 32],
            "noble-storeworld-ssa",
            None,
            vec!["if=0".to_string(), "extra".to_string()],
            vec![],
        );
        let br_bad = mk_rec(
            ClaimKind::ByteRefinement,
            "bytes refine SSA",
            query.artifact_blake3,
            "x86_64-sysv-pvh",
            Some("consumer_sw_pcc_sound_connected_e2e"),
            vec!["if=0".to_string()],
            vec![sp_bad.claim_id],
        );
        mismatch.register_declarative(sp_bad).unwrap();
        mismatch.register_declarative(br_bad).unwrap();
        let err_mismatch = evaluate_release_claim_bundle(&mismatch, std::slice::from_ref(&query))
            .expect_err("mismatched assumptions MUST fail closed");
        assert_eq!(err_mismatch.code, E_CLAIM_ASSUMPTION_MISMATCH);

        // 5. Joined (SourceProperty["noble-storeworld-ssa"] + ByteRefinement["x86_64-sysv-pvh"]
        //    with composition_theorem) + ObservedRun succeeds with typed counts (zero AsciiDoc
        //    parsing!) and explicit DeclarativeDisplayOnly provenance.
        let mut reg = ClaimRegistry::new();
        let assumptions = vec!["if=0".to_string(), "w^x-4kib".to_string()];
        let sp = mk_rec(
            ClaimKind::SourceProperty,
            "SSA satisfies spec",
            [0u8; 32],
            "noble-storeworld-ssa",
            None,
            assumptions.clone(),
            vec![],
        );
        let br = mk_rec(
            ClaimKind::ByteRefinement,
            "bytes refine SSA",
            query.artifact_blake3,
            "x86_64-sysv-pvh",
            Some("consumer_sw_pcc_sound_connected_e2e"),
            assumptions.clone(),
            vec![sp.claim_id],
        );
        let obs = mk_rec(
            ClaimKind::ObservedRun,
            "zen5 fuzz 5000",
            query.artifact_blake3,
            "live-zen5-silicon-observed",
            None,
            assumptions,
            vec![],
        );
        reg.register_declarative(sp).unwrap();
        reg.register_declarative(br).unwrap();
        reg.register_declarative(obs).unwrap();

        let rep1 = evaluate_release_claim_bundle(&reg, std::slice::from_ref(&query))
            .expect("joined pair with separated observation models must pass");
        let rep2 = evaluate_release_claim_bundle(&reg, std::slice::from_ref(&query))
            .expect("joined pair must pass deterministically");
        assert_eq!(rep1, rep2);
        assert_eq!(rep1.schema, PCC_CLAIM_BUNDLE_REPORT_SCHEMA);
        assert!(rep1.passed);
        assert_eq!(rep1.provenance, "declarative-display-only");
        assert_eq!(rep1.total_records, 3);
        assert_eq!(rep1.model_theorem_count, 0);
        assert_eq!(rep1.source_property_count, 1);
        assert_eq!(rep1.byte_refinement_count, 1);
        assert_eq!(rep1.image_composition_count, 0);
        assert_eq!(rep1.observed_run_count, 1);
        assert_eq!(rep1.joined_kernels.len(), 1);
        assert_eq!(
            rep1.joined_kernels[0].source_observation_model,
            "noble-storeworld-ssa"
        );
        assert_eq!(
            rep1.joined_kernels[0].target_observation_model,
            "x86_64-sysv-pvh"
        );
        assert_eq!(
            rep1.joined_kernels[0].composition_theorem,
            "consumer_sw_pcc_sound_connected_e2e"
        );
        assert_eq!(
            rep1.joined_kernels[0].provenance,
            "declarative-display-only"
        );
        assert!(rep1.vault_claim_table.contains("=== SourceProperty"));
        assert!(rep1.vault_claim_table.contains("=== ByteRefinement"));
        assert!(rep1.vault_claim_table.contains("=== ObservedRun"));
    }

    fn build_r5_profile_test_fixture(nvme_code: &[u8], gpu_code: &[u8]) -> Vec<u8> {
        use noble_pcc_core::elf64_loader::{ELF64_PHENTSIZE, PF_R};
        use noble_pcc_core::pvh_pt_audit::{
            PTE_NX, PTE_PRESENT, PTE_PS, PTE_WRITABLE, PT_NOTE, XEN_ELFNOTE_PHYS32_ENTRY,
        };

        let rx_file_off = 0x1000usize;
        let rx_size = (R5_RX_PAGE_COUNT as usize) * (PAGE_SIZE as usize);
        let rw_vaddr = R5_PML4_VADDR;
        let rw_file_off = rx_file_off + rx_size;
        let rw_filesz = 6 * (PAGE_SIZE as usize);
        let rw_memsz = 38 * (PAGE_SIZE as usize);
        let total_len = rw_file_off + rw_filesz;
        let note_off_in_rx = 0x0f00usize;
        let note_file_off = rx_file_off + note_off_in_rx;
        let note_vaddr = R5_BOOT_ENTRY + note_off_in_rx as u64;
        let pdpt_vaddr = 0x0021_0000u64;
        let pd_vaddr = 0x0021_1000u64;
        let pt_vaddr = 0x0021_2000u64;

        let mut elf = vec![0u8; total_len];
        elf[0..4].copy_from_slice(&ELF_MAGIC);
        elf[4] = ELFCLASS64;
        elf[5] = ELFDATA2LSB;
        elf[6] = EV_CURRENT;
        elf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
        elf[18..20].copy_from_slice(&EM_X86_64.to_le_bytes());
        elf[20..24].copy_from_slice(&(EV_CURRENT as u32).to_le_bytes());
        elf[24..32].copy_from_slice(&R5_BOOT_ENTRY.to_le_bytes());
        elf[32..40].copy_from_slice(&64u64.to_le_bytes());
        elf[52..54].copy_from_slice(&(ELF64_EHDR_SIZE as u16).to_le_bytes());
        elf[54..56].copy_from_slice(&ELF64_PHENTSIZE.to_le_bytes());
        elf[56..58].copy_from_slice(&3u16.to_le_bytes());

        let ph0 = 64usize;
        elf[ph0..ph0 + 4].copy_from_slice(&PT_LOAD.to_le_bytes());
        elf[ph0 + 4..ph0 + 8].copy_from_slice(&(PF_R | PF_X).to_le_bytes());
        elf[ph0 + 8..ph0 + 16].copy_from_slice(&(rx_file_off as u64).to_le_bytes());
        elf[ph0 + 16..ph0 + 24].copy_from_slice(&R5_BOOT_ENTRY.to_le_bytes());
        elf[ph0 + 24..ph0 + 32].copy_from_slice(&R5_BOOT_ENTRY.to_le_bytes());
        elf[ph0 + 32..ph0 + 40].copy_from_slice(&(rx_size as u64).to_le_bytes());
        elf[ph0 + 40..ph0 + 48].copy_from_slice(&(rx_size as u64).to_le_bytes());
        elf[ph0 + 48..ph0 + 56].copy_from_slice(&PAGE_SIZE.to_le_bytes());

        let ph1 = ph0 + 56;
        elf[ph1..ph1 + 4].copy_from_slice(&PT_LOAD.to_le_bytes());
        elf[ph1 + 4..ph1 + 8].copy_from_slice(&(PF_R | PF_W).to_le_bytes());
        elf[ph1 + 8..ph1 + 16].copy_from_slice(&(rw_file_off as u64).to_le_bytes());
        elf[ph1 + 16..ph1 + 24].copy_from_slice(&rw_vaddr.to_le_bytes());
        elf[ph1 + 24..ph1 + 32].copy_from_slice(&rw_vaddr.to_le_bytes());
        elf[ph1 + 32..ph1 + 40].copy_from_slice(&(rw_filesz as u64).to_le_bytes());
        elf[ph1 + 40..ph1 + 48].copy_from_slice(&(rw_memsz as u64).to_le_bytes());
        elf[ph1 + 48..ph1 + 56].copy_from_slice(&PAGE_SIZE.to_le_bytes());

        let ph2 = ph1 + 56;
        elf[ph2..ph2 + 4].copy_from_slice(&PT_NOTE.to_le_bytes());
        elf[ph2 + 4..ph2 + 8].copy_from_slice(&PF_R.to_le_bytes());
        elf[ph2 + 8..ph2 + 16].copy_from_slice(&(note_file_off as u64).to_le_bytes());
        elf[ph2 + 16..ph2 + 24].copy_from_slice(&note_vaddr.to_le_bytes());
        elf[ph2 + 24..ph2 + 32].copy_from_slice(&note_vaddr.to_le_bytes());
        elf[ph2 + 32..ph2 + 40].copy_from_slice(&20u64.to_le_bytes());
        elf[ph2 + 40..ph2 + 48].copy_from_slice(&20u64.to_le_bytes());
        elf[ph2 + 48..ph2 + 56].copy_from_slice(&4u64.to_le_bytes());

        elf[note_file_off..note_file_off + 4].copy_from_slice(&4u32.to_le_bytes());
        elf[note_file_off + 4..note_file_off + 8].copy_from_slice(&4u32.to_le_bytes());
        elf[note_file_off + 8..note_file_off + 12]
            .copy_from_slice(&XEN_ELFNOTE_PHYS32_ENTRY.to_le_bytes());
        elf[note_file_off + 12..note_file_off + 16].copy_from_slice(b"Xen\0");
        elf[note_file_off + 16..note_file_off + 20]
            .copy_from_slice(&(R5_BOOT_ENTRY as u32).to_le_bytes());

        let nvme_foff = rx_file_off + (R5_NVME_VADDR - R5_BOOT_ENTRY) as usize;
        elf[nvme_foff..nvme_foff + nvme_code.len()].copy_from_slice(nvme_code);
        let gpu_foff = rx_file_off + (R5_GPU_VADDR - R5_BOOT_ENTRY) as usize;
        elf[gpu_foff..gpu_foff + gpu_code.len()].copy_from_slice(gpu_code);

        elf[rw_file_off..rw_file_off + 8]
            .copy_from_slice(&(pdpt_vaddr | PTE_PRESENT | PTE_WRITABLE).to_le_bytes());
        let pdpt_foff = rw_file_off + PAGE_SIZE as usize;
        elf[pdpt_foff..pdpt_foff + 8]
            .copy_from_slice(&(pd_vaddr | PTE_PRESENT | PTE_WRITABLE).to_le_bytes());
        let pd_foff = rw_file_off + 2 * PAGE_SIZE as usize;
        elf[pd_foff..pd_foff + 8]
            .copy_from_slice(&(PTE_PRESENT | PTE_WRITABLE | PTE_PS | PTE_NX).to_le_bytes());
        elf[pd_foff + 8..pd_foff + 16]
            .copy_from_slice(&(pt_vaddr | PTE_PRESENT | PTE_WRITABLE).to_le_bytes());
        let pt_foff = rw_file_off + 3 * PAGE_SIZE as usize;
        for i in 0..15usize {
            let pa = R5_BOOT_ENTRY + (i as u64) * PAGE_SIZE;
            elf[pt_foff + i * 8..pt_foff + i * 8 + 8]
                .copy_from_slice(&(pa | PTE_PRESENT).to_le_bytes());
        }
        for i in 15..48usize {
            let pa = R5_BOOT_ENTRY + (i as u64) * PAGE_SIZE;
            elf[pt_foff + i * 8..pt_foff + i * 8 + 8]
                .copy_from_slice(&(pa | PTE_PRESENT | PTE_WRITABLE | PTE_NX).to_le_bytes());
        }
        for i in 49..53usize {
            let pa = R5_BOOT_ENTRY + (i as u64) * PAGE_SIZE;
            elf[pt_foff + i * 8..pt_foff + i * 8 + 8]
                .copy_from_slice(&(pa | PTE_PRESENT | PTE_WRITABLE | PTE_NX).to_le_bytes());
        }
        elf
    }

    #[test]
    fn nx_w2_release_profile_r5_nvme_connected_and_r5_full_kill_criteria() {
        let dir = std::env::temp_dir().join(format!(
            "noble-nx-w2-release-profile-{}",
            std::process::id()
        ));
        let _ = fs::create_dir_all(&dir);

        let nvme_code = vec![0x90u8; R5_NVME_LEN as usize];
        let gpu_code = vec![0xC3u8; R5_GPU_LEN as usize];
        let elf = build_r5_profile_test_fixture(&nvme_code, &gpu_code);
        let elf_path = dir.join("r5-fixture.elf");
        fs::write(&elf_path, &elf).unwrap();

        let make_args = |profile: ReleaseProfile| VerifyReleaseProfileArgs {
            profile,
            elf_path: elf_path.clone(),
            require_live_replay: false,
            ssa_path: None,
            proof_dir: PathBuf::from(crate::pcc_elf::DEFAULT_PROOF_DIR),
            lean_bin: PathBuf::from(crate::pcc_elf::DEFAULT_LEAN_BIN),
            olean_dir: None,
            timeout_ms: crate::pcc_store_world::DEFAULT_STORE_WORLD_INDEPENDENT_KERNEL_TIMEOUT_MS,
            generation: 1,
            trust: LeanTrustOptions::default(),
        };

        // 1. Production R5HwFull MUST fail closed with E_PROFILE_MISSING_CONNECTED_OBLIGATION
        //    naming `os_gpu_compositor_exec` (and refusing wrong-slot `os_gpu_compositor_auth_exec`).
        let err_full = run_verify_release_profile(&make_args(ReleaseProfile::R5HwFull))
            .expect_err("R5HwFull MUST deny when GPU connected proof is absent");
        assert_eq!(err_full.code, E_PROFILE_MISSING_CONNECTED_OBLIGATION);
        assert!(err_full.message.contains("os_gpu_compositor_exec"));
        assert!(err_full.message.contains("os_gpu_compositor_auth_exec"));

        // 2. Production R5HwNvmeConnected rejects mismatched bytes at 0x0020d000 with
        //    E_LOADER_RANGE_BLAKE3_MISMATCH!
        let err_bad_bytes =
            run_verify_release_profile(&make_args(ReleaseProfile::R5HwNvmeConnected))
                .expect_err("mismatched NVMe bytes MUST fail closed");
        assert_eq!(err_bad_bytes.code, E_LOADER_RANGE_BLAKE3_MISMATCH);

        // 3. Matching R5HwNvmeConnected spec passes with exact Verus boot facts and exact
        //    58,007 B uncovered RX bytes, honestly reporting admitted=false, live_replayed=false!
        let mut fixture_spec = ReleaseProfile::R5HwNvmeConnected.compiled_spec();
        fixture_spec.entries[0].candidate_pin = CandidatePinPolicy::PinnedCandidate {
            expected_canonical_ssa_blake3: decode_const_hex_32(R5_NVME_CANONICAL_SSA_BLAKE3),
            expected_artifact_blake3: *blake3::hash(&nvme_code).as_bytes(),
        };
        let ok = run_verify_release_profile_with_spec(
            &make_args(ReleaseProfile::R5HwNvmeConnected),
            &fixture_spec,
        )
        .expect("matching R5HwNvmeConnected fixture must pass static check");
        assert!(ok.passed);
        assert!(!ok.admitted);
        assert!(!ok.live_replayed);
        assert_eq!(ok.authority_mode, "static-profile-check-unreplayed");
        assert_eq!(ok.boot_audit.boot_entry_vaddr, R5_BOOT_ENTRY);
        assert_eq!(ok.boot_audit.pml4_vaddr, R5_PML4_VADDR);
        assert_eq!(ok.boot_audit.guard_vaddr, R5_GUARD_VADDR);
        assert!(ok.boot_audit.initial_embedded_mappings_only);
        assert_eq!(ok.total_exec_rx_bytes, R5_HW_TOTAL_RX_BYTES);
        assert_eq!(ok.covered_rx_bytes, R5_NVME_LEN);
        assert_eq!(
            ok.unverified_rx_bytes,
            R5_HW_NVME_CONNECTED_MAX_UNVERIFIED_RX_BYTES
        );
        assert_eq!(
            ok.max_unverified_rx_bytes,
            R5_HW_NVME_CONNECTED_MAX_UNVERIFIED_RX_BYTES
        );
        assert_eq!(ok.entries[0].spec_id, R5_NVME_FROZEN_SPEC_ID);
        assert_eq!(ok.entries[0].contract_id, R5_NVME_FROZEN_CONTRACT_ID);
        assert_eq!(ok.entries[0].abi_id, R5_NVME_FROZEN_ABI_ID);

        // 4. Excess uncovered RX bytes (ceiling tightened by 1 byte) MUST deny!
        let mut tight_spec = fixture_spec.clone();
        tight_spec.max_unverified_rx_bytes -= 1;
        let err_ceil = run_verify_release_profile_with_spec(
            &make_args(ReleaseProfile::R5HwNvmeConnected),
            &tight_spec,
        )
        .expect_err("excess uncovered RX bytes MUST fail closed");
        assert_eq!(err_ceil.code, E_PROFILE_UNVERIFIED_RX_CEILING_EXCEEDED);

        // 5. Discriminating negative control on the EXACT SAME ELF & IDENTICAL 3,433 bytes:
        //    `R5HwNvmeGenericBytesOnly` MUST fail closed with `E_CLAIM_THEOREM_NOT_PROVED_IN_EVIDENCE`!
        let err_generic = run_verify_release_profile_with_spec(
            &make_args(ReleaseProfile::R5HwNvmeGenericBytesOnly),
            &fixture_spec,
        )
        .expect_err("generic byte-refinement-only profile MUST fail closed on identical bytes");
        assert_eq!(err_generic.code, E_CLAIM_THEOREM_NOT_PROVED_IN_EVIDENCE);

        // 6. Astra Amendment #1: `CandidatePinPolicy::BehavioralContractOnly` MUST fail closed
        //    with `E_PROFILE_BEHAVIORAL_ONLY_UNSUPPORTED` in BOTH static and live modes!
        let mut behavioral_spec = fixture_spec;
        behavioral_spec.entries[0].candidate_pin = CandidatePinPolicy::BehavioralContractOnly;
        let err_beh_static = run_verify_release_profile_with_spec(
            &make_args(ReleaseProfile::R5HwNvmeConnected),
            &behavioral_spec,
        )
        .expect_err("BehavioralContractOnly MUST fail closed in static mode");
        assert_eq!(err_beh_static.code, E_PROFILE_BEHAVIORAL_ONLY_UNSUPPORTED);

        let mut live_args = make_args(ReleaseProfile::R5HwNvmeConnected);
        live_args.require_live_replay = true;
        let err_beh_live = run_verify_release_profile_with_spec(&live_args, &behavioral_spec)
            .expect_err("BehavioralContractOnly MUST fail closed in live-replay mode");
        assert_eq!(err_beh_live.code, E_PROFILE_BEHAVIORAL_ONLY_UNSUPPORTED);

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn r5_four_layer_behavioral_identity_matches_frozen_dossier_and_invariance_vectors() {
        // 1. Independently derived NVMe 4-layer digests match the frozen dossier hex digests bit-for-bit.
        let nvme_base = derive_r5_nvme_behavioral_identity();
        assert_eq!(bytes_to_hex(&nvme_base.spec_id), R5_NVME_FROZEN_SPEC_ID);
        assert_eq!(
            bytes_to_hex(&nvme_base.contract_id),
            R5_NVME_FROZEN_CONTRACT_ID
        );
        assert_eq!(bytes_to_hex(&nvme_base.abi_id), R5_NVME_FROZEN_ABI_ID);

        // Zero candidate SSA hash and zero target/stack leakage in spec_id / contract_id canonical JSON!
        assert!(!nvme_base
            .spec_canonical_json
            .contains(R5_NVME_CANONICAL_SSA_BLAKE3));
        assert!(!nvme_base
            .contract_canonical_json
            .contains(R5_NVME_CANONICAL_SSA_BLAKE3));
        assert!(!nvme_base.contract_canonical_json.contains("x86_64"));
        assert!(!nvme_base.contract_canonical_json.contains("856"));
        assert!(nvme_base
            .abi_canonical_json
            .contains("\"max_stack_bytes\":856"));
        assert!(nvme_base
            .abi_canonical_json
            .contains("\"target\":\"x86_64-sysv-pvh\""));

        // 2. All compiled release profiles carry the exact frozen NVMe identities and stay strictly
        //    `CandidatePinPolicy::PinnedCandidate`.
        for profile in [
            ReleaseProfile::R5HwNvmeConnected,
            ReleaseProfile::R5HwNvmeGenericBytesOnly,
            ReleaseProfile::R5HwFull,
        ] {
            let compiled = profile.compiled_spec();
            let nvme_entry = &compiled.entries[0];
            assert_eq!(bytes_to_hex(&nvme_entry.expected_spec_id), R5_NVME_FROZEN_SPEC_ID);
            assert_eq!(
                bytes_to_hex(&nvme_entry.expected_contract_id),
                R5_NVME_FROZEN_CONTRACT_ID
            );
            assert_eq!(bytes_to_hex(&nvme_entry.expected_abi_id), R5_NVME_FROZEN_ABI_ID);
            for entry in &compiled.entries {
                assert!(
                    matches!(
                        entry.candidate_pin,
                        CandidatePinPolicy::PinnedCandidate {
                            expected_canonical_ssa_blake3: _,
                            expected_artifact_blake3: _,
                        }
                    ),
                    "production release profile `{}` entry `{}` MUST use PinnedCandidate",
                    profile.as_str(),
                    entry.entry_symbol
                );
            }
        }

        // 3. Vector A: Changing ONLY candidate SSA/artifact bytes leaves (spec_id, contract_id, abi_id)
        //    100% UNCHANGED!
        let mut alt_candidate_entry = ReleaseProfile::R5HwNvmeConnected.compiled_spec().entries[0].clone();
        alt_candidate_entry.candidate_pin = CandidatePinPolicy::PinnedCandidate {
            expected_canonical_ssa_blake3: [0xBEu8; 32],
            expected_artifact_blake3: [0xEFu8; 32],
        };
        let nvme_rederived = derive_r5_nvme_behavioral_identity();
        assert_eq!(alt_candidate_entry.expected_spec_id, nvme_rederived.spec_id);
        assert_eq!(
            alt_candidate_entry.expected_contract_id,
            nvme_rederived.contract_id
        );
        assert_eq!(alt_candidate_entry.expected_abi_id, nvme_rederived.abi_id);

        // 4. Vector B: Changing capabilities/rights changes `contract_id` AND `abi_id`, while
        //    leaving Layer 1 `spec_id` 100% UNCHANGED!
        let nvme_extra_cap = derive_r5_nvme_behavioral_identity_with(
            vec![
                "nvme.queue.ram_state".to_string(),
                "nvme.queue.io_mailbox".to_string(),
                "nvme.queue.mmio_doorbell".to_string(),
            ],
            "x86_64-sysv-pvh",
            R5_NVME_STATIC_STACK_BOUND_BYTES as u64,
        );
        assert_eq!(nvme_extra_cap.spec_id, nvme_base.spec_id);
        assert_ne!(nvme_extra_cap.contract_id, nvme_base.contract_id);
        assert_ne!(nvme_extra_cap.abi_id, nvme_base.abi_id);

        // 5. Vector C: Changing `max_stack_bytes` OR `target` changes Layer 3 `abi_id`, while
        //    leaving Layer 1 `spec_id` AND Layer 2 `contract_id` 100% UNCHANGED!
        let nvme_bigger_stack = derive_r5_nvme_behavioral_identity_with(
            vec![
                "nvme.queue.ram_state".to_string(),
                "nvme.queue.io_mailbox".to_string(),
            ],
            "x86_64-sysv-pvh",
            (R5_NVME_STATIC_STACK_BOUND_BYTES + 128) as u64,
        );
        assert_eq!(nvme_bigger_stack.spec_id, nvme_base.spec_id);
        assert_eq!(nvme_bigger_stack.contract_id, nvme_base.contract_id);
        assert_ne!(nvme_bigger_stack.abi_id, nvme_base.abi_id);

        let nvme_arm64_target = derive_r5_nvme_behavioral_identity_with(
            vec![
                "nvme.queue.ram_state".to_string(),
                "nvme.queue.io_mailbox".to_string(),
            ],
            "aarch64-aapcs-pvh",
            R5_NVME_STATIC_STACK_BOUND_BYTES as u64,
        );
        assert_eq!(nvme_arm64_target.spec_id, nvme_base.spec_id);
        assert_eq!(nvme_arm64_target.contract_id, nvme_base.contract_id);
        assert_ne!(nvme_arm64_target.abi_id, nvme_base.abi_id);

        // 6. GPU pre-dossier identity: zero candidate SSA hash and zero target/stack leakage in
        //    `gpu_contract_id`, with identical 3-layer separation invariants!
        let gpu_base = derive_r5_gpu_pre_dossier_identity();
        assert!(!gpu_base
            .spec_canonical_json
            .contains(R5_GPU_CANONICAL_SSA_BLAKE3));
        assert!(!gpu_base
            .contract_canonical_json
            .contains(R5_GPU_CANONICAL_SSA_BLAKE3));
        assert!(!gpu_base.contract_canonical_json.contains("x86_64"));
        assert!(!gpu_base.contract_canonical_json.contains("872"));
        assert!(gpu_base
            .abi_canonical_json
            .contains("\"max_stack_bytes\":872"));

        let gpu_extra_cap = derive_r5_gpu_pre_dossier_identity_with(
            vec![
                "gpu.compositor.disp_state".to_string(),
                "gpu.compositor.io_mailbox".to_string(),
                "gpu.compositor.dma_scanout".to_string(),
            ],
            "x86_64-sysv-pvh",
            R5_GPU_STATIC_STACK_BOUND_BYTES as u64,
        );
        assert_eq!(gpu_extra_cap.spec_id, gpu_base.spec_id);
        assert_ne!(gpu_extra_cap.contract_id, gpu_base.contract_id);
        assert_ne!(gpu_extra_cap.abi_id, gpu_base.abi_id);

        let gpu_alt_stack = derive_r5_gpu_pre_dossier_identity_with(
            vec![
                "gpu.compositor.disp_state".to_string(),
                "gpu.compositor.io_mailbox".to_string(),
            ],
            "x86_64-sysv-pvh",
            (R5_GPU_STATIC_STACK_BOUND_BYTES + 64) as u64,
        );
        assert_eq!(gpu_alt_stack.spec_id, gpu_base.spec_id);
        assert_eq!(gpu_alt_stack.contract_id, gpu_base.contract_id);
        assert_ne!(gpu_alt_stack.abi_id, gpu_base.abi_id);
    }

    pub(crate) fn recompute_v2_release_receipt_blake3_for_test(
        val: &mut serde_json::Value,
    ) -> String {
        use crate::release::receipt::RELEASE_RECEIPT_DIGEST_DOMAIN;

        let obj = val.as_object().expect("release_receipt JSON object");
        let s = |k: &str| obj.get(k).and_then(|v| v.as_str()).expect(k);
        let nanoda_stack_size_bytes = obj
            .get("nanoda_stack_size_bytes")
            .and_then(|v| v.as_u64())
            .expect("nanoda_stack_size_bytes");
        let con_ron_declarations_checked = obj
            .get("con_ron_declarations_checked")
            .and_then(|v| v.as_u64())
            .expect("con_ron_declarations_checked");
        let axioms: Vec<&str> = obj
            .get("axioms")
            .and_then(|v| v.as_array())
            .expect("axioms")
            .iter()
            .map(|a| a.as_str().expect("axiom string"))
            .collect();

        let mut h = blake3::Hasher::new();
        h.update(RELEASE_RECEIPT_DIGEST_DOMAIN.as_bytes());
        h.update(&[0u8]);
        for field in [
            s("schema"),
            s("subject_kind"),
            s("trust_model"),
            s("artifact_blake3"),
            s("claim_id"),
            s("source_closure_blake3"),
            s("base_closure_blake3"),
            s("export_blake3"),
            s("lean_binary_sha256"),
            s("libleanshared_sha256"),
            s("leanexport_sha256"),
            s("nanoda_sha256"),
            s("con_ron_sha256"),
            s("leanchecker_paranoid_sha256"),
        ] {
            h.update(&(field.len() as u64).to_le_bytes());
            h.update(field.as_bytes());
            h.update(&[0u8]);
        }
        h.update(&nanoda_stack_size_bytes.to_le_bytes());
        h.update(&con_ron_declarations_checked.to_le_bytes());
        h.update(&(axioms.len() as u64).to_le_bytes());
        for ax in axioms {
            h.update(&(ax.len() as u64).to_le_bytes());
            h.update(ax.as_bytes());
            h.update(&[0u8]);
        }
        let digest = h.finalize().to_hex().to_string();
        val["receipt_blake3"] = serde_json::json!(digest.clone());
        digest
    }

    pub(crate) fn build_v2_release_receipt_json_for_test(
        approved_closure: ApprovedSourceClosure,
        subject: &Subject,
        export_blake3: &str,
        axioms: &[String],
    ) -> (serde_json::Value, String) {
        use crate::release::receipt::RELEASE_RECEIPT_SCHEMA;

        let policy = ReleasePolicy::pinned_435();
        let source_closure_hex = approved_closure.pinned_source_closure_blake3();
        let source_closure_b3 =
            decode_hex_32(source_closure_hex, "source_closure_blake3").expect("source closure hex");
        let artifact_hex = blake3::Hash::from_bytes(subject.artifact_blake3())
            .to_hex()
            .to_string();
        let claim_hex = blake3::Hash::from_bytes(subject.claim_id(&source_closure_b3))
            .to_hex()
            .to_string();
        let base_closure_hex = blake3::hash(format!("test-base-closure:{source_closure_hex}").as_bytes())
            .to_hex()
            .to_string();
        let mut val = serde_json::json!({
            "schema": RELEASE_RECEIPT_SCHEMA,
            "subject_kind": subject.kind_tag(),
            "trust_model": policy.expected_trust_model,
            "artifact_blake3": artifact_hex,
            "claim_id": claim_hex,
            "source_closure_blake3": source_closure_hex,
            "base_closure_blake3": base_closure_hex,
            "export_blake3": export_blake3,
            "lean_binary_sha256": policy.expected_lean_binary_sha256,
            "libleanshared_sha256": policy.expected_libleanshared_sha256,
            "leanexport_sha256": policy.expected_leanexport_sha256,
            "nanoda_sha256": policy.expected_nanoda_sha256,
            "nanoda_stack_size_bytes": policy.required_nanoda_stack_size_bytes,
            "con_ron_sha256": policy.expected_con_ron_sha256,
            "con_ron_declarations_checked": 64usize,
            "leanchecker_paranoid_sha256": policy.expected_leanchecker_paranoid_sha256,
            "axioms": axioms,
            "receipt_blake3": "",
        });
        let digest = recompute_v2_release_receipt_blake3_for_test(&mut val);
        (val, digest)
    }

    #[test]
    fn s1_v2_release_receipt_leaf_linked_store_world_acceptance_and_negative_controls() {
        // -----------------------------------------------------------------
        // 1. Leaf PCC v2 triple-kernel receipt + exhaustive negative controls
        // -----------------------------------------------------------------
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let fnv = reg.find_by_name("fnv1a_hash_u8").expect("fnv1a_hash_u8");
        let leaf = LeafKernel::Fnv1aHashU8;
        let leaf_bytes = &fnv.text_bytes;
        let pinned_leaf_sem = leaf.pinned_semantics_blake3();
        let expected_leaf_ssa = compute_leaf_ssa_blake3(leaf, pinned_leaf_sem);
        let expected_leaf_stmt =
            compute_leaf_stmt_blake3(&render_leaf_verification_lean(leaf, leaf_bytes));

        let mut leaf_exec = vec![0x90u8; 256];
        leaf_exec[0x20..0x20 + leaf_bytes.len()].copy_from_slice(leaf_bytes);
        let mut leaf_elf = make_standard_exec_elf(&leaf_exec);
        leaf_elf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
        let leaf_lv = parse_elf64_loader_view(&leaf_elf).expect("leaf loader view");
        let leaf_elf_b3 = blake3::hash(&leaf_elf).to_hex().to_string();
        let leaf_exp = blake3::hash(b"s1:v2:leaf:export").to_hex().to_string();
        let leaf_axioms = vec!["propext".to_string(), "Quot.sound".to_string()];

        let (leaf_manifest_dir, pinned_leaf_manifest) = pin_test_leaf_manifest(
            "s1_v2_leaf",
            vec![PinnedLeafProvenanceEntry {
                leaf_name: leaf.canonical_name().to_string(),
                stmt_blake3: expected_leaf_stmt.clone(),
                semantics_blake3: pinned_leaf_sem.to_string(),
                independent_kernel_verified: true,
                export_blake3: Some(leaf_exp.clone()),
            }],
        );
        let leaf_auth =
            PinnedLayoutAuthority::builtins_only().with_leaf_manifest(Some(pinned_leaf_manifest));

        let leaf_subject = Subject::Leaf {
            fn_name: leaf.canonical_name().to_string(),
            ssa_blake3: decode_hex_32(&expected_leaf_ssa, "ssa").unwrap(),
            elf_text_blake3: *blake3::hash(leaf_bytes).as_bytes(),
            stmt_blake3: decode_hex_32(&expected_leaf_stmt, "stmt").unwrap(),
        };
        let (leaf_v2_json, leaf_v2_b3) = build_v2_release_receipt_json_for_test(
            ApprovedSourceClosure::Leaf(leaf),
            &leaf_subject,
            &leaf_exp,
            &leaf_axioms,
        );

        let base_leaf_v1 = VerifyLeafPccReceipt {
            schema: PCC_LEAF_RECEIPT_SCHEMA.to_string(),
            status: "verified".to_string(),
            verified: true,
            trust_model: LEGACY_DUAL_KERNEL_TRUST_MODEL.to_string(),
            leaf_name: leaf.canonical_name().to_string(),
            fn_name: leaf.canonical_name().to_string(),
            elf_path: "pvh.elf".to_string(),
            elf_blake3: leaf_elf_b3.clone(),
            extraction_mode: Some(LEAF_EXTRACTION_MODE_STATIC_PVH_VADDR.to_string()),
            vaddr_start: 0x1020,
            vaddr_end: 0x1020 + leaf_bytes.len() as u64,
            text_size_bytes: leaf_bytes.len(),
            text_bytes_hex: bytes_to_hex(leaf_bytes),
            text_blake3: hash_pcc_text_bytes(leaf_bytes),
            ssa_blake3: expected_leaf_ssa.clone(),
            stmt_blake3: expected_leaf_stmt.clone(),
            semantics_blake3: pinned_leaf_sem.to_string(),
            lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
            lean_ms: 42,
            axioms: leaf_axioms.clone(),
            static_stack_bound_bytes: 0,
            base_olean_pins: std::collections::BTreeMap::new(),
            authenticated_base_olean_pins: None,
            independent_kernel_recheck: Some(crate::pcc_leaf::LeafIndependentKernelReport {
                nanoda_passed: true,
                nanoda_ms: 50,
                nanoda_declarations_checked: 1500,
                nanoda_stack_size_bytes: REQUIRED_NANODA_STACK_BYTES,
                leanchecker_paranoid_passed: true,
                leanchecker_paranoid_ms: 60,
                leanchecker_paranoid_sha256: PINNED_LEANCHECKER_PARANOID_435_SHA256.to_string(),
                leanexport_ms: 10,
                exported_bytes: 40960,
                export_blake3: leaf_exp.clone(),
                export_format_version: "3.1.0".to_string(),
                axioms: leaf_axioms.clone(),
                leanexport_sha256: PINNED_LEANEXPORT_435_SHA256.to_string(),
                nanoda_sha256: PINNED_NANODA_435_SHA256.to_string(),
            }),
            leaf_manifest_blake3: None,
            release_receipt_blake3: None,
            release_receipt: None,
        };

        // 1a. Legacy v1 dual-kernel leaf receipt still passes under strict mode.
        let v1_leaf_rec = extract_verified_record_from_receipt_json_with_authority(
            &leaf_elf,
            &leaf_lv,
            &serde_json::to_string(&base_leaf_v1).unwrap(),
            true,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &leaf_auth,
        )
        .expect("legacy v1 dual-kernel leaf receipt must still pass");
        assert!(v1_leaf_rec.independent_kernel_verified);

        // 1b. v2 triple-kernel leaf receipt passes under strict mode!
        let mut leaf_v2_outer = serde_json::to_value(&base_leaf_v1).unwrap();
        leaf_v2_outer["trust_model"] = serde_json::json!(RELEASE_TRUST_MODEL);
        leaf_v2_outer["release_receipt_blake3"] = serde_json::json!(leaf_v2_b3.clone());
        leaf_v2_outer["release_receipt"] = leaf_v2_json.clone();
        let leaf_v2_raw = serde_json::to_string(&leaf_v2_outer).unwrap();

        // Compile-time `skip_deserializing` invariant: raw JSON can NEVER forge in-memory `ReleaseReceipt`.
        let deserialized_leaf: VerifyLeafPccReceipt =
            serde_json::from_str(&leaf_v2_raw).expect("deserialize outer leaf receipt");
        assert!(
            deserialized_leaf.release_receipt.is_none(),
            "skip_deserializing MUST prevent untrusted JSON from minting in-memory ReleaseReceipt"
        );

        let v2_leaf_rec = extract_verified_record_from_receipt_json_with_authority(
            &leaf_elf,
            &leaf_lv,
            &leaf_v2_raw,
            true,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &leaf_auth,
        )
        .expect("valid v2 triple-kernel leaf receipt must pass in strict mode");
        assert!(v2_leaf_rec.independent_kernel_verified);

        // 1c. Negative control: forged v1-only claiming RELEASE_TRUST_MODEL WITHOUT release_receipt.
        let mut forged_v1_leaf = base_leaf_v1.clone();
        forged_v1_leaf.trust_model = RELEASE_TRUST_MODEL.to_string();
        let err_forged_v1 = extract_verified_record_from_receipt_json_with_authority(
            &leaf_elf,
            &leaf_lv,
            &serde_json::to_string(&forged_v1_leaf).unwrap(),
            true,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &leaf_auth,
        )
        .expect_err("forged v1-only leaf claiming RELEASE_TRUST_MODEL without release_receipt MUST fail");
        assert_eq!(err_forged_v1.code, "E_PCC_INDEPENDENT_KERNEL_REQUIRED");

        // 1d. Negative control: dangling release_receipt_blake3 with missing or null release_receipt.
        for dangling_case in [None, Some(serde_json::Value::Null)] {
            let mut dangling = serde_json::to_value(&base_leaf_v1).unwrap();
            dangling["release_receipt_blake3"] = serde_json::json!(leaf_v2_b3.clone());
            if let Some(v) = dangling_case {
                dangling["release_receipt"] = v;
            }
            let err_dangling = extract_verified_record_from_receipt_json_with_authority(
                &leaf_elf,
                &leaf_lv,
                &serde_json::to_string(&dangling).unwrap(),
                true,
                StoreWorldCoveragePolicy::StrictMatchElf,
                &leaf_auth,
            )
            .expect_err("dangling release_receipt_blake3 without embedded release_receipt MUST fail");
            assert_eq!(err_dangling.code, "E_PCC_RELEASE_RECEIPT_MISSING");
        }

        // 1e. Negative control: mismatched or missing outer release_receipt_blake3.
        for bad_outer_b3 in [None, Some("ab".repeat(32))] {
            let mut bad_outer = leaf_v2_outer.clone();
            match bad_outer_b3 {
                Some(h) => bad_outer["release_receipt_blake3"] = serde_json::json!(h),
                None => {
                    bad_outer.as_object_mut().unwrap().remove("release_receipt_blake3");
                }
            }
            let err_b3 = extract_verified_record_from_receipt_json_with_authority(
                &leaf_elf,
                &leaf_lv,
                &serde_json::to_string(&bad_outer).unwrap(),
                true,
                StoreWorldCoveragePolicy::StrictMatchElf,
                &leaf_auth,
            )
            .expect_err("mismatched/missing outer release_receipt_blake3 MUST fail");
            assert_eq!(err_b3.code, "E_PCC_RELEASE_RECEIPT_DIGEST_MISMATCH");
        }

        // 1f. Negative control: tampered field inside release_receipt without recomputing digest.
        let mut tampered_digest = leaf_v2_outer.clone();
        tampered_digest["release_receipt"]["con_ron_declarations_checked"] = serde_json::json!(999);
        let err_tampered = extract_verified_record_from_receipt_json_with_authority(
            &leaf_elf,
            &leaf_lv,
            &serde_json::to_string(&tampered_digest).unwrap(),
            true,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &leaf_auth,
        )
        .expect_err("tampered release_receipt field MUST fail digest verification");
        assert_eq!(err_tampered.code, "E_RELEASE_RECEIPT_TAMPERED");

        // 1g. Negative control: wrong con_ron_sha256 (even with recomputed digest + matching outer hash!).
        let mut bad_conron_sha = leaf_v2_outer.clone();
        bad_conron_sha["release_receipt"]["con_ron_sha256"] = serde_json::json!("11".repeat(32));
        let new_b3 =
            recompute_v2_release_receipt_blake3_for_test(&mut bad_conron_sha["release_receipt"]);
        bad_conron_sha["release_receipt_blake3"] = serde_json::json!(new_b3);
        let err_conron_sha = extract_verified_record_from_receipt_json_with_authority(
            &leaf_elf,
            &leaf_lv,
            &serde_json::to_string(&bad_conron_sha).unwrap(),
            true,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &leaf_auth,
        )
        .expect_err("unpinned con_ron_sha256 MUST fail even with recomputed receipt_blake3");
        assert_eq!(err_conron_sha.code, "E_RELEASE_RECEIPT_TOOLCHAIN_PIN");

        // 1h. Negative control: con_ron_declarations_checked == 0 (even with recomputed digest!).
        let mut zero_conron = leaf_v2_outer.clone();
        zero_conron["release_receipt"]["con_ron_declarations_checked"] = serde_json::json!(0);
        let new_b3 =
            recompute_v2_release_receipt_blake3_for_test(&mut zero_conron["release_receipt"]);
        zero_conron["release_receipt_blake3"] = serde_json::json!(new_b3);
        let err_zero = extract_verified_record_from_receipt_json_with_authority(
            &leaf_elf,
            &leaf_lv,
            &serde_json::to_string(&zero_conron).unwrap(),
            true,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &leaf_auth,
        )
        .expect_err("con_ron_declarations_checked == 0 MUST fail");
        assert_eq!(err_zero.code, "E_RELEASE_RECEIPT_CON_RON_DECLS");

        // 1i. Negative controls: wrong claim_id, artifact_blake3, subject_kind, source_closure_blake3.
        for (field, bad_val, expected_code) in [
            ("claim_id", "22".repeat(32), "E_RELEASE_RECEIPT_CLAIM_MISMATCH"),
            ("artifact_blake3", "33".repeat(32), "E_RELEASE_RECEIPT_ARTIFACT_MISMATCH"),
            ("subject_kind", "linked".to_string(), "E_RELEASE_RECEIPT_SUBJECT_KIND"),
            (
                "source_closure_blake3",
                ApprovedSourceClosure::Linked.pinned_source_closure_blake3().to_string(),
                "E_RELEASE_RECEIPT_SOURCE_CLOSURE_MISMATCH",
            ),
        ] {
            let mut mutated = leaf_v2_outer.clone();
            mutated["release_receipt"][field] = serde_json::json!(bad_val);
            let new_b3 =
                recompute_v2_release_receipt_blake3_for_test(&mut mutated["release_receipt"]);
            mutated["release_receipt_blake3"] = serde_json::json!(new_b3);
            let err = extract_verified_record_from_receipt_json_with_authority(
                &leaf_elf,
                &leaf_lv,
                &serde_json::to_string(&mutated).unwrap(),
                true,
                StoreWorldCoveragePolicy::StrictMatchElf,
                &leaf_auth,
            )
            .expect_err(&format!("mutated release_receipt.{field} MUST fail"));
            assert_eq!(err.code, expected_code, "wrong error for field {field}");
        }

        // 1j. Negative control: release_receipt.export_blake3 != independent_kernel_recheck.export_blake3.
        let mut bad_exp = leaf_v2_outer.clone();
        bad_exp["release_receipt"]["export_blake3"] = serde_json::json!("44".repeat(32));
        let new_b3 = recompute_v2_release_receipt_blake3_for_test(&mut bad_exp["release_receipt"]);
        bad_exp["release_receipt_blake3"] = serde_json::json!(new_b3);
        let err_exp = extract_verified_record_from_receipt_json_with_authority(
            &leaf_elf,
            &leaf_lv,
            &serde_json::to_string(&bad_exp).unwrap(),
            true,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &leaf_auth,
        )
        .expect_err("mismatched release_receipt.export_blake3 MUST fail");
        assert_eq!(err_exp.code, "E_PCC_RELEASE_RECEIPT_EXPORT_MISMATCH");

        // 1k. Negative controls: mismatched axioms (both release_receipt vs ind and top-level receipt.axioms).
        let mut bad_ax_inner = leaf_v2_outer.clone();
        bad_ax_inner["release_receipt"]["axioms"] = serde_json::json!(["propext"]);
        let new_b3 =
            recompute_v2_release_receipt_blake3_for_test(&mut bad_ax_inner["release_receipt"]);
        bad_ax_inner["release_receipt_blake3"] = serde_json::json!(new_b3);
        let err_ax_inner = extract_verified_record_from_receipt_json_with_authority(
            &leaf_elf,
            &leaf_lv,
            &serde_json::to_string(&bad_ax_inner).unwrap(),
            true,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &leaf_auth,
        )
        .expect_err("mismatched release_receipt.axioms vs ind.axioms MUST fail");
        assert_eq!(err_ax_inner.code, "E_PCC_RELEASE_RECEIPT_AXIOM_MISMATCH");

        let mut bad_ax_top = leaf_v2_outer.clone();
        bad_ax_top["axioms"] = serde_json::json!(["propext"]);
        let err_ax_top = extract_verified_record_from_receipt_json_with_authority(
            &leaf_elf,
            &leaf_lv,
            &serde_json::to_string(&bad_ax_top).unwrap(),
            true,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &leaf_auth,
        )
        .expect_err("mismatched top-level receipt.axioms vs release_receipt.axioms MUST fail");
        assert_eq!(err_ax_top.code, "E_PCC_RELEASE_RECEIPT_AXIOM_MISMATCH");

        // 1l. Negative control: valid v2 release_receipt attached with legacy dual trust_model.
        let mut legacy_tm = leaf_v2_outer.clone();
        legacy_tm["trust_model"] = serde_json::json!(LEGACY_DUAL_KERNEL_TRUST_MODEL);
        let err_legacy_tm = extract_verified_record_from_receipt_json_with_authority(
            &leaf_elf,
            &leaf_lv,
            &serde_json::to_string(&legacy_tm).unwrap(),
            true,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &leaf_auth,
        )
        .expect_err("v2 release_receipt with legacy dual trust_model MUST fail");
        assert_eq!(err_legacy_tm.code, "E_RELEASE_RECEIPT_TRUST_MODEL");

        // 1m. Negative control: valid v2 release_receipt with independent_kernel_recheck = None.
        let mut no_ind = leaf_v2_outer.clone();
        no_ind["independent_kernel_recheck"] = serde_json::Value::Null;
        let err_no_ind = extract_verified_record_from_receipt_json_with_authority(
            &leaf_elf,
            &leaf_lv,
            &serde_json::to_string(&no_ind).unwrap(),
            true,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &leaf_auth,
        )
        .expect_err("v2 release_receipt without independent_kernel_recheck MUST fail");
        assert_eq!(err_no_ind.code, "E_PCC_INDEPENDENT_KERNEL_REQUIRED");

        // 1n. Negative control: smuggled extra field inside release_receipt (`deny_unknown_fields`).
        let mut smuggled = leaf_v2_outer.clone();
        smuggled["release_receipt"]["smuggled_tactic"] = serde_json::json!("sorry");
        let err_smuggled = extract_verified_record_from_receipt_json_with_authority(
            &leaf_elf,
            &leaf_lv,
            &serde_json::to_string(&smuggled).unwrap(),
            true,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &leaf_auth,
        )
        .expect_err("unknown extra field inside release_receipt MUST fail closed");
        assert_eq!(err_smuggled.code, "E_PCC_INVALID_RELEASE_RECEIPT");
        let _ = fs::remove_dir_all(&leaf_manifest_dir);

        // -----------------------------------------------------------------
        // 2. Linked PCC v2 triple-kernel receipt + forged v1-only rejection
        // -----------------------------------------------------------------
        let linked_code = [0x48u8, 0x89, 0xF8, 0xC3, 0x90, 0x90, 0x90, 0x90];
        let mut linked_exec = vec![0x90u8; 64];
        linked_exec[16..24].copy_from_slice(&linked_code);
        let mut linked_elf = make_standard_exec_elf(&linked_exec);
        linked_elf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
        let linked_lv = parse_elf64_loader_view(&linked_elf).expect("linked loader view");
        let linked_exp = blake3::hash(b"s1:v2:linked:export").to_hex().to_string();
        let linked_axioms = vec!["propext".to_string(), "Quot.sound".to_string()];
        let (linked_store_dir, linked_ssa, linked_stmt, linked_auth) =
            pin_test_zero_callee_scalar_with_export(
                "s1_v2_linked",
                "s1_v2_id_fn",
                &linked_code,
                16,
                Some(&linked_exp),
            );
        let linked_subject = Subject::Linked {
            fn_name: "s1_v2_id_fn".to_string(),
            ssa_blake3: decode_hex_32(&linked_ssa, "ssa").unwrap(),
            elf_text_blake3: *blake3::hash(&linked_code).as_bytes(),
            stmt_blake3: decode_hex_32(&linked_stmt, "stmt").unwrap(),
            callee_count: 0,
        };
        let (linked_v2_json, linked_v2_b3) = build_v2_release_receipt_json_for_test(
            ApprovedSourceClosure::Linked,
            &linked_subject,
            &linked_exp,
            &linked_axioms,
        );
        let linked_receipt = VerifyLinkedPccReceipt {
            schema: PCC_LINKED_RECEIPT_SCHEMA.to_string(),
            status: "verified".to_string(),
            verified: true,
            trust_model: RELEASE_TRUST_MODEL.to_string(),
            fn_name: "s1_v2_id_fn".to_string(),
            depth: 1,
            ssa_blake3: linked_ssa,
            stmt_blake3: linked_stmt,
            semantics_blake3: PINNED_CALL_LINK_SEMANTICS_BLAKE3.to_string(),
            caller_len: linked_code.len(),
            linked_text_len: linked_code.len(),
            frame_bytes: 0,
            static_stack_bound_bytes: 16,
            linked_text_blake3: hash_pcc_text_bytes(&linked_code),
            raw_linked_text_blake3: blake3::hash(&linked_code).to_hex().to_string(),
            verified_linked_text_hex: bytes_to_hex(&linked_code),
            vaddr_start: Some(0x1010),
            vaddr_end: Some(0x1018),
            static_step_bound: Some(10),
            callees: Vec::new(),
            call_sites: Vec::new(),
            transitive_isa_required: Vec::new(),
            lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
            lean_ms: 50,
            axioms: linked_axioms.clone(),
            inclusive_resource_verified: true,
            entry_pre_nonvacuous_verified: true,
            base_olean_pins: std::collections::BTreeMap::new(),
            authenticated_base_olean_pins: None,
            independent_kernel_recheck: Some(crate::pcc_linked::LinkedNanodaReport {
                nanoda_passed: true,
                nanoda_ms: 40,
                nanoda_declarations_checked: 200,
                nanoda_stack_size_bytes: REQUIRED_NANODA_STACK_BYTES,
                leanchecker_paranoid_passed: true,
                leanchecker_paranoid_ms: 80,
                leanchecker_paranoid_sha256: PINNED_LEANCHECKER_PARANOID_435_SHA256.to_string(),
                leanexport_ms: 10,
                exported_bytes: 16384,
                export_blake3: linked_exp,
                export_format_version: "3.1.0".to_string(),
                axioms: linked_axioms,
                leanexport_sha256: PINNED_LEANEXPORT_435_SHA256.to_string(),
                nanoda_sha256: PINNED_NANODA_435_SHA256.to_string(),
            }),
            registered_in_store: false,
            registered_lean_module: None,
            store_index_blake3: None,
            release_receipt_blake3: None,
            release_receipt: None,
        };
        // Forged v1-only linked receipt claiming RELEASE_TRUST_MODEL without release_receipt -> MUST fail!
        let err_linked_forged = extract_verified_record_from_receipt_json_with_authority(
            &linked_elf,
            &linked_lv,
            &serde_json::to_string(&linked_receipt).unwrap(),
            true,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &linked_auth,
        )
        .expect_err("linked receipt with RELEASE_TRUST_MODEL without release_receipt MUST fail");
        assert_eq!(err_linked_forged.code, "E_PCC_INDEPENDENT_KERNEL_REQUIRED");

        // Valid v2 linked receipt -> MUST pass!
        let mut linked_v2_outer = serde_json::to_value(&linked_receipt).unwrap();
        linked_v2_outer["release_receipt_blake3"] = serde_json::json!(linked_v2_b3);
        linked_v2_outer["release_receipt"] = linked_v2_json;
        let linked_v2_rec = extract_verified_record_from_receipt_json_with_authority(
            &linked_elf,
            &linked_lv,
            &serde_json::to_string(&linked_v2_outer).unwrap(),
            true,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &linked_auth,
        )
        .expect("valid v2 linked receipt must pass under strict mode");
        assert!(linked_v2_rec.independent_kernel_verified);
        let _ = fs::remove_dir_all(&linked_store_dir);

        // -----------------------------------------------------------------
        // 3. StoreWorld PCC v2 triple-kernel receipt (built-in wire_echo_be, ssa_blake3: None)
        // -----------------------------------------------------------------
        let mut sw_exec = vec![0x90u8; 512];
        let mut sw_code = vec![0x90u8; 366];
        sw_code[0..9].copy_from_slice(&[0x53u8, 0x48, 0x83, 0xec, 0x60, 0x48, 0x83, 0xc4, 0x60]);
        sw_code[364] = 0x5b;
        sw_code[365] = 0xc3;
        sw_exec[32..32 + sw_code.len()].copy_from_slice(&sw_code);
        let mut sw_elf = make_standard_exec_elf(&sw_exec);
        sw_elf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
        let sw_lv = parse_elf64_loader_view(&sw_elf).expect("sw loader view");
        let sw_elf_b3 = blake3::hash(&sw_elf).to_hex().to_string();
        let (sw_dir, sw_auth) = pin_test_sw_wire_echo("s1_v2_sw_builtin", &sw_code);
        let sw_lean = render_store_world_pcc_lean_module(
            StoreWorldProgram::WireEchoBe,
            &sw_code,
            &sw_code,
            &[],
        )
        .expect("render wire_echo_be lean");
        let sw_stmt = blake3_domain(PCC_STORE_WORLD_STMT_DOMAIN, sw_lean.as_bytes());
        let sw_exp = blake3::hash(b"sw-export-ndjson").to_hex().to_string();
        let sw_axioms = vec!["propext".to_string(), "Quot.sound".to_string()];

        let sw_subject = Subject::StoreWorld {
            fn_name: "wire_echo_be".to_string(),
            ssa_blake3: [0u8; 32],
            elf_text_blake3: *blake3::hash(&sw_code).as_bytes(),
            stmt_blake3: decode_hex_32(&sw_stmt, "stmt").unwrap(),
        };
        let (sw_v2_json, sw_v2_b3) = build_v2_release_receipt_json_for_test(
            ApprovedSourceClosure::StoreWorld,
            &sw_subject,
            &sw_exp,
            &sw_axioms,
        );

        let sw_receipt = VerifyStoreWorldPccReceipt {
            schema: PCC_STORE_WORLD_RECEIPT_SCHEMA.to_string(),
            status: "verified".to_string(),
            verified: true,
            trust_model: RELEASE_TRUST_MODEL.to_string(),
            program: "wire_echo_be".to_string(),
            fn_name: "wire_echo_be".to_string(),
            ssa_blake3: None,
            stmt_blake3: sw_stmt,
            semantics_blake3: PINNED_STORE_WORLD_SEMANTICS_BLAKE3.to_string(),
            elf_blake3: sw_elf_b3,
            extraction_mode: Some(StoreWorldExtractionMode::StaticPvhVaddr),
            caller_len: sw_code.len(),
            linked_text_len: sw_code.len(),
            frame_bytes: 96,
            static_stack_bound_bytes: 104,
            linked_text_blake3: hash_pcc_text_bytes(&sw_code),
            raw_linked_text_blake3: blake3::hash(&sw_code).to_hex().to_string(),
            verified_linked_text_hex: bytes_to_hex(&sw_code),
            vaddr_start: 0x1020,
            vaddr_end: 0x1020 + sw_code.len() as u64,
            callees: Vec::new(),
            call_sites: Vec::new(),
            transitive_isa_required: Vec::new(),
            lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
            lean_ms: 42,
            axioms: sw_axioms.clone(),
            inclusive_resource_verified: true,
            entry_pre_nonvacuous_verified: true,
            base_olean_pins: std::collections::BTreeMap::new(),
            authenticated_base_olean_pins: None,
            independent_kernel_recheck: Some(
                crate::pcc_store_world::StoreWorldIndependentKernelReport {
                    nanoda_passed: true,
                    nanoda_ms: 120,
                    nanoda_declarations_checked: 4100,
                    nanoda_stack_size_bytes: REQUIRED_NANODA_STACK_BYTES,
                    leanexport_ms: 30,
                    exported_bytes: 131072,
                    export_blake3: sw_exp,
                    export_format_version: "3.1.0".to_string(),
                    axioms: sw_axioms,
                    leanexport_sha256: PINNED_LEANEXPORT_435_SHA256.to_string(),
                    nanoda_sha256: PINNED_NANODA_435_SHA256.to_string(),
                    leanchecker_paranoid_passed: true,
                    leanchecker_paranoid_ms: 210,
                    leanchecker_paranoid_sha256: PINNED_LEANCHECKER_PARANOID_435_SHA256.to_string(),
                    exported_theorem_roots: Vec::new(),
                },
            ),
            builtin_manifest_blake3: None,
            base_cert_blake3: None,
            release_receipt_blake3: None,
            release_receipt: None,
        };

        // Forged v1-only StoreWorld receipt claiming RELEASE_TRUST_MODEL without release_receipt -> MUST fail!
        let err_sw_forged = extract_verified_record_from_receipt_json_with_authority(
            &sw_elf,
            &sw_lv,
            &serde_json::to_string(&sw_receipt).unwrap(),
            true,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &sw_auth,
        )
        .expect_err("StoreWorld receipt with RELEASE_TRUST_MODEL without release_receipt MUST fail");
        assert_eq!(err_sw_forged.code, "E_PCC_INDEPENDENT_KERNEL_REQUIRED");

        // Valid v2 StoreWorld receipt -> MUST pass!
        let mut sw_v2_outer = serde_json::to_value(&sw_receipt).unwrap();
        sw_v2_outer["release_receipt_blake3"] = serde_json::json!(sw_v2_b3);
        sw_v2_outer["release_receipt"] = sw_v2_json;
        let sw_v2_rec = extract_verified_record_from_receipt_json_with_authority(
            &sw_elf,
            &sw_lv,
            &serde_json::to_string(&sw_v2_outer).unwrap(),
            true,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &sw_auth,
        )
        .expect("valid v2 StoreWorld receipt must pass under strict mode");
        assert!(sw_v2_rec.independent_kernel_verified);
        let _ = fs::remove_dir_all(&sw_dir);
    }

    #[test]
    #[ignore = "requires pinned Nix Lean 4.35 triple-kernel toolchain (run explicitly in self-hosted CI)"]
    fn s1_live_producer_to_pcc_report_and_linkset_v2_leaf_roundtrip() {
        use crate::linkset::{
            admit_linkset_with_receipts, compute_linkset_blake3, compute_pcc_receipt_blake3,
            compute_receipt_envelope_blake3, AdmitPolicy, LinkNode, LinksetManifest,
            NodeReceiptAttestation, NodeReceiptBinding, OomSuccessRegion, PccReceiptBundle,
            TargetFabric, TrustedNodeCommitment, VerifyTier, LINKSET_SCHEMA,
            PCC_CHECKER_ID_LEAN435_V1, PCC_RECEIPT_BUNDLE_SCHEMA,
        };
        use crate::pcc_elf::{LeanTrustOptions, DEFAULT_LEAN_BIN};
        use crate::pcc_leaf::{run_verify_leaf_pcc, LeafElfTarget, VerifyLeafPccArgs};

        let tmp = std::env::temp_dir().join(format!(
            "noble-pcc-s1-live-roundtrip-{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&tmp);
        fs::create_dir_all(&tmp).expect("mkdir live roundtrip tmp");

        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let fnv = reg.find_by_name("fnv1a_hash_u8").expect("fnv1a_hash_u8");
        let leaf_bytes = &fnv.text_bytes;
        let mut exec = vec![0x90u8; 256];
        exec[0x20..0x20 + leaf_bytes.len()].copy_from_slice(leaf_bytes);
        let mut pvh_elf = make_standard_exec_elf(&exec);
        pvh_elf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());

        let elf_path = tmp.join("fnv1a_pvh.elf");
        let receipt_path = tmp.join("fnv1a_receipt.json");
        let manifest_path = tmp.join("fnv1a_leaf_manifest.json");
        fs::write(&elf_path, &pvh_elf).expect("write test PVH ELF");

        let proof_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../verification/gpu-lower/proofs");

        // 1. Run REAL live triple-kernel producer (`verify-leaf-pcc --independent-kernel`)!
        let live_receipt = run_verify_leaf_pcc(&VerifyLeafPccArgs {
            leaf: LeafKernel::Fnv1aHashU8,
            elf_path: elf_path.clone(),
            target: LeafElfTarget::Vaddr(0x1020),
            proof_dir,
            lean_bin: PathBuf::from(DEFAULT_LEAN_BIN),
            olean_dir: None,
            out_path: Some(receipt_path.clone()),
            write_leaf_manifest: Some(manifest_path.clone()),
            expected_leaf_manifest_blake3: Some("absent".to_string()),
            independent_kernel: true,
            timeout_ms: 300_000,
            trust: LeanTrustOptions::default(),
        })
        .expect("live run_verify_leaf_pcc MUST succeed under pinned Lean 4.35 triple-kernel custody");

        assert_eq!(live_receipt.trust_model, RELEASE_TRUST_MODEL);
        let embedded = live_receipt
            .release_receipt
            .as_ref()
            .expect("live v2 leaf receipt MUST embed full ReleaseReceipt");
        assert_eq!(
            live_receipt.release_receipt_blake3.as_deref(),
            Some(embedded.receipt_blake3())
        );
        assert!(embedded.con_ron_declarations_checked() > 0);

        let disk_json = fs::read_to_string(&receipt_path).expect("read serialized live receipt");
        let manifest_pin = live_receipt
            .leaf_manifest_blake3
            .as_deref()
            .expect("live run_verify_leaf_pcc MUST publish leaf_manifest_blake3");

        // 2. Feed EXACT on-disk serialized JSON into `pcc_report` (`require_independent_kernel = true`)!
        let pinned_leaf_manifest =
            PinnedLeafProvenanceManifest::load_pinned(&manifest_path, manifest_pin)
                .expect("load pinned leaf manifest written by producer");
        let authority =
            PinnedLayoutAuthority::builtins_only().with_leaf_manifest(Some(pinned_leaf_manifest));
        let lv = parse_elf64_loader_view(&pvh_elf).expect("parse loader view");
        let verified_rec = extract_verified_record_from_receipt_json_with_authority(
            &pvh_elf,
            &lv,
            &disk_json,
            true,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect("pcc_report MUST accept live triple-kernel v2 leaf receipt in strict mode");
        assert!(verified_rec.independent_kernel_verified);
        let cov = compute_coverage_report(&pvh_elf, vec![verified_rec]).expect("coverage report");
        assert!(cov.provenance_verified);
        assert_eq!(cov.verified_exec_bytes, leaf_bytes.len() as u64);

        // 3. Feed EXACT on-disk serialized JSON into `linkset` (`require_independent_kernel = true`)!
        let pcc_val: serde_json::Value =
            serde_json::from_str(&disk_json).expect("parse disk receipt JSON");
        let code_blake3 = blake3::hash(leaf_bytes).to_hex().to_string();
        let receipt_blake3 =
            compute_pcc_receipt_blake3(&pcc_val).expect("compute pcc receipt blake3");
        let contract_id = blake3::hash(b"s1:live:fnv1a:contract").to_hex().to_string();
        let abi_id = blake3::hash(b"s1:live:fnv1a:abi").to_hex().to_string();
        let impl_cert_blake3 = blake3::hash(b"s1:live:fnv1a:impl_cert").to_hex().to_string();
        let binding = NodeReceiptBinding {
            impl_id: "impl_live_fnv1a_v2".to_string(),
            contract_id: contract_id.clone(),
            abi_id: abi_id.clone(),
            target_fabric: TargetFabric::X86_64,
            expected_artifact_blake3: code_blake3.clone(),
            impl_cert_blake3: impl_cert_blake3.clone(),
            isa_required: vec![],
            max_stack_bytes: 0,
            clobbers: vec![],
            step_grade: None,
        };
        let env_b3 = compute_receipt_envelope_blake3(
            &binding,
            &code_blake3,
            PCC_LEAF_RECEIPT_SCHEMA,
            &receipt_blake3,
            PCC_CHECKER_ID_LEAN435_V1,
            VerifyTier::T1NativeBytes,
        )
        .expect("envelope blake3");
        let bundle = PccReceiptBundle {
            schema: PCC_RECEIPT_BUNDLE_SCHEMA.to_string(),
            impl_id: binding.impl_id.clone(),
            contract_id: binding.contract_id.clone(),
            abi_id: binding.abi_id.clone(),
            target_fabric: TargetFabric::X86_64,
            artifact_blake3: code_blake3.clone(),
            impl_cert_blake3: impl_cert_blake3.clone(),
            receipt_envelope_blake3: env_b3.clone(),
            isa_required: vec![],
            max_stack_bytes: 0,
            clobbers: vec![],
            step_grade: None,
            pcc_receipt: pcc_val.clone(),
        };
        let commitment = TrustedNodeCommitment {
            impl_id: binding.impl_id.clone(),
            contract_id: binding.contract_id.clone(),
            abi_id: binding.abi_id.clone(),
            artifact_blake3: code_blake3.clone(),
        };
        let bundle_json = serde_json::to_string(&bundle).expect("serialize bundle");
        let attested = NodeReceiptAttestation::verify_from_trusted_commitment_bundle_json(
            &bundle_json,
            &env_b3,
            &commitment,
            true,
        )
        .expect("linkset MUST accept live triple-kernel v2 leaf receipt bundle in strict mode");
        assert_eq!(attested.trust_model(), RELEASE_TRUST_MODEL);

        let mut manifest = LinksetManifest {
            schema: LINKSET_SCHEMA.to_string(),
            root_idx: 0,
            nodes: vec![LinkNode {
                impl_id: binding.impl_id.clone(),
                spec_id: None,
                contract_id: binding.contract_id.clone(),
                abi_id: binding.abi_id.clone(),
                artifact_blake3: Some(code_blake3.clone()),
                receipt_blake3: Some(receipt_blake3.clone()),
                target_fabric: TargetFabric::X86_64,
                tier: VerifyTier::T1NativeBytes,
                isa_required: vec![],
                checker_id: PCC_CHECKER_ID_LEAN435_V1.to_string(),
                max_stack_bytes: 0,
                live_stack_bytes: 0,
                clobbers: vec![],
                step_grade: None,
                caps: vec![],
                oom_success_region: OomSuccessRegion::default(),
                repr_id: None,
                repr_descriptor: None,
                rx_pages: vec![0],
                rx_bytes: leaf_bytes.len() as u64,
                arena_bytes: 0,
                rank: 0,
                callee_assumptions: vec![],
            }],
            edges: vec![],
            rx_page_budget: 4,
            rx_page_size: Some(4096),
            rx_byte_budget: Some(16384),
            heap_budget: 0,
            max_instances: 1,
            root_max_stack_bytes: Some(1024),
            state_token_aliases: vec![],
            linkset_blake3: None,
        };
        manifest.linkset_blake3 = Some(compute_linkset_blake3(&manifest));
        let policy = AdmitPolicy {
            allowed_tiers: vec![VerifyTier::T1NativeBytes],
            banned_checkers: vec![],
            revoked_impls: vec![],
            isa_profile: vec![],
        };
        let admitted = admit_linkset_with_receipts(&manifest, &policy, &[attested], true)
            .expect("linkset admission MUST succeed for live v2 triple-kernel leaf receipt");
        assert!(admitted.admitted);
        assert!(admitted.certificate_bundles_verified);
        assert_eq!(admitted.status, "admitted");

        // 4. Verify live in-process serialization preserves full v2 `release_receipt`!
        let in_proc_val = serde_json::to_value(&live_receipt).expect("serialize live receipt");
        assert_eq!(in_proc_val, pcc_val);

        // 5. Negative control on REAL live disk JSON: stripping release_receipt + release_receipt_blake3
        //    while keeping RELEASE_TRUST_MODEL MUST fail closed in BOTH `pcc_report` and `linkset`!
        let mut stripped = pcc_val;
        stripped.as_object_mut().unwrap().remove("release_receipt");
        stripped
            .as_object_mut()
            .unwrap()
            .remove("release_receipt_blake3");
        let stripped_json = serde_json::to_string(&stripped).unwrap();
        let err_report_stripped = extract_verified_record_from_receipt_json_with_authority(
            &pvh_elf,
            &lv,
            &stripped_json,
            true,
            StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect_err("stripping release_receipt from live v2 receipt MUST fail closed in pcc_report");
        assert_eq!(
            err_report_stripped.code,
            "E_PCC_INDEPENDENT_KERNEL_REQUIRED"
        );

        let stripped_b3 = compute_pcc_receipt_blake3(&stripped).unwrap();
        let stripped_env = compute_receipt_envelope_blake3(
            &binding,
            &code_blake3,
            PCC_LEAF_RECEIPT_SCHEMA,
            &stripped_b3,
            PCC_CHECKER_ID_LEAN435_V1,
            VerifyTier::T1NativeBytes,
        )
        .unwrap();
        let stripped_bundle = PccReceiptBundle {
            receipt_envelope_blake3: stripped_env.clone(),
            pcc_receipt: stripped,
            ..bundle
        };
        NodeReceiptAttestation::verify_from_trusted_commitment_bundle_json(
            &serde_json::to_string(&stripped_bundle).unwrap(),
            &stripped_env,
            &commitment,
            true,
        )
        .expect_err("stripping release_receipt from live v2 receipt MUST fail closed in linkset");

        let _ = fs::remove_dir_all(&tmp);
    }
}
