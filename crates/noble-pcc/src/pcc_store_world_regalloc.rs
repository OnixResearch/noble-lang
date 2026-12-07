#![forbid(unsafe_code)]
//! Round 5 Track 1: TRUSTED Consumer-Owned Register-Allocated `StoreWorld` Proof-Carrying Code
//! Verifier (`noble-pcc verify-store-world-regalloc-pcc`).
//!
//! **Strict TCB Architecture (`AGENTS.md §3`):**
//! - `crates/noble-pcc` has **EXCLUSIVE** ownership of Lean theorem statement generation and
//!   ELF64 acceptance (`noble-lower` NEVER emits Lean source or proof tactics, and `noble-pcc`
//!   NEVER depends on or invokes `noble-lower`).
//! - Verification flow (`verify-store-world-regalloc-pcc`):
//!   1. Independently parses `--ssa <FILE.nssa>` via `noble-ssa` (`parse_store_world_ssa`),
//!      rejecting non-leaf programs (`E_PCC_REGALLOC_NON_LEAF`).
//!   2. Strictly parses `--alloc-map <FILE.json>` as data-only JSON (`parse_strict_json_object` +
//!      `#[serde(deny_unknown_fields)]`), exhaustively validating every field with ZERO `..`
//!      struct wildcards and independently verifying constant-folded/dead/materialized slot
//!      claims against the parsed `.nssa` AST (`E_PCC_REGALLOC_ALLOC_MAP_INVALID`).
//!   3. Independently extracts loader-view executable `PT_LOAD` (`PF_X`) symbol bytes from
//!      `--elf <FILE.elf>` via `extract_elf_dynamic_symbol_text_loader_view_only`.
//!   4. Emits a consumer-owned Lean 4.35 proof module importing `X86_64RegAllocSem`, proving
//!      `validateRegAllocProg regallocPlan regallocProg regallocElfBytes = true := rfl` and
//!      instantiating `X86_64RegAllocSem.validateRegAllocProg_sound` directly on the extracted
//!      ELF64 `.text` bytes (`<= 32 B` chunks for strict 8 MiB `nanoda_bin` stack).
//!   5. Compiles `X86_64RegAllocSem.olean` and the consumer module strictly inside a private
//!      temp/cache directory (NEVER writing `.olean` files into `verification/gpu-lower/proofs/`),
//!      auditing `#print axioms ⊆ ["propext", "Classical.choice", "Quot.sound"]`.
//!   6. When `--independent-kernel` is passed, runs BOTH:
//!      - `leanexport` + `nanoda_bin` (strict `8_388_608` byte stack, `unpermitted_axiom_hard_error: true`), AND
//!      - `leanchecker-paranoid --fresh --verbose <Module>`.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{BufRead as _, BufReader, Read as _};
#[cfg(unix)]
use std::os::unix::fs::{DirBuilderExt as _, PermissionsExt as _};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use serde::{Deserialize, Serialize};

use noble_ssa::ir::blake3_domain;
use noble_ssa::nssa_call_ir::{
    parse_strict_json_object, Blake3Hex, BuiltinCalleeKind, CalleeRegistry, LoadWidth,
    ResolvedCallee, ScalarBinOp,
};
use noble_ssa::nssa_store_world_ir::{
    compute_portable_store_world_prog_blake3, parse_store_world_ssa_with_exact_imports,
    parse_store_world_ssa_with_sw_store, resolve_and_validate_builtin_callee, MemRegionClass,
    ResolvedStoreWorldCallee, ResolvedSwImport, StoreWidth, StoreWorldCalleeOrigin,
    StoreWorldCalleeRecord, StoreWorldCalleeStore, StoreWorldEntryPre, StoreWorldSsaProgram,
    StoreWorldStmt, UnifiedStoreWorldCallee,
};
use noble_ssa::os_roles::{
    ExactImportCatalog, OwnedEffectSet, ParamContractKind, PermitConsumptionSpec,
    PermitProductionSpec, PortableSwContract, SwImportId,
};
use noble_ssa::pcc_ssa::{hash_pcc_text_bytes, PccElfError};

use crate::pcc_elf::{
    apply_scrubbed_lean_env_with_paths, extract_elf_dynamic_symbol_text_loader_view_only,
    resolve_and_verify_independent_kernel_tools, LeanTrustOptions, MAX_PCC_LINKED_TEXT_BYTES,
};
use crate::pcc_linked::validate_leanchecker_paranoid_output;
use crate::pcc_store_world::{
    compute_store_world_contract_core_digest, read_and_hash_store_world_semantics_snapshot,
    validate_callee_store_pin, verify_and_read_sw_callee_olean_binding_with_trust,
    AdmittedStoreWorldCalleeOlean, AuthenticatedSwCalleeBinding, CanonicalStoreWorldCalleeIds,
    DeriveValidateSwCalleeIdsInput, PINNED_STORE_WORLD_SEMANTICS_BLAKE3,
};
use crate::release::check::{
    classify_trust_model, BoundObligation, DevDiagnostic, ReleaseChecker,
    StoreWorldRegallocLinkedObligationInput,
};
use crate::release::custody::{
    ApprovedSourceClosure, CustodyMode, PinnedToolchain, ReleaseBasePin,
    LEGACY_DUAL_KERNEL_TRUST_MODEL, REGALLOC_LINKED_LEAN_MODULES, RELEASE_TRUST_MODEL,
};
use crate::release::receipt::ReleaseReceipt;

/// Receipt schema tag for `verify-store-world-regalloc-pcc`.
pub const PCC_REGALLOC_RECEIPT_SCHEMA: &str = "noble-pcc-store-world-regalloc-verify/v1";

/// Expected data-only allocation map schema emitted by leaf `noble-lower compile-store-world-regalloc`.
pub const REGALLOC_ALLOC_MAP_SCHEMA: &str = "noble-regalloc-map/v1";

/// Expected data-only allocation & placement map schema emitted by linked
/// `noble-lower compile-store-world-regalloc --canonical-linked-pcc`.
pub const REGALLOC_LINKED_ALLOC_MAP_SCHEMA: &str = "noble-regalloc-linked-map/v1";

/// Maximum frame size supported by `X86_64RegAllocLinkedSem` (32 KiB, 8-byte aligned).
pub const MAX_CANONICAL_LINKED_FRAME_BYTES: usize = 32_768;

/// Honest component verification scope tags (explicitly distinct from shipping PVH boot admission).
pub const REGALLOC_VERIFICATION_SCOPE_LEAF: &str = "component_elf_so_regalloc_leaf";
pub const REGALLOC_VERIFICATION_SCOPE_LINKED: &str = "component_elf_so_regalloc_linked";

/// Domain tag for hashing consumer-generated leaf regalloc Lean proof statements (`stmt_blake3`).
pub const PCC_REGALLOC_STMT_DOMAIN: &str = "noble-pcc-regalloc-stmt/v1";

/// Domain tag for hashing consumer-generated linked regalloc Lean proof statements (`stmt_blake3`).
pub const PCC_REGALLOC_LINKED_STMT_DOMAIN: &str = "noble-pcc-regalloc-linked-stmt/v1";

/// Domain tag for hashing `X86_64RegAllocSem.lean` (`semantics_blake3`).
pub const PCC_REGALLOC_SEMANTICS_DOMAIN: &str = "noble-pcc-regalloc-semantics/v1";

/// Domain tag for hashing the 12-module `X86_64RegAllocLinkedSem` closure (`semantics_blake3`).
pub const PCC_REGALLOC_LINKED_SEMANTICS_DOMAIN: &str = "noble-pcc-regalloc-linked-semantics/v1";

/// Compiled-in BLAKE3 pin of `verification/gpu-lower/proofs/X86_64RegAllocSem.lean`.
pub const PINNED_REGALLOC_SEMANTICS_BLAKE3: &str =
    "50e00d5978c9dcb1f43b568d1b9ecb51e7ba4b577eab14aeccdb3d457f2b1712";

/// Compiled-in BLAKE3 pin of the 12-module `X86_64RegAllocLinkedSem` Lean semantics closure.
pub const PINNED_REGALLOC_LINKED_SEMANTICS_BLAKE3: &str =
    "e7e7675ec8c88884c4dc2b3f3a903a20b69fc9ab2014907d39614bd73e382d39";

/// Strict 8 MiB stack size enforced for `nanoda_bin` (`AGENTS.md §5.1`).
pub const REGALLOC_NANODA_STACK_BYTES: u64 = 8_388_608;

/// Chunk size (bytes) for Lean `List (List UInt8)` byte literals (`O(N)` 8 MiB `nanoda_bin`).
pub const REGALLOC_LEAN_CHUNK_BYTES: usize = 32;

/// Default Lean 4.35 verification timeout (ms).
pub const DEFAULT_REGALLOC_LEAN_TIMEOUT_MS: u64 = 180_000;

/// Minimum timeout (ms) for independent dual-kernel replay (`leanchecker-paranoid --fresh`).
pub const DEFAULT_REGALLOC_INDEPENDENT_KERNEL_TIMEOUT_MS: u64 = 300_000;

/// Maximum buffered stdout/stderr bytes per diagnostic subprocess in `run_cmd_timeout` (16 MiB).
pub const MAX_REGALLOC_SUBPROCESS_OUTPUT_BYTES: usize = 16 * 1024 * 1024;

/// Maximum buffered stdout bytes for `leanexport` NDJSON proof closure (256 MiB).
pub const MAX_REGALLOC_LEANEXPORT_OUTPUT_BYTES: usize = 256 * 1024 * 1024;

/// Exact 9-register allocatable pool in `X86_64RegAllocSem.lean`.
const ALLOCATABLE_REG_NAMES: &[&str] = &[
    "r8", "r9", "r10", "r11", "rbx", "r12", "r13", "r14", "r15",
];

/// Callee-saved subset of `ALLOCATABLE_REG_NAMES`.
const CALLEE_SAVED_ALLOC_REGS: &[&str] = &["rbx", "r12", "r13", "r14", "r15"];

static REGALLOC_TEMP_SEQ: AtomicU64 = AtomicU64::new(1);

// ============================================================================
// Strictly Data-Only Allocation Map Input Types (ZERO `..` Wildcards!)
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum RegallocAllocSlotLoc {
    Reg { reg: String },
    Spill { disp8: u32, fits_disp8: bool },
    Const { value: u64 },
    FusedCond,
    Dead,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct RegallocAllocSlotEntry {
    pub slot: usize,
    #[serde(flatten)]
    pub location: RegallocAllocSlotLoc,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RegallocAllocMapInput {
    pub schema: String,
    pub fn_name: String,
    pub ssa_blake3: String,
    pub num_slots: usize,
    pub ret_slot: usize,
    pub slot_locations: Vec<RegallocAllocSlotEntry>,
    pub callee_saved_pushed: Vec<String>,
    pub frame_bytes: usize,
    pub static_stack_bound_bytes: usize,
    pub reg_pool: Vec<String>,
    pub regs_allocated: usize,
    pub spilled_slots: usize,
    pub spill_frame_slots: usize,
    pub const_folded_slots: usize,
    pub fused_cond_slots: usize,
    pub dead_slots: usize,
}

/// Strictly data-only emit-mode tag inside `noble-regalloc-linked-map/v1`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum RegallocEmitModeInput {
    OptimizedLeaf,
    CanonicalLinkedPcc,
}

/// Typed selector domain identifying how a placed callee binds to caller `call`/`call_sw` sites.
/// `SwImportId` and `RawTextBlake3` are strictly separate domains and NEVER interchangeable!
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum RegallocCalleeSelectorKindInput {
    SwImportId,
    RawTextBlake3,
}

/// Typed ABI kind of a placed callee in a linked regalloc image.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum RegallocCalleeAbiKindInput {
    StackStoreWorld,
    RegallocStoreWorld,
    BuiltinLeaf,
}

/// Canonical linked per-slot storage home (`noble-regalloc-linked-map/v1`):
/// zero `FusedCond`, zero `Dead`, explicit `disp: u32` (`8..=32768`, 8B-aligned).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum RegallocLinkedSlotLocInput {
    Reg { reg: String },
    Spill { disp: u32, fits_disp8: bool },
    Const { value: u64 },
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct RegallocLinkedSlotEntryInput {
    pub slot: usize,
    #[serde(flatten)]
    pub location: RegallocLinkedSlotLocInput,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RegallocLinkedCalleePlacementInput {
    pub callee_idx: usize,
    pub name: String,
    pub selector_kind: RegallocCalleeSelectorKindInput,
    pub callee_hash: String,
    pub abi_kind: RegallocCalleeAbiKindInput,
    pub target_offset: usize,
    pub byte_len: usize,
    pub arity: usize,
    pub static_stack_bytes: usize,
    pub raw_text_blake3: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RegallocLinkedAllocMapInput {
    pub schema: String,
    pub emit_mode: RegallocEmitModeInput,
    pub fn_name: String,
    pub ssa_blake3: String,
    pub arg_count: usize,
    pub num_slots: usize,
    pub ret_slot: usize,
    pub slot_locations: Vec<RegallocLinkedSlotEntryInput>,
    pub callee_saved_pushed: Vec<String>,
    pub frame_bytes: usize,
    pub max_spill_off: u32,
    pub wide_spills_triggered: bool,
    pub caller_stack_bytes: usize,
    pub max_child_call_stack_bytes: usize,
    pub static_stack_bound_bytes: usize,
    pub pre_call_rsp_16_aligned: bool,
    pub reg_pool: Vec<String>,
    pub regs_allocated: usize,
    pub spilled_slots: usize,
    pub spill_frame_slots: usize,
    pub const_folded_slots: usize,
    pub callee_placements: Vec<RegallocLinkedCalleePlacementInput>,
}

/// CLI / library arguments for `verify-store-world-regalloc-pcc`.
#[derive(Clone, Debug)]
pub struct VerifyStoreWorldRegallocPccArgs {
    pub ssa_path: PathBuf,
    pub elf_path: PathBuf,
    pub alloc_map_path: PathBuf,
    pub out_lean: Option<PathBuf>,
    pub elf_symbol: Option<String>,
    pub callee_store: Option<PathBuf>,
    pub expected_callee_store_blake3: Option<String>,
    pub require_pinned_store: bool,
    pub proof_dir: PathBuf,
    pub lean_bin: PathBuf,
    pub olean_dir: Option<PathBuf>,
    pub independent_kernel: bool,
    pub timeout_ms: u64,
    pub trust: LeanTrustOptions,
}

/// Independent triple-kernel recheck report (`nanoda_bin` 8 MiB + `con-ron --verified` +
/// `leanchecker-paranoid --fresh`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct RegallocIndependentKernelReport {
    pub nanoda_passed: bool,
    pub nanoda_ms: u64,
    pub nanoda_declarations_checked: usize,
    pub nanoda_stack_size_bytes: u64,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub con_ron_passed: Option<bool>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub con_ron_ms: Option<u64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub con_ron_declarations_checked: Option<usize>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub con_ron_sha256: Option<String>,
    pub leanexport_ms: u64,
    pub exported_bytes: usize,
    pub export_blake3: String,
    pub export_format_version: String,
    pub axioms: Vec<String>,
    pub leanexport_sha256: String,
    pub nanoda_sha256: String,
    pub leanchecker_paranoid_passed: bool,
    pub leanchecker_paranoid_ms: u64,
    pub leanchecker_paranoid_sha256: String,
}

/// Domain tag for deriving canonical portable `spec_id` from a certified `StoreWorldCalleeRecord`
/// when resolving exact `SwImportId` (`noble-sw-import/v2`) imports against an authenticated store.
pub const PCC_SW_STORE_PORTABLE_SPEC_DOMAIN: &str = "noble-sw-store-portable-spec/v1";

/// Canonical contract name committed inside store-derived `SwImportId` (`noble-sw-import/v2`).
pub const PCC_SW_STORE_CANONICAL_CONTRACT_NAME: &str =
    "noble-sw-store-canonical-contract/v1";

/// Verification receipt returned by `verify-store-world-regalloc-pcc`.
///
/// `Serialize` ONLY (NO `Deserialize`) because it carries a live `Option<ReleaseReceipt>` on
/// triple-kernel release certification runs; JSON consumers MUST parse the `release_receipt` field
/// as `UntrustedReceipt` and revalidate via `UntrustedReceipt::revalidate_against`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifyStoreWorldRegallocPccReceipt {
    pub schema: String,
    pub status: String,
    pub verified: bool,
    pub verification_scope: String,
    pub trust_model: String,
    pub fn_name: String,
    pub elf_symbol: String,
    pub ssa_blake3: String,
    pub alloc_map_blake3: String,
    pub caller_text_len: usize,
    pub whole_linked_text_len: usize,
    pub elf_text_len: usize,
    pub elf_text_blake3: String,
    pub raw_text_blake3: String,
    pub stmt_blake3: String,
    pub semantics_blake3: String,
    pub lean_module: String,
    pub compact_num_slots: usize,
    pub compact_ret_slot: usize,
    pub frame_bytes: usize,
    pub static_stack_bound_bytes: usize,
    pub callee_count: usize,
    pub callee_saved_pushed: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub callee_store_blake3: Option<String>,
    pub lean_binary_sha256: String,
    pub lean_ms: u64,
    pub axioms: Vec<String>,
    pub independent_kernel_recheck: Option<RegallocIndependentKernelReport>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub release_receipt_blake3: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub release_receipt: Option<ReleaseReceipt>,
}

// ============================================================================
// Consumer-Owned RegAlloc IR (`X86_64RegAllocSem` Plan + Program)
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum LeanGpr {
    R8,
    R9,
    R10,
    R11,
    Rbx,
    R12,
    R13,
    R14,
    R15,
}

impl LeanGpr {
    fn parse_allocatable(name: &str) -> Option<Self> {
        match name {
            "r8" => Some(Self::R8),
            "r9" => Some(Self::R9),
            "r10" => Some(Self::R10),
            "r11" => Some(Self::R11),
            "rbx" => Some(Self::Rbx),
            "r12" => Some(Self::R12),
            "r13" => Some(Self::R13),
            "r14" => Some(Self::R14),
            "r15" => Some(Self::R15),
            _ => None,
        }
    }

    const fn lean_ident(self) -> &'static str {
        match self {
            Self::R8 => ".r8",
            Self::R9 => ".r9",
            Self::R10 => ".r10",
            Self::R11 => ".r11",
            Self::Rbx => ".rbx",
            Self::R12 => ".r12",
            Self::R13 => ".r13",
            Self::R14 => ".r14",
            Self::R15 => ".r15",
        }
    }

    const fn is_callee_saved(self) -> bool {
        matches!(
            self,
            Self::Rbx | Self::R12 | Self::R13 | Self::R14 | Self::R15
        )
    }

    const fn is_ext(self) -> bool {
        !matches!(self, Self::Rbx)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum LeanSlotLoc {
    Reg(LeanGpr),
    Spill(u32),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum LeanLinkedSlotLoc {
    Reg(LeanGpr),
    Spill(u32),
    Const(u64),
}

/// Private-constructor proof witness for a single-read authenticated `StoreWorldCalleeStore`
/// loaded BEFORE `.nssa` parsing and leaf/linked classification (NO `Deserialize`, NO `Default`).
#[derive(Clone, Debug)]
pub(crate) struct CheckedCalleeStoreSnapshot {
    store: StoreWorldCalleeStore,
    store_blake3: String,
    pinned: bool,
}

impl CheckedCalleeStoreSnapshot {
    pub(crate) fn store(&self) -> &StoreWorldCalleeStore {
        &self.store
    }

    pub(crate) fn blake3(&self) -> &str {
        &self.store_blake3
    }

    pub(crate) fn is_pinned(&self) -> bool {
        self.pinned
    }
}

/// Load ONE single-read authenticated `StoreWorldCalleeStore` snapshot BEFORE `.nssa` parsing
/// and leaf/linked classification.
///
/// Enforces Astra Amendment #3:
/// - Rejects disk-smuggled `StoreWorldCalleeOrigin::Builtin` records (`E_SW_STORE_BUILTIN_FORBIDDEN`),
/// - In release custody (`--independent-kernel` without dev unpinned overrides), UNCONDITIONALLY
///   requires `--expected-callee-store-blake3` even when `--require-pinned-store` is omitted!
pub(crate) fn load_and_authenticate_callee_store_snapshot(
    callee_store_path: Option<&Path>,
    expected_callee_store_blake3: Option<&str>,
    require_pinned_store: bool,
    is_release_custody: bool,
) -> Result<Option<CheckedCalleeStoreSnapshot>, PccElfError> {
    let loaded = match callee_store_path {
        Some(path) => {
            let (store, b3) = StoreWorldCalleeStore::load_from_path_with_blake3(path)
                .map_err(|e| PccElfError::new(e.code, e.message))?;
            Some((store, b3))
        }
        None => None,
    };

    // Strict fail-closed store pinning: release custody ALWAYS requires a consumer-authorized
    // BLAKE3 pin even when `--require-pinned-store` is omitted; non-release invocations ALSO
    // require a pin whenever `--callee-store` is supplied (`allow_unpinned_callee_store = false`).
    let actual_b3 = loaded.as_ref().map(|(_, b3)| b3.as_str());
    validate_callee_store_pin(
        actual_b3,
        expected_callee_store_blake3,
        require_pinned_store || is_release_custody,
        false,
    )?;

    Ok(loaded.map(|(store, store_blake3)| CheckedCalleeStoreSnapshot {
        store,
        store_blake3,
        pinned: expected_callee_store_blake3.is_some(),
    }))
}

/// Authenticated placed callee resolved independently by `noble-pcc` for a linked regalloc caller.
#[derive(Clone, Debug)]
pub(crate) enum VerifiedLinkedCalleeKind {
    BuiltinFnv1a {
        raw_text_blake3: String,
    },
    StackStoreWorld {
        binding: Box<AuthenticatedSwCalleeBinding>,
        selector_kind: RegallocCalleeSelectorKindInput,
        call_site_hash: String,
    },
}

#[derive(Clone, Debug)]
pub(crate) struct VerifiedLinkedRegallocCallee {
    pub(crate) callee_idx: usize,
    pub(crate) target_offset: usize,
    pub(crate) static_stack_bytes: usize,
    pub(crate) kind: VerifiedLinkedCalleeKind,
}

/// Private-constructor validated linked regalloc plan + authenticated callees + transitive
/// `.olean`s (NO `Deserialize`, NO `Default`).
#[derive(Clone, Debug)]
pub(crate) struct ValidatedLinkedRegallocPlan {
    arg_count: usize,
    num_slots: usize,
    slot_locs: Vec<LeanLinkedSlotLoc>,
    saved_callee_regs: Vec<LeanGpr>,
    frame_bytes: usize,
    static_stack_bound_bytes: usize,
    caller_text_len: usize,
    whole_linked_text_len: usize,
    callees: Vec<VerifiedLinkedRegallocCallee>,
    admitted_sw_oleans: Vec<AdmittedStoreWorldCalleeOlean>,
}

impl ValidatedLinkedRegallocPlan {
    pub(crate) fn frame_bytes(&self) -> usize {
        self.frame_bytes
    }

    pub(crate) fn static_stack_bound_bytes(&self) -> usize {
        self.static_stack_bound_bytes
    }

    pub(crate) fn caller_text_len(&self) -> usize {
        self.caller_text_len
    }

    pub(crate) fn whole_linked_text_len(&self) -> usize {
        self.whole_linked_text_len
    }

    pub(crate) fn callees(&self) -> &[VerifiedLinkedRegallocCallee] {
        &self.callees
    }

    pub(crate) fn admitted_sw_oleans(&self) -> &[AdmittedStoreWorldCalleeOlean] {
        &self.admitted_sw_oleans
    }
}

/// Ordered element inside `raChildLinkedCallees_<tag>` audited structurally by `ExportDag`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum RenderedTransitiveChildMeta {
    StoreWorld {
        lean_callee_fn: String,
        target_offset: usize,
    },
    BuiltinFnv1a {
        target_offset: usize,
        raw_text_blake3: String,
    },
}

/// Ordered element inside top-level `raCallees` audited structurally by `ExportDag`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum RenderedDirectCalleeMeta {
    StackStoreWorld {
        lean_callee_fn: String,
        target_offset: usize,
        retag_hash: Option<String>,
    },
    BuiltinFnv1a {
        target_offset: usize,
        raw_text_blake3: String,
    },
}

/// Metadata for one consumer-emitted child binding theorem (`sw_ra_callee_binding_<tag>`),
/// used by `release/check.rs` to audit every binding let-value, conjunct, and child byte-chunk
/// definition in `ExportDag` without re-deriving tag structure.
#[derive(Clone, Debug)]
pub(crate) struct RenderedChildBindingMeta {
    pub(crate) tag: String,
    pub(crate) binding_theorem: String,
    pub(crate) lean_callee_fn: String,
    pub(crate) target_offset: usize,
    pub(crate) raw_text_blake3: String,
    pub(crate) arity: usize,
    pub(crate) text_bytes: Vec<u8>,
    pub(crate) transitive_children: Vec<RenderedTransitiveChildMeta>,
}

/// Complete consumer-rendered linked regalloc Lean 4.35 module + metadata for `ExportDag` audit.
#[derive(Clone, Debug)]
pub(crate) struct RenderedRegallocLinkedModule {
    pub(crate) mod_name: String,
    pub(crate) lean_source: String,
    pub(crate) stmt_blake3: String,
    pub(crate) child_bindings: Vec<RenderedChildBindingMeta>,
    pub(crate) direct_callees: Vec<RenderedDirectCalleeMeta>,
    pub(crate) print_axioms_targets: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct ConsumerRegAllocPlan {
    slot_locs: Vec<LeanSlotLoc>,
    saved_callee_regs: Vec<LeanGpr>,
    frame_bytes: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum LeanRegAllocStmt {
    Nop,
    SetConst { dst: usize, imm: u64 },
    Copy { dst: usize, src: usize },
    BinOp { op: ScalarBinOp, dst: usize, lhs: usize, rhs: usize },
    BinOpImm { op: ScalarBinOp, dst: usize, lhs: usize, imm: u64 },
    Load64 { dst: usize, base: usize, idx: usize },
    Store64 { base: usize, idx: usize, val: usize },
    IfNz { cond: usize, then_body: Box<LeanRegAllocStmt>, else_body: Box<LeanRegAllocStmt> },
    ForLoop { count_slot: usize, iter_slot: usize, body: Box<LeanRegAllocStmt> },
    Seq(Box<LeanRegAllocStmt>, Box<LeanRegAllocStmt>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct ConsumerRegAllocProg {
    num_slots: usize,
    body: LeanRegAllocStmt,
    ret_slot: usize,
}

// ============================================================================
// Independent Consumer-Owned Verification of `alloc_map` Against `.nssa`
// ============================================================================

/// Strictly parse `RegallocAllocMapInput` rejecting duplicate JSON keys or unknown fields.
pub fn parse_regalloc_alloc_map_data_only(
    raw_json: &str,
) -> Result<RegallocAllocMapInput, PccElfError> {
    let val = parse_strict_json_object(raw_json).map_err(|e| {
        PccElfError::new(
            "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
            format!("alloc-map JSON failed strict object/duplicate-key parsing: {e}"),
        )
    })?;
    serde_json::from_value::<RegallocAllocMapInput>(val).map_err(|e| {
        PccElfError::new(
            "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
            format!("alloc-map JSON failed strict schema decoding: {e}"),
        )
    })
}

struct SlotAccessAudit {
    reads: Vec<usize>,
    writes: Vec<usize>,
    written_in_cf: Vec<bool>,
    top_level_const: Vec<Option<u64>>,
    read_before_const_def: Vec<bool>,
}

impl SlotAccessAudit {
    fn audit(prog: &StoreWorldSsaProgram) -> Self {
        let n = prog.num_slots();
        let mut s = Self {
            reads: vec![0; n],
            writes: vec![0; n],
            written_in_cf: vec![false; n],
            top_level_const: vec![None; n],
            read_before_const_def: vec![false; n],
        };
        for slot in 0..4.min(n) {
            s.writes[slot] = 1;
        }
        s.walk(prog.body(), false);
        let ret = prog.ret_slot();
        if ret < n {
            s.reads[ret] += 1;
        }
        s
    }

    fn note_read(&mut self, slot: usize) {
        if slot < self.reads.len() {
            if self.top_level_const[slot].is_none() {
                self.read_before_const_def[slot] = true;
            }
            self.reads[slot] += 1;
        }
    }

    fn note_write(&mut self, slot: usize, in_cf: bool) {
        if slot < self.writes.len() {
            self.writes[slot] += 1;
            if in_cf {
                self.written_in_cf[slot] = true;
            }
        }
    }

    fn walk(&mut self, stmt: &StoreWorldStmt, in_cf: bool) {
        match stmt {
            StoreWorldStmt::Nop => {}
            StoreWorldStmt::SetConst { dst, imm } => {
                self.note_write(*dst, in_cf);
                if !in_cf && *dst < self.top_level_const.len() && self.writes[*dst] == 1 {
                    self.top_level_const[*dst] = Some(*imm);
                }
            }
            StoreWorldStmt::Copy { dst, src } => {
                self.note_read(*src);
                self.note_write(*dst, in_cf);
            }
            StoreWorldStmt::BinOp {
                op: _,
                dst,
                lhs,
                rhs,
            } => {
                self.note_read(*lhs);
                self.note_read(*rhs);
                self.note_write(*dst, in_cf);
            }
            StoreWorldStmt::Load {
                rc: _,
                width: _,
                dst,
                base,
                idx,
            }
            | StoreWorldStmt::LoadBE {
                rc: _,
                width: _,
                dst,
                base,
                idx,
            } => {
                self.note_read(*base);
                self.note_read(*idx);
                self.note_write(*dst, in_cf);
            }
            StoreWorldStmt::Store {
                rc: _,
                width: _,
                base,
                idx,
                val,
            }
            | StoreWorldStmt::StoreBE {
                rc: _,
                width: _,
                base,
                idx,
                val,
            } => {
                self.note_read(*base);
                self.note_read(*idx);
                self.note_read(*val);
            }
            StoreWorldStmt::Call {
                callee_idx: _,
                callee_hash: _,
                dst,
                args,
            }
            | StoreWorldStmt::CallSW {
                callee_idx: _,
                callee_hash: _,
                dst,
                args,
            } => {
                for &a in args {
                    self.note_read(a);
                }
                self.note_write(*dst, in_cf);
            }
            StoreWorldStmt::IfNz {
                cond,
                then_body,
                else_body,
            } => {
                self.note_read(*cond);
                self.walk(then_body, true);
                self.walk(else_body, true);
            }
            StoreWorldStmt::ForLoop {
                count_slot,
                iter_slot,
                body,
            } => {
                self.note_read(*count_slot);
                self.note_read(*iter_slot);
                self.note_write(*iter_slot, true);
                self.walk(body, true);
            }
            StoreWorldStmt::Pair(a, b) => {
                self.walk(a, in_cf);
                self.walk(b, in_cf);
            }
        }
    }
}

enum SlotResolution {
    Materialized(usize),
    Const(u64),
    Dead,
}

fn is_commutative_alu(op: ScalarBinOp) -> bool {
    matches!(
        op,
        ScalarBinOp::Add | ScalarBinOp::Band | ScalarBinOp::Bor | ScalarBinOp::Bxor
    )
}

fn simplify_seq(a: LeanRegAllocStmt, b: LeanRegAllocStmt) -> LeanRegAllocStmt {
    match (a, b) {
        (LeanRegAllocStmt::Nop, x) | (x, LeanRegAllocStmt::Nop) => x,
        (x, y) => LeanRegAllocStmt::Seq(Box::new(x), Box::new(y)),
    }
}

fn lower_stmt_for_validator(
    stmt: &StoreWorldStmt,
    resolutions: &[SlotResolution],
) -> Result<LeanRegAllocStmt, PccElfError> {
    let get_res = |slot: usize| -> Result<&SlotResolution, PccElfError> {
        resolutions.get(slot).ok_or_else(|| {
            PccElfError::new(
                "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
                format!("slot {slot} out of bounds for alloc-map"),
            )
        })
    };
    let require_mat = |slot: usize, role: &str| -> Result<usize, PccElfError> {
        match get_res(slot)? {
            SlotResolution::Materialized(idx) => Ok(*idx),
            SlotResolution::Const(_) => Err(PccElfError::new(
                "E_PCC_REGALLOC_UNSUPPORTED_OP",
                format!("{role} slot {slot} is const-folded in a position requiring a materialized slot"),
            )),
            SlotResolution::Dead => Err(PccElfError::new(
                "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
                format!("{role} slot {slot} is marked Dead but referenced in `.nssa`"),
            )),
        }
    };

    match stmt {
        StoreWorldStmt::Nop => Ok(LeanRegAllocStmt::Nop),
        StoreWorldStmt::SetConst { dst, imm } => match get_res(*dst)? {
            SlotResolution::Const(c) => {
                if *c != *imm {
                    return Err(PccElfError::new(
                        "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
                        format!(
                            "alloc-map claims const slot {dst} = {c}, but `.nssa` sets it to {imm}"
                        ),
                    ));
                }
                Ok(LeanRegAllocStmt::Nop)
            }
            SlotResolution::Dead => Ok(LeanRegAllocStmt::Nop),
            SlotResolution::Materialized(dst_idx) => Ok(LeanRegAllocStmt::SetConst {
                dst: *dst_idx,
                imm: *imm,
            }),
        },
        StoreWorldStmt::Copy { dst, src } => match get_res(*dst)? {
            SlotResolution::Dead => Ok(LeanRegAllocStmt::Nop),
            SlotResolution::Const(_) => Err(PccElfError::new(
                "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
                format!("copy destination slot {dst} cannot be const-folded"),
            )),
            SlotResolution::Materialized(dst_idx) => match get_res(*src)? {
                SlotResolution::Materialized(src_idx) => Ok(LeanRegAllocStmt::Copy {
                    dst: *dst_idx,
                    src: *src_idx,
                }),
                SlotResolution::Const(imm) => Ok(LeanRegAllocStmt::SetConst {
                    dst: *dst_idx,
                    imm: *imm,
                }),
                SlotResolution::Dead => Err(PccElfError::new(
                    "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
                    format!("copy source slot {src} is marked Dead"),
                )),
            },
        },
        StoreWorldStmt::BinOp { op, dst, lhs, rhs } => match get_res(*dst)? {
            SlotResolution::Dead => Ok(LeanRegAllocStmt::Nop),
            SlotResolution::Const(_) => Err(PccElfError::new(
                "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
                format!("binop destination slot {dst} cannot be const-folded"),
            )),
            SlotResolution::Materialized(dst_idx) => match (get_res(*lhs)?, get_res(*rhs)?) {
                (SlotResolution::Materialized(l), SlotResolution::Materialized(r)) => {
                    Ok(LeanRegAllocStmt::BinOp {
                        op: *op,
                        dst: *dst_idx,
                        lhs: *l,
                        rhs: *r,
                    })
                }
                (SlotResolution::Materialized(l), SlotResolution::Const(imm)) => {
                    Ok(LeanRegAllocStmt::BinOpImm {
                        op: *op,
                        dst: *dst_idx,
                        lhs: *l,
                        imm: *imm,
                    })
                }
                (SlotResolution::Const(imm), SlotResolution::Materialized(r))
                    if is_commutative_alu(*op) =>
                {
                    Ok(LeanRegAllocStmt::BinOpImm {
                        op: *op,
                        dst: *dst_idx,
                        lhs: *r,
                        imm: *imm,
                    })
                }
                _ => Err(PccElfError::new(
                    "E_PCC_REGALLOC_UNSUPPORTED_OP",
                    format!(
                        "binop {:?} on slots ({lhs}, {rhs}) has unsupported const/dead operand combination",
                        op
                    ),
                )),
            },
        },
        StoreWorldStmt::Load {
            rc: _,
            width,
            dst,
            base,
            idx,
        } => {
            if *width != LoadWidth::U64 {
                return Err(PccElfError::new(
                    "E_PCC_REGALLOC_UNSUPPORTED_OP",
                    format!(
                        "X86_64RegAllocSem supports 64-bit loads only (found {:?})",
                        width
                    ),
                ));
            }
            let dst_idx = require_mat(*dst, "load dst")?;
            let base_idx = require_mat(*base, "load base")?;
            let idx_idx = require_mat(*idx, "load idx")?;
            Ok(LeanRegAllocStmt::Load64 {
                dst: dst_idx,
                base: base_idx,
                idx: idx_idx,
            })
        }
        StoreWorldStmt::Store {
            rc: _,
            width,
            base,
            idx,
            val,
        } => {
            if *width != StoreWidth::U64 {
                return Err(PccElfError::new(
                    "E_PCC_REGALLOC_UNSUPPORTED_OP",
                    format!(
                        "X86_64RegAllocSem supports 64-bit stores only (found {:?})",
                        width
                    ),
                ));
            }
            let base_idx = require_mat(*base, "store base")?;
            let idx_idx = require_mat(*idx, "store idx")?;
            let val_idx = require_mat(*val, "store val")?;
            Ok(LeanRegAllocStmt::Store64 {
                base: base_idx,
                idx: idx_idx,
                val: val_idx,
            })
        }
        StoreWorldStmt::LoadBE {
            rc: _,
            width: _,
            dst: _,
            base: _,
            idx: _,
        }
        | StoreWorldStmt::StoreBE {
            rc: _,
            width: _,
            base: _,
            idx: _,
            val: _,
        } => Err(PccElfError::new(
            "E_PCC_REGALLOC_UNSUPPORTED_OP",
            "X86_64RegAllocSem does not yet model big-endian byte-swapped loads/stores",
        )),
        StoreWorldStmt::Call {
            callee_idx: _,
            callee_hash: _,
            dst: _,
            args: _,
        }
        | StoreWorldStmt::CallSW {
            callee_idx: _,
            callee_hash: _,
            dst: _,
            args: _,
        } => Err(PccElfError::new(
            "E_PCC_REGALLOC_NON_LEAF",
            "leaf X86_64RegAllocSem lowering does not accept call/call_sw (linked callers must use X86_64RegAllocLinkedSem)",
        )),
        StoreWorldStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => {
            let cond_idx = require_mat(*cond, "ifNz cond")?;
            let t = lower_stmt_for_validator(then_body, resolutions)?;
            let e = lower_stmt_for_validator(else_body, resolutions)?;
            Ok(LeanRegAllocStmt::IfNz {
                cond: cond_idx,
                then_body: Box::new(t),
                else_body: Box::new(e),
            })
        }
        StoreWorldStmt::ForLoop {
            count_slot,
            iter_slot,
            body,
        } => {
            let cnt_idx = require_mat(*count_slot, "forLoop count")?;
            let iter_idx = require_mat(*iter_slot, "forLoop iter")?;
            let b = lower_stmt_for_validator(body, resolutions)?;
            Ok(LeanRegAllocStmt::ForLoop {
                count_slot: cnt_idx,
                iter_slot: iter_idx,
                body: Box::new(b),
            })
        }
        StoreWorldStmt::Pair(a, b) => {
            let la = lower_stmt_for_validator(a, resolutions)?;
            let lb = lower_stmt_for_validator(b, resolutions)?;
            Ok(simplify_seq(la, lb))
        }
    }
}

pub(crate) fn validate_and_build_consumer_plan_and_prog(
    prog: &StoreWorldSsaProgram,
    alloc_map: &RegallocAllocMapInput,
) -> Result<(ConsumerRegAllocPlan, ConsumerRegAllocProg), PccElfError> {
    // Exhaustive destructuring: ZERO `..` wildcards!
    let RegallocAllocMapInput {
        ref schema,
        ref fn_name,
        ref ssa_blake3,
        num_slots,
        ret_slot,
        ref slot_locations,
        ref callee_saved_pushed,
        frame_bytes,
        static_stack_bound_bytes,
        ref reg_pool,
        regs_allocated,
        spilled_slots,
        spill_frame_slots,
        const_folded_slots,
        fused_cond_slots,
        dead_slots,
    } = *alloc_map;

    if schema != REGALLOC_ALLOC_MAP_SCHEMA {
        return Err(PccElfError::new(
            "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
            format!(
                "alloc-map schema `{schema}` disagrees with expected `{REGALLOC_ALLOC_MAP_SCHEMA}`"
            ),
        ));
    }
    if fn_name != prog.fn_name() {
        return Err(PccElfError::new(
            "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
            format!(
                "alloc-map fn_name `{fn_name}` disagrees with `.nssa` fn_name `{}`",
                prog.fn_name()
            ),
        ));
    }
    if ssa_blake3 != prog.ssa_blake3() {
        return Err(PccElfError::new(
            "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
            format!(
                "alloc-map ssa_blake3 `{ssa_blake3}` disagrees with `.nssa` ssa_blake3 `{}`",
                prog.ssa_blake3()
            ),
        ));
    }
    if num_slots != prog.num_slots() || num_slots < 4 {
        return Err(PccElfError::new(
            "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
            format!(
                "alloc-map num_slots ({num_slots}) disagrees with `.nssa` ({}) or < 4",
                prog.num_slots()
            ),
        ));
    }
    if ret_slot != prog.ret_slot() || ret_slot >= num_slots {
        return Err(PccElfError::new(
            "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
            format!(
                "alloc-map ret_slot ({ret_slot}) disagrees with `.nssa` ({})",
                prog.ret_slot()
            ),
        ));
    }
    if slot_locations.len() != num_slots {
        return Err(PccElfError::new(
            "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
            format!(
                "alloc-map slot_locations.len() ({}) != num_slots ({num_slots})",
                slot_locations.len()
            ),
        ));
    }
    let expected_pool: Vec<String> = ALLOCATABLE_REG_NAMES
        .iter()
        .map(|s| (*s).to_string())
        .collect();
    if reg_pool != &expected_pool {
        return Err(PccElfError::new(
            "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
            format!("alloc-map reg_pool {reg_pool:?} disagrees with expected {expected_pool:?}"),
        ));
    }
    if frame_bytes > 120 || frame_bytes % 8 != 0 {
        return Err(PccElfError::new(
            "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
            format!("alloc-map frame_bytes ({frame_bytes}) must be a multiple of 8 and <= 120"),
        ));
    }

    // Validate `callee_saved_pushed` (all unique allocatable callee-saved registers).
    let mut saved_callee_regs = Vec::with_capacity(callee_saved_pushed.len());
    let mut saved_set = BTreeSet::new();
    for reg_name in callee_saved_pushed {
        if !CALLEE_SAVED_ALLOC_REGS.contains(&reg_name.as_str()) {
            return Err(PccElfError::new(
                "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
                format!("invalid register `{reg_name}` in callee_saved_pushed"),
            ));
        }
        let gpr = LeanGpr::parse_allocatable(reg_name).ok_or_else(|| {
            PccElfError::new(
                "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
                format!("unknown register `{reg_name}` in callee_saved_pushed"),
            )
        })?;
        if !saved_set.insert(gpr) {
            return Err(PccElfError::new(
                "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
                format!("duplicate register `{reg_name}` in callee_saved_pushed"),
            ));
        }
        saved_callee_regs.push(gpr);
    }

    let frame_stack_bytes = if frame_bytes > 0 {
        frame_bytes.saturating_add(8)
    } else {
        0
    };
    let expected_stack_bound = callee_saved_pushed
        .len()
        .saturating_mul(8)
        .saturating_add(frame_stack_bytes);
    if static_stack_bound_bytes != expected_stack_bound {
        return Err(PccElfError::new(
            "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
            format!(
                "alloc-map static_stack_bound_bytes ({static_stack_bound_bytes}) != expected ({expected_stack_bound})"
            ),
        ));
    }

    let audit = SlotAccessAudit::audit(prog);

    let mut count_reg = 0usize;
    let mut count_spill = 0usize;
    let mut count_const = 0usize;
    let mut count_dead = 0usize;

    let mut compact_slot_locs: Vec<LeanSlotLoc> = Vec::new();
    let mut seen_locs: BTreeSet<LeanSlotLoc> = BTreeSet::new();
    let mut resolutions: Vec<SlotResolution> = Vec::with_capacity(num_slots);

    for (idx, entry) in slot_locations.iter().enumerate() {
        let RegallocAllocSlotEntry { slot, ref location } = *entry;
        if slot != idx {
            return Err(PccElfError::new(
                "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
                format!("slot_locations[{idx}] has mismatched slot index {slot}"),
            ));
        }
        match location {
            RegallocAllocSlotLoc::Reg { reg } => {
                let gpr = LeanGpr::parse_allocatable(reg).ok_or_else(|| {
                    PccElfError::new(
                        "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
                        format!("slot {idx} assigned non-allocatable register `{reg}`"),
                    )
                })?;
                if gpr.is_callee_saved() && !saved_set.contains(&gpr) {
                    return Err(PccElfError::new(
                        "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
                        format!(
                            "slot {idx} uses callee-saved register `{reg}` missing from callee_saved_pushed"
                        ),
                    ));
                }
                let loc = LeanSlotLoc::Reg(gpr);
                if !seen_locs.insert(loc) {
                    return Err(PccElfError::new(
                        "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
                        format!(
                            "register-color collision: register `{reg}` assigned to multiple slots (slot {idx})"
                        ),
                    ));
                }
                let compact_idx = compact_slot_locs.len();
                compact_slot_locs.push(loc);
                resolutions.push(SlotResolution::Materialized(compact_idx));
                count_reg += 1;
            }
            RegallocAllocSlotLoc::Spill { disp8, fits_disp8 } => {
                if !*fits_disp8 || *disp8 < 8 || (*disp8 as usize) > frame_bytes || *disp8 % 8 != 0
                {
                    return Err(PccElfError::new(
                        "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
                        format!(
                            "slot {idx} has invalid spill disp8={disp8} (fits_disp8={fits_disp8}, frame_bytes={frame_bytes})"
                        ),
                    ));
                }
                let loc = LeanSlotLoc::Spill(*disp8);
                if !seen_locs.insert(loc) {
                    return Err(PccElfError::new(
                        "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
                        format!("spill slot collision at disp8={disp8} (slot {idx})"),
                    ));
                }
                let compact_idx = compact_slot_locs.len();
                compact_slot_locs.push(loc);
                resolutions.push(SlotResolution::Materialized(compact_idx));
                count_spill += 1;
            }
            RegallocAllocSlotLoc::Const { value } => {
                if idx < 4 {
                    return Err(PccElfError::new(
                        "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
                        format!("entry argument slot {idx} cannot be const-folded"),
                    ));
                }
                if audit.writes[idx] != 1
                    || audit.written_in_cf[idx]
                    || audit.read_before_const_def[idx]
                    || audit.top_level_const[idx] != Some(*value)
                {
                    return Err(PccElfError::new(
                        "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
                        format!(
                            "alloc-map claims slot {idx} is Const({value}), contradicting `.nssa` source audit"
                        ),
                    ));
                }
                resolutions.push(SlotResolution::Const(*value));
                count_const += 1;
            }
            RegallocAllocSlotLoc::FusedCond => {
                return Err(PccElfError::new(
                    "E_PCC_REGALLOC_UNSUPPORTED_OP",
                    format!(
                        "slot {idx} uses FusedCond, which is outside the current X86_64RegAllocSem validator subset"
                    ),
                ));
            }
            RegallocAllocSlotLoc::Dead => {
                if idx < 4 {
                    return Err(PccElfError::new(
                        "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
                        format!(
                            "entry argument slot {idx} is marked Dead (X86_64RegAllocSem requires all 4 ABI args materialized)"
                        ),
                    ));
                }
                if audit.reads[idx] > 0 || idx == ret_slot {
                    return Err(PccElfError::new(
                        "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
                        format!("slot {idx} is marked Dead in alloc-map but read/returned in `.nssa`"),
                    ));
                }
                resolutions.push(SlotResolution::Dead);
                count_dead += 1;
            }
        }
    }

    if count_reg != regs_allocated
        || count_spill != spilled_slots
        || count_const != const_folded_slots
        || fused_cond_slots != 0
        || count_dead != dead_slots
        || (count_spill == 0 && spill_frame_slots != 0)
        || (count_spill > 0 && spill_frame_slots == 0)
    {
        return Err(PccElfError::new(
            "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
            "alloc-map summary counts disagree with slot_locations entries",
        ));
    }

    // Entry args 0..3 must occupy compact indices 0..3.
    for arg in 0..4 {
        match resolutions.get(arg) {
            Some(SlotResolution::Materialized(c)) if *c == arg => {}
            _ => {
                return Err(PccElfError::new(
                    "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
                    format!("entry argument slot {arg} must map to compact index {arg}"),
                ));
            }
        }
    }

    let compact_ret_slot = match resolutions.get(ret_slot) {
        Some(SlotResolution::Materialized(idx)) => *idx,
        _ => {
            return Err(PccElfError::new(
                "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
                format!("ret_slot ({ret_slot}) must be a materialized register/spill slot"),
            ));
        }
    };

    let body = lower_stmt_for_validator(prog.body(), &resolutions)?;
    let compact_num_slots = compact_slot_locs.len();

    Ok((
        ConsumerRegAllocPlan {
            slot_locs: compact_slot_locs,
            saved_callee_regs,
            frame_bytes,
        },
        ConsumerRegAllocProg {
            num_slots: compact_num_slots,
            body,
            ret_slot: compact_ret_slot,
        },
    ))
}

// ============================================================================
// Consumer-Owned Lean 4.35 Proof Module Renderer (`import X86_64RegAllocSem`)
// ============================================================================

fn render_lean_binop(op: ScalarBinOp) -> &'static str {
    match op {
        ScalarBinOp::Add => ".add",
        ScalarBinOp::Sub => ".sub",
        ScalarBinOp::Mul => ".mul",
        ScalarBinOp::Band => ".band",
        ScalarBinOp::Bor => ".bor",
        ScalarBinOp::Bxor => ".bxor",
        ScalarBinOp::Shl => ".shl",
        ScalarBinOp::Shr => ".shr",
        ScalarBinOp::Eq => ".eq",
        ScalarBinOp::Ne => ".ne",
        ScalarBinOp::Ult => ".ult",
        ScalarBinOp::Ule => ".ule",
        ScalarBinOp::Slt => ".slt",
        ScalarBinOp::Sle => ".sle",
    }
}

fn render_lean_bv64(v: u64) -> String {
    format!("0x{v:x}#64")
}

fn render_lean_stmt(stmt: &LeanRegAllocStmt, indent: usize) -> String {
    let pad = " ".repeat(indent);
    match stmt {
        LeanRegAllocStmt::Nop => format!("{pad}.nop"),
        LeanRegAllocStmt::SetConst { dst, imm } => {
            format!("{pad}.setConst {dst} ({})", render_lean_bv64(*imm))
        }
        LeanRegAllocStmt::Copy { dst, src } => format!("{pad}.copy {dst} {src}"),
        LeanRegAllocStmt::BinOp { op, dst, lhs, rhs } => {
            format!("{pad}.binOp {} {dst} {lhs} {rhs}", render_lean_binop(*op))
        }
        LeanRegAllocStmt::BinOpImm { op, dst, lhs, imm } => {
            format!(
                "{pad}.binOpImm {} {dst} {lhs} ({})",
                render_lean_binop(*op),
                render_lean_bv64(*imm)
            )
        }
        LeanRegAllocStmt::Load64 { dst, base, idx } => {
            format!("{pad}.load64 {dst} {base} {idx}")
        }
        LeanRegAllocStmt::Store64 { base, idx, val } => {
            format!("{pad}.store64 {base} {idx} {val}")
        }
        LeanRegAllocStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => {
            format!(
                "{pad}.ifNz {cond}\n{pad}  (\n{}\n{pad}  )\n{pad}  (\n{}\n{pad}  )",
                render_lean_stmt(then_body, indent + 4),
                render_lean_stmt(else_body, indent + 4)
            )
        }
        LeanRegAllocStmt::ForLoop {
            count_slot,
            iter_slot,
            body,
        } => {
            format!(
                "{pad}.forLoop {count_slot} {iter_slot}\n{pad}  (\n{}\n{pad}  )",
                render_lean_stmt(body, indent + 4)
            )
        }
        LeanRegAllocStmt::Seq(a, b) => {
            format!(
                "{pad}.seq\n{pad}  (\n{}\n{pad}  )\n{pad}  (\n{}\n{pad}  )",
                render_lean_stmt(a, indent + 4),
                render_lean_stmt(b, indent + 4)
            )
        }
    }
}

fn render_lean_chunked_bytes(bytes: &[u8]) -> String {
    if bytes.is_empty() {
        return "[]".to_string();
    }
    let mut lines = Vec::new();
    for chunk in bytes.chunks(REGALLOC_LEAN_CHUNK_BYTES) {
        let items: Vec<String> = chunk.iter().map(|b| format!("0x{b:02x}")).collect();
        lines.push(format!("    [{}]", items.join(", ")));
    }
    format!("List.flatten [\n{}\n  ]", lines.join(",\n"))
}

pub(crate) fn render_regalloc_pcc_lean_module(
    mod_name: &str,
    fn_name: &str,
    plan: &ConsumerRegAllocPlan,
    prog: &ConsumerRegAllocProg,
    elf_text_bytes: &[u8],
) -> String {
    let slot_locs_str: Vec<String> = plan
        .slot_locs
        .iter()
        .map(|loc| match loc {
            LeanSlotLoc::Reg(r) => format!(".reg {}", r.lean_ident()),
            LeanSlotLoc::Spill(d) => format!(".spill {d}"),
        })
        .collect();
    let saved_regs_str: Vec<&'static str> = plan
        .saved_callee_regs
        .iter()
        .map(|r| r.lean_ident())
        .collect();
    let body_str = render_lean_stmt(&prog.body, 4);
    let bytes_str = render_lean_chunked_bytes(elf_text_bytes);

    format!(
        r#"import X86_64RegAllocSem

/-!
Consumer-Owned Register-Allocated StoreWorld PCC Verification Module (`{mod_name}`)
Function: `{fn_name}`
Extracted ELF64 `.text` length: {byte_len} bytes
-/

namespace {mod_name}

open X86_64RegAllocSem

def regallocElfBytes : List UInt8 :=
  {bytes_str}

def regallocPlan : RegAllocPlan :=
  {{ slotLocs := [{slot_locs}]
    savedCalleeRegs := [{saved_regs}]
    frameBytes := {frame_bytes} }}

def regallocProg : RegAllocProg :=
  {{ numSlots := {num_slots}
    body :=
{body_str}
    retSlot := {ret_slot} }}

set_option maxRecDepth 4096 in
theorem regalloc_elf_validates :
    validateRegAllocProg regallocPlan regallocProg regallocElfBytes = true := rfl

theorem regalloc_elf_sound
    (initRegs : RegFile) (initFlags : X86Flags)
    (a0 a1 a2 a3 : BitVec 64) (mem0 : Mem)
    (hdisj : stmtHeapDisjoint (initRegs .rsp) (planTotalStack regallocPlan)
      regallocProg.body (initSlotEnv a0 a1 a2 a3) mem0) :
    ∃ fuel stFinal,
      execX86 regallocElfBytes fuel (initMachineState initRegs initFlags a0 a1 a2 a3 mem0) = some stFinal ∧
      stFinal.halted = true ∧
      stFinal.regs .rax = (evalRegAllocSource regallocProg a0 a1 a2 a3 mem0).1 ∧
      (∀ a, ¬ inStackFrame (initRegs .rsp) (planTotalStack regallocPlan) a →
        stFinal.mem a = (evalRegAllocSource regallocProg a0 a1 a2 a3 mem0).2 a) ∧
      (∀ r, r.isSysVPreserved = true → stFinal.regs r = initRegs r) :=
  validateRegAllocProg_sound regallocPlan regallocProg regallocElfBytes
    regalloc_elf_validates initRegs initFlags a0 a1 a2 a3 mem0 hdisj

end {mod_name}

#print axioms {mod_name}.regalloc_elf_validates
#print axioms {mod_name}.regalloc_elf_sound
"#,
        mod_name = mod_name,
        fn_name = fn_name,
        byte_len = elf_text_bytes.len(),
        bytes_str = bytes_str,
        slot_locs = slot_locs_str.join(", "),
        saved_regs = saved_regs_str.join(", "),
        frame_bytes = plan.frame_bytes,
        num_slots = prog.num_slots,
        body_str = body_str,
        ret_slot = prog.ret_slot,
    )
}

// ============================================================================
// Semantics Pin, Private Sandbox, Lean 4.35 + `nanoda_bin` + `leanchecker-paranoid`
// ============================================================================

/// Read and hash `verification/gpu-lower/proofs/X86_64RegAllocSem.lean` atomically in memory.
pub fn read_and_hash_regalloc_semantics(proof_dir: &Path) -> Result<(String, Vec<u8>), PccElfError> {
    let path = proof_dir.join("X86_64RegAllocSem.lean");
    let bytes = fs::read(&path).map_err(|e| {
        PccElfError::new(
            "E_PCC_PROOF_LIB_MISSING",
            format!("failed reading {}: {e}", path.display()),
        )
    })?;
    let mut buf = Vec::with_capacity(bytes.len() + 32);
    buf.extend_from_slice(b"X86_64RegAllocSem");
    buf.push(0);
    buf.extend_from_slice(&bytes);
    buf.push(0);
    Ok((blake3_domain(PCC_REGALLOC_SEMANTICS_DOMAIN, &buf), bytes))
}

/// Read and hash the complete 12-module `X86_64RegAllocLinkedSem` Lean semantics source closure
/// atomically in memory (`BTreeMap<mod_name, bytes>`), returning `(semantics_blake3, snapshot)`.
pub fn read_and_hash_regalloc_linked_semantics(
    proof_dir: &Path,
) -> Result<(String, BTreeMap<String, Vec<u8>>), PccElfError> {
    let mut buf = Vec::new();
    let mut snapshot = BTreeMap::new();
    for &mod_name in REGALLOC_LINKED_LEAN_MODULES {
        let path = proof_dir.join(format!("{mod_name}.lean"));
        let bytes = fs::read(&path).map_err(|e| {
            PccElfError::new(
                "E_PCC_PROOF_LIB_MISSING",
                format!("failed reading {}: {e}", path.display()),
            )
        })?;
        buf.extend_from_slice(mod_name.as_bytes());
        buf.push(0);
        buf.extend_from_slice(&bytes);
        buf.push(0);
        snapshot.insert(mod_name.to_string(), bytes);
    }
    Ok((
        blake3_domain(PCC_REGALLOC_LINKED_SEMANTICS_DOMAIN, &buf),
        snapshot,
    ))
}

// ============================================================================
// Linked Register-Allocated StoreWorld (`X86_64RegAllocLinkedSem`) Consumer
// Validation, Transitive Callee Authentication & Lean 4.35 Module Renderer
// ============================================================================

/// Strictly parse `RegallocLinkedAllocMapInput` rejecting duplicate JSON keys or unknown fields.
pub fn parse_regalloc_linked_alloc_map_data_only(
    raw_json: &str,
) -> Result<RegallocLinkedAllocMapInput, PccElfError> {
    let val = parse_strict_json_object(raw_json).map_err(|e| {
        PccElfError::new(
            "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
            format!("linked alloc-map JSON failed strict object/duplicate-key parsing: {e}"),
        )
    })?;
    serde_json::from_value::<RegallocLinkedAllocMapInput>(val).map_err(|e| {
        PccElfError::new(
            "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
            format!("linked alloc-map JSON failed strict schema decoding: {e}"),
        )
    })
}

fn check_linked_ram_only_effects(stmt: &StoreWorldStmt) -> Result<(), PccElfError> {
    match stmt {
        StoreWorldStmt::Nop
        | StoreWorldStmt::SetConst { dst: _, imm: _ }
        | StoreWorldStmt::Copy { dst: _, src: _ }
        | StoreWorldStmt::BinOp {
            op: _,
            dst: _,
            lhs: _,
            rhs: _,
        }
        | StoreWorldStmt::Call {
            dst: _,
            callee_idx: _,
            callee_hash: _,
            args: _,
        }
        | StoreWorldStmt::CallSW {
            dst: _,
            callee_idx: _,
            callee_hash: _,
            args: _,
        } => Ok(()),
        StoreWorldStmt::Load {
            rc,
            width: _,
            dst: _,
            base: _,
            idx: _,
        }
        | StoreWorldStmt::LoadBE {
            rc,
            width: _,
            dst: _,
            base: _,
            idx: _,
        }
        | StoreWorldStmt::Store {
            rc,
            width: _,
            base: _,
            idx: _,
            val: _,
        }
        | StoreWorldStmt::StoreBE {
            rc,
            width: _,
            base: _,
            idx: _,
            val: _,
        } => {
            if *rc != MemRegionClass::Ram {
                return Err(PccElfError::new(
                    "E_PCC_REGALLOC_UNSUPPORTED_OP",
                    format!(
                        "X86_64RegAllocLinkedSem refuses non-Ram memory region class `{rc:?}`"
                    ),
                ));
            }
            Ok(())
        }
        StoreWorldStmt::IfNz {
            cond: _,
            then_body,
            else_body,
        } => {
            check_linked_ram_only_effects(then_body)?;
            check_linked_ram_only_effects(else_body)
        }
        StoreWorldStmt::ForLoop {
            count_slot: _,
            iter_slot: _,
            body,
        } => check_linked_ram_only_effects(body),
        StoreWorldStmt::Pair(a, b) => {
            check_linked_ram_only_effects(a)?;
            check_linked_ram_only_effects(b)
        }
    }
}

fn ra_spill_inst_len(disp: u32) -> usize {
    if disp <= 128 {
        4
    } else {
        7
    }
}

fn ra_mov_imm_len(dst_is_ext: bool, imm: u64) -> usize {
    if imm == 0 {
        if dst_is_ext {
            3
        } else {
            2
        }
    } else if imm < (1u64 << 31) {
        if dst_is_ext {
            6
        } else {
            5
        }
    } else {
        10
    }
}

fn ra_load_loc_to_reg_len(dst_reg: Option<LeanGpr>, loc: LeanLinkedSlotLoc) -> usize {
    match loc {
        LeanLinkedSlotLoc::Reg(r) => {
            if dst_reg == Some(r) {
                0
            } else {
                3
            }
        }
        LeanLinkedSlotLoc::Spill(d) => ra_spill_inst_len(d),
        LeanLinkedSlotLoc::Const(imm) => {
            ra_mov_imm_len(dst_reg.is_some_and(LeanGpr::is_ext), imm)
        }
    }
}

fn ra_store_non_alloc_reg_to_loc_len(loc: LeanLinkedSlotLoc) -> Result<usize, PccElfError> {
    match loc {
        LeanLinkedSlotLoc::Reg(_) => Ok(3),
        LeanLinkedSlotLoc::Spill(d) => Ok(ra_spill_inst_len(d)),
        LeanLinkedSlotLoc::Const(_) => Err(PccElfError::new(
            "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
            "cannot store runtime value into const-folded slot",
        )),
    }
}

fn ra_binop_core_len(op: ScalarBinOp) -> usize {
    match op {
        ScalarBinOp::Add
        | ScalarBinOp::Sub
        | ScalarBinOp::Band
        | ScalarBinOp::Bor
        | ScalarBinOp::Bxor
        | ScalarBinOp::Shl
        | ScalarBinOp::Shr => 3,
        ScalarBinOp::Mul => 4,
        ScalarBinOp::Eq
        | ScalarBinOp::Ne
        | ScalarBinOp::Ult
        | ScalarBinOp::Ule
        | ScalarBinOp::Slt
        | ScalarBinOp::Sle => 9,
    }
}

fn ra_load_mem_core_len(w: LoadWidth) -> usize {
    match w {
        LoadWidth::U8 | LoadWidth::U16 => 5,
        LoadWidth::U32 | LoadWidth::U64 => 4,
    }
}

fn ra_bswap_load_len(w: LoadWidth) -> usize {
    match w {
        LoadWidth::U8 => 0,
        LoadWidth::U16 => 4,
        LoadWidth::U32 => 2,
        LoadWidth::U64 => 3,
    }
}

fn ra_store_mem_core_len(w: StoreWidth) -> usize {
    match w {
        StoreWidth::U8 | StoreWidth::U32 | StoreWidth::U64 => 4,
        StoreWidth::U16 => 5,
    }
}

fn ra_bswap_store_len(w: StoreWidth) -> usize {
    match w {
        StoreWidth::U8 => 0,
        StoreWidth::U16 => 4,
        StoreWidth::U32 => 2,
        StoreWidth::U64 => 3,
    }
}

/// Exact caller `.text` length matching `X86_64RegAllocLinkedSem.emitRALinkedStmtLen`.
fn compute_ra_stmt_len(
    stmt: &StoreWorldStmt,
    slot_locs: &[LeanLinkedSlotLoc],
) -> Result<usize, PccElfError> {
    let get_loc = |slot: usize| -> Result<LeanLinkedSlotLoc, PccElfError> {
        slot_locs.get(slot).copied().ok_or_else(|| {
            PccElfError::new(
                "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
                format!("slot {slot} out of bounds for linked alloc-map"),
            )
        })
    };
    match stmt {
        StoreWorldStmt::Nop => Ok(0),
        StoreWorldStmt::SetConst { dst, imm } => match get_loc(*dst)? {
            LeanLinkedSlotLoc::Const(_) => Ok(0),
            LeanLinkedSlotLoc::Reg(r) => Ok(ra_mov_imm_len(r.is_ext(), *imm)),
            LeanLinkedSlotLoc::Spill(d) => Ok(ra_mov_imm_len(false, *imm) + ra_spill_inst_len(d)),
        },
        StoreWorldStmt::Copy { dst, src } => {
            let loc_src = get_loc(*src)?;
            match get_loc(*dst)? {
                LeanLinkedSlotLoc::Reg(r_dst) => Ok(ra_load_loc_to_reg_len(Some(r_dst), loc_src)),
                LeanLinkedSlotLoc::Spill(d_dst) => {
                    Ok(ra_load_loc_to_reg_len(None, loc_src) + ra_spill_inst_len(d_dst))
                }
                LeanLinkedSlotLoc::Const(_) => Err(PccElfError::new(
                    "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
                    format!("copy destination slot {dst} cannot be const-folded"),
                )),
            }
        }
        StoreWorldStmt::BinOp { op, dst, lhs, rhs } => {
            let l = ra_load_loc_to_reg_len(None, get_loc(*lhs)?);
            let r = ra_load_loc_to_reg_len(None, get_loc(*rhs)?);
            let d = ra_store_non_alloc_reg_to_loc_len(get_loc(*dst)?)?;
            Ok(l + r + ra_binop_core_len(*op) + d)
        }
        StoreWorldStmt::Load {
            rc: _,
            width,
            dst,
            base,
            idx,
        } => {
            let b = ra_load_loc_to_reg_len(None, get_loc(*base)?);
            let i = ra_load_loc_to_reg_len(None, get_loc(*idx)?);
            let d = ra_store_non_alloc_reg_to_loc_len(get_loc(*dst)?)?;
            Ok(b + i + ra_load_mem_core_len(*width) + d)
        }
        StoreWorldStmt::LoadBE {
            rc: _,
            width,
            dst,
            base,
            idx,
        } => {
            let b = ra_load_loc_to_reg_len(None, get_loc(*base)?);
            let i = ra_load_loc_to_reg_len(None, get_loc(*idx)?);
            let d = ra_store_non_alloc_reg_to_loc_len(get_loc(*dst)?)?;
            Ok(b + i + ra_load_mem_core_len(*width) + ra_bswap_load_len(*width) + d)
        }
        StoreWorldStmt::Store {
            rc: _,
            width,
            base,
            idx,
            val,
        } => {
            let b = ra_load_loc_to_reg_len(None, get_loc(*base)?);
            let i = ra_load_loc_to_reg_len(None, get_loc(*idx)?);
            let v = ra_load_loc_to_reg_len(None, get_loc(*val)?);
            Ok(b + i + v + ra_store_mem_core_len(*width))
        }
        StoreWorldStmt::StoreBE {
            rc: _,
            width,
            base,
            idx,
            val,
        } => {
            let b = ra_load_loc_to_reg_len(None, get_loc(*base)?);
            let i = ra_load_loc_to_reg_len(None, get_loc(*idx)?);
            let v = ra_load_loc_to_reg_len(None, get_loc(*val)?);
            Ok(b + i + v + ra_bswap_store_len(*width) + ra_store_mem_core_len(*width))
        }
        StoreWorldStmt::Call {
            dst,
            callee_idx: _,
            callee_hash: _,
            args,
        }
        | StoreWorldStmt::CallSW {
            dst,
            callee_idx: _,
            callee_hash: _,
            args,
        } => {
            let mut arg_len = 0usize;
            for &a in args {
                arg_len += ra_load_loc_to_reg_len(None, get_loc(a)?);
            }
            let st_len = ra_store_non_alloc_reg_to_loc_len(get_loc(*dst)?)?;
            Ok(arg_len + 5 + st_len)
        }
        StoreWorldStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => {
            let test_len = match get_loc(*cond)? {
                LeanLinkedSlotLoc::Reg(_) => 3,
                other => ra_load_loc_to_reg_len(None, other) + 3,
            };
            Ok(test_len
                + 6
                + compute_ra_stmt_len(then_body, slot_locs)?
                + 5
                + compute_ra_stmt_len(else_body, slot_locs)?)
        }
        StoreWorldStmt::ForLoop {
            count_slot,
            iter_slot,
            body,
        } => {
            let loc_cnt = get_loc(*count_slot)?;
            let loc_iter = get_loc(*iter_slot)?;
            let (init_len, inc_len) = match loc_iter {
                LeanLinkedSlotLoc::Reg(r) => (if r.is_ext() { 3 } else { 2 }, 3),
                LeanLinkedSlotLoc::Spill(d) => {
                    let s = ra_spill_inst_len(d);
                    (2 + s, s + 3 + s)
                }
                LeanLinkedSlotLoc::Const(_) => {
                    return Err(PccElfError::new(
                        "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
                        format!("forLoop iter_slot {iter_slot} cannot be const-folded"),
                    ));
                }
            };
            let cmp_len =
                ra_load_loc_to_reg_len(None, loc_iter) + ra_load_loc_to_reg_len(None, loc_cnt) + 3;
            Ok(init_len + cmp_len + 6 + compute_ra_stmt_len(body, slot_locs)? + inc_len + 5)
        }
        StoreWorldStmt::Pair(a, b) => {
            Ok(compute_ra_stmt_len(a, slot_locs)? + compute_ra_stmt_len(b, slot_locs)?)
        }
    }
}

/// Exact caller `.text` length matching `X86_64RegAllocLinkedSem.emitRACallerLen`.
fn compute_ra_caller_len(
    prog: &StoreWorldSsaProgram,
    arg_count: usize,
    slot_locs: &[LeanLinkedSlotLoc],
    saved_callee_regs: &[LeanGpr],
    frame_bytes: usize,
) -> Result<usize, PccElfError> {
    let saved_push_pop_len: usize = saved_callee_regs
        .iter()
        .map(|r| if r.is_ext() { 2 } else { 1 })
        .sum();
    let rsp_adj_len = if frame_bytes <= 127 { 4 } else { 7 };
    let pro_save_len = saved_push_pop_len
        + if frame_bytes > 0 {
            1 + 3 + rsp_adj_len
        } else {
            0
        };
    let mut pro_arg_len = 0usize;
    for idx in 0..arg_count {
        let loc = slot_locs.get(idx).copied().ok_or_else(|| {
            PccElfError::new(
                "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
                format!("entry argument slot {idx} out of bounds"),
            )
        })?;
        pro_arg_len += ra_store_non_alloc_reg_to_loc_len(loc)?;
    }
    let body_len = compute_ra_stmt_len(prog.body(), slot_locs)?;
    let ret_loc = slot_locs.get(prog.ret_slot()).copied().ok_or_else(|| {
        PccElfError::new(
            "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
            format!("ret_slot {} out of bounds", prog.ret_slot()),
        )
    })?;
    let epi_len = ra_load_loc_to_reg_len(None, ret_loc)
        + if frame_bytes > 0 { rsp_adj_len + 1 } else { 0 }
        + saved_push_pop_len
        + 1;
    Ok(pro_save_len + pro_arg_len + body_len + epi_len)
}

fn compute_max_child_call_stack(
    stmt: &StoreWorldStmt,
    callees: &[VerifiedLinkedRegallocCallee],
) -> usize {
    match stmt {
        StoreWorldStmt::Call {
            callee_idx,
            dst: _,
            callee_hash: _,
            args: _,
        }
        | StoreWorldStmt::CallSW {
            callee_idx,
            dst: _,
            callee_hash: _,
            args: _,
        } => callees
            .get(*callee_idx)
            .map_or(0, |c| 8usize.saturating_add(c.static_stack_bytes)),
        StoreWorldStmt::IfNz {
            cond: _,
            then_body,
            else_body,
        } => compute_max_child_call_stack(then_body, callees)
            .max(compute_max_child_call_stack(else_body, callees)),
        StoreWorldStmt::ForLoop {
            count_slot: _,
            iter_slot: _,
            body,
        } => compute_max_child_call_stack(body, callees),
        StoreWorldStmt::Pair(a, b) => compute_max_child_call_stack(a, callees)
            .max(compute_max_child_call_stack(b, callees)),
        StoreWorldStmt::Nop
        | StoreWorldStmt::SetConst { dst: _, imm: _ }
        | StoreWorldStmt::Copy { dst: _, src: _ }
        | StoreWorldStmt::BinOp {
            op: _,
            dst: _,
            lhs: _,
            rhs: _,
        }
        | StoreWorldStmt::Load {
            rc: _,
            width: _,
            dst: _,
            base: _,
            idx: _,
        }
        | StoreWorldStmt::LoadBE {
            rc: _,
            width: _,
            dst: _,
            base: _,
            idx: _,
        }
        | StoreWorldStmt::Store {
            rc: _,
            width: _,
            base: _,
            idx: _,
            val: _,
        }
        | StoreWorldStmt::StoreBE {
            rc: _,
            width: _,
            base: _,
            idx: _,
            val: _,
        } => 0,
    }
}

fn authenticate_sw_callee_and_transitive_oleans(
    rec: &StoreWorldCalleeRecord,
    sw_store: &StoreWorldCalleeStore,
    sw_semantics_blake3: &str,
    trust: &LeanTrustOptions,
    seen_mods: &mut BTreeSet<String>,
    admitted_out: &mut Vec<AdmittedStoreWorldCalleeOlean>,
) -> Result<CanonicalStoreWorldCalleeIds, PccElfError> {
    let admitted =
        verify_and_read_sw_callee_olean_binding_with_trust(rec, sw_semantics_blake3, trust)?;
    let canon_ids = admitted.canon_ids().clone();
    if seen_mods.insert(canon_ids.lean_module().to_string()) {
        admitted_out.push(admitted);
    }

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
            "E_SW_STORE_BUILTIN_FORBIDDEN",
            format!(
                "StoreWorld callee `{}` has forbidden non-CertifiedStoreWorld origin",
                rec.canonical_name
            ),
        ));
    };

    let offset_map: BTreeMap<usize, usize> = callee_target_offsets.iter().copied().collect();
    for u in parsed_prog.unified_link_callees() {
        match u {
            UnifiedStoreWorldCallee::StoreWorld(gc) => {
                if !offset_map.contains_key(&gc.callee_idx) {
                    return Err(PccElfError::new(
                        "E_PCC_SW_CALLEE_BINDING_MISMATCH",
                        format!(
                            "StoreWorld callee `{}` missing callee_target_offsets for grandchild idx {}",
                            rec.canonical_name, gc.callee_idx
                        ),
                    ));
                }
                let gc_rec = sw_store
                    .find_by_ssa_and_raw_hash(gc.ssa_blake3.as_str(), gc.raw_text_blake3.as_str())
                    .ok_or_else(|| {
                        PccElfError::new(
                            "E_PCC_SW_CALLEE_BINDING_MISMATCH",
                            format!(
                                "transitive StoreWorld callee `{}` missing from authenticated --callee-store",
                                gc.canonical_name
                            ),
                        )
                    })?;
                authenticate_sw_callee_and_transitive_oleans(
                    gc_rec,
                    sw_store,
                    sw_semantics_blake3,
                    trust,
                    seen_mods,
                    admitted_out,
                )?;
            }
            UnifiedStoreWorldCallee::Builtin(b) => {
                if !offset_map.contains_key(&b.callee_idx) {
                    return Err(PccElfError::new(
                        "E_PCC_SW_CALLEE_BINDING_MISMATCH",
                        format!(
                            "StoreWorld callee `{}` missing callee_target_offsets for builtin `{}`",
                            rec.canonical_name, b.canonical_name
                        ),
                    ));
                }
                let (kind, canon_rec) = resolve_and_validate_builtin_callee(b)
                    .map_err(|e| PccElfError::new("E_PCC_REGALLOC_CALLEE_HASH_MISMATCH", e.message))?;
                CalleeRegistry::verify_record_integrity(&canon_rec)
                    .map_err(|e| PccElfError::new("E_PCC_REGALLOC_CALLEE_HASH_MISMATCH", e.message))?;
                if kind != BuiltinCalleeKind::Fnv1aHashU8 {
                    return Err(PccElfError::new(
                        "E_PCC_REGALLOC_UNSUPPORTED_CALLEE",
                        format!(
                            "transitive builtin callee kind `{kind:?}` inside `{}` is not yet supported by X86_64RegAllocLinkedSem",
                            rec.canonical_name
                        ),
                    ));
                }
            }
        }
    }

    Ok(canon_ids)
}

/// Consumer-owned per-callee role, protected-region, affine permit, and owned-effect binding
/// used to derive permit-aware single-domain `SwImportId`s (`noble-sw-import/v2`) and populate
/// the authenticated [`ExactImportCatalog`] shared between `os_roles::check_os_node` and linked
/// PCC verification.
///
/// The [`Default`] value preserves Step 1's empty-permit, empty-effect behavior.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SwImportRoleBinding {
    /// Optional portable `spec_id` override; when `None`, deterministically derived from
    /// `BLAKE3(PCC_SW_STORE_PORTABLE_SPEC_DOMAIN, portable_prog_blake3)`.
    pub spec_id_override: Option<Blake3Hex>,
    /// Optional portable contract name; when `None`, defaults to
    /// `PCC_SW_STORE_CANONICAL_CONTRACT_NAME`.
    pub contract_name: Option<String>,
    /// Optional explicit per-parameter contract kinds (e.g., `ProtectedRegion(...)`,
    /// `WritableBuffer`, `AffinePermit { .. }`). When `None`, derived from `entry_pre`.
    pub param_kinds_override: Option<Vec<ParamContractKind>>,
    /// Affine permit production specification (including `required_op_const`,
    /// `required_mailbox_consts`, and `bound_request_arg_indices`).
    pub produces_permit: PermitProductionSpec,
    /// Optional affine permit consumption specification (with non-empty
    /// `bound_request_arg_indices` when consuming a request-bound permit).
    pub consumes_permit: Option<PermitConsumptionSpec>,
    /// Owned protected regions, MMIO allowance, exported/consumed permits, and required
    /// authorities committed inside `SwImportId`.
    pub owned_effects: OwnedEffectSet,
}

impl Default for SwImportRoleBinding {
    fn default() -> Self {
        Self {
            spec_id_override: None,
            contract_name: None,
            param_kinds_override: None,
            produces_permit: PermitProductionSpec::None,
            consumes_permit: None,
            owned_effects: OwnedEffectSet::default(),
        }
    }
}

/// Consumer-owned policy binding authenticated `StoreWorldCalleeStore` programs (keyed strictly
/// by alpha-invariant `portable_prog_blake3: [u8; 32]`, NEVER by mutable names!) to their
/// [`SwImportRoleBinding`]s when deriving an [`ExactImportCatalog`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SwImportRolePolicy {
    bindings_by_portable_prog: BTreeMap<[u8; 32], SwImportRoleBinding>,
    require_explicit_binding_for_all: bool,
}

impl SwImportRolePolicy {
    /// Create a default policy (unlisted programs fall back to default empty role bindings,
    /// matching Step 1 callers and tests).
    pub fn new() -> Self {
        Self::default()
    }

    /// Create a strict policy that FAILS CLOSED if ANY program in `StoreWorldCalleeStore`
    /// lacks an explicit consumer-owned [`SwImportRoleBinding`].
    pub fn strict() -> Self {
        Self {
            bindings_by_portable_prog: BTreeMap::new(),
            require_explicit_binding_for_all: true,
        }
    }

    /// Validate `binding` against parsed `prog`, bind it by alpha-invariant
    /// `portable_prog_blake3`, and return the exact derived `SwImportId` so downstream sink
    /// bindings can pin `required_authority_import_id: Some(auth_id)` directly.
    pub fn bind_program(
        &mut self,
        prog: &StoreWorldSsaProgram,
        binding: SwImportRoleBinding,
    ) -> Result<SwImportId, PccElfError> {
        let portable_prog_b3 = compute_portable_store_world_prog_blake3(prog).map_err(|e| {
            PccElfError::new(
                "E_PCC_REGALLOC_SELECTOR_MISMATCH",
                format!(
                    "failed hashing portable StoreWorld program `{}`: {e}",
                    prog.fn_name()
                ),
            )
        })?;
        let (import_id, _, _) = derive_sw_import_id_with_role_binding(prog, &binding)?;
        self.bind_portable_prog_blake3(portable_prog_b3, binding)?;
        Ok(import_id)
    }

    /// Bind an explicit [`SwImportRoleBinding`] to a precomputed alpha-invariant
    /// `portable_prog_blake3`, rejecting conflicting rebindings fail-closed.
    pub fn bind_portable_prog_blake3(
        &mut self,
        portable_prog_blake3: [u8; 32],
        binding: SwImportRoleBinding,
    ) -> Result<(), PccElfError> {
        if let Some(existing) = self.bindings_by_portable_prog.get(&portable_prog_blake3) {
            if existing == &binding {
                return Ok(());
            }
            return Err(PccElfError::new(
                "E_PCC_REGALLOC_SELECTOR_MISMATCH",
                "conflicting SwImportRoleBinding registered for identical portable_prog_blake3",
            ));
        }
        self.bindings_by_portable_prog
            .insert(portable_prog_blake3, binding);
        Ok(())
    }

    pub fn binding_for_portable_prog(
        &self,
        portable_prog_blake3: &[u8; 32],
    ) -> Option<&SwImportRoleBinding> {
        self.bindings_by_portable_prog.get(portable_prog_blake3)
    }

    pub fn is_strict(&self) -> bool {
        self.require_explicit_binding_for_all
    }

    pub fn len(&self) -> usize {
        self.bindings_by_portable_prog.len()
    }

    pub fn is_empty(&self) -> bool {
        self.bindings_by_portable_prog.is_empty()
    }
}

/// Consumer-owned derived `ExactImportCatalog` + authenticated store record index.
///
/// Private fields + NO `Deserialize`: guarantees that `os_roles::check_os_node` and linked
/// regalloc PCC verification consume the **EXACT SAME** authenticated `ExactImportCatalog`.
pub struct DerivedSwImportCatalog<'a> {
    catalog: ExactImportCatalog,
    by_import_id: BTreeMap<String, Vec<&'a StoreWorldCalleeRecord>>,
    bindings_by_import_id: BTreeMap<SwImportId, SwImportRoleBinding>,
}

impl<'a> DerivedSwImportCatalog<'a> {
    pub fn catalog(&self) -> &ExactImportCatalog {
        &self.catalog
    }

    pub fn records_for_import_id(&self, import_id: &SwImportId) -> Option<&[&'a StoreWorldCalleeRecord]> {
        self.by_import_id.get(&import_id.to_hex()).map(Vec::as_slice)
    }

    pub fn role_binding_for_import_id(&self, import_id: &SwImportId) -> Option<&SwImportRoleBinding> {
        self.bindings_by_import_id.get(import_id)
    }
}

/// Deterministically derive a consumer-owned single-domain `SwImportId` (`noble-sw-import/v2`),
/// `PortableSwContract`, and `OwnedEffectSet` from a parsed `StoreWorldSsaProgram` and an
/// explicit [`SwImportRoleBinding`] (supporting `required_op_const`, `required_mailbox_consts`,
/// non-empty `bound_request_arg_indices`, `PermitConsumptionSpec`, `ProtectedRegion` params,
/// and arbitrary authenticated leaf roles such as one-shot boot-init leaves).
pub fn derive_sw_import_id_with_role_binding(
    prog: &StoreWorldSsaProgram,
    binding: &SwImportRoleBinding,
) -> Result<(SwImportId, PortableSwContract, OwnedEffectSet), PccElfError> {
    // Exhaustive destructuring: ZERO `..` wildcards!
    let SwImportRoleBinding {
        ref spec_id_override,
        ref contract_name,
        ref param_kinds_override,
        ref produces_permit,
        ref consumes_permit,
        ref owned_effects,
    } = *binding;

    let portable_prog_b3 = compute_portable_store_world_prog_blake3(prog).map_err(|e| {
        PccElfError::new(
            "E_PCC_REGALLOC_SELECTOR_MISMATCH",
            format!("failed hashing portable StoreWorld program `{}`: {e}", prog.fn_name()),
        )
    })?;
    let spec_id = match spec_id_override {
        Some(explicit) => explicit.clone(),
        None => {
            let spec_hex = blake3_domain(PCC_SW_STORE_PORTABLE_SPEC_DOMAIN, &portable_prog_b3);
            Blake3Hex::parse(&spec_hex).map_err(|e| {
                PccElfError::new(
                    "E_PCC_REGALLOC_SELECTOR_MISMATCH",
                    format!("invalid derived portable spec_id: {e}"),
                )
            })?
        }
    };

    let entry_pre = prog.entry_pre();
    let param_kinds = match param_kinds_override {
        Some(explicit) => explicit.clone(),
        None => {
            let mut derived = Vec::with_capacity(prog.arity());
            for arg_idx in 0..prog.arity() {
                let max_writable = entry_pre
                    .writable_const
                    .iter()
                    .filter_map(|&(a, n)| (a == arg_idx && n > 0 && n < (1u64 << 62)).then_some(n))
                    .max();
                let max_readable = entry_pre
                    .readable_const
                    .iter()
                    .filter_map(|&(a, n)| (a == arg_idx && n > 0 && n < (1u64 << 62)).then_some(n))
                    .max();
                if let Some(byte_len) = max_writable {
                    derived.push(ParamContractKind::WritableBuffer { byte_len });
                } else if let Some(byte_len) = max_readable {
                    derived.push(ParamContractKind::ReadableBuffer { byte_len });
                } else {
                    derived.push(ParamContractKind::Scalar);
                }
            }
            derived
        }
    };

    let resolved_contract_name = match contract_name {
        Some(name) => name.clone(),
        None => PCC_SW_STORE_CANONICAL_CONTRACT_NAME.to_string(),
    };

    let contract = PortableSwContract {
        spec_id,
        contract_name: resolved_contract_name,
        arity: prog.arity(),
        param_kinds,
        entry_pre: entry_pre.clone(),
        produces_permit: produces_permit.clone(),
        consumes_permit: consumes_permit.clone(),
    };
    let owned_effects_cloned = owned_effects.clone();
    let import_id = SwImportId::derive(prog, &contract, &owned_effects_cloned).map_err(|e| {
        PccElfError::new(
            "E_PCC_REGALLOC_SELECTOR_MISMATCH",
            format!(
                "failed deriving canonical SwImportId for `{}`: {e}",
                prog.fn_name()
            ),
        )
    })?;
    Ok((import_id, contract, owned_effects_cloned))
}

/// Deterministically derive the canonical single-domain `SwImportId` (`noble-sw-import/v2`),
/// `PortableSwContract`, and `OwnedEffectSet` directly from a parsed `StoreWorldSsaProgram`
/// using the default empty role binding.
///
/// The derived identity depends ONLY on portable program semantics + entry preconditions (ZERO
/// target machine bytes, ZERO function/variable names), and is guaranteed distinct from legacy v1
/// `raw_text_blake3`/`text_blake3`/`ssa_blake3` domains.
pub fn derive_canonical_sw_import_id_for_program(
    prog: &StoreWorldSsaProgram,
) -> Result<(SwImportId, PortableSwContract, OwnedEffectSet), PccElfError> {
    derive_sw_import_id_with_role_binding(prog, &SwImportRoleBinding::default())
}

/// Deterministically derive a permit-aware `SwImportId` for a certified `StoreWorldCalleeRecord`
/// using an explicit consumer-owned [`SwImportRoleBinding`].
pub fn derive_sw_import_id_for_record_with_role_binding(
    rec: &StoreWorldCalleeRecord,
    binding: &SwImportRoleBinding,
) -> Result<(SwImportId, PortableSwContract, OwnedEffectSet), PccElfError> {
    match &rec.origin {
        StoreWorldCalleeOrigin::CertifiedStoreWorld {
            depth: _,
            lean_module: _,
            lean_callee_fn: _,
            lean_contract_theorem: _,
            lean_frame_theorem: _,
            lean_resource_theorem: _,
            olean_dir: _,
            olean_blake3: _,
            callee_target_offsets: _,
            parsed_prog,
        } => derive_sw_import_id_with_role_binding(parsed_prog, binding),
        StoreWorldCalleeOrigin::Builtin { name } => Err(PccElfError::new(
            "E_SW_STORE_BUILTIN_FORBIDDEN",
            format!("cannot derive SwImportId for forbidden Builtin store record `{name}`"),
        )),
    }
}

/// Deterministically derive the canonical `SwImportId` for a certified `StoreWorldCalleeRecord`
/// from its embedded authenticated `parsed_prog` (default empty role binding).
pub fn derive_canonical_sw_import_id_for_record(
    rec: &StoreWorldCalleeRecord,
) -> Result<(SwImportId, PortableSwContract, OwnedEffectSet), PccElfError> {
    derive_sw_import_id_for_record_with_role_binding(rec, &SwImportRoleBinding::default())
}

/// Resolve the [`SwImportRoleBinding`] for `rec` under `role_policy` (keyed by alpha-invariant
/// `portable_prog_blake3`) and derive its permit-aware `SwImportId`.
pub fn derive_sw_import_id_for_record_with_policy(
    rec: &StoreWorldCalleeRecord,
    role_policy: &SwImportRolePolicy,
) -> Result<(SwImportId, PortableSwContract, OwnedEffectSet, SwImportRoleBinding), PccElfError> {
    let parsed_prog = match &rec.origin {
        StoreWorldCalleeOrigin::CertifiedStoreWorld {
            depth: _,
            lean_module: _,
            lean_callee_fn: _,
            lean_contract_theorem: _,
            lean_frame_theorem: _,
            lean_resource_theorem: _,
            olean_dir: _,
            olean_blake3: _,
            callee_target_offsets: _,
            parsed_prog,
        } => parsed_prog,
        StoreWorldCalleeOrigin::Builtin { name } => {
            return Err(PccElfError::new(
                "E_SW_STORE_BUILTIN_FORBIDDEN",
                format!("cannot derive SwImportId for forbidden Builtin store record `{name}`"),
            ));
        }
    };
    let portable_prog_b3 = compute_portable_store_world_prog_blake3(parsed_prog).map_err(|e| {
        PccElfError::new(
            "E_PCC_REGALLOC_SELECTOR_MISMATCH",
            format!(
                "failed hashing portable StoreWorld program `{}`: {e}",
                rec.canonical_name
            ),
        )
    })?;
    let binding = match role_policy.binding_for_portable_prog(&portable_prog_b3) {
        Some(b) => b.clone(),
        None if role_policy.is_strict() => {
            return Err(PccElfError::new(
                "E_PCC_REGALLOC_SELECTOR_MISMATCH",
                format!(
                    "strict SwImportRolePolicy missing explicit role binding for store callee `{}`",
                    rec.canonical_name
                ),
            ));
        }
        None => SwImportRoleBinding::default(),
    };
    let (import_id, contract, owned_effects) =
        derive_sw_import_id_with_role_binding(parsed_prog, &binding)?;
    Ok((import_id, contract, owned_effects, binding))
}

/// Build the consumer-owned authenticated [`DerivedSwImportCatalog`] directly from a verified
/// [`StoreWorldCalleeStore`] and [`SwImportRolePolicy`].
///
/// The returned `DerivedSwImportCatalog::catalog()` is the exact [`ExactImportCatalog`] used
/// for both `os_roles::check_os_node` and linked PCC verification.
pub fn build_derived_sw_import_catalog<'a>(
    store: &'a StoreWorldCalleeStore,
    role_policy: &SwImportRolePolicy,
) -> Result<DerivedSwImportCatalog<'a>, PccElfError> {
    let mut catalog = ExactImportCatalog::new();
    let mut by_import_id: BTreeMap<String, Vec<&'a StoreWorldCalleeRecord>> = BTreeMap::new();
    let mut bindings_by_import_id: BTreeMap<SwImportId, SwImportRoleBinding> = BTreeMap::new();
    for rec in store.all() {
        let parsed_prog = match &rec.origin {
            StoreWorldCalleeOrigin::CertifiedStoreWorld {
                depth: _,
                lean_module: _,
                lean_callee_fn: _,
                lean_contract_theorem: _,
                lean_frame_theorem: _,
                lean_resource_theorem: _,
                olean_dir: _,
                olean_blake3: _,
                callee_target_offsets: _,
                parsed_prog,
            } => parsed_prog,
            StoreWorldCalleeOrigin::Builtin { name } => {
                return Err(PccElfError::new(
                    "E_SW_STORE_BUILTIN_FORBIDDEN",
                    format!("forbidden Builtin record `{name}` in authenticated callee store"),
                ));
            }
        };
        let (import_id, contract, owned_effects, binding) =
            derive_sw_import_id_for_record_with_policy(rec, role_policy)?;
        let import_hex = import_id.to_hex();
        if import_hex == rec.raw_text_blake3.as_str()
            || import_hex == rec.text_blake3.as_str()
            || import_hex == rec.ssa_blake3.as_str()
        {
            return Err(PccElfError::new(
                "E_PCC_REGALLOC_SELECTOR_MISMATCH",
                format!(
                    "derived SwImportId `{import_hex}` collided with legacy hash domain for `{}`",
                    rec.canonical_name
                ),
            ));
        }
        let registered = catalog
            .register(&rec.canonical_name, parsed_prog, contract, owned_effects)
            .map_err(|e| {
                PccElfError::new(
                    "E_PCC_REGALLOC_SELECTOR_MISMATCH",
                    format!(
                        "failed registering `{}` in derived ExactImportCatalog: {e}",
                        rec.canonical_name
                    ),
                )
            })?;
        if registered != import_id {
            return Err(PccElfError::new(
                "E_PCC_REGALLOC_SELECTOR_MISMATCH",
                format!(
                    "catalog registration SwImportId `{registered}` disagreed with derived `{import_id}`"
                ),
            ));
        }
        catalog.record_legacy_wrong_domain_hash(rec.raw_text_blake3.clone(), "raw_text_blake3");
        catalog.record_legacy_wrong_domain_hash(rec.text_blake3.clone(), "text_blake3");
        by_import_id.entry(import_hex).or_default().push(rec);
        bindings_by_import_id.insert(import_id, binding);
    }
    Ok(DerivedSwImportCatalog {
        catalog,
        by_import_id,
        bindings_by_import_id,
    })
}

enum ExpectedLinkedCallee<'a> {
    Builtin(&'a ResolvedCallee),
    StoreWorldV1(&'a ResolvedStoreWorldCallee),
    SwImportV2(&'a ResolvedSwImport),
}

impl<'a> ExpectedLinkedCallee<'a> {
    fn callee_idx(&self) -> usize {
        match self {
            Self::Builtin(c) => c.callee_idx,
            Self::StoreWorldV1(c) => c.callee_idx,
            Self::SwImportV2(c) => c.callee_idx,
        }
    }
}

fn collect_expected_linked_callees<'a>(
    prog: &'a StoreWorldSsaProgram,
) -> Result<Vec<ExpectedLinkedCallee<'a>>, PccElfError> {
    if !prog.sw_callees().is_empty() && !prog.sw_imports().is_empty() {
        return Err(PccElfError::new(
            "E_PCC_REGALLOC_SELECTOR_MISMATCH",
            "program cannot mix legacy v1 raw_text_blake3 sw_callees with v2 SwImportId sw_imports",
        ));
    }
    let mut expected = Vec::with_capacity(
        prog.callees().len() + prog.sw_callees().len() + prog.sw_imports().len(),
    );
    for c in prog.callees() {
        expected.push(ExpectedLinkedCallee::Builtin(c));
    }
    for sw in prog.sw_callees() {
        expected.push(ExpectedLinkedCallee::StoreWorldV1(sw));
    }
    for imp in prog.sw_imports() {
        expected.push(ExpectedLinkedCallee::SwImportV2(imp));
    }
    expected.sort_by_key(ExpectedLinkedCallee::callee_idx);
    Ok(expected)
}

/// Independently validate a linked regalloc allocation map (`noble-regalloc-linked-map/v1`),
/// authenticate all direct & transitive callees from the single-read `CheckedCalleeStoreSnapshot`
/// using the consumer-owned [`SwImportRolePolicy`], and verify exact ELF64 `.text` layout
/// (caller + padding + placed callees + ZERO trailing bytes).
pub(crate) fn validate_and_build_linked_regalloc_plan(
    prog: &StoreWorldSsaProgram,
    alloc_map: &RegallocLinkedAllocMapInput,
    elf_text_bytes: &[u8],
    store_snapshot: Option<&CheckedCalleeStoreSnapshot>,
    sw_semantics_blake3: &str,
    trust: &LeanTrustOptions,
    role_policy: &SwImportRolePolicy,
) -> Result<ValidatedLinkedRegallocPlan, PccElfError> {
    // Exhaustive destructuring: ZERO `..` wildcards!
    let RegallocLinkedAllocMapInput {
        ref schema,
        emit_mode,
        ref fn_name,
        ref ssa_blake3,
        arg_count,
        num_slots,
        ret_slot,
        ref slot_locations,
        ref callee_saved_pushed,
        frame_bytes,
        max_spill_off,
        wide_spills_triggered,
        caller_stack_bytes,
        max_child_call_stack_bytes,
        static_stack_bound_bytes,
        pre_call_rsp_16_aligned,
        ref reg_pool,
        regs_allocated,
        spilled_slots,
        spill_frame_slots,
        const_folded_slots,
        ref callee_placements,
    } = *alloc_map;

    if schema != REGALLOC_LINKED_ALLOC_MAP_SCHEMA {
        return Err(PccElfError::new(
            "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
            format!(
                "linked alloc-map schema `{schema}` disagrees with expected `{REGALLOC_LINKED_ALLOC_MAP_SCHEMA}`"
            ),
        ));
    }
    if emit_mode != RegallocEmitModeInput::CanonicalLinkedPcc {
        return Err(PccElfError::new(
            "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
            format!(
                "linked alloc-map emit_mode `{emit_mode:?}` must be `canonical_linked_pcc`"
            ),
        ));
    }
    if fn_name != prog.fn_name() {
        return Err(PccElfError::new(
            "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
            format!(
                "linked alloc-map fn_name `{fn_name}` disagrees with `.nssa` fn_name `{}`",
                prog.fn_name()
            ),
        ));
    }
    if ssa_blake3 != prog.ssa_blake3() {
        return Err(PccElfError::new(
            "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
            format!(
                "linked alloc-map ssa_blake3 `{ssa_blake3}` disagrees with `.nssa` ssa_blake3 `{}`",
                prog.ssa_blake3()
            ),
        ));
    }
    if arg_count != prog.arity() || arg_count > 4 || arg_count > num_slots {
        return Err(PccElfError::new(
            "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
            format!(
                "linked alloc-map arg_count ({arg_count}) disagrees with `.nssa` arity ({})",
                prog.arity()
            ),
        ));
    }
    if num_slots != prog.num_slots() || num_slots == 0 {
        return Err(PccElfError::new(
            "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
            format!(
                "linked alloc-map num_slots ({num_slots}) disagrees with `.nssa` ({})",
                prog.num_slots()
            ),
        ));
    }
    if ret_slot != prog.ret_slot() || ret_slot >= num_slots {
        return Err(PccElfError::new(
            "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
            format!(
                "linked alloc-map ret_slot ({ret_slot}) disagrees with `.nssa` ({})",
                prog.ret_slot()
            ),
        ));
    }
    if slot_locations.len() != num_slots {
        return Err(PccElfError::new(
            "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
            format!(
                "linked alloc-map slot_locations.len() ({}) != num_slots ({num_slots})",
                slot_locations.len()
            ),
        ));
    }
    let expected_pool: Vec<String> = ALLOCATABLE_REG_NAMES
        .iter()
        .map(|s| (*s).to_string())
        .collect();
    if reg_pool != &expected_pool {
        return Err(PccElfError::new(
            "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
            format!(
                "linked alloc-map reg_pool {reg_pool:?} disagrees with expected {expected_pool:?}"
            ),
        ));
    }
    if frame_bytes > MAX_CANONICAL_LINKED_FRAME_BYTES || frame_bytes % 8 != 0 {
        return Err(PccElfError::new(
            "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
            format!(
                "linked alloc-map frame_bytes ({frame_bytes}) must be a multiple of 8 and <= {MAX_CANONICAL_LINKED_FRAME_BYTES}"
            ),
        ));
    }

    check_linked_ram_only_effects(prog.body())?;

    // Validate `callee_saved_pushed` (all unique allocatable callee-saved registers).
    let mut saved_callee_regs = Vec::with_capacity(callee_saved_pushed.len());
    let mut saved_set = BTreeSet::new();
    for reg_name in callee_saved_pushed {
        if !CALLEE_SAVED_ALLOC_REGS.contains(&reg_name.as_str()) {
            return Err(PccElfError::new(
                "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
                format!("invalid register `{reg_name}` in callee_saved_pushed"),
            ));
        }
        let gpr = LeanGpr::parse_allocatable(reg_name).ok_or_else(|| {
            PccElfError::new(
                "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
                format!("unknown register `{reg_name}` in callee_saved_pushed"),
            )
        })?;
        if !saved_set.insert(gpr) {
            return Err(PccElfError::new(
                "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
                format!("duplicate register `{reg_name}` in callee_saved_pushed"),
            ));
        }
        saved_callee_regs.push(gpr);
    }

    // Strict 16-byte pre-call RSP alignment invariant (System V AMD64 ABI + X86_64RegAllocLinkedSem).
    let expected_caller_stack_bytes = saved_callee_regs
        .len()
        .saturating_mul(8)
        .saturating_add(if frame_bytes > 0 {
            frame_bytes.saturating_add(8)
        } else {
            0
        });
    if !pre_call_rsp_16_aligned || expected_caller_stack_bytes % 16 != 8 {
        return Err(PccElfError::new(
            "E_PCC_REGALLOC_STACK_ALIGNMENT",
            format!(
                "linked regalloc caller violates 16-byte pre-call RSP alignment (pre_call_rsp_16_aligned={pre_call_rsp_16_aligned}, caller_stack_bytes={expected_caller_stack_bytes}, mod 16 = {})",
                expected_caller_stack_bytes % 16
            ),
        ));
    }
    if caller_stack_bytes != expected_caller_stack_bytes {
        return Err(PccElfError::new(
            "E_PCC_REGALLOC_STACK_ALIGNMENT",
            format!(
                "linked alloc-map caller_stack_bytes ({caller_stack_bytes}) disagrees with derived ({expected_caller_stack_bytes})"
            ),
        ));
    }

    let audit = SlotAccessAudit::audit(prog);
    let mut slot_locs: Vec<LeanLinkedSlotLoc> = Vec::with_capacity(num_slots);
    let mut count_reg = 0usize;
    let mut count_spill = 0usize;
    let mut count_const = 0usize;
    let mut distinct_spill_offs: BTreeSet<u32> = BTreeSet::new();

    for (idx, entry) in slot_locations.iter().enumerate() {
        let RegallocLinkedSlotEntryInput { slot, ref location } = *entry;
        if slot != idx {
            return Err(PccElfError::new(
                "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
                format!("slot_locations[{idx}] has mismatched slot index {slot}"),
            ));
        }
        match location {
            RegallocLinkedSlotLocInput::Reg { reg } => {
                let gpr = LeanGpr::parse_allocatable(reg).ok_or_else(|| {
                    PccElfError::new(
                        "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
                        format!("slot {idx} assigned non-allocatable register `{reg}`"),
                    )
                })?;
                if gpr.is_callee_saved() && !saved_set.contains(&gpr) {
                    return Err(PccElfError::new(
                        "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
                        format!(
                            "slot {idx} uses callee-saved register `{reg}` missing from callee_saved_pushed"
                        ),
                    ));
                }
                slot_locs.push(LeanLinkedSlotLoc::Reg(gpr));
                count_reg += 1;
            }
            RegallocLinkedSlotLocInput::Spill { disp, fits_disp8 } => {
                let expected_fits = *disp <= 128;
                if *disp < 8
                    || (*disp as usize) > frame_bytes
                    || (*disp as usize) > MAX_CANONICAL_LINKED_FRAME_BYTES
                    || *disp % 8 != 0
                    || *fits_disp8 != expected_fits
                {
                    return Err(PccElfError::new(
                        "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
                        format!(
                            "slot {idx} has invalid linked spill disp={disp} (fits_disp8={fits_disp8}, expected_fits={expected_fits}, frame_bytes={frame_bytes})"
                        ),
                    ));
                }
                distinct_spill_offs.insert(*disp);
                slot_locs.push(LeanLinkedSlotLoc::Spill(*disp));
                count_spill += 1;
            }
            RegallocLinkedSlotLocInput::Const { value } => {
                if idx < arg_count {
                    return Err(PccElfError::new(
                        "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
                        format!("entry argument slot {idx} cannot be const-folded"),
                    ));
                }
                if audit.writes[idx] != 1
                    || audit.written_in_cf[idx]
                    || audit.read_before_const_def[idx]
                    || audit.top_level_const[idx] != Some(*value)
                {
                    return Err(PccElfError::new(
                        "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
                        format!(
                            "linked alloc-map claims slot {idx} is Const({value}), contradicting `.nssa` source audit"
                        ),
                    ));
                }
                slot_locs.push(LeanLinkedSlotLoc::Const(*value));
                count_const += 1;
            }
        }
    }

    let derived_max_spill_off = distinct_spill_offs.iter().copied().max().unwrap_or(0);
    let derived_wide_spills = derived_max_spill_off > 128;
    if count_reg != regs_allocated
        || count_spill != spilled_slots
        || count_const != const_folded_slots
        || spill_frame_slots != distinct_spill_offs.len()
        || spill_frame_slots.saturating_mul(8) > frame_bytes
        || max_spill_off != derived_max_spill_off
        || wide_spills_triggered != derived_wide_spills
    {
        return Err(PccElfError::new(
            "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
            format!(
                "linked alloc-map summary disagrees with slot_locations (regs={count_reg}/{regs_allocated}, spills={count_spill}/{spilled_slots}, frame_slots={}/{spill_frame_slots}, consts={count_const}/{const_folded_slots}, max_spill_off={derived_max_spill_off}/{max_spill_off}, wide={derived_wide_spills}/{wide_spills_triggered})",
                distinct_spill_offs.len()
            ),
        ));
    }

    let caller_text_len =
        compute_ra_caller_len(prog, arg_count, &slot_locs, &saved_callee_regs, frame_bytes)?;
    if caller_text_len > elf_text_bytes.len() {
        return Err(PccElfError::new(
            "E_PCC_REGALLOC_BYTES_MISMATCH",
            format!(
                "derived caller_text_len ({caller_text_len}) exceeds extracted ELF `.text` length ({})",
                elf_text_bytes.len()
            ),
        ));
    }

    let expected_callees = collect_expected_linked_callees(prog)?;
    if callee_placements.len() != expected_callees.len() {
        return Err(PccElfError::new(
            "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
            format!(
                "linked alloc-map callee_placements.len() ({}) disagrees with parsed `.nssa` callees ({})",
                callee_placements.len(),
                expected_callees.len()
            ),
        ));
    }

    let derived_sw_import_index = if !prog.sw_imports().is_empty() {
        let snapshot = store_snapshot.ok_or_else(|| {
            PccElfError::new(
                "E_PCC_CALLEE_STORE_PIN_REQUIRED",
                "v2 SwImportId callees require authenticated --callee-store",
            )
        })?;
        Some(build_derived_sw_import_catalog(snapshot.store(), role_policy)?)
    } else {
        None
    };

    let mut verified_callees: Vec<VerifiedLinkedRegallocCallee> =
        Vec::with_capacity(expected_callees.len());
    let mut seen_mods: BTreeSet<String> = BTreeSet::new();
    let mut admitted_sw_oleans: Vec<AdmittedStoreWorldCalleeOlean> = Vec::new();
    let mut prev_end = caller_text_len;

    for (idx, (expected_callee, placement)) in
        expected_callees.iter().zip(callee_placements.iter()).enumerate()
    {
        // Exhaustive destructuring: ZERO `..` wildcards!
        let RegallocLinkedCalleePlacementInput {
            callee_idx,
            ref name,
            selector_kind,
            ref callee_hash,
            abi_kind,
            target_offset,
            byte_len,
            arity,
            static_stack_bytes,
            ref raw_text_blake3,
        } = *placement;

        if callee_idx != idx || expected_callee.callee_idx() != idx {
            return Err(PccElfError::new(
                "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
                format!(
                    "callee_placements[{idx}].callee_idx ({callee_idx}) disagrees with expected index {idx}"
                ),
            ));
        }

        let (rec_arity, rec_stack, rec_bytes, verified_kind) = match expected_callee {
            ExpectedLinkedCallee::Builtin(c) => {
                if name != &c.canonical_name {
                    return Err(PccElfError::new(
                        "E_PCC_REGALLOC_CALLEE_HASH_MISMATCH",
                        format!(
                            "callee_placements[{idx}].name `{name}` disagrees with parsed `.nssa` callee `{}`",
                            c.canonical_name
                        ),
                    ));
                }
                if selector_kind != RegallocCalleeSelectorKindInput::RawTextBlake3 {
                    return Err(PccElfError::new(
                        "E_PCC_REGALLOC_SELECTOR_MISMATCH",
                        format!(
                            "callee_placements[{idx}] (`{name}`) has selector_kind `{selector_kind:?}`, but builtin callee binds strictly by `raw_text_blake3`"
                        ),
                    ));
                }
                if callee_hash != &c.raw_text_blake3 || raw_text_blake3 != &c.raw_text_blake3 {
                    return Err(PccElfError::new(
                        "E_PCC_REGALLOC_SELECTOR_MISMATCH",
                        format!(
                            "callee_placements[{idx}] (`{name}`) hash (`{callee_hash}` / `{raw_text_blake3}`) disagrees with parsed `.nssa` raw_text_blake3 `{}`",
                            c.raw_text_blake3
                        ),
                    ));
                }
                if abi_kind != RegallocCalleeAbiKindInput::BuiltinLeaf {
                    return Err(PccElfError::new(
                        "E_PCC_REGALLOC_CALLEE_ABI_MISMATCH",
                        format!(
                            "builtin callee `{name}` declared abi_kind `{abi_kind:?}` (expected `builtin_leaf`)"
                        ),
                    ));
                }
                let (kind, rec) = resolve_and_validate_builtin_callee(c).map_err(|e| {
                    PccElfError::new("E_PCC_REGALLOC_CALLEE_HASH_MISMATCH", e.message)
                })?;
                CalleeRegistry::verify_record_integrity(&rec).map_err(|e| {
                    PccElfError::new("E_PCC_REGALLOC_CALLEE_HASH_MISMATCH", e.message)
                })?;
                if kind != BuiltinCalleeKind::Fnv1aHashU8 {
                    return Err(PccElfError::new(
                        "E_PCC_REGALLOC_UNSUPPORTED_CALLEE",
                        format!(
                            "builtin callee `{name}` ({kind:?}) is not yet supported by X86_64RegAllocLinkedSem"
                        ),
                    ));
                }
                if rec.raw_text_blake3 != *raw_text_blake3 {
                    return Err(PccElfError::new(
                        "E_PCC_REGALLOC_CALLEE_HASH_MISMATCH",
                        format!(
                            "builtin callee `{name}` raw_text_blake3 mismatch ({raw_text_blake3} vs {})",
                            rec.raw_text_blake3
                        ),
                    ));
                }
                (
                    rec.arity,
                    rec.static_stack_bytes,
                    rec.text_bytes,
                    VerifiedLinkedCalleeKind::BuiltinFnv1a {
                        raw_text_blake3: rec.raw_text_blake3,
                    },
                )
            }
            ExpectedLinkedCallee::StoreWorldV1(sw) => {
                if name != &sw.canonical_name {
                    return Err(PccElfError::new(
                        "E_PCC_REGALLOC_CALLEE_HASH_MISMATCH",
                        format!(
                            "callee_placements[{idx}].name `{name}` disagrees with parsed `.nssa` callee `{}`",
                            sw.canonical_name
                        ),
                    ));
                }
                // Strict typed selector domain enforcement: `SwImportId` and `RawTextBlake3` are NEVER interchangeable!
                if selector_kind != RegallocCalleeSelectorKindInput::RawTextBlake3 {
                    return Err(PccElfError::new(
                        "E_PCC_REGALLOC_SELECTOR_MISMATCH",
                        format!(
                            "callee_placements[{idx}] (`{name}`) has selector_kind `{selector_kind:?}`, but parsed `.nssa` binds by `raw_text_blake3`"
                        ),
                    ));
                }
                if callee_hash != sw.raw_text_blake3.as_str()
                    || raw_text_blake3 != sw.raw_text_blake3.as_str()
                {
                    return Err(PccElfError::new(
                        "E_PCC_REGALLOC_SELECTOR_MISMATCH",
                        format!(
                            "callee_placements[{idx}] (`{name}`) hash (`{callee_hash}` / `{raw_text_blake3}`) disagrees with parsed `.nssa` raw_text_blake3 `{}`",
                            sw.raw_text_blake3
                        ),
                    ));
                }
                if abi_kind != RegallocCalleeAbiKindInput::StackStoreWorld {
                    return Err(PccElfError::new(
                        "E_PCC_REGALLOC_CALLEE_ABI_MISMATCH",
                        format!(
                            "StoreWorld callee `{name}` declared abi_kind `{abi_kind:?}`, but authenticated StoreWorldCalleeStore certifies `stack_store_world`"
                        ),
                    ));
                }
                let snapshot = store_snapshot.ok_or_else(|| {
                    PccElfError::new(
                        "E_PCC_CALLEE_STORE_PIN_REQUIRED",
                        format!("StoreWorld callee `{name}` requires authenticated --callee-store"),
                    )
                })?;
                let rec = snapshot
                    .store()
                    .find_by_ssa_and_raw_hash(sw.ssa_blake3.as_str(), sw.raw_text_blake3.as_str())
                    .ok_or_else(|| {
                        PccElfError::new(
                            "E_PCC_REGALLOC_CALLEE_HASH_MISMATCH",
                            format!(
                                "StoreWorld callee `{name}` missing from authenticated --callee-store"
                            ),
                        )
                    })?;
                let canon_ids = authenticate_sw_callee_and_transitive_oleans(
                    rec,
                    snapshot.store(),
                    sw_semantics_blake3,
                    trust,
                    &mut seen_mods,
                    &mut admitted_sw_oleans,
                )?;
                (
                    rec.arity,
                    rec.static_stack_bytes,
                    rec.text_bytes.clone(),
                    VerifiedLinkedCalleeKind::StackStoreWorld {
                        binding: Box::new(AuthenticatedSwCalleeBinding {
                            canon_ids,
                            record: rec.clone(),
                        }),
                        selector_kind: RegallocCalleeSelectorKindInput::RawTextBlake3,
                        call_site_hash: sw.raw_text_blake3.as_str().to_string(),
                    },
                )
            }
            ExpectedLinkedCallee::SwImportV2(imp) => {
                // Strict typed selector domain enforcement: v2 `SwImportId` MUST NEVER accept `RawTextBlake3`!
                if selector_kind != RegallocCalleeSelectorKindInput::SwImportId {
                    return Err(PccElfError::new(
                        "E_PCC_REGALLOC_SELECTOR_MISMATCH",
                        format!(
                            "callee_placements[{idx}] (`{name}`) has selector_kind `{selector_kind:?}`, but parsed `.nssa` binds strictly by `sw_import_id`"
                        ),
                    ));
                }
                if callee_hash != imp.import_id_hex.as_str() {
                    return Err(PccElfError::new(
                        "E_PCC_REGALLOC_SELECTOR_MISMATCH",
                        format!(
                            "callee_placements[{idx}] (`{name}`) callee_hash `{callee_hash}` disagrees with parsed `.nssa` SwImportId `{}`",
                            imp.import_id_hex
                        ),
                    ));
                }
                if callee_hash == raw_text_blake3 {
                    return Err(PccElfError::new(
                        "E_PCC_REGALLOC_SELECTOR_MISMATCH",
                        format!(
                            "callee_placements[{idx}] (`{name}`) conflates SwImportId `{callee_hash}` with raw_text_blake3"
                        ),
                    ));
                }
                if abi_kind != RegallocCalleeAbiKindInput::StackStoreWorld {
                    return Err(PccElfError::new(
                        "E_PCC_REGALLOC_CALLEE_ABI_MISMATCH",
                        format!(
                            "SwImportId callee `{name}` declared abi_kind `{abi_kind:?}`, but authenticated StoreWorldCalleeStore certifies `stack_store_world`"
                        ),
                    ));
                }
                let snapshot = store_snapshot.ok_or_else(|| {
                    PccElfError::new(
                        "E_PCC_CALLEE_STORE_PIN_REQUIRED",
                        format!("SwImportId callee `{name}` requires authenticated --callee-store"),
                    )
                })?;
                let import_index = derived_sw_import_index.as_ref().ok_or_else(|| {
                    PccElfError::new(
                        "E_PCC_CALLEE_STORE_PIN_REQUIRED",
                        "missing derived SwImportId index for authenticated store",
                    )
                })?;
                let candidates = import_index
                    .by_import_id
                    .get(imp.import_id_hex.as_str())
                    .ok_or_else(|| {
                        PccElfError::new(
                            "E_PCC_REGALLOC_CALLEE_HASH_MISMATCH",
                            format!(
                                "SwImportId `{}` (`{name}`) missing from authenticated --callee-store",
                                imp.import_id_hex
                            ),
                        )
                    })?;
                let matched: Vec<&StoreWorldCalleeRecord> = candidates
                    .iter()
                    .copied()
                    .filter(|cand| cand.raw_text_blake3.as_str() == raw_text_blake3.as_str())
                    .collect();
                if matched.len() != 1 {
                    return Err(PccElfError::new(
                        "E_PCC_REGALLOC_CALLEE_HASH_MISMATCH",
                        format!(
                            "SwImportId `{}` (`{name}`) expected unique authenticated record matching raw_text_blake3 `{raw_text_blake3}`, found {}",
                            imp.import_id_hex,
                            matched.len()
                        ),
                    ));
                }
                let rec = matched[0];
                let (re_derived_id, _, _, _) =
                    derive_sw_import_id_for_record_with_policy(rec, role_policy)?;
                if re_derived_id.to_hex() != imp.import_id_hex.as_str() {
                    return Err(PccElfError::new(
                        "E_PCC_REGALLOC_SELECTOR_MISMATCH",
                        format!(
                            "re-derived SwImportId `{re_derived_id}` for `{}` disagrees with `{}`",
                            rec.canonical_name, imp.import_id_hex
                        ),
                    ));
                }
                if name != &rec.canonical_name {
                    return Err(PccElfError::new(
                        "E_PCC_REGALLOC_CALLEE_HASH_MISMATCH",
                        format!(
                            "callee_placements[{idx}].name `{name}` disagrees with authenticated SwImportId record `{}`",
                            rec.canonical_name
                        ),
                    ));
                }
                if rec.arity != imp.arity
                    || rec.entry_pre != imp.entry_pre
                    || rec.static_stack_bytes != imp.static_stack_bytes
                    || rec.depth != imp.depth
                {
                    return Err(PccElfError::new(
                        "E_PCC_REGALLOC_CALLEE_HASH_MISMATCH",
                        format!(
                            "authenticated SwImportId record `{}` contract/ABI disagrees with parsed ResolvedSwImport",
                            rec.canonical_name
                        ),
                    ));
                }
                let canon_ids = authenticate_sw_callee_and_transitive_oleans(
                    rec,
                    snapshot.store(),
                    sw_semantics_blake3,
                    trust,
                    &mut seen_mods,
                    &mut admitted_sw_oleans,
                )?;
                (
                    rec.arity,
                    rec.static_stack_bytes,
                    rec.text_bytes.clone(),
                    VerifiedLinkedCalleeKind::StackStoreWorld {
                        binding: Box::new(AuthenticatedSwCalleeBinding {
                            canon_ids,
                            record: rec.clone(),
                        }),
                        selector_kind: RegallocCalleeSelectorKindInput::SwImportId,
                        call_site_hash: imp.import_id_hex.as_str().to_string(),
                    },
                )
            }
        };

        if arity != rec_arity || byte_len != rec_bytes.len() {
            return Err(PccElfError::new(
                "E_PCC_REGALLOC_CALLEE_HASH_MISMATCH",
                format!(
                    "callee_placements[{idx}] (`{name}`) arity/byte_len ({arity}/{byte_len}) disagrees with authenticated store ({rec_arity}/{})",
                    rec_bytes.len()
                ),
            ));
        }
        if static_stack_bytes != rec_stack {
            return Err(PccElfError::new(
                "E_PCC_REGALLOC_STACK_BOUND_MISMATCH",
                format!(
                    "callee_placements[{idx}] (`{name}`) static_stack_bytes ({static_stack_bytes}) disagrees with authenticated store ({rec_stack})"
                ),
            ));
        }

        if target_offset < prev_end {
            return Err(PccElfError::new(
                "E_PCC_REGALLOC_CALLEE_BYTES_MISMATCH",
                format!(
                    "callee_placements[{idx}] (`{name}`) target_offset ({target_offset}) overlaps prior extent ending at {prev_end}"
                ),
            ));
        }
        let Some(end_off) = target_offset.checked_add(byte_len) else {
            return Err(PccElfError::new(
                "E_PCC_REGALLOC_CALLEE_BYTES_MISMATCH",
                format!("callee_placements[{idx}] (`{name}`) offset overflow"),
            ));
        };
        if end_off > elf_text_bytes.len() {
            return Err(PccElfError::new(
                "E_PCC_REGALLOC_CALLEE_BYTES_MISMATCH",
                format!(
                    "callee_placements[{idx}] (`{name}`) extent [{target_offset}..{end_off}) exceeds extracted ELF `.text` length ({})",
                    elf_text_bytes.len()
                ),
            ));
        }

        // Verify inter-section padding bytes strictly (`0xCC` INT3 or `0x90` NOP only).
        for (pad_idx, &b) in elf_text_bytes[prev_end..target_offset].iter().enumerate() {
            if b != 0xCC && b != 0x90 {
                return Err(PccElfError::new(
                    "E_PCC_REGALLOC_BYTES_MISMATCH",
                    format!(
                        "non-padding byte 0x{b:02x} at offset {} between prior extent ({prev_end}) and callee `{name}` ({target_offset})",
                        prev_end + pad_idx
                    ),
                ));
            }
        }

        // Independently verify exact raw placed callee bytes inside loader-view ELF64 `.text`!
        let placed_slice = &elf_text_bytes[target_offset..end_off];
        if placed_slice != rec_bytes.as_slice() {
            return Err(PccElfError::new(
                "E_PCC_REGALLOC_CALLEE_BYTES_MISMATCH",
                format!(
                    "placed bytes for callee `{name}` at [{target_offset}..{end_off}) disagree with authenticated store bytes"
                ),
            ));
        }

        prev_end = end_off;
        verified_callees.push(VerifiedLinkedRegallocCallee {
            callee_idx: idx,
            target_offset,
            static_stack_bytes: rec_stack,
            kind: verified_kind,
        });
    }

    // Enforce ZERO trailing unchecked bytes beyond caller + padding + all placed callees!
    if prev_end != elf_text_bytes.len() {
        return Err(PccElfError::new(
            "E_PCC_REGALLOC_TRAILING_BYTES",
            format!(
                "extracted ELF `.text` ({} B) contains {} trailing unchecked bytes past final placed callee end ({prev_end} B)",
                elf_text_bytes.len(),
                elf_text_bytes.len().saturating_sub(prev_end)
            ),
        ));
    }

    let derived_max_child_stack = compute_max_child_call_stack(prog.body(), &verified_callees);
    let derived_static_stack = expected_caller_stack_bytes.saturating_add(derived_max_child_stack);
    if max_child_call_stack_bytes != derived_max_child_stack
        || static_stack_bound_bytes != derived_static_stack
    {
        return Err(PccElfError::new(
            "E_PCC_REGALLOC_STACK_BOUND_MISMATCH",
            format!(
                "linked alloc-map stack bounds (max_child={max_child_call_stack_bytes}, total={static_stack_bound_bytes}) disagree with derived (max_child={derived_max_child_stack}, total={derived_static_stack})"
            ),
        ));
    }

    Ok(ValidatedLinkedRegallocPlan {
        arg_count,
        num_slots,
        slot_locs,
        saved_callee_regs,
        frame_bytes,
        static_stack_bound_bytes: derived_static_stack,
        caller_text_len,
        whole_linked_text_len: elf_text_bytes.len(),
        callees: verified_callees,
        admitted_sw_oleans,
    })
}

fn format_linked_lean_byte_chunk_slice(chunks: &[&[u8]]) -> String {
    if chunks.is_empty() {
        return "[]".to_string();
    }
    if chunks.len() > 128 {
        let mid = chunks.len() / 2;
        let left = format_linked_lean_byte_chunk_slice(&chunks[..mid]);
        let right = format_linked_lean_byte_chunk_slice(&chunks[mid..]);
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

fn format_linked_lean_byte_chunks(bytes: &[u8]) -> String {
    if bytes.is_empty() {
        return "[]".to_string();
    }
    let chunks: Vec<&[u8]> = bytes.chunks(REGALLOC_LEAN_CHUNK_BYTES).collect();
    format_linked_lean_byte_chunk_slice(&chunks)
}

fn fmt_linked_sw_stmt_lean(stmt: &StoreWorldStmt, out: &mut String, indent: usize) {
    match stmt {
        StoreWorldStmt::Nop => out.push_str(".nop"),
        StoreWorldStmt::SetConst { dst, imm } => {
            out.push_str(&format!(".setConst {dst} (0x{imm:016x}#64)"));
        }
        StoreWorldStmt::Copy { dst, src } => {
            out.push_str(&format!(".copy {dst} {src}"));
        }
        StoreWorldStmt::BinOp { op, dst, lhs, rhs } => {
            out.push_str(&format!(".binOp {} {dst} {lhs} {rhs}", op.lean_ctor()));
        }
        StoreWorldStmt::Load {
            rc,
            width,
            dst,
            base,
            idx,
        } => {
            out.push_str(&format!(
                ".load {} {} {dst} {base} {idx}",
                rc.lean_ctor(),
                width.lean_ctor()
            ));
        }
        StoreWorldStmt::LoadBE {
            rc,
            width,
            dst,
            base,
            idx,
        } => {
            out.push_str(&format!(
                ".loadBE {} {} {dst} {base} {idx}",
                rc.lean_ctor(),
                width.lean_ctor()
            ));
        }
        StoreWorldStmt::Store {
            rc,
            width,
            base,
            idx,
            val,
        } => {
            out.push_str(&format!(
                ".store {} {} {base} {idx} {val}",
                rc.lean_ctor(),
                width.lean_ctor()
            ));
        }
        StoreWorldStmt::StoreBE {
            rc,
            width,
            base,
            idx,
            val,
        } => {
            out.push_str(&format!(
                ".storeBE {} {} {base} {idx} {val}",
                rc.lean_ctor(),
                width.lean_ctor()
            ));
        }
        StoreWorldStmt::Call {
            dst,
            callee_idx,
            callee_hash,
            args,
        } => {
            out.push_str(&format!(".call {dst} {callee_idx} \"{callee_hash}\" ["));
            for (i, a) in args.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                out.push_str(&a.to_string());
            }
            out.push(']');
        }
        StoreWorldStmt::CallSW {
            dst,
            callee_idx,
            callee_hash,
            args,
        } => {
            out.push_str(&format!(".callSW {dst} {callee_idx} \"{callee_hash}\" ["));
            for (i, a) in args.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                out.push_str(&a.to_string());
            }
            out.push(']');
        }
        StoreWorldStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => {
            let pad = " ".repeat(indent);
            out.push_str(&format!(".ifNz {cond}\n{pad}("));
            fmt_linked_sw_stmt_lean(then_body, out, indent + 2);
            out.push_str(&format!(")\n{pad}("));
            fmt_linked_sw_stmt_lean(else_body, out, indent + 2);
            out.push(')');
        }
        StoreWorldStmt::ForLoop {
            count_slot,
            iter_slot,
            body,
        } => {
            let pad = " ".repeat(indent);
            out.push_str(&format!(".forLoop {count_slot} {iter_slot}\n{pad}("));
            fmt_linked_sw_stmt_lean(body, out, indent + 2);
            out.push(')');
        }
        StoreWorldStmt::Pair(a, b) => {
            let pad = " ".repeat(indent);
            out.push_str(".pair\n");
            out.push_str(&format!("{pad}("));
            fmt_linked_sw_stmt_lean(a, out, indent + 2);
            out.push_str(&format!(")\n{pad}("));
            fmt_linked_sw_stmt_lean(b, out, indent + 2);
            out.push(')');
        }
    }
}

fn fmt_linked_sw_entry_pre_lean(
    pre: &StoreWorldEntryPre,
    out: &mut String,
) -> Result<(), PccElfError> {
    let StoreWorldEntryPre {
        readable_const,
        writable_const,
        readable_slices,
        writable_tables,
        arg_bounds,
        has_world_token,
    } = pre;
    out.push_str("  readableConst := [");
    for (i, &(a, n)) in readable_const.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        out.push_str(&format!("({a}, {n})"));
    }
    out.push_str("]\n  writableConst := [");
    for (i, &(a, n)) in writable_const.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        out.push_str(&format!("({a}, {n})"));
    }
    out.push_str("]\n  readableSlices := [");
    for (i, &(p, l, m)) in readable_slices.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        out.push_str(&format!("({p}, {l}, {m})"));
    }
    out.push_str("]\n  writableTables := [");
    for (i, t) in writable_tables.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        let shift = t
            .stride_shift()
            .map_err(|e| PccElfError::new("E_PCC_STORE_WORLD_INVALID_PRE", e.message))?;
        out.push_str(&format!(
            "{{ baseArgIdx := {}, maskArgIdx := {}, strideShift := {shift}, maxMask := {} }}",
            t.ptr_arg, t.cap_arg, t.max_cap
        ));
    }
    out.push_str("]\n  argBounds := [");
    for (i, &(a, lo, hi)) in arg_bounds.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        out.push_str(&format!("({a}, {lo}, {hi})"));
    }
    out.push_str(&format!(
        "]\n  hasWorldToken := {}\n",
        if *has_world_token { "true" } else { "false" }
    ));
    Ok(())
}

/// Private fuel-determinism lemma for stack-ABI `StoreWorldCallee` executors (needed inside
/// consumer modules because `X86_64RegAllocLinkedSem.runSWLinkedDet_fuel_det` is private).
const CONSUMER_RUN_SW_LINKED_DET_FUEL_DET_LEAN: &str = r#"private theorem consumer_runSWLinkedDet_fuel_det
    {linkedImage : List UInt8} {callees : List LinkedCallee}
    {hres : ∀ lc ∈ callees, CalleeResourceSound lc.execFn lc.peakStackFn lc.calleeBytes lc.contract}
    {havoc : Nat → CallerSavedHavoc} :
    ∀ (f1 : Nat), ∀ (f2 : Nat) (st p1 p2 : CallLinkState),
      runSWLinkedConcreteDetInclusiveState linkedImage callees hres havoc f1 st = some p1 →
      runSWLinkedConcreteDetInclusiveState linkedImage callees hres havoc f2 st = some p2 →
      p1 = p2 := by
  have hstrong : ∀ (bound f1 : Nat), f1 ≤ bound → ∀ (f2 : Nat) (st p1 p2 : CallLinkState),
      runSWLinkedConcreteDetInclusiveState linkedImage callees hres havoc f1 st = some p1 →
      runSWLinkedConcreteDetInclusiveState linkedImage callees hres havoc f2 st = some p2 →
      p1 = p2 := by
    intro bound
    induction bound with
    | zero =>
      intro f1 hle f2 st p1 p2 h1 h2
      have hf1 : f1 = 0 := by omega
      subst hf1
      rw [runSWLinkedConcreteDetInclusiveState] at h1
      rw [runSWLinkedConcreteDetInclusiveState] at h2
      cases hh : st.halted with
      | true =>
        simp only [hh, ↓reduceIte, Option.some.injEq] at h1 h2
        exact h1.symm.trans h2
      | false =>
        simp only [hh, Bool.false_eq_true, ↓reduceIte] at h1
        cases hstep : stepSWLinkedConcreteDetInclusiveWithHavoc linkedImage callees hres havoc st with
        | none => rw [hstep] at h1; cases h1
        | some cs =>
          rcases cs with ⟨cost, st'⟩
          rw [hstep] at h1; dsimp only at h1
          split at h1
          · rename_i hc1; omega
          · cases h1
    | succ bound ih =>
      intro f1 hle f2 st p1 p2 h1 h2
      rw [runSWLinkedConcreteDetInclusiveState] at h1
      rw [runSWLinkedConcreteDetInclusiveState] at h2
      cases hh : st.halted with
      | true =>
        simp only [hh, ↓reduceIte, Option.some.injEq] at h1 h2
        exact h1.symm.trans h2
      | false =>
        simp only [hh, Bool.false_eq_true, ↓reduceIte] at h1 h2
        cases hstep : stepSWLinkedConcreteDetInclusiveWithHavoc linkedImage callees hres havoc st with
        | none => rw [hstep] at h1; cases h1
        | some cs =>
          rcases cs with ⟨cost, st'⟩
          rw [hstep] at h1 h2; dsimp only at h1 h2
          split at h1
          · rename_i hc1
            split at h2
            · exact ih (f1 - cost) (by omega) (f2 - cost) st' p1 p2 h1 h2
            · cases h2
          · cases h1
  intro f1; exact hstrong f1 f1 (Nat.le_refl f1)

"#;

struct EmitRaSwChildBindingInput<'a> {
    mod_name: &'a str,
    tag: &'a str,
    target_offset: usize,
    canon_ids: &'a CanonicalStoreWorldCalleeIds,
    rec: &'a StoreWorldCalleeRecord,
    sw_store: Option<&'a StoreWorldCalleeStore>,
}

fn emit_ra_sw_child_binding(
    input: EmitRaSwChildBindingInput<'_>,
    out: &mut String,
    imported_sw_mods: &mut BTreeSet<String>,
    child_bindings: &mut Vec<RenderedChildBindingMeta>,
) -> Result<(), PccElfError> {
    let EmitRaSwChildBindingInput {
        mod_name,
        tag,
        target_offset,
        canon_ids,
        rec,
        sw_store,
    } = input;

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
            "E_SW_STORE_BUILTIN_FORBIDDEN",
            format!("cannot bind non-CertifiedStoreWorld callee `{}`", rec.canonical_name),
        ));
    };

    imported_sw_mods.insert(canon_ids.lean_module().to_string());

    let unified = parsed_prog.unified_link_callees();
    let offset_map: BTreeMap<usize, usize> = callee_target_offsets.iter().copied().collect();

    // Recursively emit bindings + locality proofs for any transitive `call_sw` grandchildren first.
    let mut child_sw_entries: BTreeMap<usize, (String, usize, String, String, String)> =
        BTreeMap::new();
    for u in &unified {
        if let UnifiedStoreWorldCallee::StoreWorld(gc) = u {
            let store = sw_store.ok_or_else(|| {
                PccElfError::new(
                    "E_PCC_SW_CALLEE_BINDING_MISMATCH",
                    format!(
                        "transitive StoreWorld callee `{}` requires --callee-store",
                        gc.canonical_name
                    ),
                )
            })?;
            let gc_rec = store
                .find_by_ssa_and_raw_hash(gc.ssa_blake3.as_str(), gc.raw_text_blake3.as_str())
                .ok_or_else(|| {
                    PccElfError::new(
                        "E_PCC_SW_CALLEE_BINDING_MISMATCH",
                        format!(
                            "transitive StoreWorld callee `{}` missing from --callee-store",
                            gc.canonical_name
                        ),
                    )
                })?;
            let gc_target_off = offset_map.get(&gc.callee_idx).copied().ok_or_else(|| {
                PccElfError::new(
                    "E_PCC_SW_CALLEE_BINDING_MISMATCH",
                    format!(
                        "StoreWorld callee `{}` missing callee_target_offsets for grandchild idx {}",
                        rec.canonical_name, gc.callee_idx
                    ),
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
                    format!(
                        "grandchild `{}` has forbidden Builtin origin",
                        gc.canonical_name
                    ),
                ));
            };
            let gc_core = compute_store_world_contract_core_digest(
                gc_prog,
                gc_rec.raw_text_blake3.as_str(),
                gc_rec.text_blake3.as_str(),
            );
            let gc_ids = CanonicalStoreWorldCalleeIds::derive_and_validate(
                DeriveValidateSwCalleeIdsInput {
                    contract_core_digest: &gc_core,
                    linked_text_blake3: gc_rec.text_blake3.as_str(),
                    semantics_blake3: &gc_rec.semantics_closure_blake3,
                    record_module: lean_module,
                    record_callee_fn: lean_callee_fn,
                    record_contract_theorem: lean_contract_theorem,
                    record_frame_theorem: lean_frame_theorem,
                    record_resource_theorem: lean_resource_theorem,
                },
            )?;
            let gc_tag = format!("{tag}_{}", gc.callee_idx);
            emit_ra_sw_child_binding(
                EmitRaSwChildBindingInput {
                    mod_name,
                    tag: &gc_tag,
                    target_offset: gc_target_off,
                    canon_ids: &gc_ids,
                    rec: gc_rec,
                    sw_store,
                },
                out,
                imported_sw_mods,
                child_bindings,
            )?;
            child_sw_entries.insert(
                gc.callee_idx,
                (
                    gc_ids.lean_callee_fn().to_string(),
                    gc_target_off,
                    gc_ids.lean_resource_theorem().to_string(),
                    gc_ids.lean_frame_theorem().to_string(),
                    gc_tag,
                ),
            );
        }
    }

    out.push_str(&format!(
        "-- Consumer-owned child binding & CalleeInterfaceHolds lift for `{}`\n",
        canon_ids.lean_module()
    ));
    out.push_str(&format!(
        "def raChildProg_{tag} : StoreWorldProg where\n  numSlots := {}\n  frameBytes := {}\n  retSlot := {}\n  body :=\n    ",
        parsed_prog.num_slots(),
        parsed_prog.frame_bytes(),
        parsed_prog.ret_slot()
    ));
    fmt_linked_sw_stmt_lean(parsed_prog.body(), out, 6);
    out.push_str("\n\n");

    out.push_str(&format!(
        "def raChildEntryPre_{tag} : StoreWorldEntryPre where\n"
    ));
    fmt_linked_sw_entry_pre_lean(parsed_prog.entry_pre(), out)?;
    out.push('\n');

    out.push_str(&format!(
        "def raChildBytesChunks_{tag} : List (List UInt8) :=\n"
    ));
    out.push_str(&format_linked_lean_byte_chunks(&rec.text_bytes));
    out.push_str("\n\n");

    let child_nc = if child_sw_entries.is_empty() {
        ""
    } else {
        "noncomputable "
    };
    out.push_str(&format!(
        "{child_nc}def raChildLinkedCallees_{tag}\n\
         \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
         \x20\x20List LinkedCallee := [\n"
    ));
    let mut child_res_proofs: Vec<String> = Vec::with_capacity(unified.len());
    let mut child_loc_frame_proofs: Vec<String> = Vec::with_capacity(unified.len());
    let mut transitive_children: Vec<RenderedTransitiveChildMeta> = Vec::with_capacity(unified.len());
    for (i, u) in unified.iter().enumerate() {
        let comma = if i + 1 < unified.len() { "," } else { "" };
        match u {
            UnifiedStoreWorldCallee::StoreWorld(gc) => {
                let (fn_ident, off, res_thm, frm_thm, gc_tag) = &child_sw_entries[&gc.callee_idx];
                out.push_str(&format!(
                    "  ({fn_ident} {off} ymmInit zmmHiInit kInit).linked{comma}\n"
                ));
                child_res_proofs.push(format!("{res_thm} {off} ymmInit zmmHiInit kInit"));
                child_loc_frame_proofs.push(format!(
                    "⟨raChild_local_{gc_tag} ymmInit zmmHiInit kInit, {frm_thm} {off} ymmInit zmmHiInit kInit⟩"
                ));
                transitive_children.push(RenderedTransitiveChildMeta::StoreWorld {
                    lean_callee_fn: fn_ident.clone(),
                    target_offset: *off,
                });
            }
            UnifiedStoreWorldCallee::Builtin(b) => {
                let off = offset_map.get(&b.callee_idx).copied().ok_or_else(|| {
                    PccElfError::new(
                        "E_PCC_SW_CALLEE_BINDING_MISMATCH",
                        format!(
                            "StoreWorld callee `{}` missing callee_target_offsets for builtin `{}`",
                            rec.canonical_name, b.canonical_name
                        ),
                    )
                })?;
                let (kind, canon_rec) = resolve_and_validate_builtin_callee(b)
                    .map_err(|e| PccElfError::new("E_PCC_REGALLOC_CALLEE_HASH_MISMATCH", e.message))?;
                let raw_hex = Blake3Hex::parse(&canon_rec.raw_text_blake3)
                    .map_err(|e| PccElfError::new("E_PCC_REGALLOC_CALLEE_HASH_MISMATCH", e.message))?;
                match kind {
                    BuiltinCalleeKind::Fnv1aHashU8 => {
                        out.push_str(&format!(
                            "  {{ targetOff := {off},\n    contract := fnv1aHashU8Contract (fnHash := \"{raw_hex}\"),\n    calleeBytes := X86_64Fnv1aSem.fnv1aHashU8Bytes,\n    execFn := execFnv1aCallee,\n    peakStackFn := execFnv1aPeakStack,\n    sound := fnv1a_hash_u8_callee_sound (fnHash := \"{raw_hex}\") }}{comma}\n"
                        ));
                        child_res_proofs
                            .push(format!("fnv1a_hash_u8_resource_sound \"{raw_hex}\""));
                        child_loc_frame_proofs.push(format!(
                            "⟨(builtinCallee_fnv1a_satisfies_interface {off} \"{raw_hex}\").2.2, fnv1a_frame_preserving \"{raw_hex}\"⟩"
                        ));
                        transitive_children.push(RenderedTransitiveChildMeta::BuiltinFnv1a {
                            target_offset: off,
                            raw_text_blake3: raw_hex.as_str().to_string(),
                        });
                    }
                    other => {
                        return Err(PccElfError::new(
                            "E_PCC_REGALLOC_UNSUPPORTED_CALLEE",
                            format!(
                                "unsupported transitive builtin callee `{other:?}` inside `{}`",
                                rec.canonical_name
                            ),
                        ));
                    }
                }
            }
        }
    }
    out.push_str("]\n\n");

    out.push_str(&format!(
        "theorem raChildCalleesResSound_{tag}\n\
         \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
         \x20\x20∀ lc ∈ raChildLinkedCallees_{tag} ymmInit zmmHiInit kInit, CalleeResourceSound lc.execFn lc.peakStackFn lc.calleeBytes lc.contract := by\n"
    ));
    if child_res_proofs.is_empty() {
        out.push_str("  intro lc hlc\n  cases hlc\n\n");
    } else if child_res_proofs.len() == 1 {
        out.push_str(&format!(
            "  intro lc hlc\n  simp only [raChildLinkedCallees_{tag}, List.mem_cons, List.not_mem_nil, or_false] at hlc\n  subst hlc\n  exact {}\n\n",
            child_res_proofs[0]
        ));
    } else {
        let disj = vec!["rfl"; child_res_proofs.len()].join(" | ");
        out.push_str(&format!(
            "  intro lc hlc\n  simp only [raChildLinkedCallees_{tag}, List.mem_cons, List.not_mem_nil, or_false] at hlc\n  rcases hlc with {disj}\n"
        ));
        for rp in &child_res_proofs {
            out.push_str(&format!("  · exact {rp}\n"));
        }
        out.push('\n');
    }

    let binding_short = format!("sw_ra_callee_binding_{tag}");
    out.push_str(&format!(
        "theorem {binding_short}\n\
         \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
         \x20\x20let swc := {} {target_offset} ymmInit zmmHiInit kInit\n\
         \x20\x20let childCallees := raChildLinkedCallees_{tag} ymmInit zmmHiInit kInit\n\
         \x20\x20let childLinkTable := childCallees.map LinkedCallee.toLinkEntry\n\
         \x20\x20let childStackLim := swStaticStackBound raChildProg_{tag} childLinkTable\n\
         \x20\x20swc.swEntryPre = raChildEntryPre_{tag} ∧\n\
         \x20\x20swc.linked.targetOff = {target_offset} ∧\n\
         \x20\x20swc.linked.calleeBytes = raChildBytesChunks_{tag}.flatten ∧\n\
         \x20\x20swc.linked.contract = storeWorldToCalleeContract \"{}\" {} raChildProg_{tag} childLinkTable raChildEntryPre_{tag} rfl ∧\n\
         \x20\x20swc.linked.execFn = execSWLinkedCalleeInclusiveFn childCallees (raChildCalleesResSound_{tag} ymmInit zmmHiInit kInit) childStackLim ∧\n\
         \x20\x20swc.linked.peakStackFn = peakStackSWLinkedCalleeInclusiveFn childCallees (raChildCalleesResSound_{tag} ymmInit zmmHiInit kInit) childStackLim :=\n\
         \x20\x20⟨rfl, rfl, rfl, rfl, rfl, rfl⟩\n\n",
        canon_ids.lean_callee_fn(),
        rec.raw_text_blake3,
        rec.arity,
    ));

    out.push_str(&format!(
        "private theorem raChild_local_{tag}\n\
         \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
         \x20\x20CalleeMemLocal ({} {target_offset} ymmInit zmmHiInit kInit).linked.contract := by\n\
         \x20\x20intro a0 a1 a2 a3 m1 m2 readable writable hag hpre\n\
         \x20\x20have hb := {binding_short} ymmInit zmmHiInit kInit\n\
         \x20\x20dsimp only at hb\n\
         \x20\x20rw [hb.2.2.2.1] at hpre ⊢\n\
         \x20\x20let initTmp : MemAbiInitState :=\n\
         \x20\x20\x20\x20{{ rdi := a0, rsi := a1, rdx := a2, rcx := a3,\n\
         \x20\x20\x20\x20\x20\x20rax0 := 0#64, r8_0 := 0#64, r9_0 := 0#64, r10_0 := 0#64, r11_0 := 0#64,\n\
         \x20\x20\x20\x20\x20\x20rbx0 := 0#64, rbp0 := 0#64, r12_0 := 0#64, r13_0 := 0#64, r14_0 := 0#64, r15_0 := 0#64,\n\
         \x20\x20\x20\x20\x20\x20rsp0 := 0#64, zf0 := none, sf0 := none, of0 := none, cf0 := none,\n\
         \x20\x20\x20\x20\x20\x20mem0 := m1, readable := readable, retAddr := 0#64 }}\n\
         \x20\x20have hsafeStmt := checkStoreWorldSafeWithCallees_sound\n\
         \x20\x20\x20\x20raChildProg_{tag}\n\
         \x20\x20\x20\x20((raChildLinkedCallees_{tag} ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry)\n\
         \x20\x20\x20\x20raChildEntryPre_{tag}\n\
         \x20\x20\x20\x20{}.swPreMap\n\
         \x20\x20\x20\x20({}.sw_check_safe ymmInit zmmHiInit kInit)\n\
         \x20\x20\x20\x20({}.sw_pre_map_sound ymmInit zmmHiInit kInit)\n\
         \x20\x20\x20\x20initTmp writable hpre\n\
         \x20\x20have hlocs : ∀ e ∈ (raChildLinkedCallees_{tag} ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry,\n\
         \x20\x20\x20\x20CalleeMemLocal e.contract ∧ CalleeFramePreserving e.contract := by\n",
        canon_ids.lean_callee_fn(),
        canon_ids.lean_module(),
        canon_ids.lean_module(),
        canon_ids.lean_module(),
    ));
    if child_loc_frame_proofs.is_empty() {
        out.push_str("    intro e he; cases he\n");
    } else if child_loc_frame_proofs.len() == 1 {
        out.push_str(&format!(
            "    intro e he\n    simp only [raChildLinkedCallees_{tag}, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he\n    subst he\n    exact {}\n",
            child_loc_frame_proofs[0]
        ));
    } else {
        let disj = vec!["rfl"; child_loc_frame_proofs.len()].join(" | ");
        out.push_str(&format!(
            "    intro e he\n    simp only [raChildLinkedCallees_{tag}, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he\n    rcases he with {disj}\n"
        ));
        for lp in &child_loc_frame_proofs {
            out.push_str(&format!("    · exact {lp}\n"));
        }
    }
    out.push_str(&format!(
        "  obtain ⟨_, henvEq, hmemEq⟩ := evalStoreWorldStmt_local_rw\n\
         \x20\x20\x20\x20((raChildLinkedCallees_{tag} ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry)\n\
         \x20\x20\x20\x20readable writable hlocs raChildProg_{tag}.body (initSlotEnv a0 a1 a2 a3) m1 m2 hag hsafeStmt.2\n\
         \x20\x20refine ⟨hpre, ?_, ?_⟩\n\
         \x20\x20· simp only [storeWorldToCalleeContract, evalStoreWorldProg]\n\
         \x20\x20\x20\x20rw [henvEq]\n\
         \x20\x20· intro a ⟨r, hr, hin⟩\n\
         \x20\x20\x20\x20simp only [storeWorldToCalleeContract, evalStoreWorldProg]\n\
         \x20\x20\x20\x20exact hmemEq a ⟨r, List.mem_append.mpr (Or.inr hr), hin⟩\n\n"
    ));

    out.push_str(&format!(
        "private theorem raChild_satisfies_interface_{tag}\n\
         \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
         \x20\x20CalleeInterfaceHolds (RALinkedCallee.ofLinkedCallee ({} {target_offset} ymmInit zmmHiInit kInit).linked) := by\n\
         \x20\x20have hb := {binding_short} ymmInit zmmHiInit kInit\n\
         \x20\x20dsimp only at hb\n\
         \x20\x20apply storeWorldCallee_satisfies_interface ({} {target_offset} ymmInit zmmHiInit kInit)\n\
         \x20\x20· intro init writable f1 f2 p1 p2 h1 h2\n\
         \x20\x20\x20\x20rw [hb.2.2.2.2.1] at h1 h2\n\
         \x20\x20\x20\x20simp only [execSWLinkedCalleeInclusiveFn] at h1 h2\n\
         \x20\x20\x20\x20cases hr1 : runSWLinkedConcreteDetInclusiveState _ _ _ _ f1 _ with\n\
         \x20\x20\x20\x20| none => rw [hr1] at h1; cases h1\n\
         \x20\x20\x20\x20| some s1 =>\n\
         \x20\x20\x20\x20\x20\x20rw [hr1] at h1; injection h1 with hp1; subst hp1\n\
         \x20\x20\x20\x20\x20\x20cases hr2 : runSWLinkedConcreteDetInclusiveState _ _ _ _ f2 _ with\n\
         \x20\x20\x20\x20\x20\x20| none => rw [hr2] at h2; cases h2\n\
         \x20\x20\x20\x20\x20\x20| some s2 =>\n\
         \x20\x20\x20\x20\x20\x20\x20\x20rw [hr2] at h2; injection h2 with hp2; subst hp2\n\
         \x20\x20\x20\x20\x20\x20\x20\x20rw [consumer_runSWLinkedDet_fuel_det f1 f2 _ s1 s2 hr1 hr2]\n\
         \x20\x20· intro init writable f1 f2 pk1 pk2 h1 h2\n\
         \x20\x20\x20\x20rw [hb.2.2.2.2.2] at h1 h2\n\
         \x20\x20\x20\x20simp only [peakStackSWLinkedCalleeInclusiveFn] at h1 h2\n\
         \x20\x20\x20\x20cases hr1 : runSWLinkedConcreteDetInclusiveState _ _ _ _ f1 _ with\n\
         \x20\x20\x20\x20| none => rw [hr1] at h1; cases h1\n\
         \x20\x20\x20\x20| some s1 =>\n\
         \x20\x20\x20\x20\x20\x20rw [hr1] at h1; injection h1 with hp1; subst hp1\n\
         \x20\x20\x20\x20\x20\x20cases hr2 : runSWLinkedConcreteDetInclusiveState _ _ _ _ f2 _ with\n\
         \x20\x20\x20\x20\x20\x20| none => rw [hr2] at h2; cases h2\n\
         \x20\x20\x20\x20\x20\x20| some s2 =>\n\
         \x20\x20\x20\x20\x20\x20\x20\x20rw [hr2] at h2; injection h2 with hp2; subst hp2\n\
         \x20\x20\x20\x20\x20\x20\x20\x20rw [consumer_runSWLinkedDet_fuel_det f1 f2 _ s1 s2 hr1 hr2]\n\
         \x20\x20· exact raChild_local_{tag} ymmInit zmmHiInit kInit\n\n",
        canon_ids.lean_callee_fn(),
        canon_ids.lean_callee_fn(),
    ));

    child_bindings.push(RenderedChildBindingMeta {
        tag: tag.to_string(),
        binding_theorem: format!("{mod_name}.{binding_short}"),
        lean_callee_fn: canon_ids.lean_callee_fn().to_string(),
        target_offset,
        raw_text_blake3: rec.raw_text_blake3.as_str().to_string(),
        arity: rec.arity,
        text_bytes: rec.text_bytes.clone(),
        transitive_children,
    });
    Ok(())
}

/// Render the complete consumer-owned Lean 4.35 verification module importing
/// `X86_64RegAllocLinkedSem` + ONLY enumerated authenticated child `.olean`s, discharging ALL
/// `EntryOK` premises (`sw_ra_callee_binding_*`, `checkStoreWorldSafeWithCallees`,
/// `SWPreMapSound`, `CalleeInterfaceHolds`, `validateRALinked`, `raStaticStackBound`,
/// `SWEntryPreSat` non-vacuity) and instantiating `validateRALinked_sound` directly on extracted
/// loader-view ELF64 `.text` bytes!
pub(crate) fn render_regalloc_linked_pcc_lean_module(
    parsed: &StoreWorldSsaProgram,
    plan: &ValidatedLinkedRegallocPlan,
    alloc_map_blake3: &str,
    elf_text_bytes: &[u8],
    sw_store: Option<&StoreWorldCalleeStore>,
) -> Result<RenderedRegallocLinkedModule, PccElfError> {
    let raw_text_blake3 = blake3::hash(elf_text_bytes).to_hex().to_string();
    let mod_id_hash = blake3_domain(
        "noble-pcc-regalloc-linked-mod/v1",
        format!(
            "{}:{}:{}:{}",
            parsed.fn_name(),
            parsed.ssa_blake3(),
            raw_text_blake3,
            alloc_map_blake3
        )
        .as_bytes(),
    );
    let mod_name = format!("NoblePccRegAllocLinked_{}", &mod_id_hash[..16]);

    let mut imported_sw_mods: BTreeSet<String> = BTreeSet::new();
    let mut child_bindings_src = String::new();
    let mut child_bindings: Vec<RenderedChildBindingMeta> = Vec::new();
    let mut has_stack_sw_child = false;
    let mut has_retagged_sw_child = false;

    for c in &plan.callees {
        if let VerifiedLinkedCalleeKind::StackStoreWorld {
            ref binding,
            selector_kind,
            call_site_hash: _,
        } = c.kind
        {
            has_stack_sw_child = true;
            if selector_kind == RegallocCalleeSelectorKindInput::SwImportId {
                has_retagged_sw_child = true;
            }
            let tag = c.callee_idx.to_string();
            emit_ra_sw_child_binding(
                EmitRaSwChildBindingInput {
                    mod_name: &mod_name,
                    tag: &tag,
                    target_offset: c.target_offset,
                    canon_ids: &binding.canon_ids,
                    rec: &binding.record,
                    sw_store,
                },
                &mut child_bindings_src,
                &mut imported_sw_mods,
                &mut child_bindings,
            )?;
        }
    }

    let mut out =
        String::with_capacity(elf_text_bytes.len() * 6 + child_bindings_src.len() + 8192);
    out.push_str("/- Consumer-owned hash-pinned Noble PCC verification module (`verify-store-world-regalloc-pcc` linked). -/\n");
    out.push_str("import X86_64RegAllocLinkedSem\n");
    for child_mod in &imported_sw_mods {
        out.push_str(&format!("import {child_mod}\n"));
    }
    out.push('\n');
    out.push_str("open NobleMemSem\n");
    out.push_str("open X86_64MemSem\n");
    out.push_str("open X86_64Avx2Sem\n");
    out.push_str("open X86_64CallLinkSem\n");
    out.push_str("open X86_64StoreWorldSem\n");
    out.push_str("open X86_64RegAllocLinkedSem\n");
    out.push_str("open X86_64RegAllocSem (Gpr)\n\n");
    out.push_str("set_option maxRecDepth 65536\n");
    out.push_str("set_option maxHeartbeats 16000000\n");
    out.push_str("set_option linter.unusedVariables false\n\n");
    out.push_str(&format!("namespace {mod_name}\n\n"));

    if has_stack_sw_child {
        out.push_str(CONSUMER_RUN_SW_LINKED_DET_FUEL_DET_LEAN);
    }
    if has_retagged_sw_child {
        out.push_str(
            "def retagRACalleeHash (lc : RALinkedCallee) (newHash : String) : RALinkedCallee :=\n\
             \x20\x20{ lc with contract := { lc.contract with fnHash := newHash } }\n\n\
             private theorem retagRACalleeHash_interface (lc : RALinkedCallee) (newHash : String)\n\
             \x20\x20\x20\x20(h : CalleeInterfaceHolds lc) :\n\
             \x20\x20\x20\x20CalleeInterfaceHolds (retagRACalleeHash lc newHash) := h\n\n",
        );
    }
    if !child_bindings_src.is_empty() {
        out.push_str(&child_bindings_src);
    }

    // 1. Consumer-parsed caller `StoreWorldProg`, `StoreWorldEntryPre`, `RALinkedPlan`, and ELF bytes.
    out.push_str(&format!(
        "def raProg : StoreWorldProg where\n  numSlots := {}\n  frameBytes := {}\n  retSlot := {}\n  body :=\n    ",
        parsed.num_slots(),
        parsed.frame_bytes(),
        parsed.ret_slot()
    ));
    fmt_linked_sw_stmt_lean(parsed.body(), &mut out, 6);
    out.push_str("\n\n");

    out.push_str("def raEntryPre : StoreWorldEntryPre where\n");
    fmt_linked_sw_entry_pre_lean(parsed.entry_pre(), &mut out)?;
    out.push('\n');

    let slot_locs_lean: Vec<String> = plan
        .slot_locs
        .iter()
        .map(|loc| match *loc {
            LeanLinkedSlotLoc::Reg(g) => format!("RALinkedSlotLoc.reg {}", g.lean_ident()),
            LeanLinkedSlotLoc::Spill(d) => format!("RALinkedSlotLoc.spill {d}"),
            LeanLinkedSlotLoc::Const(v) => format!("RALinkedSlotLoc.const (0x{v:016x}#64)"),
        })
        .collect();
    let saved_regs_lean: Vec<&'static str> = plan
        .saved_callee_regs
        .iter()
        .map(|g| g.lean_ident())
        .collect();
    out.push_str(&format!(
        "def raPlan : RALinkedPlan where\n  numSlots := {}\n  argCount := {}\n  slotLocs := [{}]\n  savedRegs := [{}]\n  frameBytes := {}\n\n",
        plan.num_slots,
        plan.arg_count,
        slot_locs_lean.join(", "),
        saved_regs_lean.join(", "),
        plan.frame_bytes
    ));

    out.push_str("def raImageChunks : List (List UInt8) :=\n");
    out.push_str(&format_linked_lean_byte_chunks(elf_text_bytes));
    out.push_str("\n\n");

    // 2. Placed `RALinkedCallee` table parameterized universally over `(ymmInit, zmmHiInit, kInit)`.
    let nc = if has_stack_sw_child {
        "noncomputable "
    } else {
        ""
    };
    out.push_str(&format!(
        "{nc}def raCallees\n\
         \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
         \x20\x20List RALinkedCallee := [\n"
    ));
    let mut iface_proofs: Vec<String> = Vec::with_capacity(plan.callees.len());
    let mut pre_map_entries: Vec<(usize, String)> = Vec::new();
    let mut pre_sound_proofs: Vec<(usize, String)> = Vec::new();
    let mut direct_callees: Vec<RenderedDirectCalleeMeta> = Vec::with_capacity(plan.callees.len());
    for (i, c) in plan.callees.iter().enumerate() {
        let comma = if i + 1 < plan.callees.len() { "," } else { "" };
        match &c.kind {
            VerifiedLinkedCalleeKind::StackStoreWorld {
                binding,
                selector_kind,
                call_site_hash,
            } => {
                let swc_expr = format!(
                    "({} {} ymmInit zmmHiInit kInit)",
                    binding.canon_ids.lean_callee_fn(),
                    c.target_offset
                );
                let base_ra_expr = format!("RALinkedCallee.ofLinkedCallee {swc_expr}.linked");
                match selector_kind {
                    RegallocCalleeSelectorKindInput::RawTextBlake3 => {
                        out.push_str(&format!("  {base_ra_expr}{comma}\n"));
                        iface_proofs.push(format!(
                            "raChild_satisfies_interface_{} ymmInit zmmHiInit kInit",
                            c.callee_idx
                        ));
                        direct_callees.push(RenderedDirectCalleeMeta::StackStoreWorld {
                            lean_callee_fn: binding.canon_ids.lean_callee_fn().to_string(),
                            target_offset: c.target_offset,
                            retag_hash: None,
                        });
                    }
                    RegallocCalleeSelectorKindInput::SwImportId => {
                        out.push_str(&format!(
                            "  retagRACalleeHash ({base_ra_expr}) \"{call_site_hash}\"{comma}\n"
                        ));
                        iface_proofs.push(format!(
                            "retagRACalleeHash_interface ({base_ra_expr}) \"{call_site_hash}\" (raChild_satisfies_interface_{} ymmInit zmmHiInit kInit)",
                            c.callee_idx
                        ));
                        direct_callees.push(RenderedDirectCalleeMeta::StackStoreWorld {
                            lean_callee_fn: binding.canon_ids.lean_callee_fn().to_string(),
                            target_offset: c.target_offset,
                            retag_hash: Some(call_site_hash.clone()),
                        });
                    }
                }
                pre_map_entries.push((c.callee_idx, format!("raChildEntryPre_{}", c.callee_idx)));
                pre_sound_proofs.push((c.callee_idx, format!("{swc_expr}.pre_sound")));
            }
            VerifiedLinkedCalleeKind::BuiltinFnv1a { raw_text_blake3 } => {
                out.push_str(&format!(
                    "  fnv1aRACallee {} \"{raw_text_blake3}\"{comma}\n",
                    c.target_offset
                ));
                iface_proofs.push(format!(
                    "builtinCallee_fnv1a_satisfies_interface {} \"{raw_text_blake3}\"",
                    c.target_offset
                ));
                direct_callees.push(RenderedDirectCalleeMeta::BuiltinFnv1a {
                    target_offset: c.target_offset,
                    raw_text_blake3: raw_text_blake3.clone(),
                });
            }
        }
    }
    out.push_str("]\n\n");

    out.push_str(&format!(
        "{nc}def raCalleesClosed : List RALinkedCallee :=\n  raCallees (fun _ => 0#256) (fun _ => 0#256) (fun _ => 0#64)\n\n"
    ));

    out.push_str("def raSWPreMap : List (Nat × StoreWorldEntryPre) := [\n");
    for (i, (cidx, pre_ident)) in pre_map_entries.iter().enumerate() {
        let comma = if i + 1 < pre_map_entries.len() {
            ","
        } else {
            ""
        };
        out.push_str(&format!("  ({cidx}, {pre_ident}){comma}\n"));
    }
    out.push_str("]\n\n");

    // 3. Closed-term reflective checks + O(1) congruence over `(ymmInit, zmmHiInit, kInit)`.
    out.push_str(
        "private theorem ra_link_table_eq\n\
         \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
         \x20\x20(raCallees ymmInit zmmHiInit kInit).map RALinkedCallee.toLinkEntry =\n\
         \x20\x20raCalleesClosed.map RALinkedCallee.toLinkEntry := rfl\n\n\
         private theorem ra_placed_callees_eq\n\
         \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64)\n\
         \x20\x20(cur : List UInt8) (rest : List (List UInt8)) (pc : Nat) :\n\
         \x20\x20validatePlacedCallees (raCallees ymmInit zmmHiInit kInit) cur rest pc =\n\
         \x20\x20validatePlacedCallees raCalleesClosed cur rest pc := rfl\n\n\
         theorem ra_linked_validates_closed :\n\
         \x20\x20validateRALinked raProg raPlan raCalleesClosed raImageChunks = true := rfl\n\n\
         private theorem ra_validate_congr\n\
         \x20\x20(prog : StoreWorldProg) (plan : RALinkedPlan)\n\
         \x20\x20(c1 c2 : List RALinkedCallee) (imageChunks : List (List UInt8))\n\
         \x20\x20(hmap : c1.map RALinkedCallee.toLinkEntry = c2.map RALinkedCallee.toLinkEntry)\n\
         \x20\x20(hplaced : ∀ cur rest pc, validatePlacedCallees c1 cur rest pc = validatePlacedCallees c2 cur rest pc) :\n\
         \x20\x20validateRALinked prog plan c1 imageChunks = validateRALinked prog plan c2 imageChunks := by\n\
         \x20\x20unfold validateRALinked\n\
         \x20\x20dsimp only\n\
         \x20\x20rw [hmap]\n\
         \x20\x20cases wfRALinkedPlan plan prog && linkTableWellFormed (c2.map RALinkedCallee.toLinkEntry) with\n\
         \x20\x20| false => rfl\n\
         \x20\x20| true =>\n\
         \x20\x20\x20\x20simp only [↓reduceIte]\n\
         \x20\x20\x20\x20cases consumeLinkedInsts (prologueSaveInsts plan) [] imageChunks 0 with\n\
         \x20\x20\x20\x20| err => rfl\n\
         \x20\x20\x20\x20| ok c1' r1' pc1' =>\n\
         \x20\x20\x20\x20\x20\x20dsimp only\n\
         \x20\x20\x20\x20\x20\x20cases validatePrologueArgs plan 0 raArgGprs c1' r1' pc1' [] with\n\
         \x20\x20\x20\x20\x20\x20| err => rfl\n\
         \x20\x20\x20\x20\x20\x20| ok c2' r2' pc2' v0 =>\n\
         \x20\x20\x20\x20\x20\x20\x20\x20dsimp only\n\
         \x20\x20\x20\x20\x20\x20\x20\x20cases validateRALinkedStmt plan (c2.map RALinkedCallee.toLinkEntry) prog.body c2' r2' pc2' v0 with\n\
         \x20\x20\x20\x20\x20\x20\x20\x20| err => rfl\n\
         \x20\x20\x20\x20\x20\x20\x20\x20| ok c3' r3' pc3' vEnd =>\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20dsimp only\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20cases vEnd.contains prog.retSlot with\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20| false => rfl\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20| true =>\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20simp only [↓reduceIte]\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20cases plan.loc? prog.retSlot with\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20| none => rfl\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20| some retLoc =>\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20dsimp only\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20cases consumeLinkedInsts (epilogueRestoreInsts plan retLoc) c3' r3' pc3' with\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20| err => rfl\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20| ok c4' r4' pc4' => exact hplaced c4' r4' pc4'\n\n\
         private theorem ra_linked_validates\n\
         \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
         \x20\x20validateRALinked raProg raPlan (raCallees ymmInit zmmHiInit kInit) raImageChunks = true :=\n\
         \x20\x20(ra_validate_congr raProg raPlan (raCallees ymmInit zmmHiInit kInit) raCalleesClosed raImageChunks\n\
         \x20\x20\x20\x20(ra_link_table_eq ymmInit zmmHiInit kInit) (ra_placed_callees_eq ymmInit zmmHiInit kInit)).trans ra_linked_validates_closed\n\n",
    );

    out.push_str(
        "theorem ra_check_safe_closed :\n\
         \x20\x20checkStoreWorldSafeWithCallees raProg (raCalleesClosed.map RALinkedCallee.toLinkEntry) raEntryPre raSWPreMap = true := rfl\n\n\
         private theorem ra_check_safe\n\
         \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
         \x20\x20checkStoreWorldSafeWithCallees raProg ((raCallees ymmInit zmmHiInit kInit).map RALinkedCallee.toLinkEntry) raEntryPre raSWPreMap = true := by\n\
         \x20\x20rw [ra_link_table_eq ymmInit zmmHiInit kInit]\n\
         \x20\x20exact ra_check_safe_closed\n\n",
    );

    let static_stack = plan.static_stack_bound_bytes;
    out.push_str(&format!(
        "theorem ra_static_stack_bound_closed :\n\
         \x20\x20raStaticStackBound raPlan raProg (raCalleesClosed.map RALinkedCallee.toLinkEntry) = {static_stack} := rfl\n\n"
    ));

    out.push_str(
        "theorem ra_sw_pre_map_sound\n\
         \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
         \x20\x20SWPreMapSound ((raCallees ymmInit zmmHiInit kInit).map RALinkedCallee.toLinkEntry) raSWPreMap := by\n",
    );
    if pre_sound_proofs.is_empty() {
        out.push_str("  exact SWPreMapSound.nil _\n\n");
    } else {
        out.push_str("  unfold raSWPreMap\n");
        for (cidx, pre_prf) in &pre_sound_proofs {
            out.push_str(&format!(
                "  refine SWPreMapSound.cons (idx := {cidx}) (hget := rfl) (hpre := {pre_prf}) ?_\n"
            ));
        }
        out.push_str("  exact SWPreMapSound.nil _\n\n");
    }

    out.push_str(
        "theorem ra_callees_interface_holds\n\
         \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
         \x20\x20∀ lc ∈ raCallees ymmInit zmmHiInit kInit, CalleeInterfaceHolds lc := by\n",
    );
    if iface_proofs.is_empty() {
        out.push_str("  intro lc hlc\n  cases hlc\n\n");
    } else if iface_proofs.len() == 1 {
        out.push_str(&format!(
            "  intro lc hlc\n  simp only [raCallees, List.mem_cons, List.not_mem_nil, or_false] at hlc\n  subst hlc\n  exact {}\n\n",
            iface_proofs[0]
        ));
    } else {
        let disj = vec!["rfl"; iface_proofs.len()].join(" | ");
        out.push_str(&format!(
            "  intro lc hlc\n  simp only [raCallees, List.mem_cons, List.not_mem_nil, or_false] at hlc\n  rcases hlc with {disj}\n"
        ));
        for ip in &iface_proofs {
            out.push_str(&format!("  · exact {ip}\n"));
        }
        out.push('\n');
    }

    out.push_str(&format!(
        "theorem ra_entry_pre_nonvacuous :\n\
         \x20\x20∃ (init : MemAbiInitState) (writable : List MemRange),\n\
         \x20\x20\x20\x20init.rsp0.toNat % 16 = 8 ∧\n\
         \x20\x20\x20\x20StackMemDisjoint init.rsp0 {static_stack} init.readable writable ∧\n\
         \x20\x20\x20\x20SWEntryPreSat raEntryPre init writable :=\n\
         \x20\x20checkSWEntryPreSat_sound_full raEntryPre {static_stack} (by decide) rfl\n\n"
    ));

    // 4. Top-level consumer soundness theorem instantiating `X86_64RegAllocLinkedSem.validateRALinked_sound`,
    //    explicitly retaining `SWEntryPreSat raEntryPre` AND `raStaticStackBound ... ≤ stackLimit`!
    out.push_str(
        "theorem consumer_ra_linked_pcc_sound\n\
         \x20\x20(ymmInit : YmmReg → Ymm)\n\
         \x20\x20(zmmHiInit : YmmReg → BitVec 256)\n\
         \x20\x20(kInit : KReg → BitVec 64)\n\
         \x20\x20(init : MemAbiInitState)\n\
         \x20\x20(writable : List MemRange)\n\
         \x20\x20(stackLimit : Nat)\n\
         \x20\x20(stackMem0 : Mem)\n\
         \x20\x20(havoc : RAHavoc)\n\
         \x20\x20(halign : init.rsp0.toNat % 16 = 8)\n\
         \x20\x20(hstack : raStaticStackBound raPlan raProg ((raCallees ymmInit zmmHiInit kInit).map RALinkedCallee.toLinkEntry) ≤ stackLimit)\n\
         \x20\x20(hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)\n\
         \x20\x20(hpre : SWEntryPreSat raEntryPre init writable) :\n\
         \x20\x20∃ (steps : Nat) (post : RALinkedState),\n\
         \x20\x20\x20\x20ExecRALinked raImageChunks.flatten (raCallees ymmInit zmmHiInit kInit)\n\
         \x20\x20\x20\x20\x20\x20init.readable writable havoc steps\n\
         \x20\x20\x20\x20\x20\x20(mkInitialRAState init stackLimit stackMem0) post ∧\n\
         \x20\x20\x20\x20steps ≤ raCallerStepBound raProg raPlan\n\
         \x20\x20\x20\x20\x20\x20((raCallees ymmInit zmmHiInit kInit).map RALinkedCallee.toLinkEntry)\n\
         \x20\x20\x20\x20\x20\x20init.rdi init.rsi init.rdx init.rcx init.mem0 ∧\n\
         \x20\x20\x20\x20LinkedPost raProg raPlan (raCallees ymmInit zmmHiInit kInit)\n\
         \x20\x20\x20\x20\x20\x20init writable stackLimit post := by\n\
         \x20\x20have hsafe := checkStoreWorldSafeWithCallees_sound\n\
         \x20\x20\x20\x20raProg\n\
         \x20\x20\x20\x20((raCallees ymmInit zmmHiInit kInit).map RALinkedCallee.toLinkEntry)\n\
         \x20\x20\x20\x20raEntryPre\n\
         \x20\x20\x20\x20raSWPreMap\n\
         \x20\x20\x20\x20(ra_check_safe ymmInit zmmHiInit kInit)\n\
         \x20\x20\x20\x20(ra_sw_pre_map_sound ymmInit zmmHiInit kInit)\n\
         \x20\x20\x20\x20init writable hpre\n\
         \x20\x20exact validateRALinked_sound\n\
         \x20\x20\x20\x20raProg raPlan (raCallees ymmInit zmmHiInit kInit) raImageChunks\n\
         \x20\x20\x20\x20(ra_linked_validates ymmInit zmmHiInit kInit)\n\
         \x20\x20\x20\x20init writable stackLimit stackMem0 havoc\n\
         \x20\x20\x20\x20⟨halign, hstack, hdisj, hsafe.2, ra_callees_interface_holds ymmInit zmmHiInit kInit⟩\n\n",
    );

    out.push_str(&format!("end {mod_name}\n\n"));

    let mut print_axioms_targets: Vec<String> = Vec::new();
    for cb in &child_bindings {
        out.push_str(&format!("#print axioms {}\n", cb.binding_theorem));
        print_axioms_targets.push(cb.binding_theorem.clone());
    }
    for short in [
        "ra_linked_validates_closed",
        "ra_check_safe_closed",
        "ra_static_stack_bound_closed",
        "ra_sw_pre_map_sound",
        "ra_callees_interface_holds",
        "ra_entry_pre_nonvacuous",
        "consumer_ra_linked_pcc_sound",
    ] {
        let full = format!("{mod_name}.{short}");
        out.push_str(&format!("#print axioms {full}\n"));
        print_axioms_targets.push(full);
    }

    let stmt_blake3 = blake3_domain(PCC_REGALLOC_LINKED_STMT_DOMAIN, out.as_bytes());
    Ok(RenderedRegallocLinkedModule {
        mod_name,
        lean_source: out,
        stmt_blake3,
        child_bindings,
        direct_callees,
        print_axioms_targets,
    })
}

struct RegallocSandbox {
    root: PathBuf,
    cwd: PathBuf,
    home: PathBuf,
    tmp: PathBuf,
    src_snapshot: PathBuf,
    staged_base: PathBuf,
    out_olean: PathBuf,
}

impl RegallocSandbox {
    fn create() -> Result<Self, PccElfError> {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0);
        let seq = REGALLOC_TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let root = std::env::temp_dir().join(format!(
            "noble-pcc-regalloc-{}-{nanos}-{seq}",
            std::process::id()
        ));
        let cwd = root.join("cwd");
        let home = root.join("home");
        let tmp = root.join("tmp");
        let src_snapshot = root.join("src_snapshot");
        let staged_base = root.join("staged_base");
        let out_olean = root.join("out_olean");
        for dir in [
            &root,
            &cwd,
            &home,
            &tmp,
            &src_snapshot,
            &staged_base,
            &out_olean,
        ] {
            let mut b = fs::DirBuilder::new();
            b.recursive(true);
            #[cfg(unix)]
            b.mode(0o700);
            b.create(dir).map_err(|e| {
                PccElfError::new(
                    "E_PCC_TEMP_IO",
                    format!("failed creating regalloc sandbox dir `{}`: {e}", dir.display()),
                )
            })?;
        }
        Ok(Self {
            root,
            cwd,
            home,
            tmp,
            src_snapshot,
            staged_base,
            out_olean,
        })
    }
}

impl Drop for RegallocSandbox {
    fn drop(&mut self) {
        #[cfg(unix)]
        {
            let _ = fs::set_permissions(&self.src_snapshot, fs::Permissions::from_mode(0o700));
            let _ = fs::set_permissions(&self.staged_base, fs::Permissions::from_mode(0o700));
        }
        let _ = fs::remove_dir_all(&self.root);
    }
}

/// Strictly order `LEAN_PATH = [out_olean, staged_base]`. Raw `--olean-dir` NEVER enters `LEAN_PATH`.
pub fn build_regalloc_lean_paths<'a>(out_olean: &'a Path, staged_base: &'a Path) -> [&'a Path; 2] {
    [out_olean, staged_base]
}

fn read_bounded_stream<R: std::io::Read>(reader: R, limit: usize) -> (String, bool) {
    let mut buf = Vec::new();
    let mut limited = reader.take((limit as u64).saturating_add(1));
    let _ = limited.read_to_end(&mut buf);
    let truncated = buf.len() > limit;
    if truncated {
        buf.truncate(limit);
    }
    (String::from_utf8_lossy(&buf).into_owned(), truncated)
}

struct CmdRunOutput {
    success: bool,
    exit_code: Option<i32>,
    stdout: String,
    stderr: String,
    elapsed_ms: u64,
}

fn run_cmd_timeout(
    cmd: Command,
    timeout_ms: u64,
    label: &str,
) -> Result<CmdRunOutput, PccElfError> {
    run_cmd_timeout_capped(cmd, timeout_ms, label, MAX_REGALLOC_SUBPROCESS_OUTPUT_BYTES)
}

fn run_cmd_timeout_capped(
    mut cmd: Command,
    timeout_ms: u64,
    label: &str,
    max_output_bytes: usize,
) -> Result<CmdRunOutput, PccElfError> {
    let t0 = Instant::now();
    cmd.stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let mut child = cmd.spawn().map_err(|e| {
        PccElfError::new(
            "E_PCC_SUBPROCESS_SPAWN",
            format!("failed spawning {label}: {e}"),
        )
    })?;
    let stdout_pipe = child.stdout.take();
    let stderr_pipe = child.stderr.take();
    let stdout_thread = thread::spawn(move || {
        stdout_pipe
            .map(|p| read_bounded_stream(p, max_output_bytes))
            .unwrap_or_else(|| (String::new(), false))
    });
    let stderr_thread = thread::spawn(move || {
        stderr_pipe
            .map(|p| read_bounded_stream(p, MAX_REGALLOC_SUBPROCESS_OUTPUT_BYTES))
            .unwrap_or_else(|| (String::new(), false))
    });

    let deadline = Duration::from_millis(timeout_ms);
    let status = loop {
        match child.try_wait() {
            Ok(Some(st)) => break st,
            Ok(None) => {
                if t0.elapsed() >= deadline {
                    let _ = child.kill();
                    let _ = child.wait();
                    let _ = stdout_thread.join();
                    let _ = stderr_thread.join();
                    return Err(PccElfError::new(
                        "E_PCC_TIMEOUT",
                        format!("{label} exceeded timeout ({timeout_ms} ms)"),
                    ));
                }
                thread::sleep(Duration::from_millis(20));
            }
            Err(e) => {
                let _ = child.kill();
                let _ = child.wait();
                let _ = stdout_thread.join();
                let _ = stderr_thread.join();
                return Err(PccElfError::new(
                    "E_PCC_SUBPROCESS_WAIT",
                    format!("failed waiting on {label}: {e}"),
                ));
            }
        }
    };
    let (stdout, stdout_trunc) = stdout_thread.join().unwrap_or_else(|_| (String::new(), false));
    let (stderr, stderr_trunc) = stderr_thread.join().unwrap_or_else(|_| (String::new(), false));
    if stdout_trunc || stderr_trunc {
        return Err(PccElfError::new(
            "E_PCC_SUBPROCESS_OUTPUT_OVERFLOW",
            format!(
                "{label} exceeded {MAX_REGALLOC_SUBPROCESS_OUTPUT_BYTES}-byte output cap"
            ),
        ));
    }
    Ok(CmdRunOutput {
        success: status.success(),
        exit_code: status.code(),
        stdout,
        stderr,
        elapsed_ms: t0.elapsed().as_millis() as u64,
    })
}

fn is_pure_kernel_axiom(ax: &str) -> bool {
    matches!(ax, "propext" | "Classical.choice" | "Quot.sound")
}

fn parse_and_audit_theorem_axioms(
    stdout: &str,
    theorem_name: &str,
) -> Result<Vec<String>, PccElfError> {
    let no_ax = format!("'{theorem_name}' does not depend on any axioms");
    let dep_prefix = format!("'{theorem_name}' depends on axioms: [");
    let lines: Vec<&str> = stdout.lines().collect();
    let mut i = 0usize;
    while i < lines.len() {
        let t = lines[i].trim();
        if t == no_ax {
            return Ok(Vec::new());
        }
        if let Some(rest) = t.strip_prefix(&dep_prefix) {
            let mut combined = rest.to_string();
            while !combined.trim_end().ends_with(']') {
                i += 1;
                if i >= lines.len() {
                    return Err(PccElfError::new(
                        "E_PCC_FORBIDDEN_AXIOM",
                        format!("malformed #print axioms line for `{theorem_name}`: `{t}`"),
                    ));
                }
                let next_t = lines[i].trim();
                if next_t.is_empty() || next_t.starts_with('\'') {
                    return Err(PccElfError::new(
                        "E_PCC_FORBIDDEN_AXIOM",
                        format!("malformed #print axioms line for `{theorem_name}`: `{t}`"),
                    ));
                }
                combined.push(' ');
                combined.push_str(next_t);
            }
            let Some(inner) = combined.trim_end().strip_suffix(']') else {
                return Err(PccElfError::new(
                    "E_PCC_FORBIDDEN_AXIOM",
                    format!("malformed #print axioms line for `{theorem_name}`: `{t}`"),
                ));
            };
            let axioms: Vec<String> = inner
                .split(',')
                .map(|s| s.trim().to_string())
                .filter(|s| !s.is_empty())
                .collect();
            let forbidden: Vec<String> = axioms
                .iter()
                .filter(|a| !is_pure_kernel_axiom(a))
                .cloned()
                .collect();
            if !forbidden.is_empty() {
                return Err(PccElfError::new(
                    "E_PCC_FORBIDDEN_AXIOM",
                    format!(
                        "theorem `{theorem_name}` depends on forbidden axiom(s): [{}]",
                        forbidden.join(", ")
                    ),
                ));
            }
            return Ok(axioms);
        }
        i += 1;
    }
    Err(PccElfError::new(
        "E_PCC_AXIOM_AUDIT_FAILED",
        format!("missing `#print axioms` output for `{theorem_name}`"),
    ))
}

fn parse_nanoda_checked_count(stdout: &str) -> Option<usize> {
    for line in stdout.lines() {
        let t = line.trim();
        if let Some(rest) = t.strip_prefix("Checked ") {
            if let Some(num_str) = rest.strip_suffix(" declarations with no errors") {
                if let Ok(n) = num_str.trim().parse::<usize>() {
                    if n > 0 {
                        return Some(n);
                    }
                }
            }
        }
    }
    None
}

fn inspect_regalloc_export_closure(
    export_path: &Path,
    required_theorems: &[&str],
) -> Result<(String, usize, String, Vec<String>), PccElfError> {
    let raw_bytes = fs::read(export_path).map_err(|e| {
        PccElfError::new(
            "E_PCC_INDEPENDENT_KERNEL_FAILED",
            format!("failed reading leanexport output: {e}"),
        )
    })?;
    if raw_bytes.is_empty() {
        return Err(PccElfError::new(
            "E_PCC_INDEPENDENT_KERNEL_FAILED",
            "leanexport produced an empty file",
        ));
    }
    let exported_bytes = raw_bytes.len();
    let export_blake3 = blake3::hash(&raw_bytes).to_hex().to_string();
    let mut names: BTreeMap<u64, String> = BTreeMap::from([(0u64, String::new())]);
    let mut found_theorems: BTreeSet<String> = BTreeSet::new();
    let mut axioms: BTreeSet<String> = BTreeSet::new();
    let mut format_version: Option<String> = None;

    for (line_idx, line_res) in BufReader::new(raw_bytes.as_slice()).lines().enumerate() {
        let line = line_res.map_err(|e| {
            PccElfError::new(
                "E_PCC_INDEPENDENT_KERNEL_FAILED",
                format!("NDJSON read error line {}: {e}", line_idx + 1),
            )
        })?;
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let item: serde_json::Value = serde_json::from_str(trimmed).map_err(|e| {
            PccElfError::new(
                "E_PCC_INDEPENDENT_KERNEL_FAILED",
                format!("malformed NDJSON line {}: {e}", line_idx + 1),
            )
        })?;
        if let Some(ver) = item
            .get("meta")
            .and_then(|m| m.get("format"))
            .and_then(|f| f.get("version"))
            .and_then(|v| v.as_str())
        {
            format_version = Some(ver.to_string());
        }
        if let Some(index) = item.get("in").and_then(|v| v.as_u64()) {
            if let Some(part) = item.get("str").or_else(|| item.get("num")) {
                if let Some(pre_id) = part.get("pre").and_then(|v| v.as_u64()) {
                    if let Some(prefix) = names.get(&pre_id) {
                        if let Some(tail) = part
                            .get("str")
                            .and_then(|v| v.as_str())
                            .map(ToString::to_string)
                            .or_else(|| {
                                part.get("i").and_then(|v| v.as_u64()).map(|n| n.to_string())
                            })
                        {
                            let full = if prefix.is_empty() {
                                tail
                            } else {
                                format!("{prefix}.{tail}")
                            };
                            names.insert(index, full);
                        }
                    }
                }
            }
        }
        for kind in ["axiom", "thm"] {
            if let Some(id) = item
                .get(kind)
                .and_then(|o| o.get("name"))
                .and_then(|v| v.as_u64())
            {
                if let Some(name) = names.get(&id) {
                    if kind == "axiom" {
                        axioms.insert(name.clone());
                    } else {
                        found_theorems.insert(name.clone());
                    }
                }
            }
        }
    }

    let format_version = format_version.ok_or_else(|| {
        PccElfError::new(
            "E_PCC_INDEPENDENT_KERNEL_FAILED",
            "leanexport NDJSON missing meta.format.version",
        )
    })?;
    for req in required_theorems {
        if !found_theorems.contains(*req) {
            return Err(PccElfError::new(
                "E_PCC_INDEPENDENT_KERNEL_FAILED",
                format!("export closure omits required theorem `{req}`"),
            ));
        }
    }
    let forbidden: Vec<String> = axioms
        .iter()
        .filter(|a| !is_pure_kernel_axiom(a))
        .cloned()
        .collect();
    if !forbidden.is_empty() {
        return Err(PccElfError::new(
            "E_PCC_FORBIDDEN_AXIOM",
            format!(
                "export closure declares forbidden axiom(s): [{}]",
                forbidden.join(", ")
            ),
        ));
    }
    let ordered: Vec<String> = ["propext", "Classical.choice", "Quot.sound"]
        .iter()
        .filter(|a| axioms.contains(**a))
        .map(|a| (*a).to_string())
        .collect();
    Ok((format_version, exported_bytes, export_blake3, ordered))
}

/// Diagnostic-only staging helper for non-release/single-kernel regalloc runs.
///
/// Release-eligible runs NEVER call this function — they execute exclusively through
/// `ReleaseChecker::certify(BoundObligation::for_store_world_regalloc(...))` with compiled-in
/// `ApprovedSourceClosure` and `ReleaseBasePin` / `AdmittedBaseClosure::compile_from_snapshot`.
///
/// Even on diagnostic runs, this helper:
/// - **NEVER** reuses an unauthenticated `.olean` on file-existence alone (`E_RELEASE_BASE_UNAUTHENTICATED`
///   / `E_RELEASE_BASE_TAMPERED`),
/// - **NEVER** puts caller-supplied raw `olean_dir` on `LEAN_PATH`.
fn prepare_staged_regalloc_base_olean(
    sem_bytes: &[u8],
    lean_bin: &Path,
    olean_dir: Option<&Path>,
    sandbox: &RegallocSandbox,
    timeout_ms: u64,
    trust: &LeanTrustOptions,
) -> Result<(), PccElfError> {
    let src_copy = sandbox.src_snapshot.join("X86_64RegAllocSem.lean");
    fs::write(&src_copy, sem_bytes).map_err(|e| {
        PccElfError::new(
            "E_PCC_TEMP_IO",
            format!("failed writing X86_64RegAllocSem.lean snapshot: {e}"),
        )
    })?;
    #[cfg(unix)]
    {
        fs::set_permissions(&src_copy, fs::Permissions::from_mode(0o400)).map_err(|e| {
            PccElfError::new("E_PCC_TEMP_IO", format!("failed locking src snapshot file: {e}"))
        })?;
        fs::set_permissions(&sandbox.src_snapshot, fs::Permissions::from_mode(0o500)).map_err(
            |e| {
                PccElfError::new(
                    "E_PCC_TEMP_IO",
                    format!("failed locking src snapshot dir: {e}"),
                )
            },
        )?;
    }

    let stage_bytes = |bytes: &[u8]| -> Result<(), PccElfError> {
        let staged_dst = sandbox.staged_base.join("X86_64RegAllocSem.olean");
        fs::write(&staged_dst, bytes).map_err(|e| {
            PccElfError::new(
                "E_PCC_TEMP_IO",
                format!("failed staging X86_64RegAllocSem.olean: {e}"),
            )
        })?;
        #[cfg(unix)]
        {
            fs::set_permissions(&staged_dst, fs::Permissions::from_mode(0o400)).map_err(|e| {
                PccElfError::new("E_PCC_TEMP_IO", format!("failed locking staged olean: {e}"))
            })?;
            fs::set_permissions(&sandbox.staged_base, fs::Permissions::from_mode(0o500)).map_err(
                |e| {
                    PccElfError::new(
                        "E_PCC_TEMP_IO",
                        format!("failed locking staged_base dir: {e}"),
                    )
                },
            )?;
        }
        Ok(())
    };

    if let Some(dir) = olean_dir {
        let candidate = dir.join("X86_64RegAllocSem.olean");
        if candidate.exists() {
            let expected_pin = trust
                .expected_olean_blake3
                .get("X86_64RegAllocSem")
                .or_else(|| trust.expected_olean_blake3.get("X86_64RegAllocSem.olean"))
                .ok_or_else(|| {
                    PccElfError::new(
                        "E_RELEASE_BASE_UNAUTHENTICATED",
                        "refusing unauthenticated cached `X86_64RegAllocSem.olean` without an explicit BLAKE3 pin",
                    )
                })?;
            let cached_bytes = fs::read(&candidate).map_err(|e| {
                PccElfError::new(
                    "E_RELEASE_BASE_UNAUTHENTICATED",
                    format!("failed reading cached `{}`: {e}", candidate.display()),
                )
            })?;
            let actual_hex = blake3::hash(&cached_bytes).to_hex().to_string();
            if !actual_hex.eq_ignore_ascii_case(expected_pin.trim()) {
                return Err(PccElfError::new(
                    "E_RELEASE_BASE_TAMPERED",
                    format!(
                        "cached `X86_64RegAllocSem.olean` BLAKE3 `{actual_hex}` disagrees with expected pin `{}`",
                        expected_pin.trim()
                    ),
                ));
            }
            return stage_bytes(&cached_bytes);
        }
    }

    let tmp_olean = sandbox.root.join("X86_64RegAllocSem.olean.tmp");
    let mut cmd = Command::new(lean_bin);
    cmd.arg("-R")
        .arg(&sandbox.src_snapshot)
        .arg("-o")
        .arg(&tmp_olean)
        .arg(&src_copy);
    // Strict isolation: EMPTY `LEAN_PATH` during cold base compilation (never raw `--olean-dir`!).
    apply_scrubbed_lean_env_with_paths(
        &mut cmd,
        lean_bin,
        &sandbox.cwd,
        &sandbox.home,
        &sandbox.tmp,
        &[],
    );
    let out = run_cmd_timeout(cmd, timeout_ms.max(180_000), "lean (X86_64RegAllocSem)")?;
    if !out.success || out.exit_code != Some(0) {
        return Err(PccElfError::new(
            "E_PCC_BASE_BUILD_FAILED",
            format!(
                "failed building X86_64RegAllocSem.olean (exit {:?})",
                out.exit_code
            ),
        )
        .with_lean_details(
            out.elapsed_ms,
            Vec::new(),
            Some(format!("{}\n{}", out.stdout, out.stderr)),
        ));
    }
    let built_bytes = fs::read(&tmp_olean).map_err(|e| {
        PccElfError::new(
            "E_PCC_TEMP_IO",
            format!("failed reading freshly built X86_64RegAllocSem.olean: {e}"),
        )
    })?;
    if let Some(expected_hex) = trust
        .expected_olean_blake3
        .get("X86_64RegAllocSem")
        .or_else(|| trust.expected_olean_blake3.get("X86_64RegAllocSem.olean"))
    {
        let actual_hex = blake3::hash(&built_bytes).to_hex().to_string();
        if !actual_hex.eq_ignore_ascii_case(expected_hex.trim()) {
            return Err(PccElfError::new(
                "E_RELEASE_BASE_TAMPERED",
                format!(
                    "cold-compiled X86_64RegAllocSem.olean BLAKE3 ({actual_hex}) disagrees with explicit pin ({})",
                    expected_hex.trim()
                ),
            ));
        }
    }
    stage_bytes(&built_bytes)
}

fn run_regalloc_independent_kernel(
    lean_bin: &Path,
    olean_paths: &[&Path],
    mod_name: &str,
    required_theorems: &[&str],
    sandbox: &RegallocSandbox,
    timeout_ms: u64,
    trust: &LeanTrustOptions,
) -> Result<RegallocIndependentKernelReport, PccElfError> {
    let ind_tools = resolve_and_verify_independent_kernel_tools(lean_bin, trust)?;
    let export_path = sandbox.root.join(format!("{mod_name}.export.ndjson"));

    // 1. `leanexport`
    let mut exp_cmd = Command::new(&ind_tools.leanexport_bin);
    exp_cmd.arg(mod_name).arg("--");
    for req in required_theorems {
        exp_cmd.arg(req);
    }
    apply_scrubbed_lean_env_with_paths(
        &mut exp_cmd,
        lean_bin,
        &sandbox.cwd,
        &sandbox.home,
        &sandbox.tmp,
        olean_paths,
    );
    let exp_out = run_cmd_timeout_capped(
        exp_cmd,
        timeout_ms,
        "leanexport",
        MAX_REGALLOC_LEANEXPORT_OUTPUT_BYTES,
    )?;
    if !exp_out.success || exp_out.exit_code != Some(0) {
        return Err(PccElfError::new(
            "E_PCC_INDEPENDENT_KERNEL_FAILED",
            format!("leanexport failed (exit {:?})", exp_out.exit_code),
        )
        .with_lean_details(
            exp_out.elapsed_ms,
            Vec::new(),
            Some(format!("{}\n{}", exp_out.stdout, exp_out.stderr)),
        ));
    }
    fs::write(&export_path, exp_out.stdout.as_bytes()).map_err(|e| {
        PccElfError::new("E_PCC_TEMP_IO", format!("failed writing export file: {e}"))
    })?;

    let (format_version, exported_bytes, export_blake3, axioms) =
        inspect_regalloc_export_closure(&export_path, required_theorems)?;

    // 2. `nanoda_bin` (strict 8 MiB stack)
    let cfg_path = sandbox.root.join("nanoda_8mb.json");
    let cfg = serde_json::json!({
        "export_file_path": export_path.display().to_string(),
        "use_stdin": false,
        "num_threads": 1,
        "stack_size_bytes": REGALLOC_NANODA_STACK_BYTES,
        "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
        "unpermitted_axiom_hard_error": true,
        "unsafe_permit_all_axioms": false,
        "nat_extension": true,
        "string_extension": true,
        "print_success_message": true,
        "pp_to_stdout": true
    });
    fs::write(
        &cfg_path,
        serde_json::to_vec_pretty(&cfg).unwrap_or_default(),
    )
    .map_err(|e| PccElfError::new("E_PCC_TEMP_IO", format!("failed writing nanoda cfg: {e}")))?;

    let mut nan_cmd = Command::new(&ind_tools.nanoda_bin);
    nan_cmd.arg(&cfg_path);
    apply_scrubbed_lean_env_with_paths(
        &mut nan_cmd,
        lean_bin,
        &sandbox.cwd,
        &sandbox.home,
        &sandbox.tmp,
        &[],
    );
    let nan_out = run_cmd_timeout(nan_cmd, timeout_ms, "nanoda_bin (8 MiB stack)")?;
    if !nan_out.success || nan_out.exit_code != Some(0) {
        return Err(PccElfError::new(
            "E_PCC_INDEPENDENT_KERNEL_FAILED",
            format!(
                "nanoda_bin (8 MiB stack) rejected export (exit {:?})",
                nan_out.exit_code
            ),
        )
        .with_lean_details(
            nan_out.elapsed_ms,
            Vec::new(),
            Some(format!("{}\n{}", nan_out.stdout, nan_out.stderr)),
        ));
    }
    let Some(checked) = parse_nanoda_checked_count(&nan_out.stdout) else {
        return Err(PccElfError::new(
            "E_PCC_INDEPENDENT_KERNEL_FAILED",
            "nanoda_bin exited 0 without `Checked N declarations with no errors` sentinel",
        ));
    };

    // 3. `leanchecker-paranoid --fresh --verbose <mod_name>`
    let paranoid_timeout_ms = timeout_ms.max(DEFAULT_REGALLOC_INDEPENDENT_KERNEL_TIMEOUT_MS);
    let mut lc_cmd = Command::new(&ind_tools.leanchecker_paranoid_bin);
    lc_cmd.args(["--fresh", "--verbose", mod_name]);
    apply_scrubbed_lean_env_with_paths(
        &mut lc_cmd,
        lean_bin,
        &sandbox.cwd,
        &sandbox.home,
        &sandbox.tmp,
        olean_paths,
    );
    let lc_out = run_cmd_timeout(lc_cmd, paranoid_timeout_ms, "leanchecker-paranoid --fresh")?;
    if !lc_out.success || lc_out.exit_code != Some(0) {
        return Err(PccElfError::new(
            "E_PCC_INDEPENDENT_KERNEL_FAILED",
            format!(
                "leanchecker-paranoid --fresh rejected `{mod_name}` (exit {:?})",
                lc_out.exit_code
            ),
        )
        .with_lean_details(
            lc_out.elapsed_ms,
            Vec::new(),
            Some(format!("{}\n{}", lc_out.stdout, lc_out.stderr)),
        ));
    }
    if let Err(reason) =
        validate_leanchecker_paranoid_output(mod_name, &lc_out.stdout, &lc_out.stderr)
    {
        return Err(PccElfError::new(
            "E_PCC_INDEPENDENT_KERNEL_FAILED",
            format!(
                "leanchecker-paranoid --fresh sentinel check failed for `{mod_name}`: {reason}"
            ),
        )
        .with_lean_details(
            lc_out.elapsed_ms,
            Vec::new(),
            Some(format!("{}\n{}", lc_out.stdout, lc_out.stderr)),
        ));
    }

    Ok(RegallocIndependentKernelReport {
        nanoda_passed: true,
        nanoda_ms: nan_out.elapsed_ms,
        nanoda_declarations_checked: checked,
        nanoda_stack_size_bytes: REGALLOC_NANODA_STACK_BYTES,
        con_ron_passed: None,
        con_ron_ms: None,
        con_ron_declarations_checked: None,
        con_ron_sha256: None,
        leanexport_ms: exp_out.elapsed_ms,
        exported_bytes,
        export_blake3,
        export_format_version: format_version,
        axioms,
        leanexport_sha256: ind_tools.leanexport_sha256,
        nanoda_sha256: ind_tools.nanoda_sha256,
        leanchecker_paranoid_passed: true,
        leanchecker_paranoid_ms: lc_out.elapsed_ms,
        leanchecker_paranoid_sha256: ind_tools.leanchecker_paranoid_sha256,
    })
}

fn prepare_staged_regalloc_linked_base_oleans(
    source_snapshot: &BTreeMap<String, Vec<u8>>,
    lean_bin: &Path,
    olean_dir: Option<&Path>,
    sandbox: &RegallocSandbox,
    timeout_ms: u64,
    trust: &LeanTrustOptions,
) -> Result<(), PccElfError> {
    for &mod_name in REGALLOC_LINKED_LEAN_MODULES {
        let bytes = source_snapshot.get(mod_name).ok_or_else(|| {
            PccElfError::new(
                "E_PCC_PROOF_LIB_MISSING",
                format!("missing `{mod_name}.lean` in regalloc-linked snapshot"),
            )
        })?;
        let src_copy = sandbox.src_snapshot.join(format!("{mod_name}.lean"));
        fs::write(&src_copy, bytes).map_err(|e| {
            PccElfError::new(
                "E_PCC_TEMP_IO",
                format!("failed writing `{mod_name}.lean` snapshot: {e}"),
            )
        })?;
        #[cfg(unix)]
        fs::set_permissions(&src_copy, fs::Permissions::from_mode(0o400)).map_err(|e| {
            PccElfError::new("E_PCC_TEMP_IO", format!("failed locking src snapshot: {e}"))
        })?;
    }
    #[cfg(unix)]
    fs::set_permissions(&sandbox.src_snapshot, fs::Permissions::from_mode(0o500)).map_err(|e| {
        PccElfError::new(
            "E_PCC_TEMP_IO",
            format!("failed locking src_snapshot dir: {e}"),
        )
    })?;

    // Check if ALL 12 modules can be admitted from `olean_dir` via explicit CLI pins.
    if let Some(dir) = olean_dir {
        let all_present = REGALLOC_LINKED_LEAN_MODULES
            .iter()
            .all(|m| dir.join(format!("{m}.olean")).exists());
        if all_present {
            for &mod_name in REGALLOC_LINKED_LEAN_MODULES {
                let expected_pin = trust
                    .expected_olean_blake3
                    .get(mod_name)
                    .or_else(|| trust.expected_olean_blake3.get(&format!("{mod_name}.olean")))
                    .ok_or_else(|| {
                        PccElfError::new(
                            "E_RELEASE_BASE_UNAUTHENTICATED",
                            format!(
                                "refusing unauthenticated cached `{mod_name}.olean` without explicit BLAKE3 pin"
                            ),
                        )
                    })?;
                let candidate = dir.join(format!("{mod_name}.olean"));
                let cached_bytes = fs::read(&candidate).map_err(|e| {
                    PccElfError::new(
                        "E_RELEASE_BASE_UNAUTHENTICATED",
                        format!("failed reading cached `{}`: {e}", candidate.display()),
                    )
                })?;
                let actual_hex = blake3::hash(&cached_bytes).to_hex().to_string();
                if !actual_hex.eq_ignore_ascii_case(expected_pin.trim()) {
                    return Err(PccElfError::new(
                        "E_RELEASE_BASE_TAMPERED",
                        format!(
                            "cached `{mod_name}.olean` BLAKE3 `{actual_hex}` disagrees with pin `{}`",
                            expected_pin.trim()
                        ),
                    ));
                }
                let staged_dst = sandbox.staged_base.join(format!("{mod_name}.olean"));
                fs::write(&staged_dst, &cached_bytes).map_err(|e| {
                    PccElfError::new(
                        "E_PCC_TEMP_IO",
                        format!("failed staging `{mod_name}.olean`: {e}"),
                    )
                })?;
                #[cfg(unix)]
                fs::set_permissions(&staged_dst, fs::Permissions::from_mode(0o400)).map_err(
                    |e| {
                        PccElfError::new(
                            "E_PCC_TEMP_IO",
                            format!("failed locking staged olean: {e}"),
                        )
                    },
                )?;
            }
            #[cfg(unix)]
            fs::set_permissions(&sandbox.staged_base, fs::Permissions::from_mode(0o500)).map_err(
                |e| {
                    PccElfError::new(
                        "E_PCC_TEMP_IO",
                        format!("failed locking staged_base dir: {e}"),
                    )
                },
            )?;
            return Ok(());
        }
    }

    // Cold-build all 12 topological modules strictly inside `sandbox.staged_base`.
    for &mod_name in REGALLOC_LINKED_LEAN_MODULES {
        let src_copy = sandbox.src_snapshot.join(format!("{mod_name}.lean"));
        let dst_olean = sandbox.staged_base.join(format!("{mod_name}.olean"));
        let mut cmd = Command::new(lean_bin);
        cmd.arg("-R")
            .arg(&sandbox.src_snapshot)
            .arg("-o")
            .arg(&dst_olean)
            .arg(&src_copy);
        let build_paths = [sandbox.staged_base.as_path()];
        apply_scrubbed_lean_env_with_paths(
            &mut cmd,
            lean_bin,
            &sandbox.cwd,
            &sandbox.home,
            &sandbox.tmp,
            &build_paths,
        );
        let out = run_cmd_timeout(
            cmd,
            timeout_ms.max(180_000),
            &format!("lean ({mod_name})"),
        )?;
        if !out.success || out.exit_code != Some(0) {
            return Err(PccElfError::new(
                "E_PCC_BASE_BUILD_FAILED",
                format!("failed building {mod_name}.olean (exit {:?})", out.exit_code),
            )
            .with_lean_details(
                out.elapsed_ms,
                Vec::new(),
                Some(format!("{}\n{}", out.stdout, out.stderr)),
            ));
        }
        #[cfg(unix)]
        fs::set_permissions(&dst_olean, fs::Permissions::from_mode(0o400)).map_err(|e| {
            PccElfError::new("E_PCC_TEMP_IO", format!("failed locking built olean: {e}"))
        })?;
    }
    #[cfg(unix)]
    fs::set_permissions(&sandbox.staged_base, fs::Permissions::from_mode(0o500)).map_err(|e| {
        PccElfError::new(
            "E_PCC_TEMP_IO",
            format!("failed locking staged_base dir: {e}"),
        )
    })?;
    Ok(())
}

/// Compute honest `trust_model` label: ANY explicit tool/shared-library hash override or
/// unpinned opt-in downgrades to `"unpinned-dev"`. Routed through the single release authority
/// `crate::release::check::classify_trust_model`.
pub fn compute_regalloc_trust_model(
    independent_kernel: bool,
    semantics_pinned: bool,
    trust: &LeanTrustOptions,
    lean_binary_sha256: &str,
) -> String {
    classify_trust_model(
        independent_kernel,
        semantics_pinned,
        true,
        true,
        trust,
        lean_binary_sha256,
    )
}

fn write_out_lean_if_requested(out_lean: Option<&Path>, lean_text: &str) -> Result<(), PccElfError> {
    if let Some(out_path) = out_lean {
        if let Some(parent) = out_path.parent().filter(|p| !p.as_os_str().is_empty()) {
            fs::create_dir_all(parent).map_err(|e| {
                PccElfError::new(
                    "E_PCC_TEMP_IO",
                    format!(
                        "failed creating parent dir for `--out-lean` `{}`: {e}",
                        out_path.display()
                    ),
                )
            })?;
        }
        fs::write(out_path, lean_text.as_bytes()).map_err(|e| {
            PccElfError::new(
                "E_PCC_TEMP_IO",
                format!("failed writing `--out-lean` `{}`: {e}", out_path.display()),
            )
        })?;
    }
    Ok(())
}

/// Public entry point for `noble-pcc verify-store-world-regalloc-pcc` (leaf AND linked callers).
pub fn run_verify_store_world_regalloc_pcc(
    args: &VerifyStoreWorldRegallocPccArgs,
) -> Result<VerifyStoreWorldRegallocPccReceipt, PccElfError> {
    run_verify_store_world_regalloc_pcc_with_release_receipt(args).map(|(receipt, _)| receipt)
}

/// Full entry point returning `(VerifyStoreWorldRegallocPccReceipt, Option<ReleaseReceipt>)` so
/// release callers and tests can independently revalidate `ReleaseReceipt` v2 via `ReleasePolicy`
/// (using the default empty [`SwImportRolePolicy`]).
pub fn run_verify_store_world_regalloc_pcc_with_release_receipt(
    args: &VerifyStoreWorldRegallocPccArgs,
) -> Result<(VerifyStoreWorldRegallocPccReceipt, Option<ReleaseReceipt>), PccElfError> {
    run_verify_store_world_regalloc_pcc_with_role_policy(args, &SwImportRolePolicy::new())
}

/// Permit-aware entry point accepting a consumer-owned [`SwImportRolePolicy`] so `.nssa` parsing,
/// `os_roles::check_os_node`, and linked PCC verification all share the **EXACT SAME**
/// authenticated `ExactImportCatalog` and permit-bound `SwImportId`s.
pub fn run_verify_store_world_regalloc_pcc_with_role_policy(
    args: &VerifyStoreWorldRegallocPccArgs,
    role_policy: &SwImportRolePolicy,
) -> Result<(VerifyStoreWorldRegallocPccReceipt, Option<ReleaseReceipt>), PccElfError> {
    // Exhaustive destructuring: ZERO `..` wildcards!
    let VerifyStoreWorldRegallocPccArgs {
        ref ssa_path,
        ref elf_path,
        ref alloc_map_path,
        ref out_lean,
        ref elf_symbol,
        ref callee_store,
        ref expected_callee_store_blake3,
        require_pinned_store,
        ref proof_dir,
        ref lean_bin,
        ref olean_dir,
        independent_kernel,
        timeout_ms,
        ref trust,
    } = *args;

    // 1. Canonicalize `proof_dir` and classify toolchain custody BEFORE loading external inputs.
    let canonical_proof_dir = fs::canonicalize(proof_dir).map_err(|e| {
        PccElfError::new(
            "E_PCC_PROOF_LIB_MISSING",
            format!("failed canonicalizing proof_dir `{}`: {e}", proof_dir.display()),
        )
    })?;
    let custody_mode = PinnedToolchain::classify(lean_bin, trust)?;
    let is_release_custody =
        independent_kernel && matches!(custody_mode, CustodyMode::PinnedRelease(_));

    // 2. Load ONE single-read authenticated `StoreWorldCalleeStore` snapshot BEFORE parsing `.nssa`
    //    and BEFORE classifying leaf vs linked!
    //    Astra Amendment #3: release custody ALWAYS requires `--expected-callee-store-blake3` even
    //    when `--require-pinned-store` is omitted!
    let store_snapshot = load_and_authenticate_callee_store_snapshot(
        callee_store.as_deref(),
        expected_callee_store_blake3.as_deref(),
        require_pinned_store,
        is_release_custody,
    )?;
    let callee_store_blake3 = store_snapshot.as_ref().map(|s| s.blake3().to_string());

    // 3. Independently read & parse `.nssa` source using the single-read authenticated store
    //    snapshot (supporting both v1 `raw_text_blake3` and v2 exact `SwImportId` selectors, with
    //    ZERO cross-domain fallback!).
    let ssa_src = fs::read_to_string(ssa_path).map_err(|e| {
        PccElfError::new(
            "E_PCC_SSA_IO",
            format!("failed reading `--ssa` `{}`: {e}", ssa_path.display()),
        )
    })?;
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let parsed = match parse_store_world_ssa_with_sw_store(
        &ssa_src,
        &reg,
        store_snapshot
            .as_ref()
            .map(CheckedCalleeStoreSnapshot::store),
    ) {
        Ok(p) => p,
        Err(v1_err) if v1_err.code == "E_SW_CALLEE_UNKNOWN_HASH" => {
            if let Some(snap) = store_snapshot.as_ref() {
                let derived_index =
                    build_derived_sw_import_catalog(snap.store(), role_policy)?;
                parse_store_world_ssa_with_exact_imports(&ssa_src, &reg, derived_index.catalog())
                    .map_err(|v2_err| {
                        let code = if v2_err.code == "E_OS_INVALID_IMPORT_SELECTOR"
                            && v2_err.message.contains("forbidden domain")
                        {
                            "E_PCC_REGALLOC_SELECTOR_MISMATCH"
                        } else {
                            "E_PCC_SSA_PARSE"
                        };
                        PccElfError::new(
                            code,
                            format!(
                                "failed parsing `.nssa` `{}` (v1: {}; v2 SwImportId: {})",
                                ssa_path.display(),
                                v1_err,
                                v2_err
                            ),
                        )
                    })?
            } else {
                return Err(PccElfError::new(
                    "E_PCC_SSA_PARSE",
                    format!("failed parsing `.nssa` `{}`: {v1_err}", ssa_path.display()),
                ));
            }
        }
        Err(e) => {
            return Err(PccElfError::new(
                "E_PCC_SSA_PARSE",
                format!("failed parsing `.nssa` `{}`: {e}", ssa_path.display()),
            ));
        }
    };

    // 4. Read `--alloc-map` JSON and extract loader-view ELF64 `.text` bytes.
    let alloc_map_raw = fs::read_to_string(alloc_map_path).map_err(|e| {
        PccElfError::new(
            "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
            format!(
                "failed reading `--alloc-map` `{}`: {e}",
                alloc_map_path.display()
            ),
        )
    })?;
    let alloc_map_blake3 = blake3::hash(alloc_map_raw.as_bytes()).to_hex().to_string();

    let elf_bytes = fs::read(elf_path).map_err(|e| {
        PccElfError::new(
            "E_PCC_ELF_IO",
            format!("failed reading `--elf` `{}`: {e}", elf_path.display()),
        )
    })?;
    let sym_name = elf_symbol
        .as_deref()
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| parsed.fn_name())
        .to_string();
    let extracted = extract_elf_dynamic_symbol_text_loader_view_only(
        &elf_bytes,
        &sym_name,
        MAX_PCC_LINKED_TEXT_BYTES,
    )?;
    let elf_text_bytes = extracted.bytes;
    let elf_text_blake3 = hash_pcc_text_bytes(&elf_text_bytes);
    let raw_text_blake3 = blake3::hash(&elf_text_bytes).to_hex().to_string();

    // 5. Classify strictly by `parsed.body().call_count()`:
    //    - `== 0`: Leaf path (`noble-regalloc-map/v1`, `X86_64RegAllocSem`, untouched!)
    //    - `>  0`: Linked path (`noble-regalloc-linked-map/v1`, `X86_64RegAllocLinkedSem`)
    if parsed.body().call_count() > 0 {
        let (semantics_blake3, linked_sem_snapshot) =
            read_and_hash_regalloc_linked_semantics(&canonical_proof_dir)?;
        let semantics_pinned = semantics_blake3 == PINNED_REGALLOC_LINKED_SEMANTICS_BLAKE3;
        if !semantics_pinned && !trust.allow_unpinned_semantics {
            return Err(PccElfError::new(
                "E_PCC_SEMANTICS_PIN_MISMATCH",
                format!(
                    "X86_64RegAllocLinkedSem closure semantics_blake3 ({semantics_blake3}) disagrees with compiled-in PINNED_REGALLOC_LINKED_SEMANTICS_BLAKE3 ({PINNED_REGALLOC_LINKED_SEMANTICS_BLAKE3}); pass --allow-unpinned-semantics only for unpinned-dev runs"
                ),
            ));
        }

        let (sw_semantics_blake3, _) =
            read_and_hash_store_world_semantics_snapshot(&canonical_proof_dir)?;
        if sw_semantics_blake3 != PINNED_STORE_WORLD_SEMANTICS_BLAKE3
            && !trust.allow_unpinned_semantics
        {
            return Err(PccElfError::new(
                "E_PCC_SEMANTICS_PIN_MISMATCH",
                format!(
                    "X86_64StoreWorldSem closure semantics_blake3 ({sw_semantics_blake3}) disagrees with PINNED_STORE_WORLD_SEMANTICS_BLAKE3 ({PINNED_STORE_WORLD_SEMANTICS_BLAKE3})"
                ),
            ));
        }

        let linked_alloc_map = parse_regalloc_linked_alloc_map_data_only(&alloc_map_raw)?;
        let validated_plan = validate_and_build_linked_regalloc_plan(
            &parsed,
            &linked_alloc_map,
            &elf_text_bytes,
            store_snapshot.as_ref(),
            &sw_semantics_blake3,
            trust,
            role_policy,
        )?;

        // 5A-LINKED. RELEASE-ELIGIBLE PATH: single-input `ReleaseChecker::certify` (triple-kernel!).
        if let CustodyMode::PinnedRelease(pinned_tc) = &custody_mode {
            if independent_kernel && semantics_pinned {
                if !trust.expected_olean_blake3.is_empty() {
                    let compiled_pin = ReleaseBasePin::for_approved_closure(
                        ApprovedSourceClosure::StoreWorldRegallocLinked,
                    )
                    .ok_or_else(|| {
                        PccElfError::new(
                            "E_RELEASE_BASE_UNAUTHENTICATED",
                            "missing compiled-in ReleaseBasePin for StoreWorldRegallocLinked",
                        )
                    })?;
                    compiled_pin.reject_conflicting_cli_pins(&trust.expected_olean_blake3)?;
                }

                // Defense-in-depth: release custody with StoreWorld callees (v1 OR v2 SwImportId) MUST have a pinned store!
                if (!parsed.sw_callees().is_empty() || !parsed.sw_imports().is_empty())
                    && !store_snapshot
                        .as_ref()
                        .is_some_and(CheckedCalleeStoreSnapshot::is_pinned)
                {
                    return Err(PccElfError::new(
                        "E_PCC_CALLEE_STORE_PIN_REQUIRED",
                        "release custody requires a pinned --expected-callee-store-blake3 for StoreWorld callees",
                    ));
                }

                let obligation = BoundObligation::for_store_world_regalloc_linked(
                    StoreWorldRegallocLinkedObligationInput {
                        parsed: &parsed,
                        validated_plan: &validated_plan,
                        alloc_map_raw: alloc_map_raw.as_bytes(),
                        elf_text_bytes: &elf_text_bytes,
                        sw_store: store_snapshot
                            .as_ref()
                            .map(CheckedCalleeStoreSnapshot::store),
                        proof_dir: &canonical_proof_dir,
                    },
                )?;
                let rendered_lean = obligation.lean_source().to_string();
                let checker =
                    ReleaseChecker::new(pinned_tc.clone(), timeout_ms, olean_dir.clone());
                let evidence = checker.certify(obligation)?;
                let release_receipt = ReleaseReceipt::from_evidence(&evidence);

                // Side effect (`--out-lean`) strictly AFTER triple-kernel `certify` succeeds!
                write_out_lean_if_requested(out_lean.as_deref(), &rendered_lean)?;

                let ind_report = RegallocIndependentKernelReport {
                    nanoda_passed: true,
                    nanoda_ms: evidence.nanoda_ms(),
                    nanoda_declarations_checked: evidence.nanoda_declarations_checked(),
                    nanoda_stack_size_bytes: evidence.nanoda_stack_size_bytes(),
                    con_ron_passed: Some(evidence.con_ron_passed()),
                    con_ron_ms: Some(evidence.con_ron_ms()),
                    con_ron_declarations_checked: Some(evidence.con_ron_declarations_checked()),
                    con_ron_sha256: Some(evidence.con_ron_sha256().to_string()),
                    leanexport_ms: evidence.leanexport_ms(),
                    exported_bytes: evidence.exported_bytes(),
                    export_blake3: evidence.export_blake3_hex(),
                    export_format_version: evidence.export_format_version().to_string(),
                    axioms: evidence.axioms().to_vec(),
                    leanexport_sha256: evidence.leanexport_sha256().to_string(),
                    nanoda_sha256: evidence.nanoda_sha256().to_string(),
                    leanchecker_paranoid_passed: true,
                    leanchecker_paranoid_ms: evidence.leanchecker_paranoid_ms(),
                    leanchecker_paranoid_sha256: evidence.leanchecker_paranoid_sha256().to_string(),
                };

                let receipt = VerifyStoreWorldRegallocPccReceipt {
                    schema: PCC_REGALLOC_RECEIPT_SCHEMA.to_string(),
                    status: "verified".to_string(),
                    verified: true,
                    verification_scope: REGALLOC_VERIFICATION_SCOPE_LINKED.to_string(),
                    trust_model: release_receipt.trust_model().to_string(),
                    fn_name: parsed.fn_name().to_string(),
                    elf_symbol: sym_name,
                    ssa_blake3: parsed.ssa_blake3().to_string(),
                    alloc_map_blake3,
                    caller_text_len: validated_plan.caller_text_len(),
                    whole_linked_text_len: validated_plan.whole_linked_text_len(),
                    elf_text_len: elf_text_bytes.len(),
                    elf_text_blake3,
                    raw_text_blake3,
                    stmt_blake3: evidence.stmt_blake3().to_string(),
                    semantics_blake3,
                    lean_module: evidence.lean_module().to_string(),
                    compact_num_slots: parsed.num_slots(),
                    compact_ret_slot: parsed.ret_slot(),
                    frame_bytes: validated_plan.frame_bytes(),
                    static_stack_bound_bytes: validated_plan.static_stack_bound_bytes(),
                    callee_count: validated_plan.callees().len(),
                    callee_saved_pushed: linked_alloc_map.callee_saved_pushed,
                    callee_store_blake3,
                    lean_binary_sha256: evidence.lean_binary_sha256().to_string(),
                    lean_ms: evidence.lean_ms(),
                    axioms: evidence.axioms().to_vec(),
                    independent_kernel_recheck: Some(ind_report),
                    release_receipt_blake3: Some(release_receipt.receipt_blake3().to_string()),
                    release_receipt: Some(release_receipt.clone()),
                };
                return Ok((receipt, Some(release_receipt)));
            }
        }

        // 5B-LINKED. NON-RELEASE / DIAGNOSTIC PATH (`lean4.35-only` or `unpinned-dev`).
        let (resolved_lean_bin, lean_binary_sha256) = match &custody_mode {
            CustodyMode::PinnedRelease(tc) => (
                tc.lean_bin().to_path_buf(),
                tc.lean_binary_sha256().to_string(),
            ),
            CustodyMode::DevUnpinned {
                reason: _,
                lean_bin: dev_bin,
                lean_binary_sha256: dev_sha,
            } => (dev_bin.clone(), dev_sha.clone()),
        };

        let rendered = render_regalloc_linked_pcc_lean_module(
            &parsed,
            &validated_plan,
            &alloc_map_blake3,
            &elf_text_bytes,
            store_snapshot
                .as_ref()
                .map(CheckedCalleeStoreSnapshot::store),
        )?;
        let sandbox = RegallocSandbox::create()?;
        prepare_staged_regalloc_linked_base_oleans(
            &linked_sem_snapshot,
            &resolved_lean_bin,
            olean_dir.as_deref(),
            &sandbox,
            timeout_ms,
            trust,
        )?;

        let staged_callees_dir = sandbox.root.join("staged_callees");
        let mut olean_paths_vec: Vec<&Path> = vec![&sandbox.out_olean, &sandbox.staged_base];
        if !validated_plan.admitted_sw_oleans().is_empty() {
            let mut db = fs::DirBuilder::new();
            db.recursive(true);
            #[cfg(unix)]
            db.mode(0o700);
            db.create(&staged_callees_dir).map_err(|e| {
                PccElfError::new(
                    "E_PCC_TEMP_IO",
                    format!("failed creating staged_callees dir: {e}"),
                )
            })?;
            for admitted in validated_plan.admitted_sw_oleans() {
                let dst = staged_callees_dir.join(format!("{}.olean", admitted.lean_module()));
                fs::write(&dst, admitted.olean().as_bytes()).map_err(|e| {
                    PccElfError::new(
                        "E_PCC_TEMP_IO",
                        format!("failed staging callee olean `{}`: {e}", admitted.lean_module()),
                    )
                })?;
                #[cfg(unix)]
                fs::set_permissions(&dst, fs::Permissions::from_mode(0o400)).map_err(|e| {
                    PccElfError::new(
                        "E_PCC_TEMP_IO",
                        format!("failed locking staged callee olean: {e}"),
                    )
                })?;
            }
            #[cfg(unix)]
            fs::set_permissions(&staged_callees_dir, fs::Permissions::from_mode(0o500)).map_err(
                |e| {
                    PccElfError::new(
                        "E_PCC_TEMP_IO",
                        format!("failed locking staged_callees dir: {e}"),
                    )
                },
            )?;
            olean_paths_vec.push(&staged_callees_dir);
        }

        let mod_lean_path = sandbox.cwd.join(format!("{}.lean", rendered.mod_name));
        let mod_olean_path = sandbox.out_olean.join(format!("{}.olean", rendered.mod_name));
        fs::write(&mod_lean_path, rendered.lean_source.as_bytes()).map_err(|e| {
            PccElfError::new(
                "E_PCC_TEMP_IO",
                format!("failed staging consumer linked Lean module: {e}"),
            )
        })?;

        let mut lean_cmd = Command::new(&resolved_lean_bin);
        lean_cmd.arg("-o").arg(&mod_olean_path).arg(&mod_lean_path);
        apply_scrubbed_lean_env_with_paths(
            &mut lean_cmd,
            &resolved_lean_bin,
            &sandbox.cwd,
            &sandbox.home,
            &sandbox.tmp,
            &olean_paths_vec,
        );
        let lean_out = run_cmd_timeout(lean_cmd, timeout_ms, "lean (regalloc linked PCC)")?;
        if !lean_out.success || lean_out.exit_code != Some(0) {
            let combined = format!("{}\n{}", lean_out.stdout, lean_out.stderr);
            let code = if combined.contains("checkStoreWorldSafe")
                && !combined.contains("validateRALinked")
                && !combined.contains("ra_linked_validates")
            {
                "E_PCC_STORE_WORLD_SAFETY_FAILED"
            } else if combined.contains("ra_linked_validates")
                || combined.contains("validateRALinked")
                || combined.contains("Type mismatch")
                || combined.contains("is definitionally equal to")
            {
                "E_PCC_REGALLOC_BYTES_MISMATCH"
            } else {
                "E_PCC_REGALLOC_LEAN_FAILED"
            };
            return Err(PccElfError::new(
                code,
                format!(
                    "Lean 4.35 rejected linked register-allocated ELF `.text` for `{}` (exit {:?})",
                    parsed.fn_name(),
                    lean_out.exit_code
                ),
            )
            .with_lean_details(lean_out.elapsed_ms, Vec::new(), Some(combined)));
        }

        let mut ax_set: BTreeSet<String> = BTreeSet::new();
        for target in &rendered.print_axioms_targets {
            for a in parse_and_audit_theorem_axioms(&lean_out.stdout, target)? {
                ax_set.insert(a);
            }
        }
        let axioms: Vec<String> = ["propext", "Classical.choice", "Quot.sound"]
            .iter()
            .filter(|a| ax_set.contains(**a))
            .map(|a| (*a).to_string())
            .collect();

        let target_refs: Vec<&str> = rendered
            .print_axioms_targets
            .iter()
            .map(String::as_str)
            .collect();
        let independent_kernel_recheck = if independent_kernel {
            Some(run_regalloc_independent_kernel(
                &resolved_lean_bin,
                &olean_paths_vec,
                &rendered.mod_name,
                &target_refs,
                &sandbox,
                timeout_ms,
                trust,
            )?)
        } else {
            None
        };

        let raw_diag_trust = compute_regalloc_trust_model(
            independent_kernel_recheck.is_some(),
            semantics_pinned,
            trust,
            &lean_binary_sha256,
        );
        let diag_trust = if raw_diag_trust == RELEASE_TRUST_MODEL
            || raw_diag_trust == LEGACY_DUAL_KERNEL_TRUST_MODEL
        {
            "unpinned-dev".to_string()
        } else {
            raw_diag_trust
        };
        let diag = DevDiagnostic::new(
            diag_trust,
            "non-release custody or single-kernel run",
            "store_world_regalloc_linked",
            lean_binary_sha256.clone(),
        );

        write_out_lean_if_requested(out_lean.as_deref(), &rendered.lean_source)?;

        return Ok((
            VerifyStoreWorldRegallocPccReceipt {
                schema: PCC_REGALLOC_RECEIPT_SCHEMA.to_string(),
                status: "verified".to_string(),
                verified: true,
                verification_scope: REGALLOC_VERIFICATION_SCOPE_LINKED.to_string(),
                trust_model: diag.trust_model,
                fn_name: parsed.fn_name().to_string(),
                elf_symbol: sym_name,
                ssa_blake3: parsed.ssa_blake3().to_string(),
                alloc_map_blake3,
                caller_text_len: validated_plan.caller_text_len(),
                whole_linked_text_len: validated_plan.whole_linked_text_len(),
                elf_text_len: elf_text_bytes.len(),
                elf_text_blake3,
                raw_text_blake3,
                stmt_blake3: rendered.stmt_blake3,
                semantics_blake3,
                lean_module: rendered.mod_name,
                compact_num_slots: parsed.num_slots(),
                compact_ret_slot: parsed.ret_slot(),
                frame_bytes: validated_plan.frame_bytes(),
                static_stack_bound_bytes: validated_plan.static_stack_bound_bytes(),
                callee_count: validated_plan.callees().len(),
                callee_saved_pushed: linked_alloc_map.callee_saved_pushed,
                callee_store_blake3,
                lean_binary_sha256,
                lean_ms: lean_out.elapsed_ms,
                axioms,
                independent_kernel_recheck,
                release_receipt_blake3: None,
                release_receipt: None,
            },
            None,
        ));
    }

    // 5-LEAF (`call_count() == 0`): 100% untouched leaf `X86_64RegAllocSem` verification path.
    let alloc_map = parse_regalloc_alloc_map_data_only(&alloc_map_raw)?;
    let (plan, prog) = validate_and_build_consumer_plan_and_prog(&parsed, &alloc_map)?;

    let (semantics_blake3, sem_bytes) = read_and_hash_regalloc_semantics(&canonical_proof_dir)?;
    let semantics_pinned = semantics_blake3 == PINNED_REGALLOC_SEMANTICS_BLAKE3;
    if !semantics_pinned && !trust.allow_unpinned_semantics {
        return Err(PccElfError::new(
            "E_PCC_SEMANTICS_PIN_MISMATCH",
            format!(
                "X86_64RegAllocSem.lean semantics_blake3 ({semantics_blake3}) disagrees with compiled-in PINNED_REGALLOC_SEMANTICS_BLAKE3 ({PINNED_REGALLOC_SEMANTICS_BLAKE3}); pass --allow-unpinned-semantics only for unpinned-dev runs"
            ),
        ));
    }

    // 5A. RELEASE-ELIGIBLE LEAF PATH: single-input `ReleaseChecker::certify(BoundObligation)`!
    if let CustodyMode::PinnedRelease(pinned_tc) = &custody_mode {
        if independent_kernel && semantics_pinned {
            if !trust.expected_olean_blake3.is_empty() {
                let compiled_pin = ReleaseBasePin::for_approved_closure(
                    ApprovedSourceClosure::StoreWorldRegalloc,
                )
                .ok_or_else(|| {
                    PccElfError::new(
                        "E_RELEASE_BASE_UNAUTHENTICATED",
                        "missing compiled-in ReleaseBasePin for StoreWorldRegalloc",
                    )
                })?;
                compiled_pin.reject_conflicting_cli_pins(&trust.expected_olean_blake3)?;
            }

            let obligation = BoundObligation::for_store_world_regalloc(
                &parsed,
                &alloc_map,
                alloc_map_raw.as_bytes(),
                &elf_text_bytes,
                &canonical_proof_dir,
            )?;
            let rendered_lean = obligation.lean_source().to_string();
            let checker =
                ReleaseChecker::new(pinned_tc.clone(), timeout_ms, olean_dir.clone());
            let evidence = checker.certify(obligation)?;
            let release_receipt = ReleaseReceipt::from_evidence(&evidence);

            write_out_lean_if_requested(out_lean.as_deref(), &rendered_lean)?;

            let ind_report = RegallocIndependentKernelReport {
                nanoda_passed: true,
                nanoda_ms: evidence.nanoda_ms(),
                nanoda_declarations_checked: evidence.nanoda_declarations_checked(),
                nanoda_stack_size_bytes: evidence.nanoda_stack_size_bytes(),
                con_ron_passed: Some(evidence.con_ron_passed()),
                con_ron_ms: Some(evidence.con_ron_ms()),
                con_ron_declarations_checked: Some(evidence.con_ron_declarations_checked()),
                con_ron_sha256: Some(evidence.con_ron_sha256().to_string()),
                leanexport_ms: evidence.leanexport_ms(),
                exported_bytes: evidence.exported_bytes(),
                export_blake3: evidence.export_blake3_hex(),
                export_format_version: evidence.export_format_version().to_string(),
                axioms: evidence.axioms().to_vec(),
                leanexport_sha256: evidence.leanexport_sha256().to_string(),
                nanoda_sha256: evidence.nanoda_sha256().to_string(),
                leanchecker_paranoid_passed: true,
                leanchecker_paranoid_ms: evidence.leanchecker_paranoid_ms(),
                leanchecker_paranoid_sha256: evidence.leanchecker_paranoid_sha256().to_string(),
            };

            let receipt = VerifyStoreWorldRegallocPccReceipt {
                schema: PCC_REGALLOC_RECEIPT_SCHEMA.to_string(),
                status: "verified".to_string(),
                verified: true,
                verification_scope: REGALLOC_VERIFICATION_SCOPE_LEAF.to_string(),
                trust_model: release_receipt.trust_model().to_string(),
                fn_name: parsed.fn_name().to_string(),
                elf_symbol: sym_name,
                ssa_blake3: parsed.ssa_blake3().to_string(),
                alloc_map_blake3,
                caller_text_len: elf_text_bytes.len(),
                whole_linked_text_len: elf_text_bytes.len(),
                elf_text_len: elf_text_bytes.len(),
                elf_text_blake3,
                raw_text_blake3,
                stmt_blake3: evidence.stmt_blake3().to_string(),
                semantics_blake3,
                lean_module: evidence.lean_module().to_string(),
                compact_num_slots: prog.num_slots,
                compact_ret_slot: prog.ret_slot,
                frame_bytes: plan.frame_bytes,
                static_stack_bound_bytes: alloc_map.static_stack_bound_bytes,
                callee_count: 0,
                callee_saved_pushed: alloc_map.callee_saved_pushed,
                callee_store_blake3,
                lean_binary_sha256: evidence.lean_binary_sha256().to_string(),
                lean_ms: evidence.lean_ms(),
                axioms: evidence.axioms().to_vec(),
                independent_kernel_recheck: Some(ind_report),
                release_receipt_blake3: Some(release_receipt.receipt_blake3().to_string()),
                release_receipt: Some(release_receipt.clone()),
            };
            return Ok((receipt, Some(release_receipt)));
        }
    }

    // 5B. NON-RELEASE / DIAGNOSTIC LEAF PATH (`lean4.35-only` or `unpinned-dev`):
    //     Produces `DevDiagnostic` ONLY — NEVER `ReleaseEvidence` or `RELEASE_TRUST_MODEL`.
    let (resolved_lean_bin, lean_binary_sha256) = match &custody_mode {
        CustodyMode::PinnedRelease(tc) => (
            tc.lean_bin().to_path_buf(),
            tc.lean_binary_sha256().to_string(),
        ),
        CustodyMode::DevUnpinned {
            reason: _,
            lean_bin: dev_bin,
            lean_binary_sha256: dev_sha,
        } => (dev_bin.clone(), dev_sha.clone()),
    };

    let mod_id_hash = blake3_domain(
        "noble-pcc-regalloc-mod/v1",
        format!(
            "{}:{}:{}:{}",
            parsed.fn_name(),
            parsed.ssa_blake3(),
            raw_text_blake3,
            alloc_map_blake3
        )
        .as_bytes(),
    );
    let mod_name = format!("NoblePccRegAlloc_{}", &mod_id_hash[..16]);
    let lean_src =
        render_regalloc_pcc_lean_module(&mod_name, parsed.fn_name(), &plan, &prog, &elf_text_bytes);
    let stmt_blake3 = blake3_domain(PCC_REGALLOC_STMT_DOMAIN, lean_src.as_bytes());

    let sandbox = RegallocSandbox::create()?;
    prepare_staged_regalloc_base_olean(
        &sem_bytes,
        &resolved_lean_bin,
        olean_dir.as_deref(),
        &sandbox,
        timeout_ms,
        trust,
    )?;

    let mod_lean_path = sandbox.cwd.join(format!("{mod_name}.lean"));
    let mod_olean_path = sandbox.out_olean.join(format!("{mod_name}.olean"));
    fs::write(&mod_lean_path, lean_src.as_bytes()).map_err(|e| {
        PccElfError::new(
            "E_PCC_TEMP_IO",
            format!("failed staging consumer Lean module: {e}"),
        )
    })?;

    let olean_paths = build_regalloc_lean_paths(&sandbox.out_olean, &sandbox.staged_base);
    let mut lean_cmd = Command::new(&resolved_lean_bin);
    lean_cmd.arg("-o").arg(&mod_olean_path).arg(&mod_lean_path);
    apply_scrubbed_lean_env_with_paths(
        &mut lean_cmd,
        &resolved_lean_bin,
        &sandbox.cwd,
        &sandbox.home,
        &sandbox.tmp,
        &olean_paths,
    );
    let lean_out = run_cmd_timeout(lean_cmd, timeout_ms, "lean (regalloc PCC)")?;
    if !lean_out.success || lean_out.exit_code != Some(0) {
        let combined = format!("{}\n{}", lean_out.stdout, lean_out.stderr);
        let code = if combined.contains("regalloc_elf_validates")
            || combined.contains("Type mismatch")
            || combined.contains("is definitionally equal to")
        {
            "E_PCC_REGALLOC_BYTES_MISMATCH"
        } else {
            "E_PCC_REGALLOC_LEAN_FAILED"
        };
        return Err(PccElfError::new(
            code,
            format!(
                "Lean 4.35 rejected register-allocated ELF `.text` for `{}` (exit {:?})",
                parsed.fn_name(),
                lean_out.exit_code
            ),
        )
        .with_lean_details(lean_out.elapsed_ms, Vec::new(), Some(combined)));
    }

    let thm_val = format!("{mod_name}.regalloc_elf_validates");
    let thm_snd = format!("{mod_name}.regalloc_elf_sound");
    let ax_val = parse_and_audit_theorem_axioms(&lean_out.stdout, &thm_val)?;
    let ax_snd = parse_and_audit_theorem_axioms(&lean_out.stdout, &thm_snd)?;
    let mut ax_set: BTreeSet<String> = BTreeSet::new();
    for a in ax_val.into_iter().chain(ax_snd) {
        ax_set.insert(a);
    }
    let axioms: Vec<String> = ["propext", "Classical.choice", "Quot.sound"]
        .iter()
        .filter(|a| ax_set.contains(**a))
        .map(|a| (*a).to_string())
        .collect();

    let independent_kernel_recheck = if independent_kernel {
        Some(run_regalloc_independent_kernel(
            &resolved_lean_bin,
            &olean_paths,
            &mod_name,
            &[thm_val.as_str(), thm_snd.as_str()],
            &sandbox,
            timeout_ms,
            trust,
        )?)
    } else {
        None
    };

    let raw_diag_trust = compute_regalloc_trust_model(
        independent_kernel_recheck.is_some(),
        semantics_pinned,
        trust,
        &lean_binary_sha256,
    );
    let diag_trust = if raw_diag_trust == RELEASE_TRUST_MODEL
        || raw_diag_trust == LEGACY_DUAL_KERNEL_TRUST_MODEL
    {
        "unpinned-dev".to_string()
    } else {
        raw_diag_trust
    };
    let diag = DevDiagnostic::new(
        diag_trust,
        "non-release custody or single-kernel run",
        "store_world_regalloc",
        lean_binary_sha256.clone(),
    );

    write_out_lean_if_requested(out_lean.as_deref(), &lean_src)?;

    Ok((
        VerifyStoreWorldRegallocPccReceipt {
            schema: PCC_REGALLOC_RECEIPT_SCHEMA.to_string(),
            status: "verified".to_string(),
            verified: true,
            verification_scope: REGALLOC_VERIFICATION_SCOPE_LEAF.to_string(),
            trust_model: diag.trust_model,
            fn_name: parsed.fn_name().to_string(),
            elf_symbol: sym_name,
            ssa_blake3: parsed.ssa_blake3().to_string(),
            alloc_map_blake3,
            caller_text_len: elf_text_bytes.len(),
            whole_linked_text_len: elf_text_bytes.len(),
            elf_text_len: elf_text_bytes.len(),
            elf_text_blake3,
            raw_text_blake3,
            stmt_blake3,
            semantics_blake3,
            lean_module: mod_name,
            compact_num_slots: prog.num_slots,
            compact_ret_slot: prog.ret_slot,
            frame_bytes: plan.frame_bytes,
            static_stack_bound_bytes: alloc_map.static_stack_bound_bytes,
            callee_count: 0,
            callee_saved_pushed: alloc_map.callee_saved_pushed,
            callee_store_blake3,
            lean_binary_sha256,
            lean_ms: lean_out.elapsed_ms,
            axioms,
            independent_kernel_recheck,
            release_receipt_blake3: None,
            release_receipt: None,
        },
        None,
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pcc_elf::PINNED_LEAN_435_BINARY_SHA256;
    use noble_ssa::nssa_store_world_ir::parse_store_world_ssa;

    #[test]
    fn regalloc_semantics_blake3_matches_compiled_pin() {
        let proof_dir = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../verification/gpu-lower/proofs");
        let (actual, _) =
            read_and_hash_regalloc_semantics(&proof_dir).expect("read X86_64RegAllocSem.lean");
        assert_eq!(
            actual, PINNED_REGALLOC_SEMANTICS_BLAKE3,
            "update PINNED_REGALLOC_SEMANTICS_BLAKE3 to `{actual}`"
        );
    }

    #[test]
    fn regalloc_alloc_map_rejects_unknown_fields_and_duplicate_keys() {
        let bad_unknown = r#"{
            "schema": "noble-regalloc-map/v1",
            "fn_name": "f",
            "ssa_blake3": "0000000000000000000000000000000000000000000000000000000000000000",
            "num_slots": 4,
            "ret_slot": 0,
            "slot_locations": [],
            "callee_saved_pushed": [],
            "frame_bytes": 0,
            "static_stack_bound_bytes": 0,
            "reg_pool": [],
            "regs_allocated": 0,
            "spilled_slots": 0,
            "spill_frame_slots": 0,
            "const_folded_slots": 0,
            "fused_cond_slots": 0,
            "dead_slots": 0,
            "tactic": "by sorry"
        }"#;
        let err = parse_regalloc_alloc_map_data_only(bad_unknown)
            .expect_err("unknown field / tactic smuggling must fail closed");
        assert_eq!(err.code, "E_PCC_REGALLOC_ALLOC_MAP_INVALID");

        let bad_dup = r#"{
            "schema": "noble-regalloc-map/v1",
            "schema": "noble-regalloc-map/v1"
        }"#;
        let err_dup = parse_regalloc_alloc_map_data_only(bad_dup)
            .expect_err("duplicate JSON keys must fail closed");
        assert_eq!(err_dup.code, "E_PCC_REGALLOC_ALLOC_MAP_INVALID");
    }

    #[test]
    fn regalloc_alloc_map_rejects_color_collision_and_missing_callee_save() {
        let ssa_src = r#"
fn cap_attenuate_test(%rights: i64, %mask: i64, %a2: i64, %a3: i64) -> i64 {
  %c1f = const 31
  %m = i64.and %mask, %c1f
  %r = i64.and %rights, %m
  %mix = i64.xor %a2, %a3
  %c0 = const 0
  %z = i64.and %mix, %c0
  %out = i64.or %r, %z
  ret %out
}
"#;
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let parsed = parse_store_world_ssa(ssa_src, &reg).expect("parse ssa");
        let n = parsed.num_slots();

        // Missing callee-saved `rbx` from `callee_saved_pushed`
        let mut slots = Vec::new();
        let regs = ["r8", "r9", "r10", "r11", "rbx", "r12", "r13", "r14", "r15"];
        let mut r_idx = 0usize;
        let mut reg_cnt = 0usize;
        let mut const_cnt = 0usize;
        for s in 0..n {
            if s == 4 {
                slots.push(RegallocAllocSlotEntry {
                    slot: s,
                    location: RegallocAllocSlotLoc::Const { value: 31 },
                });
                const_cnt += 1;
            } else if s == 8 {
                slots.push(RegallocAllocSlotEntry {
                    slot: s,
                    location: RegallocAllocSlotLoc::Const { value: 0 },
                });
                const_cnt += 1;
            } else {
                slots.push(RegallocAllocSlotEntry {
                    slot: s,
                    location: RegallocAllocSlotLoc::Reg {
                        reg: regs[r_idx].to_string(),
                    },
                });
                r_idx += 1;
                reg_cnt += 1;
            }
        }
        let bad_missing_cs = RegallocAllocMapInput {
            schema: REGALLOC_ALLOC_MAP_SCHEMA.to_string(),
            fn_name: parsed.fn_name().to_string(),
            ssa_blake3: parsed.ssa_blake3().to_string(),
            num_slots: n,
            ret_slot: parsed.ret_slot(),
            slot_locations: slots.clone(),
            callee_saved_pushed: vec![], // missing rbx, r12, ...
            frame_bytes: 0,
            static_stack_bound_bytes: 0,
            reg_pool: ALLOCATABLE_REG_NAMES
                .iter()
                .map(|s| (*s).to_string())
                .collect(),
            regs_allocated: reg_cnt,
            spilled_slots: 0,
            spill_frame_slots: 0,
            const_folded_slots: const_cnt,
            fused_cond_slots: 0,
            dead_slots: 0,
        };
        let err = validate_and_build_consumer_plan_and_prog(&parsed, &bad_missing_cs)
            .expect_err("missing callee-saved register must fail closed");
        assert_eq!(err.code, "E_PCC_REGALLOC_ALLOC_MAP_INVALID");

        // Color collision: slot 1 also assigned `r8`
        let mut collided = bad_missing_cs;
        collided.callee_saved_pushed = vec![
            "rbx".to_string(),
            "r12".to_string(),
            "r13".to_string(),
            "r14".to_string(),
            "r15".to_string(),
        ];
        collided.static_stack_bound_bytes = 40;
        collided.slot_locations[1].location = RegallocAllocSlotLoc::Reg {
            reg: "r8".to_string(),
        };
        let err_col = validate_and_build_consumer_plan_and_prog(&parsed, &collided)
            .expect_err("register-color collision must fail closed");
        assert_eq!(err_col.code, "E_PCC_REGALLOC_ALLOC_MAP_INVALID");
    }

    #[test]
    fn regalloc_rogue_olean_in_olean_dir_fails_closed_and_never_enters_lean_path() {
        let sandbox = RegallocSandbox::create().expect("create sandbox");
        let caller_olean_dir = sandbox.root.join("caller_untrusted_oleans");
        fs::create_dir_all(&caller_olean_dir).expect("mkdir caller_olean_dir");
        fs::write(
            caller_olean_dir.join("X86_64RegAllocSem.olean"),
            b"ROGUE_STALE_OLEAN_PAYLOAD",
        )
        .expect("write rogue olean");
        fs::write(
            caller_olean_dir.join("RogueShadow.olean"),
            b"ROGUE_SHADOW_PAYLOAD",
        )
        .expect("write rogue shadow");

        // (a) Unauthenticated cached `.olean` without pin MUST fail closed!
        let err_unpinned = prepare_staged_regalloc_base_olean(
            b"-- sem",
            Path::new("/nonexistent/lean"),
            Some(&caller_olean_dir),
            &sandbox,
            10_000,
            &LeanTrustOptions::default(),
        )
        .expect_err("unauthenticated X86_64RegAllocSem.olean must fail closed");
        assert_eq!(err_unpinned.code, "E_RELEASE_BASE_UNAUTHENTICATED");

        // (b) Wrong pin MUST fail closed (using a fresh sandbox so staging dir is empty)!
        let sandbox_b = RegallocSandbox::create().expect("sandbox_b");
        let mut wrong_pin_trust = LeanTrustOptions::default();
        wrong_pin_trust
            .expected_olean_blake3
            .insert("X86_64RegAllocSem".to_string(), "0".repeat(64));
        let err_wrong_pin = prepare_staged_regalloc_base_olean(
            b"-- sem",
            Path::new("/nonexistent/lean"),
            Some(&caller_olean_dir),
            &sandbox_b,
            10_000,
            &wrong_pin_trust,
        )
        .expect_err("mismatched X86_64RegAllocSem.olean pin must fail closed");
        assert_eq!(err_wrong_pin.code, "E_RELEASE_BASE_TAMPERED");

        // (c) `LEAN_PATH` strictly contains `[out_olean, staged_base]` and NEVER raw `caller_olean_dir`.
        let paths = build_regalloc_lean_paths(&sandbox.out_olean, &sandbox.staged_base);
        assert_eq!(paths[0], sandbox.out_olean.as_path());
        assert_eq!(paths[1], sandbox.staged_base.as_path());
        assert_ne!(paths[0], caller_olean_dir.as_path());
        assert_ne!(paths[1], caller_olean_dir.as_path());
        assert!(!sandbox.staged_base.join("RogueShadow.olean").exists());
    }

    #[test]
    fn regalloc_trust_model_downgrades_on_any_override_or_unpinned_flag() {
        let pinned_sha = PINNED_LEAN_435_BINARY_SHA256;
        assert_eq!(
            compute_regalloc_trust_model(true, true, &LeanTrustOptions::default(), pinned_sha),
            RELEASE_TRUST_MODEL
        );
        let with_lean_override = LeanTrustOptions {
            expected_lean_sha256: Some(pinned_sha.to_string()),
            ..LeanTrustOptions::default()
        };
        assert_eq!(
            compute_regalloc_trust_model(true, true, &with_lean_override, pinned_sha),
            "unpinned-dev"
        );
        let with_lib_override = LeanTrustOptions {
            expected_libleanshared_sha256: Some("0".repeat(64)),
            ..LeanTrustOptions::default()
        };
        assert_eq!(
            compute_regalloc_trust_model(true, true, &with_lib_override, pinned_sha),
            "unpinned-dev"
        );
    }

    #[test]
    fn regalloc_linked_semantics_and_closure_pins_match_disk() {
        use crate::release::custody::{
            SourceSnapshot, PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD_REGALLOC_LINKED,
        };

        let proof_dir = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../verification/gpu-lower/proofs");
        let (actual_sem, _) = read_and_hash_regalloc_linked_semantics(&proof_dir)
            .expect("read 12-module X86_64RegAllocLinkedSem closure");
        assert_eq!(
            actual_sem, PINNED_REGALLOC_LINKED_SEMANTICS_BLAKE3,
            "PINNED_REGALLOC_LINKED_SEMANTICS_BLAKE3 mismatch: got `{actual_sem}`"
        );

        let sandbox = RegallocSandbox::create().expect("sandbox");
        let snap = SourceSnapshot::materialize_approved_closure(
            &sandbox.root.join("snap_linked"),
            ApprovedSourceClosure::StoreWorldRegallocLinked,
            &proof_dir,
        )
        .expect("materialize StoreWorldRegallocLinked source closure");
        assert_eq!(
            snap.source_closure_blake3_hex(),
            PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD_REGALLOC_LINKED
        );
    }

    /// Build a minimal loader-valid `ET_DYN` ELF64 `.so` defining dynamic symbol `sym_name`
    /// pointing at exact `text_bytes` (for testing exact trailing/tampered ELF byte checks).
    fn build_test_dynamic_symbol_elf(sym_name: &str, text_bytes: &[u8]) -> Vec<u8> {
        let text_vaddr: u64 = 0x1000;
        let text_off: usize = 0x1000;

        let mut dynstr = vec![0u8];
        let sym_name_off = dynstr.len() as u32;
        dynstr.extend_from_slice(sym_name.as_bytes());
        dynstr.push(0);

        let mut dynsym = vec![0u8; 48];
        dynsym[24..28].copy_from_slice(&sym_name_off.to_le_bytes());
        dynsym[28] = (1 << 4) | 2; // STB_GLOBAL | STT_FUNC
        dynsym[29] = 0;
        dynsym[30..32].copy_from_slice(&3u16.to_le_bytes()); // section 3 = .text
        dynsym[32..40].copy_from_slice(&text_vaddr.to_le_bytes());
        dynsym[40..48].copy_from_slice(&(text_bytes.len() as u64).to_le_bytes());

        let dynsym_off: usize = 0x200;
        let hash_off: usize = 0x240;
        let dynstr_off: usize = 0x280;
        let dynamic_off: usize = 0x300;
        let mut sysv_hash = Vec::with_capacity(20);
        for word in [1u32, 2u32, 1u32, 0u32, 0u32] {
            sysv_hash.extend_from_slice(&word.to_le_bytes());
        }
        let mut dyn_bytes = Vec::new();
        for (tag, val) in [
            (4u64, hash_off as u64),
            (6u64, dynsym_off as u64),
            (5u64, dynstr_off as u64),
            (10u64, dynstr.len() as u64),
            (11u64, 24u64),
            (0u64, 0u64),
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
        let mut elf = vec![0u8; shoff + num_shdrs * 64];

        elf[0..4].copy_from_slice(b"\x7fELF");
        elf[4] = 2; // ELFCLASS64
        elf[5] = 1; // ELFDATA2LSB
        elf[6] = 1; // EV_CURRENT
        elf[16..18].copy_from_slice(&3u16.to_le_bytes()); // ET_DYN
        elf[18..20].copy_from_slice(&62u16.to_le_bytes()); // EM_X86_64
        elf[20..24].copy_from_slice(&1u32.to_le_bytes());
        elf[32..40].copy_from_slice(&64u64.to_le_bytes()); // e_phoff
        elf[40..48].copy_from_slice(&(shoff as u64).to_le_bytes());
        elf[52..54].copy_from_slice(&64u16.to_le_bytes());
        elf[54..56].copy_from_slice(&56u16.to_le_bytes());
        elf[56..58].copy_from_slice(&4u16.to_le_bytes());
        elf[58..60].copy_from_slice(&64u16.to_le_bytes());
        elf[60..62].copy_from_slice(&(num_shdrs as u16).to_le_bytes());
        elf[62..64].copy_from_slice(&5u16.to_le_bytes());

        let phdrs = [
            (1u32, 4u32, 0u64, 0u64, 0x400u64, 0x400u64, 0x1000u64),
            (
                1u32,
                5u32, // PF_R | PF_X
                text_off as u64,
                text_vaddr,
                text_bytes.len() as u64,
                text_bytes.len() as u64,
                0x1000u64,
            ),
            (
                2u32,
                4u32,
                dynamic_off as u64,
                dynamic_off as u64,
                dyn_bytes.len() as u64,
                dyn_bytes.len() as u64,
                8u64,
            ),
            (0x6474e551u32, 6u32, 0u64, 0u64, 0u64, 0u64, 0x10u64),
        ];
        for (i, (pt, pf, off, va, fsz, msz, align)) in phdrs.into_iter().enumerate() {
            let b = 64 + i * 56;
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
            11,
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
            3,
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
            1,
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
            6,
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
            3,
            0,
            0,
            shstrtab_off as u64,
            shstrtab.len() as u64,
            0,
            0,
            1,
            0,
        );
        elf
    }

    fn shared_regalloc_linked_base_olean_dir() -> PathBuf {
        use crate::pcc_elf::DEFAULT_LEAN_BIN;
        use crate::release::custody::{AdmittedBaseClosure, SourceSnapshot};
        use std::sync::OnceLock;

        static SHARED_DIR: OnceLock<PathBuf> = OnceLock::new();
        SHARED_DIR
            .get_or_init(|| {
                let proof_dir = Path::new(env!("CARGO_MANIFEST_DIR"))
                    .join("../../verification/gpu-lower/proofs");
                if let Ok(env_dir) = std::env::var("NOBLE_TEST_REGALLOC_LINKED_OLEAN_DIR") {
                    let p = PathBuf::from(env_dir);
                    if REGALLOC_LINKED_LEAN_MODULES
                        .iter()
                        .all(|m| p.join(format!("{m}.olean")).exists())
                    {
                        return p;
                    }
                }
                let root = std::env::temp_dir().join(format!(
                    "noble-pcc-regalloc-linked-shared-base-{}",
                    std::process::id()
                ));
                let _ = fs::remove_dir_all(&root);
                fs::create_dir_all(&root).expect("mkdir shared base root");
                let tc = PinnedToolchain::verify(
                    Path::new(DEFAULT_LEAN_BIN),
                    &LeanTrustOptions::default(),
                )
                .expect("pinned Lean 4.35 triple-kernel toolchain must verify");
                let snap = SourceSnapshot::materialize_approved_closure(
                    &root.join("snap"),
                    ApprovedSourceClosure::StoreWorldRegallocLinked,
                    &proof_dir,
                )
                .expect("materialize StoreWorldRegallocLinked closure");
                let built = AdmittedBaseClosure::compile_from_snapshot(
                    &tc,
                    &snap,
                    &root.join("work"),
                    &root.join("staged"),
                    ApprovedSourceClosure::StoreWorldRegallocLinked.ordered_modules(),
                    360_000,
                )
                .expect("cold-build 12-module X86_64RegAllocLinkedSem closure");
                let out_dir = root.join("oleans");
                fs::create_dir_all(&out_dir).expect("mkdir shared oleans");
                for m in ApprovedSourceClosure::StoreWorldRegallocLinked.ordered_modules() {
                    fs::copy(
                        built.staged_base_dir().join(format!("{m}.olean")),
                        out_dir.join(format!("{m}.olean")),
                    )
                    .expect("copy built olean");
                }
                out_dir
            })
            .clone()
    }

    fn resolve_untrusted_noble_lower_bin_for_test() -> PathBuf {
        use std::sync::OnceLock;

        static LOWER_BIN: OnceLock<PathBuf> = OnceLock::new();
        LOWER_BIN
            .get_or_init(|| {
                if let Ok(env_bin) = std::env::var("NOBLE_LOWER_BIN") {
                    let p = PathBuf::from(env_bin);
                    if p.is_file() {
                        return p;
                    }
                }
                // Check sibling target profile directory first (fast path when built).
                if let Ok(exe) = std::env::current_exe() {
                    if let Some(profile_dir) = exe.parent().and_then(Path::parent) {
                        let candidate = profile_dir.join("noble-lower");
                        if candidate.is_file() {
                            return candidate;
                        }
                    }
                }
                // Build into a separate temp target-dir so outer `cargo test` NEVER deadlocks on `target/.cargo-lock`!
                let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
                let separate_target = std::env::temp_dir().join(format!(
                    "noble-pcc-test-untrusted-lower-target-{}",
                    std::process::id()
                ));
                let cargo_bin = std::env::var("CARGO").unwrap_or_else(|_| "cargo".to_string());
                let status = Command::new(&cargo_bin)
                    .current_dir(&repo_root)
                    .args([
                        "build",
                        "--locked",
                        "--package",
                        "noble-lower",
                        "--bin",
                        "noble-lower",
                        "--target-dir",
                    ])
                    .arg(&separate_target)
                    .status()
                    .expect("spawn cargo build --bin noble-lower");
                assert!(
                    status.success(),
                    "failed building untrusted noble-lower test fixture binary"
                );
                let built = separate_target.join("debug").join("noble-lower");
                assert!(built.is_file(), "missing built noble-lower at {}", built.display());
                built
            })
            .clone()
    }

    fn compile_and_certify_sw_child_into_store(
        lower_bin: &Path,
        ssa_path: &Path,
        work_dir: &Path,
        label: &str,
        store_dir: &Path,
        prior_dest_pin: &str,
        base_olean_dir: &Path,
    ) -> (String, String) {
        use crate::pcc_elf::DEFAULT_LEAN_BIN;
        use crate::pcc_store_world::{
            run_verify_store_world_pcc_with_registration, StoreWorldVerifySpec,
            VerifyStoreWorldPccArgs,
        };

        let elf_path = work_dir.join(format!("{label}.so"));
        let witness_path = work_dir.join(format!("{label}.witness.json"));
        let out = Command::new(lower_bin)
            .args(["compile-store-world", "--ssa"])
            .arg(ssa_path)
            .arg("--out-elf")
            .arg(&elf_path)
            .arg("--out-witness")
            .arg(&witness_path)
            .output()
            .expect("spawn noble-lower compile-store-world");
        assert!(
            out.status.success(),
            "noble-lower compile-store-world failed for {label}: stdout={} stderr={}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );

        let proof_dir = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../verification/gpu-lower/proofs");
        let (receipt, reg_opt) =
            run_verify_store_world_pcc_with_registration(&VerifyStoreWorldPccArgs {
                spec: StoreWorldVerifySpec::SsaFile(ssa_path.to_path_buf()),
                elf_path,
                witness_path,
                elf_symbol: None,
                vaddr: None,
                proof_dir,
                lean_bin: PathBuf::from(DEFAULT_LEAN_BIN),
                olean_dir: Some(base_olean_dir.to_path_buf()),
                certified_base_cache: None,
                callee_store: None,
                expected_callee_store_blake3: None,
                require_pinned_store: false,
                allow_unpinned_callee_store: false,
                register_store: Some(store_dir.to_path_buf()),
                expected_dest_store_blake3: Some(prior_dest_pin.to_string()),
                write_builtin_manifest: None,
                expected_builtin_sw_manifest_blake3: None,
                independent_kernel: true,
                timeout_ms: 300_000,
                trust: LeanTrustOptions::default(),
            })
            .expect("triple-kernel certify & register StoreWorld child");
        assert!(receipt.verified);
        assert_eq!(receipt.trust_model, RELEASE_TRUST_MODEL);
        let reg = reg_opt.expect("registration receipt");
        (reg.raw_text_blake3, reg.store_index_blake3)
    }

    fn revalidate_linked_release_receipt(
        receipt: &VerifyStoreWorldRegallocPccReceipt,
        release_receipt: &ReleaseReceipt,
        ssa_blake3: &str,
        alloc_map_blake3: &str,
        elf_text_bytes: &[u8],
        callee_count: usize,
    ) {
        use crate::release::check::{decode_hex_32, Subject};
        use crate::release::custody::PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD_REGALLOC_LINKED;
        use crate::release::receipt::{ReleasePolicy, UntrustedReceipt, RELEASE_RECEIPT_SCHEMA};

        assert_eq!(release_receipt.schema(), RELEASE_RECEIPT_SCHEMA);
        assert_eq!(release_receipt.subject_kind(), "store_world_regalloc_linked");
        assert_eq!(release_receipt.trust_model(), RELEASE_TRUST_MODEL);
        assert!(release_receipt.con_ron_declarations_checked() > 0);

        let expected_artifact = *blake3::hash(elf_text_bytes).as_bytes();
        let subject = Subject::StoreWorldRegallocLinked {
            fn_name: receipt.fn_name.clone(),
            ssa_blake3: decode_hex_32(ssa_blake3, "ssa_blake3").expect("ssa hex"),
            alloc_map_blake3: decode_hex_32(alloc_map_blake3, "alloc_map_blake3")
                .expect("alloc_map hex"),
            elf_text_blake3: expected_artifact,
            stmt_blake3: decode_hex_32(&receipt.stmt_blake3, "stmt_blake3").expect("stmt hex"),
            callee_count,
        };
        let closure_b3 = decode_hex_32(
            PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD_REGALLOC_LINKED,
            "source_closure",
        )
        .expect("closure hex");
        let expected_claim_id = subject.claim_id(&closure_b3);

        let json = serde_json::to_string_pretty(release_receipt).expect("serialize ReleaseReceipt");
        let untrusted: UntrustedReceipt =
            serde_json::from_str(&json).expect("deserialize UntrustedReceipt");
        let validated = untrusted
            .revalidate_against(&ReleasePolicy::pinned_435(), expected_artifact, expected_claim_id)
            .expect("ReleaseReceipt v2 revalidation MUST PASS against ReleasePolicy::pinned_435()");
        assert_eq!(validated.subject_kind(), "store_world_regalloc_linked");
        assert_eq!(validated.trust_model(), RELEASE_TRUST_MODEL);
        assert_eq!(validated.receipt_blake3(), release_receipt.receipt_blake3());

        // Also assert the outer `VerifyStoreWorldRegallocPccReceipt` carries and serializes the exact v2 `release_receipt`!
        assert_eq!(
            receipt.release_receipt.as_ref(),
            Some(release_receipt),
            "VerifyStoreWorldRegallocPccReceipt must expose live ReleaseReceipt on release certification"
        );
        let outer_json = serde_json::to_string_pretty(receipt).expect("serialize outer receipt");
        let outer_val: serde_json::Value =
            serde_json::from_str(&outer_json).expect("parse outer receipt JSON");
        let embedded_untrusted: UntrustedReceipt = serde_json::from_value(
            outer_val
                .get("release_receipt")
                .cloned()
                .expect("serialized VerifyStoreWorldRegallocPccReceipt MUST include release_receipt"),
        )
        .expect("deserialize embedded release_receipt as UntrustedReceipt");
        let embedded_validated = embedded_untrusted
            .revalidate_against(&ReleasePolicy::pinned_435(), expected_artifact, expected_claim_id)
            .expect("embedded serialized release_receipt MUST revalidate against ReleasePolicy::pinned_435()");
        assert_eq!(
            embedded_validated.receipt_blake3(),
            release_receipt.receipt_blake3()
        );
    }

    fn resolve_noble_pcc_bin_for_test() -> PathBuf {
        use std::sync::OnceLock;

        static PCC_BIN: OnceLock<PathBuf> = OnceLock::new();
        PCC_BIN
            .get_or_init(|| {
                if let Ok(env_bin) = std::env::var("NOBLE_PCC_BIN") {
                    let p = PathBuf::from(env_bin);
                    if p.is_file() {
                        return p;
                    }
                }
                // Build into a separate temp target-dir so outer `cargo test` NEVER deadlocks on
                // `target/.cargo-lock` AND always compiles the current workspace source!
                let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
                let separate_target = std::env::temp_dir().join(format!(
                    "noble-pcc-test-self-bin-target-{}",
                    std::process::id()
                ));
                let cargo_bin = std::env::var("CARGO").unwrap_or_else(|_| "cargo".to_string());
                let status = Command::new(&cargo_bin)
                    .current_dir(&repo_root)
                    .args([
                        "build",
                        "--locked",
                        "--package",
                        "noble-pcc",
                        "--bin",
                        "noble-pcc",
                        "--target-dir",
                    ])
                    .arg(&separate_target)
                    .status()
                    .expect("spawn cargo build --bin noble-pcc");
                assert!(
                    status.success(),
                    "failed building noble-pcc CLI binary for serialized JSON revalidation test"
                );
                let built = separate_target.join("debug").join("noble-pcc");
                assert!(built.is_file(), "missing built noble-pcc at {}", built.display());
                built
            })
            .clone()
    }

    #[test]
    fn regalloc_receipt_omits_release_receipt_when_none() {
        let dev_receipt = VerifyStoreWorldRegallocPccReceipt {
            schema: PCC_REGALLOC_RECEIPT_SCHEMA.to_string(),
            status: "verified".to_string(),
            verified: true,
            verification_scope: REGALLOC_VERIFICATION_SCOPE_LINKED.to_string(),
            trust_model: "lean4.35-only".to_string(),
            fn_name: "demo".to_string(),
            elf_symbol: "demo".to_string(),
            ssa_blake3: "0".repeat(64),
            alloc_map_blake3: "1".repeat(64),
            caller_text_len: 16,
            whole_linked_text_len: 16,
            elf_text_len: 16,
            elf_text_blake3: "2".repeat(64),
            raw_text_blake3: "3".repeat(64),
            stmt_blake3: "4".repeat(64),
            semantics_blake3: "5".repeat(64),
            lean_module: "NoblePccRegAllocLinked_0000000000000000".to_string(),
            compact_num_slots: 4,
            compact_ret_slot: 0,
            frame_bytes: 0,
            static_stack_bound_bytes: 8,
            callee_count: 0,
            callee_saved_pushed: Vec::new(),
            callee_store_blake3: None,
            lean_binary_sha256: "6".repeat(64),
            lean_ms: 1,
            axioms: Vec::new(),
            independent_kernel_recheck: None,
            release_receipt_blake3: None,
            release_receipt: None,
        };
        let json = serde_json::to_string_pretty(&dev_receipt).expect("serialize dev receipt");
        let val: serde_json::Value = serde_json::from_str(&json).expect("parse dev receipt JSON");
        assert!(
            val.get("release_receipt").is_none(),
            "non-release VerifyStoreWorldRegallocPccReceipt MUST omit release_receipt"
        );
        assert!(val.get("release_receipt_blake3").is_none());
    }

    #[test]
    fn regalloc_sw_import_id_derivation_is_deterministic_alpha_invariant_and_domain_separated() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let src_a = include_str!("../../../kernels/nssa2/kv_slot_commit.nssa");
        let src_b = src_a
            .replace("fn kv_slot_commit", "fn kv_slot_commit_alpha_renamed")
            .replace("%slot", "%buf_s")
            .replace("%delta", "%inc_d");
        let prog_a = parse_store_world_ssa(src_a, &reg).expect("parse a");
        let prog_b = parse_store_world_ssa(&src_b, &reg).expect("parse b");

        let (id_a, contract_a, effects_a) =
            derive_canonical_sw_import_id_for_program(&prog_a).expect("derive a");
        let (id_b, _, _) = derive_canonical_sw_import_id_for_program(&prog_b).expect("derive b");
        assert_eq!(
            id_a, id_b,
            "canonical SwImportId MUST be alpha-invariant to function and variable renaming"
        );
        assert_ne!(
            id_a.to_hex(),
            prog_a.ssa_blake3(),
            "SwImportId MUST be domain-separated from v1 ssa_blake3"
        );

        let mut catalog = ExactImportCatalog::new();
        catalog
            .register("kv_slot_commit", &prog_a, contract_a, effects_a)
            .expect("register");
        let fake_raw = Blake3Hex::parse(&"ab".repeat(32)).expect("hex");
        catalog.record_legacy_wrong_domain_hash(fake_raw.clone(), "raw_text_blake3");
        assert!(catalog.resolve_selector(&id_a.to_hex()).is_ok());
        let err_wrong_domain = catalog
            .resolve_selector(fake_raw.as_str())
            .expect_err("raw_text_blake3 MUST be rejected in SwImportId domain");
        assert!(
            err_wrong_domain.to_string().contains("forbidden domain"),
            "unexpected error: {err_wrong_domain}"
        );
    }

    #[test]
    fn step2_permit_aware_sw_import_role_policy_derivation_and_os_roles_integration() {
        use noble_ssa::nssa_store_world_ir::CodeBodySubrange;
        use noble_ssa::os_roles::{
            check_os_node, ArenaSubregion, ArenaSubregionKind, CheckedNodeRoleKind,
            EventDispatchSpec, MailboxWordInvariant, NodeRole, ParamRole, PermitKind,
            ProfileNodeRule, ProtectedRegionSpec, SuccessPredicate, E_OS_FORGED_PERMIT,
            E_OS_PERMIT_REQUEST_MISMATCH,
        };
        use noble_ssa::pcc_ssa::bytes_to_hex;

        let reg = CalleeRegistry::with_builtin_proved_kernels();

        let cap_spec = ProtectedRegionSpec {
            region_id: "cap_arena".to_string(),
            authority_id: "cap_arena_authority".to_string(),
            byte_len: 2048,
            writable: true,
        };
        let nvme_spec = ProtectedRegionSpec {
            region_id: "nvme_state".to_string(),
            authority_id: "nvme_queue_authority".to_string(),
            byte_len: 4096,
            writable: true,
        };

        // 1. Authority primitive (`cap_arena`), plus alpha-renamed copy to verify alpha-invariance.
        let cap_src = r#"
@pre writable_const 0 2048
@pre writable_const 1 128
fn os_cap_arena_leaf(buf.u8 %arena, buf.u8 %io, %op: i64, %arg: i64) -> i64 {
  %c0 = const 0
  %w = buf.load.u64 %arena, %c0
  %sch = buf.load.u64 %io, 16
  ret %c0
}
"#;
        let cap_src_renamed = cap_src
            .replace("fn os_cap_arena_leaf", "fn cap_leaf_renamed_alpha")
            .replace("%arena", "%a_buf")
            .replace("%io", "%m_buf")
            .replace("%op", "%cmd_op");
        let cap_prog = parse_store_world_ssa(cap_src, &reg).expect("parse cap");
        let cap_prog_renamed =
            parse_store_world_ssa(&cap_src_renamed, &reg).expect("parse cap renamed");

        let cap_binding = SwImportRoleBinding {
            spec_id_override: None,
            contract_name: Some("os.cap_arena.check_op2_permit_producer".to_string()),
            param_kinds_override: Some(vec![
                ParamContractKind::ProtectedRegion(cap_spec.clone()),
                ParamContractKind::WritableBuffer { byte_len: 128 },
                ParamContractKind::Scalar,
                ParamContractKind::Scalar,
            ]),
            produces_permit: PermitProductionSpec::ReturnValue {
                authority_id: "cap_arena_authority".to_string(),
                permit_kind: PermitKind::CapabilityGrant,
                success_pred: SuccessPredicate::ReturnEqZero,
                required_op_const: Some((2, 2)),
                required_mailbox_consts: vec![
                    MailboxWordInvariant::exact(1, 16, 5),
                    MailboxWordInvariant::in_range(1, 24, 1, 2),
                ],
                bound_request_arg_indices: vec![1],
            },
            consumes_permit: None,
            owned_effects: OwnedEffectSet {
                owned_regions: vec![cap_spec.clone()],
                allows_mmio_volatile: false,
                exported_permits: vec![PermitKind::CapabilityGrant],
                consumed_permits: Vec::new(),
                required_authorities: vec!["cap_arena_authority".to_string()],
            },
        };

        let (cap_id, _, _) =
            derive_sw_import_id_with_role_binding(&cap_prog, &cap_binding).expect("derive cap");
        let (cap_id_repeat, _, _) =
            derive_sw_import_id_with_role_binding(&cap_prog, &cap_binding).expect("derive repeat");
        let (cap_id_renamed, _, _) =
            derive_sw_import_id_with_role_binding(&cap_prog_renamed, &cap_binding)
                .expect("derive alpha-renamed");
        let (cap_id_default, _, _) =
            derive_canonical_sw_import_id_for_program(&cap_prog).expect("derive default");

        // Deterministic, alpha-invariant, domain-separated, and distinct from default empty binding!
        assert_eq!(cap_id, cap_id_repeat, "permit-bearing SwImportId must be deterministic");
        assert_eq!(
            cap_id, cap_id_renamed,
            "permit-bearing SwImportId MUST be alpha-invariant to fn & var renaming"
        );
        assert_ne!(
            cap_id, cap_id_default,
            "permit-bearing SwImportId MUST differ from default empty-permit SwImportId"
        );
        assert_ne!(cap_id.to_hex(), cap_prog.ssa_blake3());

        // Sensitivity to `required_op_const`, `required_mailbox_consts`, and `bound_request_arg_indices`!
        let mut cap_diff_op = cap_binding.clone();
        if let PermitProductionSpec::ReturnValue {
            ref mut required_op_const,
            ..
        } = cap_diff_op.produces_permit
        {
            *required_op_const = Some((2, 1));
        }
        let (id_diff_op, _, _) =
            derive_sw_import_id_with_role_binding(&cap_prog, &cap_diff_op).expect("diff op");
        assert_ne!(
            id_diff_op, cap_id,
            "SwImportId MUST change when required_op_const changes"
        );

        let mut cap_diff_bound = cap_binding.clone();
        if let PermitProductionSpec::ReturnValue {
            ref mut bound_request_arg_indices,
            ..
        } = cap_diff_bound.produces_permit
        {
            *bound_request_arg_indices = vec![1, 3];
        }
        let (id_diff_bound, _, _) =
            derive_sw_import_id_with_role_binding(&cap_prog, &cap_diff_bound)
                .expect("diff bound");
        assert_ne!(
            id_diff_bound, cap_id,
            "SwImportId MUST change when bound_request_arg_indices changes"
        );

        // 2. Arbitrary authenticated leaf role: one-shot NVMe boot-init leaf owning protected `nvme_state`.
        let boot_init_src = r#"
@pre writable_const 0 4096
@pre writable_const 1 128
fn os_nvme_boot_init_leaf(buf.u8 %state, buf.u8 %io, %qsize: i64, %max_lba: i64) -> i64 {
  %c0 = const 0
  buf.store.u64 %state, 0, %qsize
  buf.store.u64 %state, 24, 1
  buf.store.u64 %state, 32, %max_lba
  ret %c0
}
"#;
        let boot_init_prog =
            parse_store_world_ssa(boot_init_src, &reg).expect("parse nvme boot_init leaf");
        let boot_init_binding = SwImportRoleBinding {
            spec_id_override: None,
            contract_name: Some("os.nvme.boot_init.event0_only".to_string()),
            param_kinds_override: Some(vec![
                ParamContractKind::ProtectedRegion(nvme_spec.clone()),
                ParamContractKind::WritableBuffer { byte_len: 128 },
                ParamContractKind::Scalar,
                ParamContractKind::Scalar,
            ]),
            produces_permit: PermitProductionSpec::None,
            consumes_permit: None,
            owned_effects: OwnedEffectSet {
                owned_regions: vec![nvme_spec.clone()],
                allows_mmio_volatile: false,
                exported_permits: Vec::new(),
                consumed_permits: Vec::new(),
                required_authorities: vec!["nvme_queue_authority".to_string()],
            },
        };

        // 3. Permit-consuming NVMe queue sink (`consumes_permit` with non-empty `bound_request_arg_indices`).
        let nvme_src = r#"
@pre writable_const 0 4096
@pre writable_const 1 128
fn os_nvme_queue_leaf(buf.u8 %state, buf.u8 %io, %sub_op: i64, %permit: i64) -> i64 {
  %c0 = const 0
  %cur = buf.load.u64 %state, 8
  %nxt = i64.add %cur, 1
  buf.store.u64 %state, 8, %nxt
  buf.store.u64 %io, 112, %nxt
  ret %c0
}
"#;
        let nvme_prog = parse_store_world_ssa(nvme_src, &reg).expect("parse nvme queue");

        // Build strict consumer-owned `SwImportRolePolicy`!
        let mut role_policy = SwImportRolePolicy::strict();
        let bound_cap_id = role_policy
            .bind_program(&cap_prog, cap_binding)
            .expect("bind cap");
        assert_eq!(bound_cap_id, cap_id);

        let nvme_binding = SwImportRoleBinding {
            spec_id_override: None,
            contract_name: Some("os.nvme.queue.permit_consumer_arg3".to_string()),
            param_kinds_override: Some(vec![
                ParamContractKind::ProtectedRegion(nvme_spec.clone()),
                ParamContractKind::WritableBuffer { byte_len: 128 },
                ParamContractKind::Scalar,
                ParamContractKind::AffinePermit {
                    kind: PermitKind::CapabilityGrant,
                },
            ]),
            produces_permit: PermitProductionSpec::None,
            consumes_permit: Some(PermitConsumptionSpec {
                permit_arg_idx: 3,
                required_kind: PermitKind::CapabilityGrant,
                required_authority_id: "cap_arena_authority".to_string(),
                required_authority_import_id: Some(bound_cap_id),
                bound_request_arg_indices: vec![1],
            }),
            owned_effects: OwnedEffectSet {
                owned_regions: vec![nvme_spec.clone()],
                allows_mmio_volatile: false,
                exported_permits: Vec::new(),
                consumed_permits: vec![PermitKind::CapabilityGrant],
                required_authorities: vec!["cap_arena_authority".to_string()],
            },
        };
        let bound_nvme_id = role_policy
            .bind_program(&nvme_prog, nvme_binding)
            .expect("bind nvme");
        let bound_boot_id = role_policy
            .bind_program(&boot_init_prog, boot_init_binding)
            .expect("bind boot_init");

        // Populate a `StoreWorldCalleeStore` with all 3 callees and derive the single shared
        // `ExactImportCatalog` via `build_derived_sw_import_catalog`!
        let mk_rec = |prog: &StoreWorldSsaProgram, bytes: &[u8]| StoreWorldCalleeRecord {
            origin: StoreWorldCalleeOrigin::CertifiedStoreWorld {
                depth: prog.depth(),
                lean_module: format!("Mod_{}", prog.fn_name()),
                lean_callee_fn: format!("fn_{}", prog.fn_name()),
                lean_contract_theorem: format!("c_{}", prog.fn_name()),
                lean_frame_theorem: format!("f_{}", prog.fn_name()),
                lean_resource_theorem: format!("r_{}", prog.fn_name()),
                olean_dir: None,
                olean_blake3: None,
                callee_target_offsets: Vec::new(),
                parsed_prog: Box::new(prog.clone()),
            },
            program: format!("ssa:{}", prog.fn_name()),
            canonical_name: prog.fn_name().to_string(),
            depth: prog.depth(),
            arity: prog.arity(),
            frame_bytes: prog.frame_bytes(),
            static_stack_bytes: prog.static_stack_bound_bytes(),
            isa_required: prog.derived_isa_required(),
            ssa_blake3: Blake3Hex::parse(prog.ssa_blake3()).expect("ssa"),
            stmt_blake3: blake3::hash(prog.fn_name().as_bytes()).to_hex().to_string(),
            raw_text_blake3: Blake3Hex::parse(blake3::hash(bytes).to_hex().as_ref())
                .expect("raw"),
            text_blake3: Blake3Hex::parse(&hash_pcc_text_bytes(bytes)).expect("text"),
            text_bytes: bytes.to_vec(),
            text_hex: bytes_to_hex(bytes),
            body_subranges: vec![CodeBodySubrange {
                start_offset: 0,
                end_offset: bytes.len() as u64,
            }],
            entry_pre: prog.entry_pre().clone(),
            independent_kernel_verified: true,
            trust_model: RELEASE_TRUST_MODEL.to_string(),
            export_blake3: Some(
                blake3::hash(format!("export:{}", prog.fn_name()).as_bytes())
                    .to_hex()
                    .to_string(),
            ),
            semantics_closure_blake3: PINNED_STORE_WORLD_SEMANTICS_BLAKE3.to_string(),
            dependency_sw_hashes: Vec::new(),
        };

        let mut store = StoreWorldCalleeStore::default();
        store
            .register_record(mk_rec(&cap_prog, &[0x48, 0x31, 0xC0, 0xC3]))
            .expect("register cap");
        store
            .register_record(mk_rec(&nvme_prog, &[0xB8, 0x00, 0x00, 0x00, 0x00, 0xC3]))
            .expect("register nvme");
        store
            .register_record(mk_rec(&boot_init_prog, &[0x31, 0xC0, 0xC3]))
            .expect("register boot_init");

        // Strict policy with missing entry MUST fail closed!
        let incomplete_policy = SwImportRolePolicy::strict();
        let err_missing = build_derived_sw_import_catalog(&store, &incomplete_policy)
            .err()
            .expect("strict policy missing binding MUST fail closed");
        assert_eq!(err_missing.code, "E_PCC_REGALLOC_SELECTOR_MISMATCH");

        let derived =
            build_derived_sw_import_catalog(&store, &role_policy).expect("derive catalog");
        assert_eq!(derived.catalog().len(), 3);
        assert_eq!(
            derived.records_for_import_id(&bound_cap_id).map(<[_]>::len),
            Some(1)
        );
        assert_eq!(
            derived
                .records_for_import_id(&bound_nvme_id)
                .map(<[_]>::len),
            Some(1)
        );
        assert_eq!(
            derived
                .records_for_import_id(&bound_boot_id)
                .map(<[_]>::len),
            Some(1)
        );

        // Integrate directly with `os_roles::check_os_node` using the EXACT SAME `derived.catalog()`!
        let root_rule = ProfileNodeRule {
            node_name: "os_step_root_nvme_auth_exec".to_string(),
            role: NodeRole::Root {
                entry_event_dispatch: EventDispatchSpec {
                    event_arg_idx: 2,
                    required_event_ids: vec![0, 3],
                },
                allowed_imports: vec![bound_cap_id, bound_nvme_id, bound_boot_id],
                required_services: vec![bound_cap_id, bound_nvme_id, bound_boot_id],
            },
            param_roles: vec![
                ParamRole::WorldArena {
                    len_bytes: 16384,
                    subregions: vec![
                        ArenaSubregion {
                            start_offset: 0,
                            len_bytes: 2048,
                            kind: ArenaSubregionKind::Protected(cap_spec),
                        },
                        ArenaSubregion {
                            start_offset: 8192,
                            len_bytes: 4096,
                            kind: ArenaSubregionKind::Protected(nvme_spec),
                        },
                    ],
                },
                ParamRole::ScratchBuffer {
                    len_bytes: 128,
                    writable: true,
                },
                ParamRole::Scalar {
                    min: 0,
                    max: u64::MAX,
                },
                ParamRole::Scalar {
                    min: 0,
                    max: u64::MAX,
                },
            ],
            allow_pure_builtins: false,
        };

        let root_src = format!(
            r#"
@pre writable_const 0 16384
@pre writable_const 1 128
fn os_step_root_nvme_auth_exec(buf.u8 %world, buf.u8 %io, %event: i64, %arg: i64) -> i64 {{
  %p_cap = i64.add %world, 0
  %p_nvme = i64.add %world, 8192
  let mut %ret = -2
  %is_ev0 = i64.eq %event, 0
  if %is_ev0 {{
    %bi_rc = call_sw @os_nvme_boot_init_leaf#{bound_boot_id}(%p_nvme, %io, 16, 2048)
    %m_rc = call_sw @os_cap_arena_leaf#{bound_cap_id}(%p_cap, %io, 1, 0)
    %ret = copy %m_rc
  }} else {{
    %is_ev3 = i64.eq %event, 3
    if %is_ev3 {{
      buf.store.u64 %io, 16, 5
      buf.store.u64 %io, 24, 2
      %permit = call_sw @os_cap_arena_leaf#{bound_cap_id}(%p_cap, %io, 2, 0)
      %ok = i64.eq %permit, 0
      if %ok {{
        %ret = call_sw @os_nvme_queue_leaf#{bound_nvme_id}(%p_nvme, %io, 1, %permit)
      }} else {{
        %ret = copy %permit
      }}
    }} else {{
    }}
  }}
  ret %ret
}}
"#
        );
        let root_prog =
            parse_store_world_ssa_with_exact_imports(&root_src, &reg, derived.catalog())
                .expect("parse root via derived catalog");
        let checked = check_os_node(&root_prog, &root_rule, derived.catalog())
            .expect("valid composed root MUST pass check_os_node against derived catalog");
        assert_eq!(checked.role_kind(), CheckedNodeRoleKind::Root);
        assert_eq!(checked.consumed_permits().len(), 1);

        // Negative control through derived catalog: MINT(1) cannot forge a permit!
        let bad_mint_src = root_src.replace(
            &format!("call_sw @os_cap_arena_leaf#{bound_cap_id}(%p_cap, %io, 2, 0)"),
            &format!("call_sw @os_cap_arena_leaf#{bound_cap_id}(%p_cap, %io, 1, 0)"),
        );
        let bad_mint_prog =
            parse_store_world_ssa_with_exact_imports(&bad_mint_src, &reg, derived.catalog())
                .expect("parse bad mint root");
        let err_mint = check_os_node(&bad_mint_prog, &root_rule, derived.catalog())
            .expect_err("MINT op=1 MUST fail closed via derived catalog");
        assert_eq!(err_mint.code(), E_OS_FORGED_PERMIT);

        // Negative control through derived catalog: TOCTOU mutation of io_buf between CHECK and sink!
        let bad_toctou_src = root_src.replace(
            &format!("%ret = call_sw @os_nvme_queue_leaf#{bound_nvme_id}(%p_nvme, %io, 1, %permit)"),
            &format!(
                "buf.store.u64 %io, 32, 9\n        %ret = call_sw @os_nvme_queue_leaf#{bound_nvme_id}(%p_nvme, %io, 1, %permit)"
            ),
        );
        let bad_toctou_prog =
            parse_store_world_ssa_with_exact_imports(&bad_toctou_src, &reg, derived.catalog())
                .expect("parse bad toctou root");
        let err_toctou = check_os_node(&bad_toctou_prog, &root_rule, derived.catalog())
            .expect_err("TOCTOU io_buf write MUST fail closed via derived catalog");
        assert_eq!(err_toctou.code(), E_OS_PERMIT_REQUEST_MISMATCH);
    }

    /// Positive E2E #1 (Wide-Frame Boundary Linked Caller: `frame_bytes >= 136`, executing BOTH
    /// `off = 128` (`0x80`) AND `off = 136` (`disp32`) store+reload across `call_sw`) PLUS ALL 6
    /// mandatory Fail-Closed Negative Controls!
    #[test]
    #[ignore = "requires pinned Nix Lean 4.35 triple-kernel toolchain (run explicitly in self-hosted CI)"]
    fn regalloc_linked_wide_spill_boundary_e2e_triple_kernel_and_negative_controls() {
        use crate::pcc_elf::DEFAULT_LEAN_BIN;

        let base_olean_dir = shared_regalloc_linked_base_olean_dir();
        let lower_bin = resolve_untrusted_noble_lower_bin_for_test();
        let proof_dir = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../verification/gpu-lower/proofs");
        let sandbox = RegallocSandbox::create().expect("sandbox");
        let store_dir = sandbox.root.join("certified_store");

        // 1. Certify & register `kernels/nssa2/kv_slot_commit.nssa` via triple-kernel `verify-store-world-pcc`.
        let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let callee_ssa_path = repo_root.join("kernels/nssa2/kv_slot_commit.nssa");
        let (callee_raw_hash, store_b3) = compile_and_certify_sw_child_into_store(
            &lower_bin,
            &callee_ssa_path,
            &sandbox.root,
            "kv_slot_commit",
            &store_dir,
            "absent",
            &base_olean_dir,
        );
        let (store_index_path, _) = StoreWorldCalleeStore::resolve_store_paths(&store_dir);

        // 2. Construct & compile the wide-frame boundary linked caller (`frame_bytes >= 136`,
        //    spills at `off = 128` (4-byte `0x80`) AND `off = 136` (7-byte `disp32`) across `call_sw`).
        let mut caller_src = String::from(
            "@pre writable_const 0 64\n\
             @pre readable_const 1 256\n\
             fn wide_spill_boundary_caller(buf.u8 %slot, buf.u8 %wire, %seed: i64, %flag: i64) -> i64 {\n\
               %c1 = const 1\n",
        );
        for i in 0..22usize {
            let off = i * 8;
            caller_src.push_str(&format!("  %o{i} = const {off}\n"));
            caller_src.push_str(&format!("  %w{i} = buf.load.u64 %wire, %o{i}\n"));
            caller_src.push_str(&format!("  %v{i} = i64.xor %w{i}, %seed\n"));
        }
        caller_src.push_str(&format!(
            "  %rc = call_sw @kv_slot_commit#{callee_raw_hash}(%slot, %c1, %v0, %v1)\n"
        ));
        caller_src.push_str("  let mut %acc = copy %rc\n");
        caller_src.push_str("  if %flag {\n");
        caller_src.push_str("    %acc = i64.add %acc, %seed\n");
        caller_src.push_str("  }\n");
        for i in 0..22usize {
            let op = if i % 2 == 0 { "add" } else { "xor" };
            caller_src.push_str(&format!("  %acc = i64.{op} %acc, %v{i}\n"));
        }
        caller_src.push_str("  %c0 = const 0\n");
        caller_src.push_str("  buf.store.u64 %slot, %c0, %acc\n");
        caller_src.push_str("  ret %acc\n}\n");

        let caller_ssa_path = sandbox.root.join("wide_spill_boundary_caller.nssa");
        let caller_elf_path = sandbox.root.join("wide_spill_boundary_caller.so");
        let caller_map_path = sandbox.root.join("wide_spill_boundary_caller.map.json");
        fs::write(&caller_ssa_path, &caller_src).expect("write caller nssa");

        let compile_out = Command::new(&lower_bin)
            .args([
                "compile-store-world-regalloc",
                "--canonical-linked-pcc",
                "--ssa",
            ])
            .arg(&caller_ssa_path)
            .arg("--callee-store")
            .arg(&store_index_path)
            .arg("--out-elf")
            .arg(&caller_elf_path)
            .arg("--out-alloc-map")
            .arg(&caller_map_path)
            .output()
            .expect("spawn noble-lower compile-store-world-regalloc");
        assert!(
            compile_out.status.success(),
            "noble-lower wide-spill compile failed: stdout={} stderr={}",
            String::from_utf8_lossy(&compile_out.stdout),
            String::from_utf8_lossy(&compile_out.stderr)
        );

        let raw_map_str = fs::read_to_string(&caller_map_path).expect("read alloc map");
        let parsed_map =
            parse_regalloc_linked_alloc_map_data_only(&raw_map_str).expect("parse linked map");
        assert!(parsed_map.frame_bytes >= 136);
        assert!(parsed_map.max_spill_off >= 136);
        assert!(parsed_map.wide_spills_triggered);
        assert!(parsed_map.slot_locations.iter().any(|e| {
            e.location
                == RegallocLinkedSlotLocInput::Spill {
                    disp: 128,
                    fits_disp8: true,
                }
        }));
        assert!(parsed_map.slot_locations.iter().any(|e| {
            e.location
                == RegallocLinkedSlotLocInput::Spill {
                    disp: 136,
                    fits_disp8: false,
                }
        }));

        // 3. POSITIVE E2E #1: Triple-kernel certification + ReleaseReceipt v2 revalidation!
        let pos_out_lean = sandbox.root.join("wide_spill_verified.lean");
        let (receipt, rel_receipt_opt) =
            run_verify_store_world_regalloc_pcc_with_release_receipt(
                &VerifyStoreWorldRegallocPccArgs {
                    ssa_path: caller_ssa_path.clone(),
                    elf_path: caller_elf_path.clone(),
                    alloc_map_path: caller_map_path.clone(),
                    out_lean: Some(pos_out_lean.clone()),
                    elf_symbol: None,
                    callee_store: Some(store_index_path.clone()),
                    expected_callee_store_blake3: Some(store_b3.clone()),
                    require_pinned_store: true,
                    proof_dir: proof_dir.clone(),
                    lean_bin: PathBuf::from(DEFAULT_LEAN_BIN),
                    olean_dir: Some(base_olean_dir.clone()),
                    independent_kernel: true,
                    timeout_ms: 300_000,
                    trust: LeanTrustOptions::default(),
                },
            )
            .expect("Positive E2E #1 (wide-frame boundary linked caller) MUST PASS triple-kernel");

        assert!(receipt.verified);
        assert_eq!(receipt.verification_scope, REGALLOC_VERIFICATION_SCOPE_LINKED);
        assert_eq!(receipt.trust_model, RELEASE_TRUST_MODEL);
        assert!(receipt.frame_bytes >= 136);
        assert!(receipt.caller_text_len < receipt.whole_linked_text_len);
        assert_eq!(receipt.whole_linked_text_len, receipt.elf_text_len);
        assert_eq!(receipt.callee_count, 1);
        assert_eq!(receipt.callee_store_blake3.as_deref(), Some(store_b3.as_str()));
        assert!(pos_out_lean.exists(), "--out-lean must be emitted after triple-kernel pass");

        let ind = receipt
            .independent_kernel_recheck
            .as_ref()
            .expect("independent kernel report");
        assert!(ind.nanoda_passed);
        assert!(ind.nanoda_declarations_checked > 0);
        assert_eq!(ind.con_ron_passed, Some(true));
        assert!(ind.con_ron_declarations_checked.unwrap_or(0) > 0);
        assert!(ind.leanchecker_paranoid_passed);

        let orig_elf_bytes = fs::read(&caller_elf_path).expect("read caller elf");
        let extracted = extract_elf_dynamic_symbol_text_loader_view_only(
            &orig_elf_bytes,
            "wide_spill_boundary_caller",
            MAX_PCC_LINKED_TEXT_BYTES,
        )
        .expect("extract caller text");
        let rel_receipt = rel_receipt_opt.expect("ReleaseReceipt v2 minted");
        revalidate_linked_release_receipt(
            &receipt,
            &rel_receipt,
            &receipt.ssa_blake3,
            &receipt.alloc_map_blake3,
            &extracted.bytes,
            1,
        );

        eprintln!(
            "[E2E-1 WIDE-SPILL-BOUNDARY] caller={}B whole_linked={}B frame={}B stack_bound={}B \
             nanoda_decls={} con_ron_decls={} paranoid={} trust_model={}",
            receipt.caller_text_len,
            receipt.whole_linked_text_len,
            receipt.frame_bytes,
            receipt.static_stack_bound_bytes,
            ind.nanoda_declarations_checked,
            ind.con_ron_declarations_checked.unwrap_or(0),
            ind.leanchecker_paranoid_passed,
            receipt.trust_model
        );

        let make_neg_args = |elf_p: PathBuf,
                             map_p: PathBuf,
                             out_l: PathBuf,
                             exp_pin: Option<String>,
                             req_pin: bool| {
            VerifyStoreWorldRegallocPccArgs {
                ssa_path: caller_ssa_path.clone(),
                elf_path: elf_p,
                alloc_map_path: map_p,
                out_lean: Some(out_l),
                elf_symbol: None,
                callee_store: Some(store_index_path.clone()),
                expected_callee_store_blake3: exp_pin,
                require_pinned_store: req_pin,
                proof_dir: proof_dir.clone(),
                lean_bin: PathBuf::from(DEFAULT_LEAN_BIN),
                olean_dir: Some(base_olean_dir.clone()),
                independent_kernel: true,
                timeout_ms: 300_000,
                trust: LeanTrustOptions::default(),
            }
        };

        // NEGATIVE CONTROL #1: 1-byte tamper in `call rel32` displacement -> `E_PCC_REGALLOC_BYTES_MISMATCH`.
        {
            let target_off = parsed_map.callee_placements[0].target_offset;
            let mut tampered_text = extracted.bytes.clone();
            let call_pos = (0..receipt.caller_text_len.saturating_sub(5))
                .find(|&pc| {
                    if tampered_text[pc] != 0xE8 {
                        return false;
                    }
                    let rel = i32::from_le_bytes([
                        tampered_text[pc + 1],
                        tampered_text[pc + 2],
                        tampered_text[pc + 3],
                        tampered_text[pc + 4],
                    ]);
                    ((pc as i64) + 5 + (rel as i64)) == (target_off as i64)
                })
                .expect("locate 0xE8 call rel32 in caller bytes");
            tampered_text[call_pos + 1] ^= 0x01;
            let neg_elf = sandbox.root.join("neg1_call_rel32.so");
            fs::write(
                &neg_elf,
                build_test_dynamic_symbol_elf("wide_spill_boundary_caller", &tampered_text),
            )
            .expect("write neg1 elf");
            let neg_lean = sandbox.root.join("neg1_must_not_exist.lean");
            let err = run_verify_store_world_regalloc_pcc_with_release_receipt(&make_neg_args(
                neg_elf,
                caller_map_path.clone(),
                neg_lean.clone(),
                Some(store_b3.clone()),
                true,
            ))
            .expect_err("Neg #1 (1-byte call rel32 tamper) MUST fail closed");
            assert_eq!(err.code, "E_PCC_REGALLOC_BYTES_MISMATCH", "err={err}");
            assert!(!neg_lean.exists(), "Neg #1 MUST NOT emit --out-lean");
        }

        // NEGATIVE CONTROL #2: 1-byte tamper in `disp32` spill offset (`-136 = 0xffffff78`) -> `E_PCC_REGALLOC_BYTES_MISMATCH`.
        {
            let mut tampered_text = extracted.bytes.clone();
            let neg136_le = (-136i32).to_le_bytes();
            let disp32_pos = (0..receipt.caller_text_len.saturating_sub(7))
                .find(|&pc| {
                    (tampered_text[pc] == 0x48 || tampered_text[pc] == 0x4C)
                        && (tampered_text[pc + 1] == 0x89 || tampered_text[pc + 1] == 0x8B)
                        && (tampered_text[pc + 2] & 0xC7) == 0x85
                        && tampered_text[pc + 3..pc + 7] == neg136_le
                })
                .expect("locate 7-byte [rbp - 136] disp32 spill instruction in caller bytes");
            tampered_text[disp32_pos + 3] ^= 0x08; // corrupt -136 -> -128 or -144
            let neg_elf = sandbox.root.join("neg2_disp32.so");
            fs::write(
                &neg_elf,
                build_test_dynamic_symbol_elf("wide_spill_boundary_caller", &tampered_text),
            )
            .expect("write neg2 elf");
            let neg_lean = sandbox.root.join("neg2_must_not_exist.lean");
            let err = run_verify_store_world_regalloc_pcc_with_release_receipt(&make_neg_args(
                neg_elf,
                caller_map_path.clone(),
                neg_lean.clone(),
                Some(store_b3.clone()),
                true,
            ))
            .expect_err("Neg #2 (1-byte disp32 spill tamper) MUST fail closed");
            assert_eq!(err.code, "E_PCC_REGALLOC_BYTES_MISMATCH", "err={err}");
            assert!(!neg_lean.exists(), "Neg #2 MUST NOT emit --out-lean");
        }

        // NEGATIVE CONTROL #3a: Wrong placed callee bytes -> `E_PCC_REGALLOC_CALLEE_BYTES_MISMATCH`.
        {
            let mut tampered_text = extracted.bytes.clone();
            let c_off = parsed_map.callee_placements[0].target_offset;
            tampered_text[c_off] ^= 0xFF;
            let neg_elf = sandbox.root.join("neg3a_callee_bytes.so");
            fs::write(
                &neg_elf,
                build_test_dynamic_symbol_elf("wide_spill_boundary_caller", &tampered_text),
            )
            .expect("write neg3a elf");
            let neg_lean = sandbox.root.join("neg3a_must_not_exist.lean");
            let err = run_verify_store_world_regalloc_pcc_with_release_receipt(&make_neg_args(
                neg_elf,
                caller_map_path.clone(),
                neg_lean.clone(),
                Some(store_b3.clone()),
                true,
            ))
            .expect_err("Neg #3a (tampered placed callee bytes) MUST fail closed");
            assert_eq!(err.code, "E_PCC_REGALLOC_CALLEE_BYTES_MISMATCH", "err={err}");
            assert!(!neg_lean.exists(), "Neg #3a MUST NOT emit --out-lean");
        }

        // NEGATIVE CONTROL #3b: Trailing unchecked byte after final callee -> `E_PCC_REGALLOC_TRAILING_BYTES`.
        {
            let mut extended_text = extracted.bytes.clone();
            extended_text.push(0x90); // trailing unchecked NOP
            let neg_elf = sandbox.root.join("neg3b_trailing.so");
            fs::write(
                &neg_elf,
                build_test_dynamic_symbol_elf("wide_spill_boundary_caller", &extended_text),
            )
            .expect("write neg3b elf");
            let neg_lean = sandbox.root.join("neg3b_must_not_exist.lean");
            let err = run_verify_store_world_regalloc_pcc_with_release_receipt(&make_neg_args(
                neg_elf,
                caller_map_path.clone(),
                neg_lean.clone(),
                Some(store_b3.clone()),
                true,
            ))
            .expect_err("Neg #3b (trailing unchecked bytes) MUST fail closed");
            assert_eq!(err.code, "E_PCC_REGALLOC_TRAILING_BYTES", "err={err}");
            assert!(!neg_lean.exists(), "Neg #3b MUST NOT emit --out-lean");
        }

        // NEGATIVE CONTROL #4: Wrong selector kind (`SwImportId` vs `RawTextBlake3` swap) -> `E_PCC_REGALLOC_SELECTOR_MISMATCH`.
        {
            let mut swapped_map = parsed_map.clone();
            swapped_map.callee_placements[0].selector_kind =
                RegallocCalleeSelectorKindInput::SwImportId;
            let neg_map = sandbox.root.join("neg4_selector_swap.map.json");
            fs::write(
                &neg_map,
                serde_json::to_string_pretty(&swapped_map).expect("ser neg4 map"),
            )
            .expect("write neg4 map");
            let neg_lean = sandbox.root.join("neg4_must_not_exist.lean");
            let err = run_verify_store_world_regalloc_pcc_with_release_receipt(&make_neg_args(
                caller_elf_path.clone(),
                neg_map,
                neg_lean.clone(),
                Some(store_b3.clone()),
                true,
            ))
            .expect_err("Neg #4 (selector kind swap) MUST fail closed");
            assert_eq!(err.code, "E_PCC_REGALLOC_SELECTOR_MISMATCH", "err={err}");
            assert!(!neg_lean.exists(), "Neg #4 MUST NOT emit --out-lean");
        }

        // NEGATIVE CONTROL #5: Non-16-byte pre-call RSP alignment in `--alloc-map` -> `E_PCC_REGALLOC_STACK_ALIGNMENT`.
        {
            let mut misaligned_map = parsed_map.clone();
            misaligned_map.frame_bytes += 8;
            misaligned_map.caller_stack_bytes += 8;
            misaligned_map.static_stack_bound_bytes += 8;
            let neg_map = sandbox.root.join("neg5_misaligned.map.json");
            fs::write(
                &neg_map,
                serde_json::to_string_pretty(&misaligned_map).expect("ser neg5 map"),
            )
            .expect("write neg5 map");
            let neg_lean = sandbox.root.join("neg5_must_not_exist.lean");
            let err = run_verify_store_world_regalloc_pcc_with_release_receipt(&make_neg_args(
                caller_elf_path.clone(),
                neg_map,
                neg_lean.clone(),
                Some(store_b3.clone()),
                true,
            ))
            .expect_err("Neg #5 (non-16-byte pre-call RSP alignment) MUST fail closed");
            assert_eq!(err.code, "E_PCC_REGALLOC_STACK_ALIGNMENT", "err={err}");
            assert!(!neg_lean.exists(), "Neg #5 MUST NOT emit --out-lean");
        }

        // NEGATIVE CONTROL #6 (Astra Amendment #3): Unpinned callee store in release mode
        // EVEN WHEN `--require-pinned-store` IS OMITTED (`require_pinned_store: false`)!
        {
            let neg_lean = sandbox.root.join("neg6_must_not_exist.lean");
            let err = run_verify_store_world_regalloc_pcc_with_release_receipt(&make_neg_args(
                caller_elf_path.clone(),
                caller_map_path.clone(),
                neg_lean.clone(),
                None,  // omitted --expected-callee-store-blake3!
                false, // omitted --require-pinned-store!
            ))
            .expect_err("Neg #6 (unpinned store in release mode with --require-pinned-store omitted) MUST fail closed");
            assert_eq!(err.code, "E_PCC_CALLEE_STORE_PIN_REQUIRED", "err={err}");
            assert!(!neg_lean.exists(), "Neg #6 MUST NOT emit --out-lean");
        }
    }

    /// Positive E2E #2: Certify `kernels/os/os_step_root_composed.nssa` (13 call sites across
    /// 3 certified OS StoreWorld callees: `os_cap_arena`, `os_gpu_compositor_auth`, `os_nvme_queue`),
    /// compiled in `CanonicalLinkedPcc` mode via `noble-lower`, end-to-end through
    /// `noble-pcc verify-store-world-regalloc-pcc --independent-kernel` (triple-kernel verified)!
    #[test]
    #[ignore = "requires pinned Nix Lean 4.35 triple-kernel toolchain (run explicitly in self-hosted CI)"]
    fn regalloc_linked_os_step_root_composed_e2e_triple_kernel() {
        use crate::pcc_elf::DEFAULT_LEAN_BIN;

        let base_olean_dir = shared_regalloc_linked_base_olean_dir();
        let lower_bin = resolve_untrusted_noble_lower_bin_for_test();
        let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let proof_dir = repo_root.join("verification/gpu-lower/proofs");
        let sandbox = RegallocSandbox::create().expect("sandbox");
        let store_dir = sandbox.root.join("os_certified_store");

        // 1. Compile & triple-kernel-certify all 3 OS StoreWorld callees in parallel, then commit
        //    all 3 certified records into ONE atomic `StoreWorldCalleeStore` index.
        use noble_ssa::nssa_store_world_ir::StoreWorldPriorPin;

        let child_specs = [
            ("os_cap_arena", "kernels/os/os_cap_arena.nssa"),
            (
                "os_gpu_compositor_auth",
                "kernels/os/os_gpu_compositor_auth.nssa",
            ),
            ("os_nvme_queue", "kernels/os/os_nvme_queue.nssa"),
        ];
        let per_child_stores: Vec<PathBuf> = std::thread::scope(|s| {
            let handles: Vec<_> = child_specs
                .iter()
                .map(|&(label, rel_path)| {
                    let child_work = sandbox.root.join(format!("work_{label}"));
                    let child_store = sandbox.root.join(format!("store_{label}"));
                    fs::create_dir_all(&child_work).expect("mkdir child_work");
                    let ssa_p = repo_root.join(rel_path);
                    let lb = &lower_bin;
                    let bd = &base_olean_dir;
                    s.spawn(move || {
                        let _ = compile_and_certify_sw_child_into_store(
                            lb,
                            &ssa_p,
                            &child_work,
                            label,
                            &child_store,
                            "absent",
                            bd,
                        );
                        child_store
                    })
                })
                .collect();
            handles
                .into_iter()
                .map(|h| h.join().expect("join OS child certification"))
                .collect()
        });
        let mut merged_store = StoreWorldCalleeStore::new();
        for cs in &per_child_stores {
            let loaded = StoreWorldCalleeStore::load_from_path(cs).expect("load child store");
            for rec in loaded.all() {
                merged_store
                    .register_record(rec.clone())
                    .expect("merge certified OS child record");
            }
        }
        let cur_pin = merged_store
            .commit_atomic_cas(&store_dir, &StoreWorldPriorPin::Absent)
            .expect("commit merged OS certified store");
        let (store_index_path, _) = StoreWorldCalleeStore::resolve_store_paths(&store_dir);

        // 2. Compile `kernels/os/os_step_root_composed.nssa` in `CanonicalLinkedPcc` mode.
        let root_ssa_path = repo_root.join("kernels/os/os_step_root_composed.nssa");
        let root_elf_path = sandbox.root.join("os_step_root_composed.so");
        let root_map_path = sandbox.root.join("os_step_root_composed.map.json");
        let compile_out = Command::new(&lower_bin)
            .args([
                "compile-store-world-regalloc",
                "--canonical-linked-pcc",
                "--ssa",
            ])
            .arg(&root_ssa_path)
            .arg("--callee-store")
            .arg(&store_index_path)
            .arg("--out-elf")
            .arg(&root_elf_path)
            .arg("--out-alloc-map")
            .arg(&root_map_path)
            .output()
            .expect("spawn noble-lower compile-store-world-regalloc for os_step_root_composed");
        assert!(
            compile_out.status.success(),
            "noble-lower os_step_root_composed failed: stdout={} stderr={}",
            String::from_utf8_lossy(&compile_out.stdout),
            String::from_utf8_lossy(&compile_out.stderr)
        );

        // 3. Certify `os_step_root_composed.nssa` end-to-end through triple-kernel `noble-pcc`!
        let root_out_lean = sandbox.root.join("os_step_root_composed_verified.lean");
        let (receipt, rel_receipt_opt) =
            run_verify_store_world_regalloc_pcc_with_release_receipt(
                &VerifyStoreWorldRegallocPccArgs {
                    ssa_path: root_ssa_path,
                    elf_path: root_elf_path.clone(),
                    alloc_map_path: root_map_path,
                    out_lean: Some(root_out_lean.clone()),
                    elf_symbol: None,
                    callee_store: Some(store_index_path),
                    expected_callee_store_blake3: Some(cur_pin.clone()),
                    require_pinned_store: true,
                    proof_dir,
                    lean_bin: PathBuf::from(DEFAULT_LEAN_BIN),
                    olean_dir: Some(base_olean_dir),
                    independent_kernel: true,
                    timeout_ms: 360_000,
                    trust: LeanTrustOptions::default(),
                },
            )
            .expect("Positive E2E #2 (os_step_root_composed.nssa) MUST PASS triple-kernel PCC");

        assert!(receipt.verified);
        assert_eq!(receipt.fn_name, "os_step_root_exec");
        assert_eq!(receipt.verification_scope, REGALLOC_VERIFICATION_SCOPE_LINKED);
        assert_eq!(receipt.trust_model, RELEASE_TRUST_MODEL);
        assert_eq!(receipt.callee_count, 3);
        assert!(receipt.caller_text_len < receipt.whole_linked_text_len);
        assert_eq!(receipt.whole_linked_text_len, receipt.elf_text_len);
        assert_eq!(receipt.callee_store_blake3.as_deref(), Some(cur_pin.as_str()));
        assert!(root_out_lean.exists());

        let ind = receipt
            .independent_kernel_recheck
            .as_ref()
            .expect("independent kernel report");
        assert!(ind.nanoda_passed);
        assert!(ind.nanoda_declarations_checked > 0);
        assert_eq!(ind.con_ron_passed, Some(true));
        assert!(ind.con_ron_declarations_checked.unwrap_or(0) > 0);
        assert!(ind.leanchecker_paranoid_passed);

        let elf_bytes = fs::read(&root_elf_path).expect("read root elf");
        let extracted = extract_elf_dynamic_symbol_text_loader_view_only(
            &elf_bytes,
            "os_step_root_exec",
            MAX_PCC_LINKED_TEXT_BYTES,
        )
        .expect("extract root elf text");
        let rel_receipt = rel_receipt_opt.expect("ReleaseReceipt v2 minted");
        revalidate_linked_release_receipt(
            &receipt,
            &rel_receipt,
            &receipt.ssa_blake3,
            &receipt.alloc_map_blake3,
            &extracted.bytes,
            3,
        );

        eprintln!(
            "[E2E-2 OS-STEP-ROOT-COMPOSED] caller={}B whole_linked={}B frame={}B stack_bound={}B \
             callees={} nanoda_decls={} con_ron_decls={} paranoid={} trust_model={}",
            receipt.caller_text_len,
            receipt.whole_linked_text_len,
            receipt.frame_bytes,
            receipt.static_stack_bound_bytes,
            receipt.callee_count,
            ind.nanoda_declarations_checked,
            ind.con_ron_declarations_checked.unwrap_or(0),
            ind.leanchecker_paranoid_passed,
            receipt.trust_model
        );
    }

    /// Positive E2E #3 (Astra Blockers #2 + #5):
    /// 1. End-to-end positive `SwImportId` (`call_sw @kv_slot_commit#<SwImportId>`) linked regalloc
    ///    triple-kernel verification against an authenticated single-read `StoreWorldCalleeStore`!
    /// 2. Spawns the ACTUAL `noble-pcc verify-store-world-regalloc-pcc --independent-kernel` CLI
    ///    binary, parses its real serialized stdout JSON, extracts `release_receipt`, and passes it
    ///    through `UntrustedReceipt::revalidate_against(&ReleasePolicy::pinned_435(), ...)` (plus
    ///    tampered-receipt and dev/non-release omission controls)!
    /// 3. Reverse cross-domain swap negative controls (`SwImportId` caller with `RawTextBlake3`
    ///    placement or raw hash in `callee_hash` -> `E_PCC_REGALLOC_SELECTOR_MISMATCH`; unpinned
    ///    store in release mode -> `E_PCC_CALLEE_STORE_PIN_REQUIRED`)!
    #[test]
    #[ignore = "requires pinned Nix Lean 4.35 triple-kernel toolchain (run explicitly in self-hosted CI)"]
    fn regalloc_linked_sw_import_id_e2e_triple_kernel_and_cli_v2_revalidation() {
        use crate::pcc_elf::DEFAULT_LEAN_BIN;
        use crate::release::check::{decode_hex_32, Subject};
        use crate::release::custody::PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD_REGALLOC_LINKED;
        use crate::release::receipt::{ReleasePolicy, UntrustedReceipt, RELEASE_RECEIPT_SCHEMA};
        use noble_ssa::nssa_store_world_ir::SwLinkCalleeInput;

        let base_olean_dir = shared_regalloc_linked_base_olean_dir();
        let lower_bin = resolve_untrusted_noble_lower_bin_for_test();
        let pcc_bin = resolve_noble_pcc_bin_for_test();
        let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let proof_dir = repo_root.join("verification/gpu-lower/proofs");
        let sandbox = RegallocSandbox::create().expect("sandbox");
        let store_dir = sandbox.root.join("sw_import_store");

        // 1. Certify & register `kv_slot_commit.nssa` into a `StoreWorldCalleeStore`.
        let callee_ssa_path = repo_root.join("kernels/nssa2/kv_slot_commit.nssa");
        let (callee_raw_hash, store_b3) = compile_and_certify_sw_child_into_store(
            &lower_bin,
            &callee_ssa_path,
            &sandbox.root,
            "kv_slot_commit",
            &store_dir,
            "absent",
            &base_olean_dir,
        );
        let (store_index_path, _) = StoreWorldCalleeStore::resolve_store_paths(&store_dir);

        // 2. Derive canonical `SwImportId` from the authenticated store record and project an
        //    untrusted `SwLinkInputTable` entry keyed by exact `SwImportId` for `noble-lower`.
        let loaded_store = StoreWorldCalleeStore::load_from_path(&store_index_path)
            .expect("load certified store");
        let callee_rec = loaded_store
            .all()
            .iter()
            .find(|r| r.raw_text_blake3.as_str() == callee_raw_hash.as_str())
            .expect("locate certified kv_slot_commit record");
        let (sw_import_id, _, _) =
            derive_canonical_sw_import_id_for_record(callee_rec).expect("derive SwImportId");
        let sw_import_hex = sw_import_id.to_hex();
        assert_ne!(
            sw_import_hex, callee_raw_hash,
            "SwImportId MUST be domain-separated from raw_text_blake3"
        );

        let link_in = SwLinkCalleeInput::from_certified_record(
            callee_rec,
            Some(sw_import_id.to_blake3_hex()),
        )
        .expect("project certified record to SwLinkCalleeInput");
        let link_table_path = sandbox.root.join("sw_import_link_table.json");
        fs::write(
            &link_table_path,
            serde_json::to_string_pretty(&serde_json::json!({ "callees": [link_in] }))
                .expect("serialize link table"),
        )
        .expect("write link table");

        // 3. Author a v2 `SwImportId` caller (`call_sw @kv_slot_commit#<SwImportId>`) and compile
        //    it via untrusted `noble-lower compile-store-world-regalloc --canonical-linked-pcc`.
        let caller_src = format!(
            "@pre writable_const 0 64\n\
             @pre readable_const 1 16\n\
             fn sw_import_caller(buf.u8 %slot, buf.u8 %wire, %seed: i64, %flag: i64) -> i64 {{\n\
               %c0 = const 0\n\
               %c1 = const 1\n\
               %c8 = const 8\n\
               %val = buf.load_be.u64 %wire, %c0\n\
               %delta = buf.load_be.u64 %wire, %c8\n\
               %v0 = i64.xor %val, %seed\n\
               %r1 = call_sw @kv_slot_commit#{sw_import_hex}(%slot, %c1, %v0, %delta)\n\
               let mut %acc = copy %r1\n\
               if %flag {{\n\
                 %r2 = call_sw @kv_slot_commit#{sw_import_hex}(%slot, %c1, %r1, %delta)\n\
                 %acc = i64.add %acc, %r2\n\
               }}\n\
               %out = i64.xor %acc, %seed\n\
               ret %out\n\
             }}\n"
        );
        let caller_ssa_path = sandbox.root.join("sw_import_caller.nssa");
        let caller_elf_path = sandbox.root.join("sw_import_caller.so");
        let caller_map_path = sandbox.root.join("sw_import_caller.map.json");
        fs::write(&caller_ssa_path, &caller_src).expect("write v2 caller nssa");

        let compile_out = Command::new(&lower_bin)
            .args([
                "compile-store-world-regalloc",
                "--canonical-linked-pcc",
                "--ssa",
            ])
            .arg(&caller_ssa_path)
            .arg("--callee-link-table")
            .arg(&link_table_path)
            .arg("--out-elf")
            .arg(&caller_elf_path)
            .arg("--out-alloc-map")
            .arg(&caller_map_path)
            .output()
            .expect("spawn noble-lower compile-store-world-regalloc for SwImportId caller");
        assert!(
            compile_out.status.success(),
            "noble-lower SwImportId compile failed: stdout={} stderr={}",
            String::from_utf8_lossy(&compile_out.stdout),
            String::from_utf8_lossy(&compile_out.stderr)
        );

        let raw_map_str = fs::read_to_string(&caller_map_path).expect("read map");
        let parsed_map =
            parse_regalloc_linked_alloc_map_data_only(&raw_map_str).expect("parse map");
        assert_eq!(parsed_map.callee_placements.len(), 1);
        assert_eq!(
            parsed_map.callee_placements[0].selector_kind,
            RegallocCalleeSelectorKindInput::SwImportId
        );
        assert_eq!(parsed_map.callee_placements[0].callee_hash, sw_import_hex);
        assert_eq!(
            parsed_map.callee_placements[0].raw_text_blake3,
            callee_raw_hash
        );

        // 4. Invoke the ACTUAL `noble-pcc verify-store-world-regalloc-pcc --independent-kernel`
        //    CLI binary and revalidate the ACTUAL serialized `release_receipt` JSON!
        let cli_out = Command::new(&pcc_bin)
            .arg("verify-store-world-regalloc-pcc")
            .arg("--ssa")
            .arg(&caller_ssa_path)
            .arg("--elf")
            .arg(&caller_elf_path)
            .arg("--alloc-map")
            .arg(&caller_map_path)
            .arg("--callee-store")
            .arg(&store_index_path)
            .arg("--expected-callee-store-blake3")
            .arg(&store_b3)
            .arg("--require-pinned-store")
            .arg("--proof-dir")
            .arg(&proof_dir)
            .arg("--lean-bin")
            .arg(DEFAULT_LEAN_BIN)
            .arg("--olean-dir")
            .arg(&base_olean_dir)
            .arg("--independent-kernel")
            .arg("--timeout-ms")
            .arg("300000")
            .output()
            .expect("spawn noble-pcc verify-store-world-regalloc-pcc CLI");
        let cli_stdout = String::from_utf8_lossy(&cli_out.stdout);
        let cli_stderr = String::from_utf8_lossy(&cli_out.stderr);
        assert!(
            cli_out.status.success(),
            "noble-pcc CLI SwImportId triple-kernel verify failed (exit {:?}):\nstdout:\n{cli_stdout}\nstderr:\n{cli_stderr}",
            cli_out.status.code()
        );

        let cli_json: serde_json::Value = serde_json::from_str(&cli_stdout)
            .expect("parse actual CLI JSON stdout of verify-store-world-regalloc-pcc");
        assert_eq!(cli_json["verified"], serde_json::json!(true));
        assert_eq!(cli_json["status"], serde_json::json!("verified"));
        assert_eq!(
            cli_json["verification_scope"],
            serde_json::json!(REGALLOC_VERIFICATION_SCOPE_LINKED)
        );
        assert_eq!(
            cli_json["trust_model"],
            serde_json::json!(RELEASE_TRUST_MODEL)
        );
        assert_eq!(cli_json["callee_count"], serde_json::json!(1));

        let rel_val = cli_json
            .get("release_receipt")
            .cloned()
            .expect("CLI JSON on triple-kernel release run MUST expose `release_receipt`");
        assert_eq!(rel_val["schema"], serde_json::json!(RELEASE_RECEIPT_SCHEMA));
        assert_eq!(
            rel_val["receipt_blake3"],
            cli_json["release_receipt_blake3"]
        );

        let elf_bytes = fs::read(&caller_elf_path).expect("read elf");
        let extracted = extract_elf_dynamic_symbol_text_loader_view_only(
            &elf_bytes,
            "sw_import_caller",
            MAX_PCC_LINKED_TEXT_BYTES,
        )
        .expect("extract elf text");
        let expected_artifact = *blake3::hash(&extracted.bytes).as_bytes();
        let ssa_b3 = cli_json["ssa_blake3"].as_str().expect("ssa_blake3");
        let alloc_b3 = cli_json["alloc_map_blake3"]
            .as_str()
            .expect("alloc_map_blake3");
        let stmt_b3 = cli_json["stmt_blake3"].as_str().expect("stmt_blake3");
        let subject = Subject::StoreWorldRegallocLinked {
            fn_name: "sw_import_caller".to_string(),
            ssa_blake3: decode_hex_32(ssa_b3, "ssa_blake3").expect("ssa hex"),
            alloc_map_blake3: decode_hex_32(alloc_b3, "alloc_map_blake3").expect("alloc hex"),
            elf_text_blake3: expected_artifact,
            stmt_blake3: decode_hex_32(stmt_b3, "stmt_blake3").expect("stmt hex"),
            callee_count: 1,
        };
        let closure_b3 = decode_hex_32(
            PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD_REGALLOC_LINKED,
            "source_closure",
        )
        .expect("closure hex");
        let expected_claim_id = subject.claim_id(&closure_b3);

        let untrusted_v2: UntrustedReceipt = serde_json::from_value(rel_val.clone())
            .expect("deserialize actual CLI release_receipt as UntrustedReceipt");
        let revalidated = untrusted_v2
            .revalidate_against(&ReleasePolicy::pinned_435(), expected_artifact, expected_claim_id)
            .expect("ACTUAL serialized CLI release_receipt MUST pass UntrustedReceipt::revalidate_against(&ReleasePolicy::pinned_435(), ...)");
        assert_eq!(revalidated.subject_kind(), "store_world_regalloc_linked");
        assert_eq!(revalidated.trust_model(), RELEASE_TRUST_MODEL);
        assert!(!revalidated.is_live_replayed());

        // Tampered serialized CLI v2 receipt MUST fail closed!
        let mut tampered_rel = rel_val;
        tampered_rel["con_ron_declarations_checked"] = serde_json::json!(0usize);
        let tampered_untrusted: UntrustedReceipt =
            serde_json::from_value(tampered_rel).expect("parse tampered");
        assert_eq!(
            tampered_untrusted
                .revalidate_against(&ReleasePolicy::pinned_435(), expected_artifact, expected_claim_id)
                .expect_err("tampered CLI v2 release_receipt MUST fail closed")
                .code,
            "E_RELEASE_RECEIPT_CON_RON_DECLS"
        );

        // 5. Non-release CLI run (without `--independent-kernel`, explicit base `.olean` BLAKE3 pins) MUST OMIT `release_receipt`!
        let olean_pins_csv = REGALLOC_LINKED_LEAN_MODULES
            .iter()
            .map(|m| {
                let bytes = fs::read(base_olean_dir.join(format!("{m}.olean")))
                    .expect("read cached linked base olean");
                format!("{m}={}", blake3::hash(&bytes).to_hex())
            })
            .collect::<Vec<_>>()
            .join(",");
        let dev_out = Command::new(&pcc_bin)
            .arg("verify-store-world-regalloc-pcc")
            .arg("--ssa")
            .arg(&caller_ssa_path)
            .arg("--elf")
            .arg(&caller_elf_path)
            .arg("--alloc-map")
            .arg(&caller_map_path)
            .arg("--callee-store")
            .arg(&store_index_path)
            .arg("--expected-callee-store-blake3")
            .arg(&store_b3)
            .arg("--proof-dir")
            .arg(&proof_dir)
            .arg("--lean-bin")
            .arg(DEFAULT_LEAN_BIN)
            .arg("--olean-dir")
            .arg(&base_olean_dir)
            .arg("--expected-olean-blake3")
            .arg(&olean_pins_csv)
            .arg("--timeout-ms")
            .arg("300000")
            .output()
            .expect("spawn non-release noble-pcc CLI");
        assert!(
            dev_out.status.success(),
            "non-release CLI verify failed: {}",
            String::from_utf8_lossy(&dev_out.stdout)
        );
        let dev_json: serde_json::Value =
            serde_json::from_slice(&dev_out.stdout).expect("parse non-release CLI JSON");
        assert!(
            dev_json.get("release_receipt").is_none(),
            "non-release CLI JSON MUST omit release_receipt"
        );
        assert_ne!(
            dev_json["trust_model"].as_str(),
            Some(RELEASE_TRUST_MODEL)
        );

        // 6. Reverse Cross-Domain Swap Negative Controls on the `SwImportId` caller!
        // (a) Swap `selector_kind` from `SwImportId` -> `RawTextBlake3` -> `E_PCC_REGALLOC_SELECTOR_MISMATCH`.
        {
            let mut swapped_map = parsed_map.clone();
            swapped_map.callee_placements[0].selector_kind =
                RegallocCalleeSelectorKindInput::RawTextBlake3;
            let neg_map = sandbox.root.join("neg_sw_import_to_raw_kind.map.json");
            fs::write(
                &neg_map,
                serde_json::to_string_pretty(&swapped_map).expect("ser"),
            )
            .expect("write");
            let err = run_verify_store_world_regalloc_pcc_with_release_receipt(
                &VerifyStoreWorldRegallocPccArgs {
                    ssa_path: caller_ssa_path.clone(),
                    elf_path: caller_elf_path.clone(),
                    alloc_map_path: neg_map,
                    out_lean: None,
                    elf_symbol: None,
                    callee_store: Some(store_index_path.clone()),
                    expected_callee_store_blake3: Some(store_b3.clone()),
                    require_pinned_store: true,
                    proof_dir: proof_dir.clone(),
                    lean_bin: PathBuf::from(DEFAULT_LEAN_BIN),
                    olean_dir: Some(base_olean_dir.clone()),
                    independent_kernel: true,
                    timeout_ms: 300_000,
                    trust: LeanTrustOptions::default(),
                },
            )
            .expect_err("SwImportId caller with RawTextBlake3 selector_kind MUST fail closed");
            assert_eq!(err.code, "E_PCC_REGALLOC_SELECTOR_MISMATCH", "err={err}");
        }

        // (b) Put `raw_text_blake3` into `callee_hash` while keeping `SwImportId` -> `E_PCC_REGALLOC_SELECTOR_MISMATCH`.
        {
            let mut swapped_hash = parsed_map.clone();
            swapped_hash.callee_placements[0].callee_hash = callee_raw_hash.clone();
            let neg_map = sandbox.root.join("neg_sw_import_raw_hash.map.json");
            fs::write(
                &neg_map,
                serde_json::to_string_pretty(&swapped_hash).expect("ser"),
            )
            .expect("write");
            let err = run_verify_store_world_regalloc_pcc_with_release_receipt(
                &VerifyStoreWorldRegallocPccArgs {
                    ssa_path: caller_ssa_path.clone(),
                    elf_path: caller_elf_path.clone(),
                    alloc_map_path: neg_map,
                    out_lean: None,
                    elf_symbol: None,
                    callee_store: Some(store_index_path.clone()),
                    expected_callee_store_blake3: Some(store_b3.clone()),
                    require_pinned_store: true,
                    proof_dir: proof_dir.clone(),
                    lean_bin: PathBuf::from(DEFAULT_LEAN_BIN),
                    olean_dir: Some(base_olean_dir.clone()),
                    independent_kernel: true,
                    timeout_ms: 300_000,
                    trust: LeanTrustOptions::default(),
                },
            )
            .expect_err("SwImportId placement carrying raw_text_blake3 MUST fail closed");
            assert_eq!(err.code, "E_PCC_REGALLOC_SELECTOR_MISMATCH", "err={err}");
        }

        // (c) Omitting store pin in release mode on `SwImportId` caller -> `E_PCC_CALLEE_STORE_PIN_REQUIRED`.
        {
            let err = run_verify_store_world_regalloc_pcc_with_release_receipt(
                &VerifyStoreWorldRegallocPccArgs {
                    ssa_path: caller_ssa_path,
                    elf_path: caller_elf_path,
                    alloc_map_path: caller_map_path,
                    out_lean: None,
                    elf_symbol: None,
                    callee_store: Some(store_index_path),
                    expected_callee_store_blake3: None,
                    require_pinned_store: false,
                    proof_dir,
                    lean_bin: PathBuf::from(DEFAULT_LEAN_BIN),
                    olean_dir: Some(base_olean_dir),
                    independent_kernel: true,
                    timeout_ms: 300_000,
                    trust: LeanTrustOptions::default(),
                },
            )
            .expect_err("unpinned store in release mode for SwImportId caller MUST fail closed");
            assert_eq!(err.code, "E_PCC_CALLEE_STORE_PIN_REQUIRED", "err={err}");
        }

        eprintln!(
            "[E2E-3 SW-IMPORT-ID + CLI-V2-RECEIPT] sw_import_id={sw_import_hex} \
             cli_v2_receipt_blake3={} revalidated=PASS reverse_swap_negatives=3/3",
            revalidated.receipt_blake3()
        );
    }
}
