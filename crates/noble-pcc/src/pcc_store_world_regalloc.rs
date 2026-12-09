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
use std::path::Path;

use serde::{Deserialize, Serialize};

use noble_ssa::ir::blake3_domain;
use noble_ssa::nssa_call_ir::{
    Blake3Hex, BuiltinCalleeKind, CalleeRegistry, LoadWidth, ResolvedCallee, ScalarBinOp,
};
use noble_ssa::nssa_store_world_ir::{
    compute_portable_store_world_prog_blake3, resolve_and_validate_builtin_callee, MemRegionClass,
    ResolvedStoreWorldCallee, ResolvedSwImport, StoreWidth, StoreWorldCalleeOrigin,
    StoreWorldCalleeRecord, StoreWorldCalleeStore, StoreWorldSsaProgram, StoreWorldStmt,
    UnifiedStoreWorldCallee,
};
use noble_ssa::os_roles::{
    ExactImportCatalog, OwnedEffectSet, ParamContractKind, PermitConsumptionSpec,
    PermitProductionSpec, PortableSwContract, SwImportId,
};
use noble_ssa::pcc_ssa::PccElfError;

use crate::pcc_elf::LeanTrustOptions;
use crate::pcc_store_world::{
    emit_builtin_linked_callee_entry, emit_lean_list_mem_proof, emit_sw_child_prog_pre_bytes,
    emit_sw_child_res_and_binding, fmt_lean_sw_entry_pre, fmt_lean_sw_stmt,
    format_lean_byte_chunks, resolve_sw_grandchild, validate_callee_store_pin,
    verify_and_read_sw_callee_olean_binding_with_trust, AdmittedStoreWorldCalleeOlean,
    AuthenticatedSwCalleeBinding, CanonicalStoreWorldCalleeIds,
};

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
    "8c34e3abfaea0ec0c8ee1d94073fc42e9e2832d3b9b2093d02909136e5b86234";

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
/// Domain tag for deriving portable StoreWorld `spec_id` values in `SwImportId` derivation.
pub const PCC_SW_STORE_PORTABLE_SPEC_DOMAIN: &str = "noble-sw-store-portable-spec/v1";

/// Canonical contract name for StoreWorld `SwImportId` derivation.
pub const PCC_SW_STORE_CANONICAL_CONTRACT_NAME: &str = "noble-sw-store-canonical-contract/v1";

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
pub struct CheckedCalleeStoreSnapshot {
    store: StoreWorldCalleeStore,
    store_blake3: String,
    pinned: bool,
}

impl CheckedCalleeStoreSnapshot {
    pub fn store(&self) -> &StoreWorldCalleeStore {
        &self.store
    }

    pub fn blake3(&self) -> &str {
        &self.store_blake3
    }

    pub fn is_pinned(&self) -> bool {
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
pub fn load_and_authenticate_callee_store_snapshot(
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
pub enum VerifiedLinkedCalleeKind {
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
pub struct VerifiedLinkedRegallocCallee {
    pub callee_idx: usize,
    pub target_offset: usize,
    pub static_stack_bytes: usize,
    pub kind: VerifiedLinkedCalleeKind,
}

/// Private-constructor validated linked regalloc plan + authenticated callees + transitive
/// `.olean`s (NO `Deserialize`, NO `Default`).
#[derive(Clone, Debug)]
pub struct ValidatedLinkedRegallocPlan {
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
    pub fn frame_bytes(&self) -> usize {
        self.frame_bytes
    }

    pub fn static_stack_bound_bytes(&self) -> usize {
        self.static_stack_bound_bytes
    }

    pub fn caller_text_len(&self) -> usize {
        self.caller_text_len
    }

    pub fn whole_linked_text_len(&self) -> usize {
        self.whole_linked_text_len
    }

    pub fn callees(&self) -> &[VerifiedLinkedRegallocCallee] {
        &self.callees
    }

    pub fn admitted_sw_oleans(&self) -> &[AdmittedStoreWorldCalleeOlean] {
        &self.admitted_sw_oleans
    }
}

/// Ordered element inside `raChildLinkedCallees_<tag>` audited structurally by `ExportDag`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RenderedTransitiveChildMeta {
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
pub enum RenderedDirectCalleeMeta {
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
pub struct RenderedChildBindingMeta {
    pub(crate) tag: String,
    pub(crate) binding_theorem: String,
    pub(crate) lean_callee_fn: String,
    pub target_offset: usize,
    pub(crate) raw_text_blake3: String,
    pub(crate) arity: usize,
    pub(crate) text_bytes: Vec<u8>,
    pub(crate) transitive_children: Vec<RenderedTransitiveChildMeta>,
}

/// Complete consumer-rendered linked regalloc Lean 4.35 module + metadata for `ExportDag` audit.
#[derive(Clone, Debug)]
pub struct RenderedRegallocLinkedModule {
    pub mod_name: String,
    pub lean_source: String,
    pub stmt_blake3: String,
    pub child_bindings: Vec<RenderedChildBindingMeta>,
    pub direct_callees: Vec<RenderedDirectCalleeMeta>,
    pub print_axioms_targets: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConsumerRegAllocPlan {
    slot_locs: Vec<LeanSlotLoc>,
    saved_callee_regs: Vec<LeanGpr>,
    frame_bytes: usize,
}

impl ConsumerRegAllocPlan {
    pub fn frame_bytes(&self) -> usize {
        self.frame_bytes
    }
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
pub struct ConsumerRegAllocProg {
    num_slots: usize,
    body: LeanRegAllocStmt,
    ret_slot: usize,
}

impl ConsumerRegAllocProg {
    pub fn num_slots(&self) -> usize {
        self.num_slots
    }
    pub fn ret_slot(&self) -> usize {
        self.ret_slot
    }
}

// ============================================================================
// Independent Consumer-Owned Verification of `alloc_map` Against `.nssa`
// ============================================================================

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

fn validate_callee_saved_pushed(
    callee_saved_pushed: &[String],
) -> Result<(Vec<LeanGpr>, BTreeSet<LeanGpr>), PccElfError> {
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
    Ok((saved_callee_regs, saved_set))
}

fn validate_const_folded_slot(
    idx: usize,
    arg_count: usize,
    value: u64,
    audit: &SlotAccessAudit,
    map_label: &str,
) -> Result<(), PccElfError> {
    if idx < arg_count {
        return Err(PccElfError::new(
            "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
            format!("entry argument slot {idx} cannot be const-folded"),
        ));
    }
    if audit.writes[idx] != 1
        || audit.written_in_cf[idx]
        || audit.read_before_const_def[idx]
        || audit.top_level_const[idx] != Some(value)
    {
        return Err(PccElfError::new(
            "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
            format!(
                "{map_label} claims slot {idx} is Const({value}), contradicting `.nssa` source audit"
            ),
        ));
    }
    Ok(())
}

fn validate_alloc_slot_gpr(
    idx: usize,
    reg: &str,
    saved_set: &BTreeSet<LeanGpr>,
) -> Result<LeanGpr, PccElfError> {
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
    Ok(gpr)
}

pub fn validate_and_build_consumer_plan_and_prog(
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
    let (saved_callee_regs, saved_set) = validate_callee_saved_pushed(callee_saved_pushed)?;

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
                let gpr = validate_alloc_slot_gpr(idx, reg, &saved_set)?;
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
                validate_const_folded_slot(idx, 4, *value, &audit, "alloc-map")?;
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

pub fn render_regalloc_pcc_lean_module(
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
pub fn validate_and_build_linked_regalloc_plan(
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
    let (saved_callee_regs, saved_set) = validate_callee_saved_pushed(callee_saved_pushed)?;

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
                let gpr = validate_alloc_slot_gpr(idx, reg, &saved_set)?;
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
                validate_const_folded_slot(idx, arg_count, *value, &audit, "linked alloc-map")?;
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
    let EmitRaSwChildBindingInput { mod_name, tag, target_offset, canon_ids, rec, sw_store } = input;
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

    let mut child_sw_entries: BTreeMap<usize, (String, usize, String, String, String)> = BTreeMap::new();
    for u in &unified {
        if let UnifiedStoreWorldCallee::StoreWorld(gc) = u {
            let (gc_rec, gc_target_off, gc_ids) = resolve_sw_grandchild(rec, gc, &offset_map, sw_store)?;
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

    emit_sw_child_prog_pre_bytes(
        out,
        &format!("-- Consumer-owned child binding & CalleeInterfaceHolds lift for `{}`\n", canon_ids.lean_module()),
        "ra",
        tag,
        parsed_prog,
        &rec.text_bytes,
        !child_sw_entries.is_empty(),
    )?;
    let mut child_res_proofs: Vec<String> = Vec::with_capacity(unified.len());
    let mut child_loc_frame_proofs: Vec<String> = Vec::with_capacity(unified.len());
    let mut transitive_children: Vec<RenderedTransitiveChildMeta> = Vec::with_capacity(unified.len());
    for (i, u) in unified.iter().enumerate() {
        let comma = if i + 1 < unified.len() { "," } else { "" };
        match u {
            UnifiedStoreWorldCallee::StoreWorld(gc) => {
                let (fn_ident, off, res_thm, frm_thm, gc_tag) = &child_sw_entries[&gc.callee_idx];
                out.push_str(&format!("  ({fn_ident} {off} ymmInit zmmHiInit kInit).linked{comma}\n"));
                child_res_proofs.push(format!("{res_thm} {off} ymmInit zmmHiInit kInit"));
                child_loc_frame_proofs.push(format!("⟨raChild_local_{gc_tag} ymmInit zmmHiInit kInit, {frm_thm} {off} ymmInit zmmHiInit kInit⟩"));
                transitive_children.push(RenderedTransitiveChildMeta::StoreWorld {
                    lean_callee_fn: fn_ident.clone(),
                    target_offset: *off,
                });
            }
            UnifiedStoreWorldCallee::Builtin(b) => {
                let off = offset_map.get(&b.callee_idx).copied().ok_or_else(|| {
                    PccElfError::new(
                        "E_PCC_SW_CALLEE_BINDING_MISMATCH",
                        format!("StoreWorld callee `{}` missing callee_target_offsets for builtin `{}`", rec.canonical_name, b.canonical_name),
                    )
                })?;
                let (kind, canon_rec) = resolve_and_validate_builtin_callee(b)
                    .map_err(|e| PccElfError::new("E_PCC_REGALLOC_CALLEE_HASH_MISMATCH", e.message))?;
                let raw_hex = Blake3Hex::parse(&canon_rec.raw_text_blake3)
                    .map_err(|e| PccElfError::new("E_PCC_REGALLOC_CALLEE_HASH_MISMATCH", e.message))?;
                if kind != BuiltinCalleeKind::Fnv1aHashU8 {
                    return Err(PccElfError::new(
                        "E_PCC_REGALLOC_UNSUPPORTED_CALLEE",
                        format!("unsupported transitive builtin callee `{kind:?}` inside `{}`", rec.canonical_name),
                    ));
                }
                let (_, res_prf) = emit_builtin_linked_callee_entry(out, kind, off, &raw_hex, comma, "")?;
                child_res_proofs.push(res_prf);
                child_loc_frame_proofs.push(format!(
                    "⟨(builtinCallee_fnv1a_satisfies_interface {off} \"{raw_hex}\").2.2, fnv1a_frame_preserving \"{raw_hex}\"⟩"
                ));
                transitive_children.push(RenderedTransitiveChildMeta::BuiltinFnv1a {
                    target_offset: off,
                    raw_text_blake3: raw_hex.as_str().to_string(),
                });
            }
        }
    }
    out.push_str("]\n\n");

    let binding_short = format!("sw_ra_callee_binding_{tag}");
    emit_sw_child_res_and_binding(out, ("ra", &binding_short, tag), target_offset, canon_ids, rec, &child_res_proofs);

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
    emit_lean_list_mem_proof(
        out,
        "e",
        "he",
        &format!("raChildLinkedCallees_{tag}, List.map_cons, List.map_nil"),
        &child_loc_frame_proofs,
        "    ",
        false,
    );
    out.push_str(&format!(
        "  obtain ⟨_, henvEq, hmemEq⟩ := evalStoreWorldStmt_local_rw\n\
         \x20\x20\x20\x20((raChildLinkedCallees_{tag} ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry)\n\
         \x20\x20\x20\x20readable writable hlocs raChildProg_{tag}.body (initSlotEnv a0 a1 a2 a3) m1 m2 hag hsafeStmt.2\n\
         \x20\x20refine ⟨hpre, ?_, ?_⟩\n\
         \x20\x20· simp only [storeWorldToCalleeContract, evalStoreWorldProg]\n\
         \x20\x20\x20\x20rw [henvEq]\n\
         \x20\x20· intro a ⟨r, hr, hin⟩\n\
         \x20\x20\x20\x20simp only [storeWorldToCalleeContract, evalStoreWorldProg]\n\
         \x20\x20\x20\x20exact hmemEq a ⟨r, List.mem_append.mpr (Or.inr hr), hin⟩\n\n\
         private theorem raChild_satisfies_interface_{tag}\n\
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
pub fn render_regalloc_linked_pcc_lean_module(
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
    fmt_lean_sw_stmt(parsed.body(), &mut out, 6);
    out.push_str("\n\n");

    out.push_str("def raEntryPre : StoreWorldEntryPre where\n");
    fmt_lean_sw_entry_pre(parsed.entry_pre(), &mut out)?;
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
    out.push_str(&format_lean_byte_chunks(elf_text_bytes));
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
    emit_lean_list_mem_proof(&mut out, "lc", "hlc", "raCallees", &iface_proofs, "  ", true);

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


