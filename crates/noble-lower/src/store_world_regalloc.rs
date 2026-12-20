#![forbid(unsafe_code)]
//! Register-Allocating x86-64 Codegen Optimizer for Leaf `StoreWorld` Programs (`noble-lower`).
//!
//! **Strict TCB Boundary (`AGENTS.md §3`):**
//! - This module is 100% **UNTRUSTED** and emits **ZERO** Lean source code, **ZERO** proof
//!   tactics, and **ZERO** authoritative theorem statements.
//! - Input: any valid leaf `StoreWorldSsaProgram` (zero `Call`/`CallSW` sites).
//! - Optimizations over the baseline stack-slot emitter (`store_world_emit.rs`):
//!   1. **Top-level constant propagation**: read-only single-assignment `SetConst` slots are
//!      folded directly into x86-64 immediates (`add/sub/and/or/xor/cmp r, imm8/imm32`,
//!      `shl/shr r, imm8`, `[base + disp8/disp32]`) and occupy 0 registers and 0 stack bytes.
//!   2. **Fused comparison-branch lowering (`cmp + jcc`)**: single-use comparison results
//!      consumed immediately by `IfNz` bypass `setcc`/`movzx`/spill/reload and branch directly
//!      on CPU flags (`je`/`jne`/`jb`/`jbe`/`ja`/`jae`/`jl`/`jle`/`jg`/`jge`).
//!   3. **Loop-aware live-range interval coloring**: computes conservative loop-extended live
//!      intervals `[first, last]` and loop-weighted frequencies, coloring non-overlapping slots
//!      into the 9 hardware registers (`r8, r9, r10, r11, rbx, r12, r13, r14, r15`), saving and
//!      restoring callee-saved registers (`rbx, r12, r13, r14, r15`) ONLY if actually allocated.
//!   4. **Color-reused compact `disp8` spill frame**: any spilled slots with disjoint live
//!      intervals share stack slots packed into `[rsp + 0..120]` (`disp8`, 4–5 B) instead of
//!      8-byte `disp32` loads/stores on every instruction.
//!   5. **Compact control-flow lowering**: `IfNz` with empty `then` or `else` omits the redundant
//!      unconditional jump; `ForLoop` keeps the loop iterator in a hardware register with direct
//!      `inc reg` and `cmp reg, imm/reg`.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use serde::{Deserialize, Serialize};

use noble_isa_lap::rewrite_opt::{
    optimize_x86_stream, X86RewriteOptResult, DEFAULT_REWRITE_STEP_BUDGET,
};
use noble_isa_lap::x86_typed::decode_stream_regalloc;
use noble_ssa::ir::blake3_domain;
use noble_ssa::nssa_call_ir::{
    Blake3Hex, CallError, CalleeOrigin, CalleeRegistry, LoadWidth, ResolvedCallee, ScalarBinOp,
};
use noble_ssa::nssa_store_world_ir::{
    parse_store_world_ssa, parse_store_world_ssa_with_sw_store, seq_sw_stmts, MemRegionClass,
    StoreWidth, StoreWorldCalleeStore, StoreWorldEntryPre, StoreWorldSsaProgram, StoreWorldStmt,
    SwLinkCalleeInput, SwLinkInputTable, UnifiedStoreWorldCallee, WritableTableExtent,
    MAX_STORE_WORLD_SSA_BYTES, MAX_SW_NESTING_DEPTH, MAX_SW_SLOTS, MAX_SW_STATIC_STACK_BYTES,
    STORE_WORLD_SSA_DOMAIN,
};
use noble_ssa::pcc_ssa::hash_pcc_text_bytes;

use crate::nssa_call_emit::{package_linked_pic_elf64_so, ExportedTextSymbol};
use crate::store_world_emit::CompiledStoreWorldArtifact;
use crate::store_world_locations::{
    live_before, location_report, no_fold, ConstFold, EmittedLoop, ImageFacts, LocationReport,
    LoopHeadReport, SlotLocation, SlotLocationEntry, LOCATIONS_SCHEMA,
};
use crate::x86_typed::{
    assemble_linked_text, AluOp, AsmProgram, BranchRelaxPolicy, CallSiteId, CondCode, DispKind,
    Gpr, LabelId, MemWidth, RegAllocInst, ShiftOp, SpillDisp, SubWidth, X86EncodeError,
};

/// Maximum canonical linked register-allocation frame size (matching `X86_64RegAllocLinkedSem.lean`).
pub const MAX_CANONICAL_LINKED_FRAME_BYTES: usize = 32_768;

/// Schema identifier for canonical linked register-allocation maps (strictly data-only; zero Lean/proof fields).
pub const REGALLOC_LINKED_MAP_SCHEMA: &str = "noble-regalloc-linked-map/v1";

/// Accurate signed-displacement check for `[rbp - off]` (`disp8` encodes `-128..=-1`, so `off = 128`
/// encodes as `0x80` 4-byte `disp8` and `136` is the first 8-byte-aligned wide `disp32` spill).
pub fn spill_off_fits_disp8(off: u32) -> bool {
    i32::try_from(off)
        .ok()
        .and_then(i32::checked_neg)
        .is_some_and(|neg| i8::try_from(neg).is_ok())
}

/// Code-generation mode for the register-allocating `StoreWorld` backend.
/// - `OptimizedLeaf`: compact peephole lowering (`FusedCond`, immediate folding, compact `IfNz`).
/// - `CanonicalLinkedPcc`: exact bit-for-bit byte grammar validated by
///   `X86_64RegAllocLinkedSem.validateRALinked` (zero `FusedCond`, canonical scratch sequences,
///   explicit `E9` on `IfNz`, signed `-128` `0x80` & wide `disp32` spills, wide `sub/add rsp, imm32`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum RegallocEmitMode {
    OptimizedLeaf,
    CanonicalLinkedPcc,
}

/// Typed selector domain identifying how a placed callee hash binds to caller `call` / `call_sw` sites.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum RegallocCalleeSelectorKind {
    SwImportId,
    RawTextBlake3,
}

/// Allocatable register pool: caller-saved `r8..r11` first (zero save/restore cost),
/// then callee-saved `rbx, r12..r15` (saved/restored ONLY if allocated).
const ALLOCATABLE_REGS: [Gpr; 9] = [
    Gpr::R8,
    Gpr::R9,
    Gpr::R10,
    Gpr::R11,
    Gpr::Rbx,
    Gpr::R12,
    Gpr::R13,
    Gpr::R14,
    Gpr::R15,
];

/// Entry argument registers under System V AMD64 (`StoreWorld` 4-arg ABI).
const ARG_REGS: [Gpr; 4] = [Gpr::Rdi, Gpr::Rsi, Gpr::Rdx, Gpr::Rcx];

/// Full System V AMD64 integer register arguments (`rdi, rsi, rdx, rcx, r8, r9`) for 5..=6-arg
/// leaf scalar kernels.
const SYSV_ARG_REGS: [Gpr; 6] = [
    Gpr::Rdi,
    Gpr::Rsi,
    Gpr::Rdx,
    Gpr::Rcx,
    Gpr::R8,
    Gpr::R9,
];

/// Assigned storage location for a `StoreWorld` SSA slot.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SlotLoc {
    Const(u64),
    FusedCond,
    Reg(Gpr),
    Stack(u32),
    Dead,
}

/// Serializable per-slot storage assignment aligned with `X86_64RegAllocSem.lean`
/// (`SlotLoc.reg` vs `SlotLoc.spill disp8`, plus compile-time folded/dead slots).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum RegallocSlotLocation {
    Reg { reg: String },
    Spill { disp8: u32, fits_disp8: bool },
    Const { value: u64 },
    FusedCond,
    Dead,
}

/// Single slot entry in [`RegallocAllocationMap`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct RegallocSlotEntry {
    pub slot: usize,
    #[serde(flatten)]
    pub location: RegallocSlotLocation,
}

/// Exportable register-allocation map aligned with `X86_64RegAllocSem.lean` (`RegAllocPlan`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct RegallocAllocationMap {
    pub schema: String,
    pub fn_name: String,
    pub ssa_blake3: String,
    pub num_slots: usize,
    pub ret_slot: usize,
    pub slot_locations: Vec<RegallocSlotEntry>,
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

/// Output file paths written by `noble-lower compile-store-world-regalloc`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct RegallocCliOutputs {
    pub elf_path: Option<String>,
    pub bin_path: Option<String>,
    pub alloc_map_path: Option<String>,
    pub locations_path: Option<String>,
}

/// Clean JSON CLI output for `noble-lower compile-store-world-regalloc`.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct RegallocCliOutput {
    pub schema: String,
    pub status: String,
    pub trust_role: String,
    pub fn_name: String,
    pub ssa_blake3: String,
    pub regalloc_text_len: usize,
    pub baseline_text_len: usize,
    pub size_reduction_pct: f64,
    pub compression_ratio: f64,
    pub regalloc_frame_bytes: usize,
    pub baseline_frame_bytes: usize,
    pub regalloc_text_blake3: String,
    pub raw_text_blake3: String,
    pub elf_blake3: String,
    pub regs_allocated: usize,
    pub spilled_slots: usize,
    pub spill_frame_slots: usize,
    pub const_folded_slots: usize,
    pub fused_cond_slots: usize,
    pub dead_slots: usize,
    pub callee_saved_pushed: Vec<String>,
    pub static_stack_bound_bytes: usize,
    pub outputs: RegallocCliOutputs,
}

/// Compiled register-allocated `StoreWorld` artifact (executable PIC ELF64 `.so` + diagnostics).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct RegallocStoreWorldArtifact {
    pub program: String,
    pub fn_name: String,
    pub ssa_blake3: String,
    pub num_slots: usize,
    pub reg_allocated_slots: usize,
    pub const_folded_slots: usize,
    pub fused_cond_slots: usize,
    pub spilled_slots: usize,
    pub spill_frame_slots: usize,
    pub dead_slots: usize,
    pub saved_callee_regs: Vec<String>,
    pub frame_bytes: usize,
    pub static_stack_bound_bytes: usize,
    pub text_len: usize,
    pub text_blake3: String,
    pub raw_text_blake3: String,
    pub elf_blake3: String,
    pub stmt_count: usize,
    pub alloc_map: RegallocAllocationMap,
    /// Value-location report for the image (written by `--out-locations`).
    #[serde(skip)]
    pub locations: LocationReport,
    #[serde(skip)]
    pub text_bytes: Vec<u8>,
    #[serde(skip)]
    pub elf_bytes: Vec<u8>,
}

/// Canonical PIC `.text` base virtual address emitted by `package_linked_pic_elf64_so`.
pub const REGALLOC_LINKED_TEXT_BASE_VADDR: u64 = 0x1000;

/// Backend ABI kind of a placed callee linked under the common StoreWorld System V ABI contract
/// (`rdi, rsi, rdx, rcx -> rax`, 16-byte pre-call `rsp` alignment, callee-saved preservation).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum RegallocCalleeAbiKind {
    StackStoreWorld,
    RegallocStoreWorld,
    BuiltinLeaf,
}

/// Untrusted linker input for a separately compiled callee invoked via `call` / `call_sw`.
/// Carries ZERO verification flags, ZERO proof digests, and ZERO Lean identifiers.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct RegallocCalleeInput {
    pub callee_idx: usize,
    pub name: String,
    pub selector_kind: RegallocCalleeSelectorKind,
    pub abi_kind: RegallocCalleeAbiKind,
    /// Exact 64-hex hash matching the AST's `Call`/`CallSW` `callee_hash`
    /// (`raw_text_blake3` for v1/builtin links or portable `SwImportId` for v2 links).
    pub callee_hash: String,
    pub ssa_blake3: String,
    pub raw_text_blake3: String,
    pub text_blake3: String,
    pub arity: usize,
    pub static_stack_bytes: usize,
    pub text_bytes: Vec<u8>,
}

impl RegallocCalleeInput {
    /// Construct an untrusted link input from a leaf register-allocated artifact.
    pub fn from_regalloc_leaf(
        callee_idx: usize,
        callee_hash: impl Into<String>,
        arity: usize,
        art: &RegallocStoreWorldArtifact,
    ) -> Self {
        let callee_hash = callee_hash.into();
        let selector_kind = if callee_hash == art.raw_text_blake3 {
            RegallocCalleeSelectorKind::RawTextBlake3
        } else {
            RegallocCalleeSelectorKind::SwImportId
        };
        Self {
            callee_idx,
            name: art.fn_name.clone(),
            selector_kind,
            abi_kind: RegallocCalleeAbiKind::RegallocStoreWorld,
            callee_hash,
            ssa_blake3: art.ssa_blake3.clone(),
            raw_text_blake3: art.raw_text_blake3.clone(),
            text_blake3: art.text_blake3.clone(),
            arity,
            static_stack_bytes: art.static_stack_bound_bytes,
            text_bytes: art.text_bytes.clone(),
        }
    }

    /// Construct an untrusted link input from a linked register-allocated artifact.
    pub fn from_regalloc_linked(
        callee_idx: usize,
        callee_hash: impl Into<String>,
        arity: usize,
        art: &RegallocLinkedArtifact,
    ) -> Self {
        let callee_hash = callee_hash.into();
        let selector_kind = if callee_hash == art.raw_linked_text_blake3 {
            RegallocCalleeSelectorKind::RawTextBlake3
        } else {
            RegallocCalleeSelectorKind::SwImportId
        };
        Self {
            callee_idx,
            name: art.fn_name.clone(),
            selector_kind,
            abi_kind: RegallocCalleeAbiKind::RegallocStoreWorld,
            callee_hash,
            ssa_blake3: art.ssa_blake3.clone(),
            raw_text_blake3: art.raw_linked_text_blake3.clone(),
            text_blake3: art.linked_text_blake3.clone(),
            arity,
            static_stack_bytes: art.static_stack_bound_bytes,
            text_bytes: art.linked_text_bytes.clone(),
        }
    }

    /// Construct an untrusted link input from a canonical stack-ABI `StoreWorld` artifact.
    pub fn from_stack_store_world(
        callee_idx: usize,
        callee_hash: impl Into<String>,
        arity: usize,
        art: &CompiledStoreWorldArtifact,
    ) -> Self {
        let callee_hash = callee_hash.into();
        let selector_kind = if callee_hash == art.raw_linked_text_blake3 {
            RegallocCalleeSelectorKind::RawTextBlake3
        } else {
            RegallocCalleeSelectorKind::SwImportId
        };
        Self {
            callee_idx,
            name: art.fn_name.clone(),
            selector_kind,
            abi_kind: RegallocCalleeAbiKind::StackStoreWorld,
            callee_hash,
            ssa_blake3: art.ssa_blake3.clone().unwrap_or_default(),
            raw_text_blake3: art.raw_linked_text_blake3.clone(),
            text_blake3: art.linked_text_blake3.clone(),
            arity,
            static_stack_bytes: art.static_stack_bound_bytes,
            text_bytes: art.linked_text_bytes.clone(),
        }
    }

    /// Construct an untrusted link input from a [`SwLinkCalleeInput`] DTO (zero proof fields).
    pub fn from_sw_link_input(
        callee_idx: usize,
        abi_kind: RegallocCalleeAbiKind,
        inp: &SwLinkCalleeInput,
    ) -> Self {
        let SwLinkCalleeInput {
            canonical_name,
            import_id_hex,
            depth: _,
            arity,
            frame_bytes: _,
            static_stack_bytes,
            isa_required: _,
            ssa_blake3,
            raw_text_blake3,
            text_blake3,
            text_bytes,
            body_subranges: _,
            callee_target_offsets: _,
            entry_pre: _,
            dependency_sw_hashes: _,
        } = inp;
        let (selector_kind, callee_hash) = match import_id_hex {
            Some(h) => (RegallocCalleeSelectorKind::SwImportId, h.as_str().to_string()),
            None => (
                RegallocCalleeSelectorKind::RawTextBlake3,
                raw_text_blake3.as_str().to_string(),
            ),
        };
        Self {
            callee_idx,
            name: canonical_name.clone(),
            selector_kind,
            abi_kind,
            callee_hash,
            ssa_blake3: ssa_blake3.as_str().to_string(),
            raw_text_blake3: raw_text_blake3.as_str().to_string(),
            text_blake3: text_blake3.as_str().to_string(),
            arity: *arity,
            static_stack_bytes: *static_stack_bytes,
            text_bytes: text_bytes.clone(),
        }
    }
}

/// Placed callee layout record emitted for the independent linked validator.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct RegallocPlacedCallee {
    pub callee_idx: usize,
    pub name: String,
    pub selector_kind: RegallocCalleeSelectorKind,
    pub abi_kind: RegallocCalleeAbiKind,
    pub callee_hash: String,
    pub ssa_blake3: String,
    pub raw_text_blake3: String,
    pub text_blake3: String,
    pub target_offset: usize,
    pub target_vaddr: u64,
    pub byte_len: usize,
    pub arity: usize,
    pub static_stack_bytes: usize,
}

/// Canonical linked per-slot storage home aligned 1-to-1 with `X86_64RegAllocLinkedSem.RALinkedSlotLoc`
/// (zero `FusedCond`, zero `Dead`, explicit `disp: u32` never inferred from `fits_disp8`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum RegallocLinkedSlotLocation {
    Reg { reg: String },
    Spill { disp: u32, fits_disp8: bool },
    Const { value: u64 },
}

/// Single slot entry in [`RegallocLinkedAllocationMap`] (`noble-regalloc-linked-map/v1`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct RegallocLinkedSlotEntry {
    pub slot: usize,
    #[serde(flatten)]
    pub location: RegallocLinkedSlotLocation,
}

/// Strictly data-only placed callee descriptor in [`RegallocLinkedAllocationMap`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct RegallocLinkedCalleePlacement {
    pub callee_idx: usize,
    pub name: String,
    pub selector_kind: RegallocCalleeSelectorKind,
    pub callee_hash: String,
    pub abi_kind: RegallocCalleeAbiKind,
    pub target_offset: usize,
    pub byte_len: usize,
    pub arity: usize,
    pub static_stack_bytes: usize,
    pub raw_text_blake3: String,
}

/// Strictly data-only `noble-regalloc-linked-map/v1` allocation & callee-placement map
/// emitted by `RegallocEmitMode::CanonicalLinkedPcc` (ZERO Lean source, ZERO tactics,
/// ZERO proof claims).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct RegallocLinkedAllocationMap {
    pub schema: String,
    pub emit_mode: RegallocEmitMode,
    pub fn_name: String,
    pub ssa_blake3: String,
    pub arg_count: usize,
    pub num_slots: usize,
    pub ret_slot: usize,
    pub slot_locations: Vec<RegallocLinkedSlotEntry>,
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
    pub callee_placements: Vec<RegallocLinkedCalleePlacement>,
}

/// Clean JSON CLI output for `noble-lower compile-store-world-regalloc --canonical-linked-pcc`
/// (and linked callee-table / callee-store invocations).
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct RegallocLinkedCliOutput {
    pub schema: String,
    pub status: String,
    pub trust_role: String,
    pub emit_mode: RegallocEmitMode,
    pub fn_name: String,
    pub ssa_blake3: String,
    pub caller_len: usize,
    pub linked_text_len: usize,
    pub baseline_caller_len: usize,
    pub baseline_linked_text_len: usize,
    pub caller_size_reduction_pct: f64,
    pub linked_size_reduction_pct: f64,
    pub regalloc_frame_bytes: usize,
    pub baseline_frame_bytes: usize,
    pub max_spill_off: u32,
    pub wide_spills_triggered: bool,
    pub caller_stack_bytes: usize,
    pub max_child_call_stack_bytes: usize,
    pub static_stack_bound_bytes: usize,
    pub pre_call_rsp_16_aligned: bool,
    pub caller_blake3: String,
    pub raw_caller_blake3: String,
    pub linked_text_blake3: String,
    pub raw_linked_text_blake3: String,
    pub elf_blake3: String,
    pub regs_allocated: usize,
    pub spilled_slots: usize,
    pub spill_frame_slots: usize,
    pub const_folded_slots: usize,
    pub fused_cond_slots: usize,
    pub dead_slots: usize,
    pub call_site_count: usize,
    pub callee_saved_pushed: Vec<String>,
    pub callee_placements: Vec<RegallocLinkedCalleePlacement>,
    pub outputs: RegallocCliOutputs,
}

/// Per-call-site metadata emitted for the independent linked regalloc validator.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct RegallocLinkedCallSite {
    pub call_offset: usize,
    pub target_offset: usize,
    pub target_vaddr: u64,
    pub disp32: i32,
    pub callee_idx: usize,
    pub callee_name: String,
    pub abi_kind: RegallocCalleeAbiKind,
    pub callee_blake3: String,
    pub arg_homes: Vec<RegallocSlotEntry>,
    pub dst_home: RegallocSlotEntry,
    pub live_across_homes: Vec<RegallocSlotEntry>,
    pub callee_peak_stack: usize,
}

/// Compiled & linked register-allocated `StoreWorld` artifact supporting `call` / `call_sw`.
/// Strictly untrusted: emits ZERO Lean source code, ZERO tactics, and ZERO proof claims.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct RegallocLinkedArtifact {
    pub program: String,
    pub emit_mode: RegallocEmitMode,
    pub fn_name: String,
    pub ssa_blake3: String,
    pub num_slots: usize,
    pub reg_allocated_slots: usize,
    pub const_folded_slots: usize,
    pub fused_cond_slots: usize,
    pub spilled_slots: usize,
    pub spill_frame_slots: usize,
    pub dead_slots: usize,
    pub saved_callee_regs: Vec<String>,
    pub frame_bytes: usize,
    pub max_spill_off: u32,
    pub wide_spills_triggered: bool,
    pub caller_stack_bytes: usize,
    pub max_child_call_stack_bytes: usize,
    pub static_stack_bound_bytes: usize,
    pub pre_call_rsp_16_aligned: bool,
    pub caller_len: usize,
    pub linked_text_len: usize,
    pub caller_blake3: String,
    pub raw_caller_blake3: String,
    pub linked_text_blake3: String,
    pub raw_linked_text_blake3: String,
    pub elf_blake3: String,
    pub stmt_count: usize,
    pub call_site_count: usize,
    pub alloc_map: RegallocAllocationMap,
    pub linked_alloc_map: Option<RegallocLinkedAllocationMap>,
    pub callees: Vec<RegallocPlacedCallee>,
    pub call_sites: Vec<RegallocLinkedCallSite>,
    /// Value-location report (`noble-store-world-locations/v2`) for the caller image when compiled
    /// from a `StoreWorldSsaProgram`.
    #[serde(skip)]
    pub locations: Option<LocationReport>,
    #[serde(skip)]
    pub caller_bytes: Vec<u8>,
    #[serde(skip)]
    pub linked_text_bytes: Vec<u8>,
    #[serde(skip)]
    pub elf_bytes: Vec<u8>,
}

/// Verify System V AMD64 16-byte pre-call `rsp` alignment invariant and compute caller stack bytes.
/// On entry `rsp0 % 16 == 8`; for every `call rel32` to observe `rsp % 16 == 0`, the total prologue
/// subtraction (`8 * saved_callee_regs_len + (if frame_bytes > 0 { 8 + frame_bytes } else { 0 })`)
/// MUST satisfy `caller_stack_bytes % 16 == 8` whenever `has_calls` is true.
pub fn verify_pre_call_rsp_alignment(
    saved_callee_regs_len: usize,
    frame_bytes: usize,
    has_calls: bool,
) -> Result<usize, CallError> {
    if !frame_bytes.is_multiple_of(8) {
        return Err(CallError::new(
            "E_REGALLOC_STACK_ALIGNMENT",
            format!("frame_bytes ({frame_bytes}) must be a multiple of 8"),
        ));
    }
    let saved_bytes = saved_callee_regs_len.checked_mul(8).ok_or_else(|| {
        CallError::new(
            "E_REGALLOC_STACK_OVERFLOW",
            "saved callee-saved stack size overflow",
        )
    })?;
    let frame_stack_bytes = if frame_bytes > 0 {
        frame_bytes.checked_add(8).ok_or_else(|| {
            CallError::new(
                "E_REGALLOC_STACK_OVERFLOW",
                "frame stack size overflow",
            )
        })?
    } else {
        0
    };
    let caller_stack_bytes = saved_bytes.checked_add(frame_stack_bytes).ok_or_else(|| {
        CallError::new(
            "E_REGALLOC_STACK_OVERFLOW",
            "caller stack size overflow",
        )
    })?;
    if has_calls && caller_stack_bytes % 16 != 8 {
        return Err(CallError::new(
            "E_REGALLOC_STACK_ALIGNMENT",
            format!(
                "pre-call RSP misaligned: caller_stack_bytes={caller_stack_bytes} (mod 16 = {}, expected 8)",
                caller_stack_bytes % 16
            ),
        ));
    }
    Ok(caller_stack_bytes)
}

/// Construct the clean CLI JSON summary comparing register-allocated codegen against baseline.
pub fn build_regalloc_cli_output(
    artifact: &RegallocStoreWorldArtifact,
    baseline_text_len: usize,
    baseline_frame_bytes: usize,
    outputs: RegallocCliOutputs,
) -> RegallocCliOutput {
    let size_reduction_pct = if baseline_text_len > 0 {
        ((baseline_text_len as f64 - artifact.text_len as f64) * 100.0)
            / (baseline_text_len as f64)
    } else {
        0.0
    };
    let compression_ratio = if artifact.text_len > 0 {
        (baseline_text_len as f64) / (artifact.text_len as f64)
    } else {
        0.0
    };
    RegallocCliOutput {
        schema: "noble-lower-compile-store-world-regalloc/v1".to_string(),
        status: "ok".to_string(),
        trust_role: "untrusted_compiler_zero_lean_emission".to_string(),
        fn_name: artifact.fn_name.clone(),
        ssa_blake3: artifact.ssa_blake3.clone(),
        regalloc_text_len: artifact.text_len,
        baseline_text_len,
        size_reduction_pct,
        compression_ratio,
        regalloc_frame_bytes: artifact.frame_bytes,
        baseline_frame_bytes,
        regalloc_text_blake3: artifact.text_blake3.clone(),
        raw_text_blake3: artifact.raw_text_blake3.clone(),
        elf_blake3: artifact.elf_blake3.clone(),
        regs_allocated: artifact.reg_allocated_slots,
        spilled_slots: artifact.spilled_slots,
        spill_frame_slots: artifact.spill_frame_slots,
        const_folded_slots: artifact.const_folded_slots,
        fused_cond_slots: artifact.fused_cond_slots,
        dead_slots: artifact.dead_slots,
        callee_saved_pushed: artifact.saved_callee_regs.clone(),
        static_stack_bound_bytes: artifact.static_stack_bound_bytes,
        outputs,
    }
}

/// Construct the clean CLI JSON summary for `--canonical-linked-pcc` / linked register allocation.
pub fn build_regalloc_linked_cli_output(
    artifact: &RegallocLinkedArtifact,
    baseline_caller_len: usize,
    baseline_linked_text_len: usize,
    baseline_frame_bytes: usize,
    outputs: RegallocCliOutputs,
) -> RegallocLinkedCliOutput {
    let caller_size_reduction_pct = if baseline_caller_len > 0 {
        ((baseline_caller_len as f64 - artifact.caller_len as f64) * 100.0)
            / (baseline_caller_len as f64)
    } else {
        0.0
    };
    let linked_size_reduction_pct = if baseline_linked_text_len > 0 {
        ((baseline_linked_text_len as f64 - artifact.linked_text_len as f64) * 100.0)
            / (baseline_linked_text_len as f64)
    } else {
        0.0
    };
    let callee_placements = artifact
        .callees
        .iter()
        .map(|c| RegallocLinkedCalleePlacement {
            callee_idx: c.callee_idx,
            name: c.name.clone(),
            selector_kind: c.selector_kind,
            callee_hash: c.callee_hash.clone(),
            abi_kind: c.abi_kind,
            target_offset: c.target_offset,
            byte_len: c.byte_len,
            arity: c.arity,
            static_stack_bytes: c.static_stack_bytes,
            raw_text_blake3: c.raw_text_blake3.clone(),
        })
        .collect();
    RegallocLinkedCliOutput {
        schema: "noble-lower-compile-store-world-regalloc-linked/v1".to_string(),
        status: "ok".to_string(),
        trust_role: "untrusted_compiler_zero_lean_emission".to_string(),
        emit_mode: artifact.emit_mode,
        fn_name: artifact.fn_name.clone(),
        ssa_blake3: artifact.ssa_blake3.clone(),
        caller_len: artifact.caller_len,
        linked_text_len: artifact.linked_text_len,
        baseline_caller_len,
        baseline_linked_text_len,
        caller_size_reduction_pct,
        linked_size_reduction_pct,
        regalloc_frame_bytes: artifact.frame_bytes,
        baseline_frame_bytes,
        max_spill_off: artifact.max_spill_off,
        wide_spills_triggered: artifact.wide_spills_triggered,
        caller_stack_bytes: artifact.caller_stack_bytes,
        max_child_call_stack_bytes: artifact.max_child_call_stack_bytes,
        static_stack_bound_bytes: artifact.static_stack_bound_bytes,
        pre_call_rsp_16_aligned: artifact.pre_call_rsp_16_aligned,
        caller_blake3: artifact.caller_blake3.clone(),
        raw_caller_blake3: artifact.raw_caller_blake3.clone(),
        linked_text_blake3: artifact.linked_text_blake3.clone(),
        raw_linked_text_blake3: artifact.raw_linked_text_blake3.clone(),
        elf_blake3: artifact.elf_blake3.clone(),
        regs_allocated: artifact.reg_allocated_slots,
        spilled_slots: artifact.spilled_slots,
        spill_frame_slots: artifact.spill_frame_slots,
        const_folded_slots: artifact.const_folded_slots,
        fused_cond_slots: artifact.fused_cond_slots,
        dead_slots: artifact.dead_slots,
        call_site_count: artifact.call_site_count,
        callee_saved_pushed: artifact.saved_callee_regs.clone(),
        callee_placements,
        outputs,
    }
}

/// Borrowed view over a `StoreWorld` program (either `StoreWorldSsaProgram` or link-table-parsed).
struct RegallocProgRef<'a> {
    fn_name: &'a str,
    ssa_blake3: &'a str,
    arity: usize,
    num_slots: usize,
    ret_slot: usize,
    body: &'a StoreWorldStmt,
}

impl<'a> RegallocProgRef<'a> {
    fn from_program(prog: &'a StoreWorldSsaProgram) -> Self {
        Self {
            fn_name: prog.fn_name(),
            ssa_blake3: prog.ssa_blake3(),
            arity: prog.arity(),
            num_slots: prog.num_slots(),
            ret_slot: prog.ret_slot(),
            body: prog.body(),
        }
    }
}

// ============================================================================
// Pass 1: Slot Usage Frequency, Constant/Branch Fusion & Interval Coloring
// ============================================================================

fn is_cmp_op(op: ScalarBinOp) -> bool {
    matches!(
        op,
        ScalarBinOp::Eq
            | ScalarBinOp::Ne
            | ScalarBinOp::Ult
            | ScalarBinOp::Ule
            | ScalarBinOp::Slt
            | ScalarBinOp::Sle
    )
}

fn flatten_pairs<'a>(stmt: &'a StoreWorldStmt, out: &mut Vec<&'a StoreWorldStmt>) {
    match stmt {
        StoreWorldStmt::Pair(a, b) => {
            flatten_pairs(a, out);
            flatten_pairs(b, out);
        }
        StoreWorldStmt::Nop => {}
        other => out.push(other),
    }
}

struct RegallocLoopRecord {
    loop_start: usize,
    loop_end: usize,
    iter_slot: usize,
    count_slot: usize,
    touched: Vec<usize>,
    upward_exposed: BTreeSet<usize>,
}

/// Computes `(uevar, must_def, may_break)` via exact structured dataflow over `StoreWorldStmt`:
/// - `uevar`: slots for which there exists an execution path from entry of `stmt` to a read
///   of the slot without an intervening unconditional write (upward-exposed uses).
/// - `must_def`: slots unconditionally written along every non-breaking path through `stmt`.
/// - `may_break`: whether `stmt` may execute `BreakIf` targeting the enclosing loop.
fn compute_uevar_mustdef_regalloc(stmt: &StoreWorldStmt) -> (BTreeSet<usize>, BTreeSet<usize>, bool) {
    let mut ue = BTreeSet::new();
    let mut md = BTreeSet::new();
    match stmt {
        StoreWorldStmt::Nop => (ue, md, false),
        StoreWorldStmt::SetConst { dst, .. } => {
            md.insert(*dst);
            (ue, md, false)
        }
        StoreWorldStmt::Copy { dst, src } => {
            ue.insert(*src);
            md.insert(*dst);
            (ue, md, false)
        }
        StoreWorldStmt::BinOp { dst, lhs, rhs, .. } => {
            ue.insert(*lhs);
            ue.insert(*rhs);
            md.insert(*dst);
            (ue, md, false)
        }
        StoreWorldStmt::Load { dst, base, idx, .. }
        | StoreWorldStmt::LoadBE { dst, base, idx, .. } => {
            ue.insert(*base);
            ue.insert(*idx);
            md.insert(*dst);
            (ue, md, false)
        }
        StoreWorldStmt::Store { base, idx, val, .. }
        | StoreWorldStmt::StoreBE { base, idx, val, .. } => {
            ue.insert(*base);
            ue.insert(*idx);
            ue.insert(*val);
            (ue, md, false)
        }
        StoreWorldStmt::Call { dst, args, .. } | StoreWorldStmt::CallSW { dst, args, .. } => {
            for &a in args {
                ue.insert(a);
            }
            md.insert(*dst);
            (ue, md, false)
        }
        StoreWorldStmt::BreakIf { cond_slot } => {
            ue.insert(*cond_slot);
            (ue, md, true)
        }
        StoreWorldStmt::Pair(a, b) => {
            let (mut ue_a, mut md_a, brk_a) = compute_uevar_mustdef_regalloc(a);
            let (ue_b, md_b, brk_b) = compute_uevar_mustdef_regalloc(b);
            for r in ue_b {
                if !md_a.contains(&r) {
                    ue_a.insert(r);
                }
            }
            if !brk_a {
                md_a.extend(md_b);
            }
            (ue_a, md_a, brk_a || brk_b)
        }
        StoreWorldStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => {
            let (ue_t, md_t, brk_t) = compute_uevar_mustdef_regalloc(then_body);
            let (ue_e, md_e, brk_e) = compute_uevar_mustdef_regalloc(else_body);
            ue.insert(*cond);
            ue.extend(ue_t);
            ue.extend(ue_e);
            if !brk_t && !brk_e {
                for d in md_t {
                    if md_e.contains(&d) {
                        md.insert(d);
                    }
                }
            }
            (ue, md, brk_t || brk_e)
        }
        StoreWorldStmt::ForLoop {
            count_slot,
            iter_slot,
            body,
        } => {
            let (ue_b, _md_b, _brk_b) = compute_uevar_mustdef_regalloc(body);
            ue.insert(*count_slot);
            for r in ue_b {
                if r != *iter_slot {
                    ue.insert(r);
                }
            }
            // Inner loop may run 0 times (must_def is empty) and inner BreakIf targets inner loop.
            (ue, md, false)
        }
    }
}

struct SlotAnalysis {
    reads: Vec<usize>,
    writes: Vec<usize>,
    weighted_uses: Vec<u64>,
    written_in_cf: Vec<bool>,
    first_pos: Vec<usize>,
    last_pos: Vec<usize>,
    write_positions: Vec<Vec<usize>>,
    for_loops: Vec<(usize, usize, bool)>,
    loop_records: Vec<RegallocLoopRecord>,
    pos: usize,
}

impl SlotAnalysis {
    fn new(num_slots: usize, arg_count: usize) -> Self {
        let mut writes = vec![0usize; num_slots];
        let mut first_pos = vec![usize::MAX; num_slots];
        let mut last_pos = vec![0usize; num_slots];
        let mut write_positions = vec![Vec::new(); num_slots];
        for s in 0..arg_count.min(num_slots) {
            writes[s] = 1;
            first_pos[s] = 0;
            last_pos[s] = 0;
            write_positions[s].push(0);
        }
        Self {
            reads: vec![0; num_slots],
            writes,
            weighted_uses: vec![0; num_slots],
            written_in_cf: vec![false; num_slots],
            first_pos,
            last_pos,
            write_positions,
            for_loops: Vec::new(),
            loop_records: Vec::new(),
            pos: 1,
        }
    }

    fn finalize_loop_liveness(&mut self, ret_slot: usize) {
        loop {
            let mut changed = false;
            for rec in &self.loop_records {
                for &s in &rec.touched {
                    if s >= self.first_pos.len() || self.first_pos[s] == usize::MAX {
                        continue;
                    }
                    let f = self.first_pos[s];
                    let l = self.last_pos[s];
                    let live_across_backedge = s == rec.iter_slot
                        || s == rec.count_slot
                        || s == ret_slot
                        || f < rec.loop_start
                        || l > rec.loop_end
                        || rec.upward_exposed.contains(&s);
                    if live_across_backedge {
                        let new_f = f.min(rec.loop_start);
                        let new_l = l.max(rec.loop_end);
                        if new_f != f || new_l != l {
                            self.first_pos[s] = new_f;
                            self.last_pos[s] = new_l;
                            changed = true;
                        }
                    }
                }
            }
            if !changed {
                break;
            }
        }
    }

    fn touch_pos(&mut self, slot: usize, p: usize) {
        if slot < self.first_pos.len() {
            if p < self.first_pos[slot] {
                self.first_pos[slot] = p;
            }
            if p > self.last_pos[slot] {
                self.last_pos[slot] = p;
            }
        }
    }

    fn note_read(&mut self, slot: usize, weight: u64, p: usize) {
        if slot < self.reads.len() {
            self.reads[slot] += 1;
            self.weighted_uses[slot] = self.weighted_uses[slot].saturating_add(weight);
            self.touch_pos(slot, p);
        }
    }

    fn note_write(&mut self, slot: usize, weight: u64, in_cf: bool, p: usize) {
        if slot < self.writes.len() {
            self.writes[slot] += 1;
            self.weighted_uses[slot] = self.weighted_uses[slot].saturating_add(weight);
            if in_cf {
                self.written_in_cf[slot] = true;
            }
            self.write_positions[slot].push(p);
            self.touch_pos(slot, p);
        }
    }

    fn slot_written_in_range(&self, slot: usize, start: usize, end: usize) -> bool {
        self.write_positions
            .get(slot)
            .is_some_and(|ps| ps.iter().any(|&p| p >= start && p <= end))
    }

    fn walk(&mut self, stmt: &StoreWorldStmt, loop_depth: u32, in_cf: bool) {
        let weight = 1u64 << (loop_depth.min(4) * 3);
        match stmt {
            StoreWorldStmt::Nop => {}
            StoreWorldStmt::SetConst { dst, .. } => {
                let p = self.pos;
                self.pos += 1;
                self.note_write(*dst, weight, in_cf, p);
            }
            StoreWorldStmt::Copy { dst, src } => {
                let p = self.pos;
                self.pos += 1;
                self.note_read(*src, weight, p);
                self.note_write(*dst, weight, in_cf, p);
            }
            StoreWorldStmt::BinOp { dst, lhs, rhs, .. } => {
                let p = self.pos;
                self.pos += 1;
                self.note_read(*lhs, weight, p);
                self.note_read(*rhs, weight, p);
                self.note_write(*dst, weight, in_cf, p);
            }
            StoreWorldStmt::Load { dst, base, idx, .. }
            | StoreWorldStmt::LoadBE { dst, base, idx, .. } => {
                let p = self.pos;
                self.pos += 1;
                self.note_read(*base, weight, p);
                self.note_read(*idx, weight, p);
                self.note_write(*dst, weight, in_cf, p);
            }
            StoreWorldStmt::Store { base, idx, val, .. }
            | StoreWorldStmt::StoreBE { base, idx, val, .. } => {
                let p = self.pos;
                self.pos += 1;
                self.note_read(*base, weight, p);
                self.note_read(*idx, weight, p);
                self.note_read(*val, weight, p);
            }
            StoreWorldStmt::Call { dst, args, .. } | StoreWorldStmt::CallSW { dst, args, .. } => {
                let p = self.pos;
                self.pos += 1;
                for &a in args {
                    self.note_read(a, weight, p);
                }
                self.note_write(*dst, weight, in_cf, p);
            }
            StoreWorldStmt::IfNz {
                cond,
                then_body,
                else_body,
            } => {
                let p = self.pos;
                self.pos += 1;
                self.note_read(*cond, weight, p);
                self.walk(then_body, loop_depth, true);
                self.walk(else_body, loop_depth, true);
            }
            StoreWorldStmt::ForLoop {
                count_slot,
                iter_slot,
                body,
            } => {
                let loop_start = self.pos;
                self.pos += 1;
                let inner_weight = 1u64 << ((loop_depth + 1).min(4) * 3);
                self.note_read(*count_slot, inner_weight, loop_start);
                self.note_read(*iter_slot, inner_weight.saturating_mul(2), loop_start);
                self.note_write(*iter_slot, inner_weight.saturating_mul(2), true, loop_start);

                // Snapshot which slots existed before the loop and which are touched inside.
                let pre_reads = self.reads.clone();
                let pre_writes = self.writes.clone();

                self.walk(body, loop_depth + 1, true);

                let loop_end = self.pos;
                self.pos += 1;
                self.for_loops
                    .push((loop_start, loop_end, body.call_count() > 0));
                self.touch_pos(*count_slot, loop_end);
                self.touch_pos(*iter_slot, loop_end);

                // Record loop-touched slots and must-def-before-use set so `finalize_loop_liveness`
                // can close live intervals across loop back-edges (including `writes[s] == 1`
                // loop-carried reads, conditional writes, and live-out slots after the loop).
                let mut touched = Vec::new();
                for s in 0..self.first_pos.len() {
                    if self.reads[s] > pre_reads[s] || self.writes[s] > pre_writes[s] {
                        touched.push(s);
                    }
                }
                let (upward_exposed, _, _) = compute_uevar_mustdef_regalloc(body);
                self.loop_records.push(RegallocLoopRecord {
                    loop_start,
                    loop_end,
                    iter_slot: *iter_slot,
                    count_slot: *count_slot,
                    touched,
                    upward_exposed,
                });
            }
            StoreWorldStmt::BreakIf { cond_slot } => {
                let p = self.pos;
                self.pos += 1;
                self.note_read(*cond_slot, weight, p);
            }
            StoreWorldStmt::Pair(a, b) => {
                self.walk(a, loop_depth, in_cf);
                self.walk(b, loop_depth, in_cf);
            }
        }
    }
}

fn mark_reads_in_stmt(stmt: &StoreWorldStmt, seen_read: &mut [bool]) {
    let mut mark = |s: usize| {
        if s < seen_read.len() {
            seen_read[s] = true;
        }
    };
    match stmt {
        StoreWorldStmt::Nop | StoreWorldStmt::SetConst { .. } => {}
        StoreWorldStmt::Copy { src, .. } => mark(*src),
        StoreWorldStmt::BinOp { lhs, rhs, .. } => {
            mark(*lhs);
            mark(*rhs);
        }
        StoreWorldStmt::Load { base, idx, .. } | StoreWorldStmt::LoadBE { base, idx, .. } => {
            mark(*base);
            mark(*idx);
        }
        StoreWorldStmt::Store { base, idx, val, .. }
        | StoreWorldStmt::StoreBE { base, idx, val, .. } => {
            mark(*base);
            mark(*idx);
            mark(*val);
        }
        StoreWorldStmt::Call { args, .. } | StoreWorldStmt::CallSW { args, .. } => {
            for &a in args {
                mark(a);
            }
        }
        StoreWorldStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => {
            mark(*cond);
            mark_reads_in_stmt(then_body, seen_read);
            mark_reads_in_stmt(else_body, seen_read);
        }
        StoreWorldStmt::ForLoop {
            count_slot,
            iter_slot,
            body,
        } => {
            mark(*count_slot);
            mark(*iter_slot);
            mark_reads_in_stmt(body, seen_read);
        }
        StoreWorldStmt::BreakIf { cond_slot } => mark(*cond_slot),
        StoreWorldStmt::Pair(a, b) => {
            mark_reads_in_stmt(a, seen_read);
            mark_reads_in_stmt(b, seen_read);
        }
    }
}

fn collect_top_level_consts(
    stmt: &StoreWorldStmt,
    analysis: &SlotAnalysis,
    min_non_arg_slot: usize,
    seen_read: &mut [bool],
    consts: &mut [Option<u64>],
) {
    match stmt {
        StoreWorldStmt::Pair(a, b) => {
            collect_top_level_consts(a, analysis, min_non_arg_slot, seen_read, consts);
            collect_top_level_consts(b, analysis, min_non_arg_slot, seen_read, consts);
        }
        StoreWorldStmt::SetConst { dst, imm } => {
            let s = *dst;
            if s >= min_non_arg_slot
                && s < consts.len()
                && analysis.writes[s] == 1
                && !analysis.written_in_cf[s]
                && !seen_read[s]
            {
                consts[s] = Some(*imm);
            }
        }
        other => {
            mark_reads_in_stmt(other, seen_read);
        }
    }
}

fn collect_fused_conds(
    stmt: &StoreWorldStmt,
    analysis: &SlotAnalysis,
    min_non_arg_slot: usize,
    ret_slot: usize,
    fused: &mut [bool],
) {
    let mut seq = Vec::new();
    flatten_pairs(stmt, &mut seq);
    let mut i = 0usize;
    while i < seq.len() {
        if i + 1 < seq.len() {
            if let (
                StoreWorldStmt::BinOp { op, dst, .. },
                StoreWorldStmt::IfNz {
                    cond,
                    then_body,
                    else_body,
                },
            ) = (seq[i], seq[i + 1])
            {
                if is_cmp_op(*op)
                    && *dst == *cond
                    && *dst >= min_non_arg_slot
                    && *dst != ret_slot
                    && *dst < fused.len()
                    && analysis.writes[*dst] == 1
                    && analysis.reads[*dst] == 1
                {
                    fused[*dst] = true;
                    collect_fused_conds(then_body, analysis, min_non_arg_slot, ret_slot, fused);
                    collect_fused_conds(else_body, analysis, min_non_arg_slot, ret_slot, fused);
                    i += 2;
                    continue;
                }
            } else if let (
                StoreWorldStmt::BinOp { op, dst, .. },
                StoreWorldStmt::BreakIf { cond_slot },
            ) = (seq[i], seq[i + 1])
            {
                if is_cmp_op(*op)
                    && *dst == *cond_slot
                    && *dst >= min_non_arg_slot
                    && *dst != ret_slot
                    && *dst < fused.len()
                    && analysis.writes[*dst] == 1
                    && analysis.reads[*dst] == 1
                {
                    fused[*dst] = true;
                    i += 2;
                    continue;
                }
            }
        }
        match seq[i] {
            StoreWorldStmt::IfNz {
                then_body,
                else_body,
                ..
            } => {
                collect_fused_conds(then_body, analysis, min_non_arg_slot, ret_slot, fused);
                collect_fused_conds(else_body, analysis, min_non_arg_slot, ret_slot, fused);
            }
            StoreWorldStmt::ForLoop { body, .. } => {
                collect_fused_conds(body, analysis, min_non_arg_slot, ret_slot, fused);
            }
            _ => {}
        }
        i += 1;
    }
}

fn intervals_overlap(a: (usize, usize), b: (usize, usize)) -> bool {
    a.0 <= b.1 && b.0 <= a.1
}

struct AllocationPlan {
    slot_locs: Vec<SlotLoc>,
    saved_callee_regs: Vec<Gpr>,
    frame_bytes: usize,
    reg_allocated_slots: usize,
    const_folded_slots: usize,
    fused_cond_slots: usize,
    spilled_slots: usize,
    spill_frame_slots: usize,
    dead_slots: usize,
}

impl SlotLoc {
    /// The constant this slot was folded to, if any.
    fn const_value(self) -> Option<u64> {
        match self {
            SlotLoc::Const(value) => Some(value),
            SlotLoc::FusedCond | SlotLoc::Reg(_) | SlotLoc::Stack(_) | SlotLoc::Dead => None,
        }
    }

    fn report_location(self) -> SlotLocation {
        match self {
            SlotLoc::Reg(r) => SlotLocation::Reg {
                reg: r.name().to_string(),
            },
            SlotLoc::Stack(off) => SlotLocation::Stack { rbp_offset: off },
            SlotLoc::Const(value) => SlotLocation::Const { value },
            SlotLoc::FusedCond => SlotLocation::Folded,
            SlotLoc::Dead => SlotLocation::Dead,
        }
    }
}

fn align_up_16(v: usize) -> usize {
    (v + 15) & !15
}

fn slot_loc_to_entry(slot: usize, loc: SlotLoc) -> RegallocSlotEntry {
    let location = match loc {
        SlotLoc::Reg(r) => RegallocSlotLocation::Reg {
            reg: r.name().to_string(),
        },
        SlotLoc::Stack(off) => RegallocSlotLocation::Spill {
            disp8: off,
            fits_disp8: spill_off_fits_disp8(off),
        },
        SlotLoc::Const(value) => RegallocSlotLocation::Const { value },
        SlotLoc::FusedCond => RegallocSlotLocation::FusedCond,
        SlotLoc::Dead => RegallocSlotLocation::Dead,
    };
    RegallocSlotEntry { slot, location }
}

fn slot_loc_to_linked_entry(
    slot: usize,
    loc: SlotLoc,
) -> Result<RegallocLinkedSlotEntry, CallError> {
    let location = match loc {
        SlotLoc::Reg(r) => RegallocLinkedSlotLocation::Reg {
            reg: r.name().to_string(),
        },
        SlotLoc::Stack(off) => RegallocLinkedSlotLocation::Spill {
            disp: off,
            fits_disp8: spill_off_fits_disp8(off),
        },
        SlotLoc::Const(value) => RegallocLinkedSlotLocation::Const { value },
        SlotLoc::FusedCond | SlotLoc::Dead => {
            return Err(CallError::new(
                "E_REGALLOC_CANONICAL_SLOT_LOC",
                format!(
                    "CanonicalLinkedPcc forbids non-canonical slot location {loc:?} on slot {slot}"
                ),
            ));
        }
    };
    Ok(RegallocLinkedSlotEntry { slot, location })
}

pub fn sw_slot_not_written(slot: usize, stmt: &StoreWorldStmt) -> bool {
    match stmt {
        StoreWorldStmt::Nop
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
        }
        | StoreWorldStmt::BreakIf { cond_slot: _ } => true,
        StoreWorldStmt::SetConst { dst, imm: _ }
        | StoreWorldStmt::Copy { dst, src: _ }
        | StoreWorldStmt::BinOp {
            op: _,
            dst,
            lhs: _,
            rhs: _,
        }
        | StoreWorldStmt::Load {
            rc: _,
            width: _,
            dst,
            base: _,
            idx: _,
        }
        | StoreWorldStmt::LoadBE {
            rc: _,
            width: _,
            dst,
            base: _,
            idx: _,
        }
        | StoreWorldStmt::Call {
            dst,
            callee_idx: _,
            callee_hash: _,
            args: _,
        }
        | StoreWorldStmt::CallSW {
            dst,
            callee_idx: _,
            callee_hash: _,
            args: _,
        } => *dst != slot,
        StoreWorldStmt::IfNz {
            cond: _,
            then_body,
            else_body,
        } => sw_slot_not_written(slot, then_body) && sw_slot_not_written(slot, else_body),
        StoreWorldStmt::ForLoop {
            count_slot: _,
            iter_slot,
            body,
        } => *iter_slot != slot && sw_slot_not_written(slot, body),
        StoreWorldStmt::Pair(a, b) => {
            sw_slot_not_written(slot, a) && sw_slot_not_written(slot, b)
        }
    }
}

fn slot_loc_same_physical(a: SlotLoc, b: SlotLoc) -> bool {
    match (a, b) {
        (SlotLoc::Reg(r1), SlotLoc::Reg(r2)) => r1 == r2,
        (SlotLoc::Stack(d1), SlotLoc::Stack(d2)) => d1 == d2,
        _ => false,
    }
}

fn slot_loc_is_call_preserved(loc: SlotLoc) -> bool {
    match loc {
        SlotLoc::Reg(r) => r.is_callee_saved(),
        SlotLoc::Stack(_) | SlotLoc::Const(_) => true,
        SlotLoc::FusedCond | SlotLoc::Dead => false,
    }
}

fn canonical_evict_same_loc(slot_locs: &[SlotLoc], dst: usize, valid: &BTreeSet<usize>) -> BTreeSet<usize> {
    let Some(&dst_loc) = slot_locs.get(dst) else {
        return BTreeSet::new();
    };
    valid
        .iter()
        .copied()
        .filter(|&s| {
            slot_locs
                .get(s)
                .is_some_and(|&s_loc| !slot_loc_same_physical(dst_loc, s_loc))
        })
        .collect()
}

fn canonical_filter_call_preserved(slot_locs: &[SlotLoc], valid: &BTreeSet<usize>) -> BTreeSet<usize> {
    valid
        .iter()
        .copied()
        .filter(|&s| slot_locs.get(s).is_some_and(|&loc| slot_loc_is_call_preserved(loc)))
        .collect()
}

fn canonical_check_stmt_valid_flow(
    slot_locs: &[SlotLoc],
    stmt: &StoreWorldStmt,
    valid: &BTreeSet<usize>,
    loop_inv: Option<&BTreeSet<usize>>,
) -> Result<BTreeSet<usize>, CallError> {
    let require_valid = |s: usize, set: &BTreeSet<usize>| -> Result<(), CallError> {
        if set.contains(&s) {
            Ok(())
        } else {
            Err(CallError::new(
                "E_REGALLOC_CANONICAL_FLOW",
                format!("CanonicalLinkedPcc valid-slot flow check failed: slot {s} not valid at read"),
            ))
        }
    };
    let require_writable = |dst: usize| -> Result<(), CallError> {
        match slot_locs.get(dst).copied() {
            Some(SlotLoc::Reg(_)) | Some(SlotLoc::Stack(_)) => Ok(()),
            other => Err(CallError::new(
                "E_REGALLOC_CANONICAL_FLOW",
                format!("CanonicalLinkedPcc destination slot {dst} has non-writable home {other:?}"),
            )),
        }
    };
    match stmt {
        StoreWorldStmt::Nop => Ok(valid.clone()),
        StoreWorldStmt::SetConst { dst, imm } => match slot_locs.get(*dst).copied() {
            Some(SlotLoc::Const(c)) => {
                if c != *imm {
                    return Err(CallError::new(
                        "E_REGALLOC_CANONICAL_FLOW",
                        format!("CanonicalLinkedPcc constant slot {dst} mismatch ({c} != {imm})"),
                    ));
                }
                let mut out = valid.clone();
                out.insert(*dst);
                Ok(out)
            }
            Some(SlotLoc::Reg(_)) | Some(SlotLoc::Stack(_)) => {
                let mut out = canonical_evict_same_loc(slot_locs, *dst, valid);
                out.insert(*dst);
                Ok(out)
            }
            other => Err(CallError::new(
                "E_REGALLOC_CANONICAL_FLOW",
                format!("CanonicalLinkedPcc setConst dst {dst} has invalid home {other:?}"),
            )),
        },
        StoreWorldStmt::Copy { dst, src } => {
            require_valid(*src, valid)?;
            require_writable(*dst)?;
            let mut out = canonical_evict_same_loc(slot_locs, *dst, valid);
            out.insert(*dst);
            Ok(out)
        }
        StoreWorldStmt::BinOp {
            op: _,
            dst,
            lhs,
            rhs,
        } => {
            require_valid(*lhs, valid)?;
            require_valid(*rhs, valid)?;
            require_writable(*dst)?;
            let mut out = canonical_evict_same_loc(slot_locs, *dst, valid);
            out.insert(*dst);
            Ok(out)
        }
        StoreWorldStmt::Load {
            rc,
            width: _,
            dst,
            base,
            idx,
        }
        | StoreWorldStmt::LoadBE {
            rc,
            width: _,
            dst,
            base,
            idx,
        } => {
            if *rc != MemRegionClass::Ram {
                return Err(CallError::new(
                    "E_REGALLOC_UNSUPPORTED_EFFECT",
                    "CanonicalLinkedPcc only supports Ram loads",
                ));
            }
            require_valid(*base, valid)?;
            require_valid(*idx, valid)?;
            require_writable(*dst)?;
            let mut out = canonical_evict_same_loc(slot_locs, *dst, valid);
            out.insert(*dst);
            Ok(out)
        }
        StoreWorldStmt::Store {
            rc,
            width: _,
            base,
            idx,
            val,
        }
        | StoreWorldStmt::StoreBE {
            rc,
            width: _,
            base,
            idx,
            val,
        } => {
            if *rc != MemRegionClass::Ram {
                return Err(CallError::new(
                    "E_REGALLOC_UNSUPPORTED_EFFECT",
                    "CanonicalLinkedPcc only supports Ram stores",
                ));
            }
            require_valid(*base, valid)?;
            require_valid(*idx, valid)?;
            require_valid(*val, valid)?;
            Ok(valid.clone())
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
            for &a in args {
                require_valid(a, valid)?;
            }
            require_writable(*dst)?;
            let preserved = canonical_filter_call_preserved(slot_locs, valid);
            let mut out = canonical_evict_same_loc(slot_locs, *dst, &preserved);
            out.insert(*dst);
            Ok(out)
        }
        StoreWorldStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => {
            require_valid(*cond, valid)?;
            let vt = canonical_check_stmt_valid_flow(slot_locs, then_body, valid, loop_inv)?;
            let ve = canonical_check_stmt_valid_flow(slot_locs, else_body, valid, loop_inv)?;
            Ok(vt.intersection(&ve).copied().collect())
        }
        StoreWorldStmt::ForLoop {
            count_slot,
            iter_slot,
            body,
        } => {
            require_valid(*count_slot, valid)?;
            require_writable(*iter_slot)?;
            if count_slot == iter_slot
                || !sw_slot_not_written(*count_slot, body)
                || !sw_slot_not_written(*iter_slot, body)
            {
                return Err(CallError::new(
                    "E_REGALLOC_CANONICAL_FLOW",
                    format!(
                        "CanonicalLinkedPcc forLoop requires distinct unwritten count ({count_slot}) and iter ({iter_slot})"
                    ),
                ));
            }
            let mut valid0 = canonical_evict_same_loc(slot_locs, *iter_slot, valid);
            valid0.insert(*iter_slot);
            let inner_loop_inv = if body.call_count() > 0 {
                canonical_filter_call_preserved(slot_locs, &valid0)
            } else {
                valid0
            };
            if !inner_loop_inv.contains(count_slot) || !inner_loop_inv.contains(iter_slot) {
                return Err(CallError::new(
                    "E_REGALLOC_CANONICAL_FLOW",
                    format!(
                        "CanonicalLinkedPcc forLoop count ({count_slot}) or iter ({iter_slot}) not preserved across loop invariant"
                    ),
                ));
            }
            let valid_body_out =
                canonical_check_stmt_valid_flow(slot_locs, body, &inner_loop_inv, Some(&inner_loop_inv))?;
            if !inner_loop_inv.is_subset(&valid_body_out) {
                return Err(CallError::new(
                    "E_REGALLOC_CANONICAL_FLOW",
                    "CanonicalLinkedPcc forLoop body evicted a slot required by loopInv",
                ));
            }
            Ok(inner_loop_inv)
        }
        StoreWorldStmt::BreakIf { cond_slot } => {
            let Some(inv) = loop_inv else {
                return Err(CallError::new(
                    "E_SW_BREAK_OUTSIDE_LOOP",
                    "CanonicalLinkedPcc break_if outside any enclosing `for` loop",
                ));
            };
            require_valid(*cond_slot, valid)?;
            if !inv.is_subset(valid) {
                return Err(CallError::new(
                    "E_REGALLOC_CANONICAL_FLOW",
                    "CanonicalLinkedPcc break_if jumps to loop exit after evicting a slot required by loopInv",
                ));
            }
            Ok(valid.clone())
        }
        StoreWorldStmt::Pair(a, b) => {
            let v1 = canonical_check_stmt_valid_flow(slot_locs, a, valid, loop_inv)?;
            canonical_check_stmt_valid_flow(slot_locs, b, &v1, loop_inv)
        }
    }
}

fn verify_canonical_valid_flow(
    prog: &RegallocProgRef<'_>,
    slot_locs: &[SlotLoc],
) -> Result<(), CallError> {
    let mut valid0 = BTreeSet::new();
    for arg_idx in 0..prog.arity {
        match slot_locs.get(arg_idx).copied() {
            Some(SlotLoc::Reg(_)) | Some(SlotLoc::Stack(_)) => {
                valid0 = canonical_evict_same_loc(slot_locs, arg_idx, &valid0);
                valid0.insert(arg_idx);
            }
            other => {
                return Err(CallError::new(
                    "E_REGALLOC_CANONICAL_FLOW",
                    format!("CanonicalLinkedPcc prologue arg {arg_idx} has non-writable home {other:?}"),
                ));
            }
        }
    }
    let valid_end = canonical_check_stmt_valid_flow(slot_locs, prog.body, &valid0, None)?;
    if !valid_end.contains(&prog.ret_slot) {
        return Err(CallError::new(
            "E_REGALLOC_CANONICAL_FLOW",
            format!(
                "CanonicalLinkedPcc return slot {} not valid at function exit",
                prog.ret_slot
            ),
        ));
    }
    Ok(())
}

/// Fail-closed check rejecting unsupported memory region effects (`MmioVolatile`) in the
/// register-allocating backend (never silently lower volatile MMIO to RAM).
fn check_supported_linked_effects(stmt: &StoreWorldStmt) -> Result<(), CallError> {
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
        }
        | StoreWorldStmt::BreakIf { cond_slot: _ } => Ok(()),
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
                return Err(CallError::new(
                    "E_REGALLOC_UNSUPPORTED_EFFECT",
                    format!(
                        "regalloc backend refuses unsupported memory region class `{rc:?}` (only Ram is supported)"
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
            check_supported_linked_effects(then_body)?;
            check_supported_linked_effects(else_body)
        }
        StoreWorldStmt::ForLoop {
            count_slot: _,
            iter_slot: _,
            body,
        } => check_supported_linked_effects(body),
        StoreWorldStmt::Pair(a, b) => {
            check_supported_linked_effects(a)?;
            check_supported_linked_effects(b)
        }
    }
}

struct CallLivenessReport {
    live_across_any_call: BTreeSet<usize>,
    per_call_live_across: BTreeMap<usize, BTreeSet<usize>>,
}

fn collect_call_liveness(
    stmt: &StoreWorldStmt,
    base_ord: usize,
    live_after: &BTreeSet<usize>,
    loop_exit_live: Option<&BTreeSet<usize>>,
    per_call: &mut BTreeMap<usize, BTreeSet<usize>>,
    loop_call_preserved: &mut BTreeSet<usize>,
) -> BTreeSet<usize> {
    match stmt {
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
            let mut live_across = live_after.clone();
            live_across.remove(dst);
            per_call.insert(base_ord, live_across.clone());
            for &a in args {
                live_across.insert(a);
            }
            live_across
        }
        StoreWorldStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => {
            let then_calls = then_body.call_count();
            let mut out = collect_call_liveness(
                then_body,
                base_ord,
                live_after,
                loop_exit_live,
                per_call,
                loop_call_preserved,
            );
            out.extend(collect_call_liveness(
                else_body,
                base_ord + then_calls,
                live_after,
                loop_exit_live,
                per_call,
                loop_call_preserved,
            ));
            out.insert(*cond);
            out
        }
        StoreWorldStmt::ForLoop {
            count_slot,
            iter_slot,
            body,
        } => {
            let mut loop_head = live_after.clone();
            loop_head.insert(*count_slot);
            loop_head.insert(*iter_slot);
            loop {
                let body_in = live_before(body, &loop_head, Some(live_after), &no_fold);
                let mut next = loop_head.clone();
                next.extend(body_in);
                if next == loop_head {
                    break;
                }
                loop_head = next;
            }
            if body.call_count() > 0 {
                // `X86_64RegAllocLinkedSem.raLoopInv` applies `filterCallPreserved` whenever
                // `raStmtHasCall body`, so every slot in `loop_head` must be call-preserved.
                loop_call_preserved.extend(loop_head.iter().copied());
            }
            let _ = collect_call_liveness(
                body,
                base_ord,
                &loop_head,
                Some(live_after),
                per_call,
                loop_call_preserved,
            );
            loop_head.remove(iter_slot);
            loop_head.insert(*count_slot);
            loop_head
        }
        StoreWorldStmt::Pair(a, b) => {
            let a_calls = a.call_count();
            let mid = collect_call_liveness(
                b,
                base_ord + a_calls,
                live_after,
                loop_exit_live,
                per_call,
                loop_call_preserved,
            );
            collect_call_liveness(a, base_ord, &mid, loop_exit_live, per_call, loop_call_preserved)
        }
        other => live_before(other, live_after, loop_exit_live, &no_fold),
    }
}

fn compute_call_liveness_for_mode(
    stmt: &StoreWorldStmt,
    ret_slot: usize,
    emit_mode: RegallocEmitMode,
) -> CallLivenessReport {
    let mut exit_live = BTreeSet::new();
    exit_live.insert(ret_slot);
    let mut per_call_live_across = BTreeMap::new();
    let mut loop_call_preserved = BTreeSet::new();
    let _ = collect_call_liveness(
        stmt,
        0,
        &exit_live,
        None,
        &mut per_call_live_across,
        &mut loop_call_preserved,
    );
    let mut live_across_any_call = BTreeSet::new();
    for set in per_call_live_across.values() {
        live_across_any_call.extend(set.iter().copied());
    }
    if emit_mode == RegallocEmitMode::CanonicalLinkedPcc {
        live_across_any_call.extend(loop_call_preserved);
    }
    CallLivenessReport {
        live_across_any_call,
        per_call_live_across,
    }
}

fn plan_allocation(prog: &StoreWorldSsaProgram) -> Result<AllocationPlan, CallError> {
    let view = RegallocProgRef::from_program(prog);
    plan_allocation_inner(&view, None, RegallocEmitMode::OptimizedLeaf)
}

fn slots_conflict_for_location(
    u: usize,
    iv_u: (usize, usize),
    v: usize,
    iv_v: (usize, usize),
    analysis: &SlotAnalysis,
    emit_mode: RegallocEmitMode,
    loc_is_call_preserved: bool,
) -> bool {
    if intervals_overlap(iv_u, iv_v) {
        return true;
    }
    if emit_mode == RegallocEmitMode::CanonicalLinkedPcc {
        for &(loop_start, loop_end, has_call) in &analysis.for_loops {
            if !has_call || loc_is_call_preserved {
                let u_in_v_pre = analysis.slot_written_in_range(u, loop_start, loop_end)
                    && analysis.first_pos[v] < loop_start;
                let v_in_u_pre = analysis.slot_written_in_range(v, loop_start, loop_end)
                    && analysis.first_pos[u] < loop_start;
                if u_in_v_pre || v_in_u_pre {
                    return true;
                }
            }
        }
    }
    false
}

fn plan_allocation_inner(
    prog: &RegallocProgRef<'_>,
    call_liveness: Option<&CallLivenessReport>,
    emit_mode: RegallocEmitMode,
) -> Result<AllocationPlan, CallError> {
    let num_slots = prog.num_slots;
    let ret_slot = prog.ret_slot;
    if num_slots < 4 {
        return Err(CallError::new(
            "E_REGALLOC_INVALID_SLOTS",
            format!("num_slots ({num_slots}) must be >= 4"),
        ));
    }
    if prog.arity > SYSV_ARG_REGS.len() || prog.arity > num_slots {
        return Err(CallError::new(
            "E_REGALLOC_ARITY_MISMATCH",
            format!("arity ({}) invalid for num_slots ({num_slots})", prog.arity),
        ));
    }
    if ret_slot >= num_slots {
        return Err(CallError::new(
            "E_REGALLOC_INVALID_RET",
            format!("ret_slot ({ret_slot}) >= num_slots ({num_slots})"),
        ));
    }

    let min_non_arg_slot = prog.arity.max(4);
    let init_args = match emit_mode {
        RegallocEmitMode::OptimizedLeaf => min_non_arg_slot.min(num_slots),
        RegallocEmitMode::CanonicalLinkedPcc => prog.arity,
    };
    let mut analysis = SlotAnalysis::new(num_slots, init_args);
    analysis.walk(prog.body, 0, false);
    let exit_pos = analysis.pos;
    analysis.note_read(ret_slot, 1, exit_pos);
    analysis.finalize_loop_liveness(ret_slot);

    let mut seen_read = vec![false; num_slots];
    let mut consts = vec![None; num_slots];
    collect_top_level_consts(
        prog.body,
        &analysis,
        min_non_arg_slot,
        &mut seen_read,
        &mut consts,
    );

    let mut fused_conds = vec![false; num_slots];
    if emit_mode == RegallocEmitMode::OptimizedLeaf {
        collect_fused_conds(
            prog.body,
            &analysis,
            min_non_arg_slot,
            ret_slot,
            &mut fused_conds,
        );
    }

    let live_across_any_call = call_liveness.map(|cl| &cl.live_across_any_call);
    if let Some(live_set) = live_across_any_call {
        for &s in live_set {
            if s < fused_conds.len() && fused_conds[s] {
                return Err(CallError::new(
                    "E_REGALLOC_FUSED_ACROSS_CALL",
                    format!("slot {s} cannot be a fused flag condition across a call site"),
                ));
            }
        }
    }

    let mut slot_locs = vec![SlotLoc::Dead; num_slots];
    let mut live_candidates: Vec<(u64, usize)> = Vec::new();
    let mut reg_allocated_slots = 0usize;
    let mut const_folded_slots = 0usize;
    let mut fused_cond_slots = 0usize;
    let mut dead_slots = 0usize;

    for s in 0..num_slots {
        if let Some(imm) = consts[s] {
            slot_locs[s] = SlotLoc::Const(imm);
            const_folded_slots += 1;
        } else if fused_conds[s] {
            slot_locs[s] = SlotLoc::FusedCond;
            fused_cond_slots += 1;
        } else if match emit_mode {
            RegallocEmitMode::OptimizedLeaf => {
                s < prog.arity || analysis.reads[s] > 0 || s == ret_slot
            }
            RegallocEmitMode::CanonicalLinkedPcc => {
                s < prog.arity || analysis.reads[s] > 0 || analysis.writes[s] > 0 || s == ret_slot
            }
        } {
            live_candidates.push((analysis.weighted_uses[s], s));
        } else {
            match emit_mode {
                RegallocEmitMode::OptimizedLeaf => {
                    slot_locs[s] = SlotLoc::Dead;
                    dead_slots += 1;
                }
                RegallocEmitMode::CanonicalLinkedPcc => {
                    // Unreferenced unused slots (`s >= arity`, zero reads & zero writes) are
                    // assigned caller-saved `r8` (zero prologue/epilogue cost, zero stack bytes,
                    // valid under `wfRALinkedSlotLoc`, and never emit a spurious `const 0` entry
                    // without a corresponding top-level `SetConst`).
                    slot_locs[s] = SlotLoc::Reg(Gpr::R8);
                    reg_allocated_slots += 1;
                }
            }
        }
    }

    // Color hottest live intervals first; break ties deterministically by ascending slot index.
    live_candidates.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));

    let mut reg_intervals: [Vec<(usize, (usize, usize))>; ALLOCATABLE_REGS.len()] =
        std::array::from_fn(|_| Vec::new());
    let mut spill_intervals: Vec<Vec<(usize, (usize, usize))>> = Vec::new();
    let mut spilled_slots = 0usize;

    for &(_, slot) in &live_candidates {
        let must_preserve_across_call =
            live_across_any_call.is_some_and(|set| set.contains(&slot));
        let interval = (analysis.first_pos[slot], analysis.last_pos[slot]);
        let mut assigned_reg = None;
        for (reg_idx, intervals) in reg_intervals.iter_mut().enumerate() {
            let candidate_reg = ALLOCATABLE_REGS[reg_idx];
            if must_preserve_across_call && !candidate_reg.is_callee_saved() {
                continue;
            }
            let is_cp = candidate_reg.is_callee_saved();
            if intervals.iter().all(|&(other_slot, other_iv)| {
                !slots_conflict_for_location(
                    slot,
                    interval,
                    other_slot,
                    other_iv,
                    &analysis,
                    emit_mode,
                    is_cp,
                )
            }) {
                intervals.push((slot, interval));
                assigned_reg = Some(candidate_reg);
                break;
            }
        }
        if let Some(reg) = assigned_reg {
            slot_locs[slot] = SlotLoc::Reg(reg);
            reg_allocated_slots += 1;
        } else {
            let mut assigned_spill = None;
            for (sp_idx, intervals) in spill_intervals.iter_mut().enumerate() {
                if intervals.iter().all(|&(other_slot, other_iv)| {
                    !slots_conflict_for_location(
                        slot,
                        interval,
                        other_slot,
                        other_iv,
                        &analysis,
                        emit_mode,
                        true,
                    )
                }) {
                    intervals.push((slot, interval));
                    assigned_spill = Some(sp_idx);
                    break;
                }
            }
            let sp_idx = match assigned_spill {
                Some(idx) => idx,
                None => {
                    spill_intervals.push(vec![(slot, interval)]);
                    spill_intervals.len() - 1
                }
            };
            let off_usize = (sp_idx + 1).checked_mul(8).ok_or_else(|| {
                CallError::new("E_REGALLOC_FRAME_OVERFLOW", "spill stack offset overflow")
            })?;
            let off = u32::try_from(off_usize).map_err(|_| {
                CallError::new("E_REGALLOC_FRAME_OVERFLOW", "spill stack offset exceeds u32")
            })?;
            slot_locs[slot] = SlotLoc::Stack(off);
            spilled_slots += 1;
        }
    }

    // Belt-and-suspenders post-coloring check: NO live-across-call slot may reside in a
    // caller-clobbered register (`r8..r11`), flags (`FusedCond`), or `Dead`.
    if let Some(live_set) = live_across_any_call {
        for &slot in live_set {
            let loc = slot_locs.get(slot).copied().ok_or_else(|| {
                CallError::new(
                    "E_REGALLOC_SLOT_OOB",
                    format!("live-across-call slot {slot} out of bounds"),
                )
            })?;
            if !slot_loc_is_call_preserved(loc) {
                return Err(CallError::new(
                    "E_REGALLOC_LIVE_CALLER_SAVED",
                    format!(
                        "slot {slot} is live across a call site but assigned non-preserved location {loc:?}"
                    ),
                ));
            }
        }
    }

    let mut saved_callee_regs = Vec::new();
    for (reg_idx, intervals) in reg_intervals.iter().enumerate() {
        let reg = ALLOCATABLE_REGS[reg_idx];
        if !intervals.is_empty() && reg.is_callee_saved() {
            saved_callee_regs.push(reg);
        }
    }

    let has_calls = call_liveness.is_some() && prog.body.call_count() > 0;
    let spill_frame_slots = spill_intervals.len();
    let raw_frame = spill_frame_slots.checked_mul(8).ok_or_else(|| {
        CallError::new("E_REGALLOC_FRAME_OVERFLOW", "frame size overflow")
    })?;
    let frame_bytes = if !has_calls {
        if raw_frame == 0 {
            0
        } else {
            align_up_16(raw_frame)
        }
    } else if raw_frame == 0 {
        if saved_callee_regs.len() % 2 == 1 {
            0
        } else {
            // Even number of saved callee-saved registers: push `rbp` (+8) + `sub rsp, 16` (+16)
            // yields `caller_stack_bytes = 8*k + 24 ≡ 8 (mod 16)` -> 16-byte pre-call `rsp`!
            16
        }
    } else if saved_callee_regs.len() % 2 == 0 {
        // `8*(k+1) ≡ 8 (mod 16)` -> require `frame_bytes ≡ 0 (mod 16)`.
        align_up_16(raw_frame)
    } else {
        // `8*(k+1) ≡ 0 (mod 16)` -> require `frame_bytes ≡ 8 (mod 16)`.
        if raw_frame % 16 == 8 {
            raw_frame
        } else {
            raw_frame.checked_add(8).ok_or_else(|| {
                CallError::new("E_REGALLOC_FRAME_OVERFLOW", "aligned frame size overflow")
            })?
        }
    };
    if emit_mode == RegallocEmitMode::CanonicalLinkedPcc
        && frame_bytes > MAX_CANONICAL_LINKED_FRAME_BYTES
    {
        return Err(CallError::new(
            "E_REGALLOC_FRAME_OVERFLOW",
            format!(
                "CanonicalLinkedPcc frame_bytes ({frame_bytes}) exceeds limit {MAX_CANONICAL_LINKED_FRAME_BYTES}"
            ),
        ));
    }
    let _ = verify_pre_call_rsp_alignment(saved_callee_regs.len(), frame_bytes, has_calls)?;
    if emit_mode == RegallocEmitMode::CanonicalLinkedPcc {
        verify_canonical_valid_flow(prog, &slot_locs)?;
    }

    Ok(AllocationPlan {
        slot_locs,
        saved_callee_regs,
        frame_bytes,
        reg_allocated_slots,
        const_folded_slots,
        fused_cond_slots,
        spilled_slots,
        spill_frame_slots,
        dead_slots,
    })
}

// ============================================================================
// Low-Level Typed x86-64 Instruction Emitters (System V AMD64 PIC)
// ============================================================================
// Every instruction is constructed as a typed `RegAllocInst` (NO `Raw` constructor)
// and encoded in a single pass through `RegAllocInst::encode` (`crate::x86_typed`).

fn fits_i32(v: u64) -> Option<i32> {
    i32::try_from(v as i64).ok()
}

fn map_encode_error(err: X86EncodeError) -> CallError {
    let code = match err {
        X86EncodeError::BranchOutOfRange { .. } | X86EncodeError::LayoutOverflow { .. } => {
            "E_REGALLOC_REL32_RANGE"
        }
        X86EncodeError::InvalidSpillDisp8 { .. }
        | X86EncodeError::InvalidSpillDisp32 { .. }
        | X86EncodeError::InvalidSpillOffset { .. } => "E_REGALLOC_FRAME_OVERFLOW",
        X86EncodeError::InvalidRegisterEncoding { .. }
        | X86EncodeError::InvalidSibIndexRsp
        | X86EncodeError::InvalidShiftAmount { .. }
        | X86EncodeError::InvalidDispBaseRbp
        | X86EncodeError::InvalidZeroDispForRbpOrR13 { .. }
        | X86EncodeError::DuplicateLabel { .. }
        | X86EncodeError::UndefinedLabel { .. }
        | X86EncodeError::DuplicateCallSite { .. }
        | X86EncodeError::MissingCallTarget { .. }
        | X86EncodeError::PaddingTargetBehindCursor { .. } => "E_REGALLOC_ENCODE",
    };
    CallError::new(code, err.to_string())
}

fn emit_push(asm: &mut AsmProgram, reg: Gpr) {
    asm.push(RegAllocInst::PushReg(reg));
}

fn emit_pop(asm: &mut AsmProgram, reg: Gpr) {
    asm.push(RegAllocInst::PopReg(reg));
}

fn emit_sub_rsp(asm: &mut AsmProgram, bytes: usize) -> Result<(), CallError> {
    if bytes == 0 {
        return Ok(());
    }
    if let Ok(imm8) = i8::try_from(bytes) {
        asm.push(RegAllocInst::AluRI8 {
            op: AluOp::Sub,
            dst: Gpr::Rsp,
            imm8,
        });
    } else {
        let imm32 = i32::try_from(bytes).map_err(|_| {
            CallError::new("E_REGALLOC_FRAME_OVERFLOW", "frame_bytes exceeds i32")
        })?;
        asm.push(RegAllocInst::AluRI32 {
            op: AluOp::Sub,
            dst: Gpr::Rsp,
            imm32,
        });
    }
    Ok(())
}

fn emit_add_rsp(asm: &mut AsmProgram, bytes: usize) -> Result<(), CallError> {
    if bytes == 0 {
        return Ok(());
    }
    if let Ok(imm8) = i8::try_from(bytes) {
        asm.push(RegAllocInst::AluRI8 {
            op: AluOp::Add,
            dst: Gpr::Rsp,
            imm8,
        });
    } else {
        let imm32 = i32::try_from(bytes).map_err(|_| {
            CallError::new("E_REGALLOC_FRAME_OVERFLOW", "frame_bytes exceeds i32")
        })?;
        asm.push(RegAllocInst::AluRI32 {
            op: AluOp::Add,
            dst: Gpr::Rsp,
            imm32,
        });
    }
    Ok(())
}

/// `mov dst, src` (64-bit; emits 0 instructions if `dst == src`).
fn emit_mov_rr(asm: &mut AsmProgram, dst: Gpr, src: Gpr) {
    if dst == src {
        return;
    }
    asm.push(RegAllocInst::MovRR { dst, src });
}

/// Compact 64-bit immediate materialization into `dst`.
fn emit_mov_imm(asm: &mut AsmProgram, dst: Gpr, imm: u64) {
    if imm == 0 {
        asm.push(RegAllocInst::XorSelf32 { dst });
    } else if let Ok(imm32) = u32::try_from(imm) {
        asm.push(RegAllocInst::MovImm32Z { dst, imm: imm32 });
    } else if let Some(simm32) = fits_i32(imm) {
        asm.push(RegAllocInst::MovImm32S { dst, imm: simm32 });
    } else {
        asm.push(RegAllocInst::MovImm64 { dst, imm });
    }
}

/// `mov dst, [rbp - disp8]` (`8..=128`, including `0x80` for `-128`) or `[rbp - disp32]` (`136..`).
fn emit_load_stack(asm: &mut AsmProgram, dst: Gpr, off: u32) -> Result<(), CallError> {
    if off == 0 {
        return Err(CallError::new(
            "E_REGALLOC_FRAME_OVERFLOW",
            "spill offset must be >= 8",
        ));
    }
    let inst = RegAllocInst::load_spill_for_offset(dst, off).map_err(map_encode_error)?;
    asm.push(inst);
    Ok(())
}

/// `mov [rbp - disp8], src` (`8..=128`, including `0x80` for `-128`) or `[rbp - disp32]` (`136..`).
fn emit_store_stack(asm: &mut AsmProgram, off: u32, src: Gpr) -> Result<(), CallError> {
    if off == 0 {
        return Err(CallError::new(
            "E_REGALLOC_FRAME_OVERFLOW",
            "spill offset must be >= 8",
        ));
    }
    let inst = RegAllocInst::store_spill_for_offset(off, src).map_err(map_encode_error)?;
    asm.push(inst);
    Ok(())
}

/// Canonical immediate materialization matching `X86_64RegAllocLinkedSem.emitMovImmInsts`
/// (`xor0` for `0`, `movImm32Z` for `< 2^31`, `movImm64` otherwise — NEVER `movImm32S`).
fn emit_mov_imm_canonical(asm: &mut AsmProgram, dst: Gpr, imm: u64) {
    if imm == 0 {
        asm.push(RegAllocInst::XorSelf32 { dst });
    } else if imm < (1u64 << 31) {
        asm.push(RegAllocInst::MovImm32Z {
            dst,
            imm: imm as u32,
        });
    } else {
        asm.push(RegAllocInst::MovImm64 { dst, imm });
    }
}

/// Canonical spill load matching `X86_64RegAllocLinkedSem.loadSpillInst` bit-for-bit:
/// - `8..=120`: 4-byte `[rbp - disp8]` (`0x88..=0xf8`)
/// - `128`: 4-byte `[rbp - 128]` (`0x80`)
/// - `136..=32768`: 7-byte `[rbp - disp32]` (`mod=10, rm=5`, exact 32-bit two's-complement negation).
fn emit_load_stack_canonical(asm: &mut AsmProgram, dst: Gpr, off: u32) -> Result<(), CallError> {
    if off < 8 || (off as usize) > MAX_CANONICAL_LINKED_FRAME_BYTES || !off.is_multiple_of(8) {
        return Err(CallError::new(
            "E_REGALLOC_FRAME_OVERFLOW",
            format!(
                "canonical spill load offset {off} must be 8-byte aligned in 8..={MAX_CANONICAL_LINKED_FRAME_BYTES}"
            ),
        ));
    }
    let inst = RegAllocInst::load_spill_for_offset(dst, off).map_err(map_encode_error)?;
    asm.push(inst);
    Ok(())
}

/// Canonical spill store matching `X86_64RegAllocLinkedSem.storeSpillInst` bit-for-bit.
fn emit_store_stack_canonical(asm: &mut AsmProgram, off: u32, src: Gpr) -> Result<(), CallError> {
    if off < 8 || (off as usize) > MAX_CANONICAL_LINKED_FRAME_BYTES || !off.is_multiple_of(8) {
        return Err(CallError::new(
            "E_REGALLOC_FRAME_OVERFLOW",
            format!(
                "canonical spill store offset {off} must be 8-byte aligned in 8..={MAX_CANONICAL_LINKED_FRAME_BYTES}"
            ),
        ));
    }
    let inst = RegAllocInst::store_spill_for_offset(off, src).map_err(map_encode_error)?;
    asm.push(inst);
    Ok(())
}

fn emit_sub_rsp_canonical(asm: &mut AsmProgram, bytes: usize) -> Result<(), CallError> {
    if bytes == 0 {
        return Ok(());
    }
    if bytes > MAX_CANONICAL_LINKED_FRAME_BYTES || !bytes.is_multiple_of(8) {
        return Err(CallError::new(
            "E_REGALLOC_FRAME_OVERFLOW",
            format!(
                "canonical frame_bytes ({bytes}) must be 8-byte aligned in 0..={MAX_CANONICAL_LINKED_FRAME_BYTES}"
            ),
        ));
    }
    if bytes <= 127 {
        asm.push(RegAllocInst::AluRI8 {
            op: AluOp::Sub,
            dst: Gpr::Rsp,
            imm8: bytes as i8,
        });
    } else {
        asm.push(RegAllocInst::AluRI32 {
            op: AluOp::Sub,
            dst: Gpr::Rsp,
            imm32: bytes as i32,
        });
    }
    Ok(())
}

fn emit_add_rsp_canonical(asm: &mut AsmProgram, bytes: usize) -> Result<(), CallError> {
    if bytes == 0 {
        return Ok(());
    }
    if bytes > MAX_CANONICAL_LINKED_FRAME_BYTES || !bytes.is_multiple_of(8) {
        return Err(CallError::new(
            "E_REGALLOC_FRAME_OVERFLOW",
            format!(
                "canonical frame_bytes ({bytes}) must be 8-byte aligned in 0..={MAX_CANONICAL_LINKED_FRAME_BYTES}"
            ),
        ));
    }
    if bytes <= 127 {
        asm.push(RegAllocInst::AluRI8 {
            op: AluOp::Add,
            dst: Gpr::Rsp,
            imm8: bytes as i8,
        });
    } else {
        asm.push(RegAllocInst::AluRI32 {
            op: AluOp::Add,
            dst: Gpr::Rsp,
            imm32: bytes as i32,
        });
    }
    Ok(())
}

fn emit_load_loc_canonical(asm: &mut AsmProgram, dst: Gpr, loc: SlotLoc) -> Result<(), CallError> {
    match loc {
        SlotLoc::Reg(r) => {
            emit_mov_rr(asm, dst, r);
            Ok(())
        }
        SlotLoc::Stack(off) => emit_load_stack_canonical(asm, dst, off),
        SlotLoc::Const(imm) => {
            emit_mov_imm_canonical(asm, dst, imm);
            Ok(())
        }
        SlotLoc::Dead | SlotLoc::FusedCond => Err(CallError::new(
            "E_REGALLOC_CANONICAL_SLOT_LOC",
            format!("CanonicalLinkedPcc cannot load non-canonical location {loc:?}"),
        )),
    }
}

fn emit_store_loc_canonical(asm: &mut AsmProgram, src: Gpr, loc: SlotLoc) -> Result<(), CallError> {
    match loc {
        SlotLoc::Reg(r) => {
            emit_mov_rr(asm, r, src);
            Ok(())
        }
        SlotLoc::Stack(off) => emit_store_stack_canonical(asm, off, src),
        SlotLoc::Const(_) | SlotLoc::Dead | SlotLoc::FusedCond => Err(CallError::new(
            "E_REGALLOC_CANONICAL_SLOT_LOC",
            format!("CanonicalLinkedPcc cannot store to non-writable location {loc:?}"),
        )),
    }
}

fn scalar_cmp_cond(op: ScalarBinOp) -> CondCode {
    match op {
        ScalarBinOp::Eq => CondCode::Eq,
        ScalarBinOp::Ne => CondCode::Ne,
        ScalarBinOp::Ult => CondCode::Ult,
        ScalarBinOp::Ule => CondCode::Ule,
        ScalarBinOp::Slt => CondCode::Slt,
        ScalarBinOp::Sle => CondCode::Sle,
        ScalarBinOp::Add
        | ScalarBinOp::Sub
        | ScalarBinOp::Mul
        | ScalarBinOp::Band
        | ScalarBinOp::Bor
        | ScalarBinOp::Bxor
        | ScalarBinOp::Shl
        | ScalarBinOp::Shr => unreachable!("scalar_cmp_cond called on non-comparison op"),
    }
}

fn emit_binop_core_canonical(asm: &mut AsmProgram, op: ScalarBinOp) {
    match op {
        ScalarBinOp::Add => asm.push(RegAllocInst::AluRR {
            op: AluOp::Add,
            dst: Gpr::Rax,
            src: Gpr::Rcx,
        }),
        ScalarBinOp::Sub => asm.push(RegAllocInst::AluRR {
            op: AluOp::Sub,
            dst: Gpr::Rax,
            src: Gpr::Rcx,
        }),
        ScalarBinOp::Mul => asm.push(RegAllocInst::ImulRR {
            dst: Gpr::Rax,
            src: Gpr::Rcx,
        }),
        ScalarBinOp::Band => asm.push(RegAllocInst::AluRR {
            op: AluOp::Band,
            dst: Gpr::Rax,
            src: Gpr::Rcx,
        }),
        ScalarBinOp::Bor => asm.push(RegAllocInst::AluRR {
            op: AluOp::Bor,
            dst: Gpr::Rax,
            src: Gpr::Rcx,
        }),
        ScalarBinOp::Bxor => asm.push(RegAllocInst::AluRR {
            op: AluOp::Bxor,
            dst: Gpr::Rax,
            src: Gpr::Rcx,
        }),
        ScalarBinOp::Shl => asm.push(RegAllocInst::ShiftCl {
            op: ShiftOp::Shl,
            dst: Gpr::Rax,
        }),
        ScalarBinOp::Shr => asm.push(RegAllocInst::ShiftCl {
            op: ShiftOp::Shr,
            dst: Gpr::Rax,
        }),
        ScalarBinOp::Eq
        | ScalarBinOp::Ne
        | ScalarBinOp::Ult
        | ScalarBinOp::Ule
        | ScalarBinOp::Slt
        | ScalarBinOp::Sle => {
            asm.push(RegAllocInst::CmpRR {
                lhs: Gpr::Rax,
                rhs: Gpr::Rcx,
            });
            emit_setcc_to_reg(asm, scalar_cmp_cond(op), Gpr::Rax);
        }
    }
}

/// Canonical indexed RAM load into `rax` from `[rax + rcx]` (explicit `0x40` REX on sub-64-bit
/// widths, matching `X86_64RegAllocLinkedSem.loadMemCoreInst` bit-for-bit).
fn emit_load_mem_core_canonical(asm: &mut AsmProgram, width: LoadWidth) {
    match width {
        LoadWidth::U8 => asm.push(RegAllocInst::LoadMemIdxSubForcedRex {
            width: SubWidth::U8,
            dst: Gpr::Rax,
            base: Gpr::Rax,
            idx: Gpr::Rcx,
        }),
        LoadWidth::U16 => asm.push(RegAllocInst::LoadMemIdxSubForcedRex {
            width: SubWidth::U16,
            dst: Gpr::Rax,
            base: Gpr::Rax,
            idx: Gpr::Rcx,
        }),
        LoadWidth::U32 => asm.push(RegAllocInst::LoadMemIdxSubForcedRex {
            width: SubWidth::U32,
            dst: Gpr::Rax,
            base: Gpr::Rax,
            idx: Gpr::Rcx,
        }),
        LoadWidth::U64 => asm.push(RegAllocInst::LoadMemIdx {
            dst: Gpr::Rax,
            base: Gpr::Rax,
            idx: Gpr::Rcx,
        }),
    }
}

fn emit_bswap_load_canonical(asm: &mut AsmProgram, width: LoadWidth) {
    match width {
        LoadWidth::U8 => {}
        LoadWidth::U16 => asm.push(RegAllocInst::Bswap16Reg(Gpr::Rax)),
        LoadWidth::U32 => asm.push(RegAllocInst::Bswap32Reg(Gpr::Rax)),
        LoadWidth::U64 => asm.push(RegAllocInst::Bswap64Reg(Gpr::Rax)),
    }
}

/// Canonical indexed RAM store of `rdx` to `[rax + rcx]` (explicit `0x40` REX on sub-64-bit
/// widths, matching `X86_64RegAllocLinkedSem.storeMemCoreInst` bit-for-bit).
fn emit_store_mem_core_canonical(asm: &mut AsmProgram, width: StoreWidth) {
    match width {
        StoreWidth::U8 => asm.push(RegAllocInst::StoreMemIdxSubForcedRex {
            width: SubWidth::U8,
            base: Gpr::Rax,
            idx: Gpr::Rcx,
            src: Gpr::Rdx,
        }),
        StoreWidth::U16 => asm.push(RegAllocInst::StoreMemIdxSubForcedRex {
            width: SubWidth::U16,
            base: Gpr::Rax,
            idx: Gpr::Rcx,
            src: Gpr::Rdx,
        }),
        StoreWidth::U32 => asm.push(RegAllocInst::StoreMemIdxSubForcedRex {
            width: SubWidth::U32,
            base: Gpr::Rax,
            idx: Gpr::Rcx,
            src: Gpr::Rdx,
        }),
        StoreWidth::U64 => asm.push(RegAllocInst::StoreMemIdx {
            base: Gpr::Rax,
            idx: Gpr::Rcx,
            src: Gpr::Rdx,
        }),
    }
}

/// Canonical big-endian byte swap on `rdx` prior to `storeMemCoreInst`
/// (matching `X86_64RegAllocLinkedSem.bswapStoreInsts sw .rdx` bit-for-bit).
fn emit_bswap_store_canonical(asm: &mut AsmProgram, width: StoreWidth) {
    match width {
        StoreWidth::U8 => {}
        StoreWidth::U16 => asm.push(RegAllocInst::Bswap16Reg(Gpr::Rdx)),
        StoreWidth::U32 => asm.push(RegAllocInst::Bswap32Reg(Gpr::Rdx)),
        StoreWidth::U64 => asm.push(RegAllocInst::Bswap64Reg(Gpr::Rdx)),
    }
}

/// ALU register-to-register (`op dst, src`).
fn emit_alu_rr(asm: &mut AsmProgram, op: AluOp, dst: Gpr, src: Gpr) {
    asm.push(RegAllocInst::AluRR { op, dst, src });
}

/// ALU register-immediate (`op dst, imm8/imm32`).
fn emit_alu_ri(asm: &mut AsmProgram, op: AluOp, dst: Gpr, imm: i32) {
    if let Ok(imm8) = i8::try_from(imm) {
        asm.push(RegAllocInst::AluRI8 { op, dst, imm8 });
    } else {
        asm.push(RegAllocInst::AluRI32 {
            op,
            dst,
            imm32: imm,
        });
    }
}

/// `cmp lhs, imm8/imm32`.
fn emit_cmp_ri(asm: &mut AsmProgram, lhs: Gpr, imm: i32) {
    if let Ok(imm8) = i8::try_from(imm) {
        asm.push(RegAllocInst::CmpRI8 { lhs, imm8 });
    } else {
        asm.push(RegAllocInst::CmpRI32 { lhs, imm32: imm });
    }
}

/// `imul dst, src` (64-bit).
fn emit_imul_rr(asm: &mut AsmProgram, dst: Gpr, src: Gpr) {
    asm.push(RegAllocInst::ImulRR { dst, src });
}

/// `shl/shr dst, cl` (64-bit).
fn emit_shift_cl(asm: &mut AsmProgram, op: ShiftOp, dst: Gpr) {
    asm.push(RegAllocInst::ShiftCl { op, dst });
}

/// `shl/shr dst, imm8` (64-bit; `shamt` masked to 6 bits; `sh == 1` uses compact `ShiftOne`).
fn emit_shift_imm(asm: &mut AsmProgram, op: ShiftOp, dst: Gpr, shamt: u8) {
    let sh = shamt & 63;
    if sh == 0 {
        return;
    }
    if sh == 1 {
        asm.push(RegAllocInst::ShiftOne { op, dst });
    } else {
        asm.push(RegAllocInst::ShiftImm8 { op, dst, shamt: sh });
    }
}

/// `test reg, reg` (64-bit).
fn emit_test_rr(asm: &mut AsmProgram, reg: Gpr) {
    asm.push(RegAllocInst::TestSelf(reg));
}

/// `inc reg` (64-bit).
fn emit_inc_r(asm: &mut AsmProgram, reg: Gpr) {
    asm.push(RegAllocInst::IncReg(reg));
}

/// `cmp qword ptr [rbp - off], imm32_sext` (`imm8` compact form when in `i8`).
fn emit_cmp_stack_imm(asm: &mut AsmProgram, off: u32, imm: i32) -> Result<(), CallError> {
    if off == 0 {
        return Err(CallError::new(
            "E_REGALLOC_FRAME_OVERFLOW",
            "spill offset must be >= 8",
        ));
    }
    let disp = SpillDisp::from_offset(off).map_err(map_encode_error)?;
    if let Ok(imm8) = i8::try_from(imm) {
        asm.push(RegAllocInst::CmpSpillImm8 { disp, imm8 });
    } else {
        asm.push(RegAllocInst::CmpSpillImm32 { disp, imm32: imm });
    }
    Ok(())
}

/// `setcc al; movzx dst32, al` (zero-extends 0/1 into 64-bit `dst`).
fn emit_setcc_to_reg(asm: &mut AsmProgram, cc: CondCode, dst: Gpr) {
    asm.push(RegAllocInst::SetccAl(cc));
    asm.push(RegAllocInst::MovzxAl { dst });
}

/// In-place big-endian byte swap on `reg` for `width`.
fn emit_bswap_load(asm: &mut AsmProgram, width: LoadWidth, reg: Gpr) {
    match width {
        LoadWidth::U8 => {}
        LoadWidth::U16 => asm.push(RegAllocInst::Bswap16Reg(reg)),
        LoadWidth::U32 => asm.push(RegAllocInst::Bswap32Reg(reg)),
        LoadWidth::U64 => asm.push(RegAllocInst::Bswap64Reg(reg)),
    }
}

fn emit_bswap_store_rax(asm: &mut AsmProgram, width: StoreWidth) {
    match width {
        StoreWidth::U8 => {}
        StoreWidth::U16 => asm.push(RegAllocInst::Bswap16Reg(Gpr::Rax)),
        StoreWidth::U32 => asm.push(RegAllocInst::Bswap32Reg(Gpr::Rax)),
        StoreWidth::U64 => asm.push(RegAllocInst::Bswap64Reg(Gpr::Rax)),
    }
}

fn load_width_to_mem(width: LoadWidth) -> MemWidth {
    match width {
        LoadWidth::U8 => MemWidth::U8,
        LoadWidth::U16 => MemWidth::U16,
        LoadWidth::U32 => MemWidth::U32,
        LoadWidth::U64 => MemWidth::U64,
    }
}

fn store_width_to_mem(width: StoreWidth) -> MemWidth {
    match width {
        StoreWidth::U8 => MemWidth::U8,
        StoreWidth::U16 => MemWidth::U16,
        StoreWidth::U32 => MemWidth::U32,
        StoreWidth::U64 => MemWidth::U64,
    }
}

fn emit_mem_load(
    asm: &mut AsmProgram,
    width: LoadWidth,
    dst: Gpr,
    base: Gpr,
    index: Option<Gpr>,
    disp: i32,
) {
    if let Some(idx) = index {
        debug_assert_eq!(disp, 0, "indexed loads always use disp == 0");
        match width {
            LoadWidth::U8 => asm.push(RegAllocInst::LoadMemIdxSubCompact {
                width: SubWidth::U8,
                dst,
                base,
                idx,
            }),
            LoadWidth::U16 => asm.push(RegAllocInst::LoadMemIdxSubCompact {
                width: SubWidth::U16,
                dst,
                base,
                idx,
            }),
            LoadWidth::U32 => asm.push(RegAllocInst::LoadMemIdxSubCompact {
                width: SubWidth::U32,
                dst,
                base,
                idx,
            }),
            LoadWidth::U64 => asm.push(RegAllocInst::LoadMemIdx { dst, base, idx }),
        }
    } else {
        asm.push(RegAllocInst::LoadMemDisp {
            width: load_width_to_mem(width),
            dst,
            base,
            disp: DispKind::shortest_for_base(base, disp),
        });
    }
}

fn emit_mem_store(
    asm: &mut AsmProgram,
    width: StoreWidth,
    src: Gpr,
    base: Gpr,
    index: Option<Gpr>,
    disp: i32,
) {
    if let Some(idx) = index {
        debug_assert_eq!(disp, 0, "indexed stores always use disp == 0");
        match width {
            StoreWidth::U8 => asm.push(RegAllocInst::StoreMemIdxSubCompact {
                width: SubWidth::U8,
                base,
                idx,
                src,
            }),
            StoreWidth::U16 => asm.push(RegAllocInst::StoreMemIdxSubCompact {
                width: SubWidth::U16,
                base,
                idx,
                src,
            }),
            StoreWidth::U32 => asm.push(RegAllocInst::StoreMemIdxSubCompact {
                width: SubWidth::U32,
                base,
                idx,
                src,
            }),
            StoreWidth::U64 => asm.push(RegAllocInst::StoreMemIdx { base, idx, src }),
        }
    } else {
        asm.push(RegAllocInst::StoreMemDisp {
            width: store_width_to_mem(width),
            base,
            disp: DispKind::shortest_for_base(base, disp),
            src,
        });
    }
}

/// Condition code for jumping when `op` is FALSE vs TRUE.
fn cmp_jcc_cond(op: ScalarBinOp, jump_if_true: bool) -> CondCode {
    match (op, jump_if_true) {
        (ScalarBinOp::Eq, true) => CondCode::Eq,
        (ScalarBinOp::Eq, false) => CondCode::Ne,
        (ScalarBinOp::Ne, true) => CondCode::Ne,
        (ScalarBinOp::Ne, false) => CondCode::Eq,
        (ScalarBinOp::Ult, true) => CondCode::Ult,
        (ScalarBinOp::Ult, false) => CondCode::Uge,
        (ScalarBinOp::Ule, true) => CondCode::Ule,
        (ScalarBinOp::Ule, false) => CondCode::Ugt,
        (ScalarBinOp::Slt, true) => CondCode::Slt,
        (ScalarBinOp::Slt, false) => CondCode::Sge,
        (ScalarBinOp::Sle, true) => CondCode::Sle,
        (ScalarBinOp::Sle, false) => CondCode::Sgt,
        (
            ScalarBinOp::Add
            | ScalarBinOp::Sub
            | ScalarBinOp::Mul
            | ScalarBinOp::Band
            | ScalarBinOp::Bor
            | ScalarBinOp::Bxor
            | ScalarBinOp::Shl
            | ScalarBinOp::Shr,
            _,
        ) => unreachable!("cmp_jcc_cond called on non-comparison op"),
    }
}

// ============================================================================
// Pass 2: Register-Allocated `StoreWorldStmt` Code Emission
// ============================================================================

struct PendingCallPatch {
    call_id: CallSiteId,
    callee_idx: usize,
    arg_homes: Vec<RegallocSlotEntry>,
    dst_home: RegallocSlotEntry,
    live_across_homes: Vec<RegallocSlotEntry>,
}

struct PendingLoopLabels {
    ordinal: usize,
    head_label: LabelId,
    exit_label: LabelId,
    iter_slot: usize,
    count_slot: usize,
}

struct LinkedEmitState<'a> {
    callees: &'a [RegallocCalleeInput],
    liveness: &'a CallLivenessReport,
    next_call_ord: usize,
    pending_calls: Vec<PendingCallPatch>,
}

struct RegallocEmitter<'a> {
    locs: &'a [SlotLoc],
    asm: AsmProgram,
    linked: Option<LinkedEmitState<'a>>,
    loop_break_labels: Vec<LabelId>,
    /// Ordinal of the next `ForLoop` `emit_stmt` emits.
    next_loop: usize,
    /// Loop head/exit label pairs emitted by `emit_stmt`, resolved for the location report.
    loop_labels: Vec<PendingLoopLabels>,
}

impl<'a> RegallocEmitter<'a> {
    fn new(locs: &'a [SlotLoc]) -> Self {
        Self {
            locs,
            asm: AsmProgram::new(),
            linked: None,
            loop_break_labels: Vec::new(),
            next_loop: 0,
            loop_labels: Vec::new(),
        }
    }

    fn new_linked(
        locs: &'a [SlotLoc],
        callees: &'a [RegallocCalleeInput],
        liveness: &'a CallLivenessReport,
    ) -> Self {
        Self {
            locs,
            asm: AsmProgram::new(),
            linked: Some(LinkedEmitState {
                callees,
                liveness,
                next_call_ord: 0,
                pending_calls: Vec::new(),
            }),
            loop_break_labels: Vec::new(),
            next_loop: 0,
            loop_labels: Vec::new(),
        }
    }

    fn loc(&self, slot: usize) -> Result<SlotLoc, CallError> {
        self.locs.get(slot).copied().ok_or_else(|| {
            CallError::new(
                "E_REGALLOC_SLOT_OOB",
                format!("slot {slot} out of bounds (num_slots={})", self.locs.len()),
            )
        })
    }

    fn materialize_in_reg(&mut self, slot: usize, scratch: Gpr) -> Result<Gpr, CallError> {
        match self.loc(slot)? {
            SlotLoc::Reg(r) => Ok(r),
            SlotLoc::Stack(off) => {
                emit_load_stack(&mut self.asm, scratch, off)?;
                Ok(scratch)
            }
            SlotLoc::Const(imm) => {
                emit_mov_imm(&mut self.asm, scratch, imm);
                Ok(scratch)
            }
            SlotLoc::Dead | SlotLoc::FusedCond => Err(CallError::new(
                "E_REGALLOC_DEAD_READ",
                format!("internal error: direct read of non-materialized slot {slot}"),
            )),
        }
    }

    fn load_slot_into(&mut self, slot: usize, dst: Gpr) -> Result<(), CallError> {
        match self.loc(slot)? {
            SlotLoc::Reg(r) => emit_mov_rr(&mut self.asm, dst, r),
            SlotLoc::Stack(off) => emit_load_stack(&mut self.asm, dst, off)?,
            SlotLoc::Const(imm) => emit_mov_imm(&mut self.asm, dst, imm),
            SlotLoc::Dead | SlotLoc::FusedCond => {
                return Err(CallError::new(
                    "E_REGALLOC_DEAD_READ",
                    format!("internal error: load of non-materialized slot {slot}"),
                ));
            }
        }
        Ok(())
    }

    fn store_reg_to_slot(&mut self, dst_slot: usize, src: Gpr) -> Result<(), CallError> {
        match self.loc(dst_slot)? {
            SlotLoc::Reg(r) => emit_mov_rr(&mut self.asm, r, src),
            SlotLoc::Stack(off) => emit_store_stack(&mut self.asm, off, src)?,
            SlotLoc::Dead | SlotLoc::Const(_) | SlotLoc::FusedCond => {}
        }
        Ok(())
    }

    fn emit_cmp_slots(&mut self, lhs: usize, rhs: usize) -> Result<(), CallError> {
        match (self.loc(lhs)?, self.loc(rhs)?) {
            (SlotLoc::Stack(off), SlotLoc::Const(c)) if fits_i32(c).is_some() => {
                emit_cmp_stack_imm(&mut self.asm, off, fits_i32(c).unwrap_or(0))
            }
            _ => {
                let lr = self.materialize_in_reg(lhs, Gpr::Rax)?;
                match self.loc(rhs)? {
                    SlotLoc::Const(c) if fits_i32(c).is_some() => {
                        emit_cmp_ri(&mut self.asm, lr, fits_i32(c).unwrap_or(0));
                    }
                    _ => {
                        let rr = self.materialize_in_reg(rhs, Gpr::Rcx)?;
                        self.asm.push(RegAllocInst::CmpRR { lhs: lr, rhs: rr });
                    }
                }
                Ok(())
            }
        }
    }

    fn resolve_base_index(
        &mut self,
        base_slot: usize,
        idx_slot: usize,
    ) -> Result<(Gpr, Option<Gpr>, i32), CallError> {
        let base_reg = self.materialize_in_reg(base_slot, Gpr::Rdi)?;
        match self.loc(idx_slot)? {
            SlotLoc::Const(c) => {
                if let Some(disp) = fits_i32(c) {
                    Ok((base_reg, None, disp))
                } else {
                    emit_mov_imm(&mut self.asm, Gpr::Rcx, c);
                    Ok((base_reg, Some(Gpr::Rcx), 0))
                }
            }
            SlotLoc::Reg(ir) => Ok((base_reg, Some(ir), 0)),
            SlotLoc::Stack(off) => {
                emit_load_stack(&mut self.asm, Gpr::Rcx, off)?;
                Ok((base_reg, Some(Gpr::Rcx), 0))
            }
            SlotLoc::Dead | SlotLoc::FusedCond => Err(CallError::new(
                "E_REGALLOC_DEAD_READ",
                format!("internal error: read of non-materialized index slot {idx_slot}"),
            )),
        }
    }

    fn is_effectively_nop(&self, stmt: &StoreWorldStmt) -> bool {
        match stmt {
            StoreWorldStmt::Nop => true,
            StoreWorldStmt::SetConst { dst, .. } => {
                matches!(
                    self.locs.get(*dst),
                    Some(SlotLoc::Const(_) | SlotLoc::Dead)
                )
            }
            StoreWorldStmt::Copy { dst, src } => {
                *dst == *src || matches!(self.locs.get(*dst), Some(SlotLoc::Dead))
            }
            StoreWorldStmt::BinOp { dst, .. } => {
                matches!(self.locs.get(*dst), Some(SlotLoc::Dead))
            }
            StoreWorldStmt::BreakIf { cond_slot } => {
                matches!(self.locs.get(*cond_slot), Some(SlotLoc::Const(0)))
            }
            StoreWorldStmt::Pair(a, b) => {
                self.is_effectively_nop(a) && self.is_effectively_nop(b)
            }
            _ => false,
        }
    }

    fn emit_alu_binop(
        &mut self,
        op: ScalarBinOp,
        dst: usize,
        lhs: usize,
        rhs: usize,
    ) -> Result<(), CallError> {
        let dst_loc = self.loc(dst)?;
        if matches!(dst_loc, SlotLoc::Dead | SlotLoc::Const(_) | SlotLoc::FusedCond) {
            return Ok(());
        }

        let (alu_op, commutative) = match op {
            ScalarBinOp::Add => (AluOp::Add, true),
            ScalarBinOp::Bor => (AluOp::Bor, true),
            ScalarBinOp::Band => (AluOp::Band, true),
            ScalarBinOp::Sub => (AluOp::Sub, false),
            ScalarBinOp::Bxor => (AluOp::Bxor, true),
            _ => unreachable!("handled in emit_binop"),
        };

        let lhs_loc = self.loc(lhs)?;
        let rhs_loc = self.loc(rhs)?;

        if let SlotLoc::Reg(dr) = dst_loc {
            if let SlotLoc::Const(c) = rhs_loc {
                if let Some(imm) = fits_i32(c) {
                    self.load_slot_into(lhs, dr)?;
                    if imm != 0 || op == ScalarBinOp::Band {
                        emit_alu_ri(&mut self.asm, alu_op, dr, imm);
                    }
                    return Ok(());
                }
            }
            if commutative {
                if let SlotLoc::Const(c) = lhs_loc {
                    if let Some(imm) = fits_i32(c) {
                        self.load_slot_into(rhs, dr)?;
                        if imm != 0 || op == ScalarBinOp::Band {
                            emit_alu_ri(&mut self.asm, alu_op, dr, imm);
                        }
                        return Ok(());
                    }
                }
            }
            if let SlotLoc::Reg(rr) = rhs_loc {
                if dr != rr {
                    self.load_slot_into(lhs, dr)?;
                    emit_alu_rr(&mut self.asm, alu_op, dr, rr);
                    return Ok(());
                } else if commutative {
                    let lr = self.materialize_in_reg(lhs, Gpr::Rax)?;
                    emit_alu_rr(&mut self.asm, alu_op, dr, lr);
                    return Ok(());
                }
            }
            if lhs_loc == SlotLoc::Reg(dr) {
                let rr = self.materialize_in_reg(rhs, Gpr::Rcx)?;
                emit_alu_rr(&mut self.asm, alu_op, dr, rr);
                return Ok(());
            }
        }

        self.load_slot_into(lhs, Gpr::Rax)?;
        match rhs_loc {
            SlotLoc::Const(c) if fits_i32(c).is_some() => {
                let imm = fits_i32(c).unwrap_or(0);
                if imm != 0 || op == ScalarBinOp::Band {
                    emit_alu_ri(&mut self.asm, alu_op, Gpr::Rax, imm);
                }
            }
            _ => {
                let rr = self.materialize_in_reg(rhs, Gpr::Rcx)?;
                emit_alu_rr(&mut self.asm, alu_op, Gpr::Rax, rr);
            }
        }
        self.store_reg_to_slot(dst, Gpr::Rax)
    }

    fn emit_binop(
        &mut self,
        op: ScalarBinOp,
        dst: usize,
        lhs: usize,
        rhs: usize,
    ) -> Result<(), CallError> {
        let dst_loc = self.loc(dst)?;
        if matches!(dst_loc, SlotLoc::Dead | SlotLoc::Const(_) | SlotLoc::FusedCond) {
            return Ok(());
        }

        match op {
            ScalarBinOp::Add
            | ScalarBinOp::Sub
            | ScalarBinOp::Band
            | ScalarBinOp::Bor
            | ScalarBinOp::Bxor => self.emit_alu_binop(op, dst, lhs, rhs),

            ScalarBinOp::Mul => {
                let lhs_loc = self.loc(lhs)?;
                let rhs_loc = self.loc(rhs)?;
                if let SlotLoc::Reg(dr) = dst_loc {
                    if rhs_loc != SlotLoc::Reg(dr) {
                        self.load_slot_into(lhs, dr)?;
                        let rr = self.materialize_in_reg(rhs, Gpr::Rcx)?;
                        emit_imul_rr(&mut self.asm, dr, rr);
                        return Ok(());
                    } else if lhs_loc != SlotLoc::Reg(dr) {
                        let lr = self.materialize_in_reg(lhs, Gpr::Rax)?;
                        emit_imul_rr(&mut self.asm, dr, lr);
                        return Ok(());
                    } else {
                        emit_imul_rr(&mut self.asm, dr, dr);
                        return Ok(());
                    }
                }
                self.load_slot_into(lhs, Gpr::Rax)?;
                let rr = self.materialize_in_reg(rhs, Gpr::Rcx)?;
                emit_imul_rr(&mut self.asm, Gpr::Rax, rr);
                self.store_reg_to_slot(dst, Gpr::Rax)
            }

            ScalarBinOp::Shl | ScalarBinOp::Shr => {
                let shift_op = if op == ScalarBinOp::Shr {
                    ShiftOp::Shr
                } else {
                    ShiftOp::Shl
                };
                let rhs_loc = self.loc(rhs)?;
                let target = match dst_loc {
                    SlotLoc::Reg(dr) => dr,
                    _ => Gpr::Rax,
                };
                if let SlotLoc::Const(c) = rhs_loc {
                    self.load_slot_into(lhs, target)?;
                    emit_shift_imm(&mut self.asm, shift_op, target, (c & 63) as u8);
                } else {
                    self.load_slot_into(rhs, Gpr::Rcx)?;
                    self.load_slot_into(lhs, target)?;
                    emit_shift_cl(&mut self.asm, shift_op, target);
                }
                self.store_reg_to_slot(dst, target)
            }

            ScalarBinOp::Eq
            | ScalarBinOp::Ne
            | ScalarBinOp::Ult
            | ScalarBinOp::Ule
            | ScalarBinOp::Slt
            | ScalarBinOp::Sle => {
                let cc = scalar_cmp_cond(op);
                self.emit_cmp_slots(lhs, rhs)?;
                match dst_loc {
                    SlotLoc::Reg(dr) => emit_setcc_to_reg(&mut self.asm, cc, dr),
                    SlotLoc::Stack(off) => {
                        emit_setcc_to_reg(&mut self.asm, cc, Gpr::Rax);
                        emit_store_stack(&mut self.asm, off, Gpr::Rax)?;
                    }
                    SlotLoc::Dead | SlotLoc::Const(_) | SlotLoc::FusedCond => {}
                }
                Ok(())
            }
        }
    }

    fn emit_branch_bodies(
        &mut self,
        jcc_if_false: CondCode,
        jcc_if_true: CondCode,
        then_body: &StoreWorldStmt,
        else_body: &StoreWorldStmt,
    ) -> Result<(), CallError> {
        let then_empty = self.is_effectively_nop(then_body);
        let else_empty = self.is_effectively_nop(else_body);
        if else_empty {
            let end_label = self.asm.new_label();
            self.asm.jcc(jcc_if_false, end_label);
            self.emit_stmt(then_body)?;
            self.asm.bind_label(end_label);
            Ok(())
        } else if then_empty {
            let end_label = self.asm.new_label();
            self.asm.jcc(jcc_if_true, end_label);
            self.emit_stmt(else_body)?;
            self.asm.bind_label(end_label);
            Ok(())
        } else {
            let else_label = self.asm.new_label();
            let end_label = self.asm.new_label();
            self.asm.jcc(jcc_if_false, else_label);
            self.emit_stmt(then_body)?;
            self.asm.jmp(end_label);
            self.asm.bind_label(else_label);
            self.emit_stmt(else_body)?;
            self.asm.bind_label(end_label);
            Ok(())
        }
    }

    fn emit_stmt(&mut self, stmt: &StoreWorldStmt) -> Result<(), CallError> {
        let mut seq = Vec::new();
        flatten_pairs(stmt, &mut seq);
        let mut i = 0usize;
        while i < seq.len() {
            // Peephole fusion: `cmp_slot = i64.<cmp> lhs, rhs; if cmp_slot { then } else { else }`.
            if i + 1 < seq.len() {
                if let (
                    StoreWorldStmt::BinOp { op, dst, lhs, rhs },
                    StoreWorldStmt::IfNz {
                        cond,
                        then_body,
                        else_body,
                    },
                ) = (seq[i], seq[i + 1])
                {
                    if is_cmp_op(*op)
                        && *dst == *cond
                        && self.loc(*dst)? == SlotLoc::FusedCond
                    {
                        if !(self.is_effectively_nop(then_body)
                            && self.is_effectively_nop(else_body))
                        {
                            self.emit_cmp_slots(*lhs, *rhs)?;
                            self.emit_branch_bodies(
                                cmp_jcc_cond(*op, false),
                                cmp_jcc_cond(*op, true),
                                then_body,
                                else_body,
                            )?;
                        }
                        i += 2;
                        continue;
                    }
                } else if let (
                    StoreWorldStmt::BinOp { op, dst, lhs, rhs },
                    StoreWorldStmt::BreakIf { cond_slot },
                ) = (seq[i], seq[i + 1])
                {
                    if is_cmp_op(*op)
                        && *dst == *cond_slot
                        && self.loc(*dst)? == SlotLoc::FusedCond
                    {
                        self.emit_cmp_slots(*lhs, *rhs)?;
                        let Some(&exit_label) = self.loop_break_labels.last() else {
                            return Err(CallError::new(
                                "E_SW_BREAK_OUTSIDE_LOOP",
                                "break_if emitted outside any enclosing `for` loop",
                            ));
                        };
                        self.asm.jcc(cmp_jcc_cond(*op, true), exit_label);
                        i += 2;
                        continue;
                    }
                }
            }
            self.emit_single_stmt(seq[i])?;
            i += 1;
        }
        Ok(())
    }

    fn emit_single_stmt(&mut self, stmt: &StoreWorldStmt) -> Result<(), CallError> {
        match stmt {
            StoreWorldStmt::Nop | StoreWorldStmt::Pair(_, _) => Ok(()),

            StoreWorldStmt::SetConst { dst, imm } => match self.loc(*dst)? {
                SlotLoc::Const(_) | SlotLoc::Dead | SlotLoc::FusedCond => Ok(()),
                SlotLoc::Reg(dr) => {
                    emit_mov_imm(&mut self.asm, dr, *imm);
                    Ok(())
                }
                SlotLoc::Stack(off) => {
                    emit_mov_imm(&mut self.asm, Gpr::Rax, *imm);
                    emit_store_stack(&mut self.asm, off, Gpr::Rax)
                }
            },

            StoreWorldStmt::Copy { dst, src } => {
                if dst == src {
                    return Ok(());
                }
                match self.loc(*dst)? {
                    SlotLoc::Dead | SlotLoc::Const(_) | SlotLoc::FusedCond => Ok(()),
                    SlotLoc::Reg(dr) => self.load_slot_into(*src, dr),
                    SlotLoc::Stack(off) => match self.loc(*src)? {
                        SlotLoc::Reg(sr) => emit_store_stack(&mut self.asm, off, sr),
                        _ => {
                            self.load_slot_into(*src, Gpr::Rax)?;
                            emit_store_stack(&mut self.asm, off, Gpr::Rax)
                        }
                    },
                }
            }

            StoreWorldStmt::BinOp { op, dst, lhs, rhs } => self.emit_binop(*op, *dst, *lhs, *rhs),

            StoreWorldStmt::Load {
                rc,
                width,
                dst,
                base,
                idx,
            } => {
                let dst_loc = self.loc(*dst)?;
                if matches!(dst_loc, SlotLoc::Dead) && *rc == MemRegionClass::Ram {
                    return Ok(());
                }
                let (base_reg, idx_reg, disp) = self.resolve_base_index(*base, *idx)?;
                let target = match dst_loc {
                    SlotLoc::Reg(dr) => dr,
                    _ => Gpr::Rax,
                };
                emit_mem_load(&mut self.asm, *width, target, base_reg, idx_reg, disp);
                self.store_reg_to_slot(*dst, target)
            }

            StoreWorldStmt::LoadBE {
                rc,
                width,
                dst,
                base,
                idx,
            } => {
                let dst_loc = self.loc(*dst)?;
                if matches!(dst_loc, SlotLoc::Dead) && *rc == MemRegionClass::Ram {
                    return Ok(());
                }
                let (base_reg, idx_reg, disp) = self.resolve_base_index(*base, *idx)?;
                let target = match dst_loc {
                    SlotLoc::Reg(dr) => dr,
                    _ => Gpr::Rax,
                };
                emit_mem_load(&mut self.asm, *width, target, base_reg, idx_reg, disp);
                emit_bswap_load(&mut self.asm, *width, target);
                self.store_reg_to_slot(*dst, target)
            }

            StoreWorldStmt::Store {
                rc: _,
                width,
                base,
                idx,
                val,
            } => {
                let (base_reg, idx_reg, disp) = self.resolve_base_index(*base, *idx)?;
                let val_reg = self.materialize_in_reg(*val, Gpr::Rax)?;
                emit_mem_store(&mut self.asm, *width, val_reg, base_reg, idx_reg, disp);
                Ok(())
            }

            StoreWorldStmt::StoreBE {
                rc: _,
                width,
                base,
                idx,
                val,
            } => {
                let (base_reg, idx_reg, disp) = self.resolve_base_index(*base, *idx)?;
                self.load_slot_into(*val, Gpr::Rax)?;
                emit_bswap_store_rax(&mut self.asm, *width);
                emit_mem_store(&mut self.asm, *width, Gpr::Rax, base_reg, idx_reg, disp);
                Ok(())
            }

            StoreWorldStmt::Call {
                dst,
                callee_idx,
                callee_hash,
                args,
            }
            | StoreWorldStmt::CallSW {
                dst,
                callee_idx,
                callee_hash,
                args,
            } => {
                let (call_ord, callee_arity, callee_expected_hash, callee_name, live_across_slots) = {
                    let Some(ref mut linked) = self.linked else {
                        return Err(CallError::new(
                            "E_REGALLOC_NON_LEAF",
                            "compile_store_world_regalloc supports leaf StoreWorld programs only",
                        ));
                    };
                    let ord = linked.next_call_ord;
                    linked.next_call_ord += 1;
                    let entry = linked.callees.get(*callee_idx).ok_or_else(|| {
                        CallError::new(
                            "E_REGALLOC_UNKNOWN_CALLEE",
                            format!(
                                "callee index {callee_idx} missing from regalloc linked callee table"
                            ),
                        )
                    })?;
                    let live_set = linked
                        .liveness
                        .per_call_live_across
                        .get(&ord)
                        .cloned()
                        .unwrap_or_default();
                    (
                        ord,
                        entry.arity,
                        entry.callee_hash.clone(),
                        entry.name.clone(),
                        live_set,
                    )
                };

                if callee_expected_hash != callee_hash.as_str() {
                    return Err(CallError::new(
                        "E_REGALLOC_CALLEE_HASH_MISMATCH",
                        format!(
                            "call site #{call_ord} hash `{callee_hash}` != placed callee `{callee_name}` hash `{callee_expected_hash}`"
                        ),
                    ));
                }
                if args.len() != callee_arity || args.len() > ARG_REGS.len() {
                    return Err(CallError::new(
                        "E_REGALLOC_ARITY_MISMATCH",
                        format!(
                            "call to `{callee_name}` passes {} args, callee expects {callee_arity}",
                            args.len()
                        ),
                    ));
                }

                let dst_loc = self.loc(*dst)?;
                if matches!(dst_loc, SlotLoc::Const(_) | SlotLoc::FusedCond) {
                    return Err(CallError::new(
                        "E_REGALLOC_INVALID_CALL_DST",
                        format!("call destination slot {dst} assigned non-writable {dst_loc:?}"),
                    ));
                }

                // Verify every live-across value resides in a call-preserved home (callee-saved
                // GPR, `[rbp - disp8]` spill, or compile-time `Const`), NEVER in `r8..r11` or flags.
                let mut live_across_homes = Vec::with_capacity(live_across_slots.len());
                for &live_slot in &live_across_slots {
                    let loc = self.loc(live_slot)?;
                    let preserved = match loc {
                        SlotLoc::Reg(r) => r.is_callee_saved(),
                        SlotLoc::Stack(_) | SlotLoc::Const(_) => true,
                        SlotLoc::FusedCond | SlotLoc::Dead => false,
                    };
                    if !preserved {
                        return Err(CallError::new(
                            "E_REGALLOC_LIVE_CALLER_SAVED",
                            format!(
                                "call site #{call_ord}: live-across slot {live_slot} assigned caller-clobbered {loc:?}"
                            ),
                        ));
                    }
                    live_across_homes.push(slot_loc_to_entry(live_slot, loc));
                }

                // Step 1: Materialize arguments from stable homes into `rdi, rsi, rdx, rcx`.
                // Because `ARG_REGS` (`rdi, rsi, rdx, rcx`) are strictly disjoint from
                // `ALLOCATABLE_REGS` (`r8..r11, rbx, r12..r15`) and `rbp`, no argument load
                // can clobber another argument's home or alias `dst` before the call executes!
                let mut arg_homes = Vec::with_capacity(args.len());
                for (arg_i, &arg_slot) in args.iter().enumerate() {
                    let arg_loc = self.loc(arg_slot)?;
                    arg_homes.push(slot_loc_to_entry(arg_slot, arg_loc));
                    self.load_slot_into(arg_slot, ARG_REGS[arg_i])?;
                }

                // Step 2: Emit typed direct call site (resolved to `CallRel32` during encoding).
                let call_id = self.asm.call_site();

                // Step 3: Store returned `rax` into destination home AFTER the call returns
                // (safe even when `dst` aliases an argument slot!).
                self.store_reg_to_slot(*dst, Gpr::Rax)?;

                let dst_home = slot_loc_to_entry(*dst, dst_loc);
                if let Some(ref mut linked) = self.linked {
                    linked.pending_calls.push(PendingCallPatch {
                        call_id,
                        callee_idx: *callee_idx,
                        arg_homes,
                        dst_home,
                        live_across_homes,
                    });
                }
                Ok(())
            }

            StoreWorldStmt::IfNz {
                cond,
                then_body,
                else_body,
            } => {
                if let SlotLoc::Const(v) = self.loc(*cond)? {
                    return if v != 0 {
                        self.emit_stmt(then_body)?;
                        if let Some(ref mut linked) = self.linked {
                            linked.next_call_ord += else_body.call_count();
                        }
                        Ok(())
                    } else {
                        if let Some(ref mut linked) = self.linked {
                            linked.next_call_ord += then_body.call_count();
                        }
                        self.emit_stmt(else_body)
                    };
                }
                if self.is_effectively_nop(then_body) && self.is_effectively_nop(else_body) {
                    if let Some(ref mut linked) = self.linked {
                        linked.next_call_ord += then_body.call_count() + else_body.call_count();
                    }
                    return Ok(());
                }
                match self.loc(*cond)? {
                    SlotLoc::Reg(cr) => emit_test_rr(&mut self.asm, cr),
                    SlotLoc::Stack(off) => {
                        emit_load_stack(&mut self.asm, Gpr::Rax, off)?;
                        emit_test_rr(&mut self.asm, Gpr::Rax);
                    }
                    SlotLoc::Const(_) | SlotLoc::Dead | SlotLoc::FusedCond => unreachable!(),
                }
                // `je` when zero (false), `jne` when nonzero (true).
                self.emit_branch_bodies(CondCode::Eq, CondCode::Ne, then_body, else_body)
            }

            StoreWorldStmt::ForLoop {
                count_slot,
                iter_slot,
                body,
            } => {
                if iter_slot == count_slot
                    || !sw_slot_not_written(*count_slot, body)
                    || !sw_slot_not_written(*iter_slot, body)
                {
                    return Err(CallError::new(
                        "E_REGALLOC_LOOP_ALIAS",
                        format!(
                            "forLoop requires distinct unwritten count ({count_slot}) and iter ({iter_slot})"
                        ),
                    ));
                }

                let iter_loc = self.loc(*iter_slot)?;
                match iter_loc {
                    SlotLoc::Reg(ir) => emit_mov_imm(&mut self.asm, ir, 0),
                    SlotLoc::Stack(off) => {
                        emit_mov_imm(&mut self.asm, Gpr::Rax, 0);
                        emit_store_stack(&mut self.asm, off, Gpr::Rax)?;
                    }
                    SlotLoc::Const(_) | SlotLoc::Dead | SlotLoc::FusedCond => {
                        return Err(CallError::new(
                            "E_REGALLOC_INVALID_ITER",
                            format!("forLoop iter_slot ({iter_slot}) is not writable"),
                        ));
                    }
                }

                let ordinal = self.next_loop;
                self.next_loop = self.next_loop.saturating_add(1);
                let head_label = self.asm.new_label();
                let exit_label = self.asm.new_label();
                self.asm.bind_label(head_label);
                self.emit_cmp_slots(*iter_slot, *count_slot)?;

                // `jae loop_exit`
                self.asm.jcc(CondCode::Uge, exit_label);

                self.loop_break_labels.push(exit_label);
                let body_res = self.emit_stmt(body);
                let _ = self.loop_break_labels.pop();
                body_res?;

                match iter_loc {
                    SlotLoc::Reg(ir) => emit_inc_r(&mut self.asm, ir),
                    SlotLoc::Stack(off) => {
                        emit_load_stack(&mut self.asm, Gpr::Rax, off)?;
                        emit_inc_r(&mut self.asm, Gpr::Rax);
                        emit_store_stack(&mut self.asm, off, Gpr::Rax)?;
                    }
                    SlotLoc::Const(_) | SlotLoc::Dead | SlotLoc::FusedCond => unreachable!(),
                }

                self.asm.jmp(head_label);
                self.asm.bind_label(exit_label);
                self.loop_labels.push(PendingLoopLabels {
                    ordinal,
                    head_label,
                    exit_label,
                    iter_slot: *iter_slot,
                    count_slot: *count_slot,
                });
                Ok(())
            }

            StoreWorldStmt::BreakIf { cond_slot } => {
                let loc_c = self.loc(*cond_slot)?;
                match loc_c {
                    SlotLoc::Const(0) => Ok(()),
                    SlotLoc::Const(_) => {
                        let Some(&exit_label) = self.loop_break_labels.last() else {
                            return Err(CallError::new(
                                "E_SW_BREAK_OUTSIDE_LOOP",
                                "break_if emitted outside any enclosing `for` loop",
                            ));
                        };
                        self.asm.jmp(exit_label);
                        Ok(())
                    }
                    SlotLoc::Reg(cr) => {
                        let Some(&exit_label) = self.loop_break_labels.last() else {
                            return Err(CallError::new(
                                "E_SW_BREAK_OUTSIDE_LOOP",
                                "break_if emitted outside any enclosing `for` loop",
                            ));
                        };
                        emit_test_rr(&mut self.asm, cr);
                        self.asm.jcc(CondCode::Ne, exit_label);
                        Ok(())
                    }
                    SlotLoc::Stack(off) => {
                        let Some(&exit_label) = self.loop_break_labels.last() else {
                            return Err(CallError::new(
                                "E_SW_BREAK_OUTSIDE_LOOP",
                                "break_if emitted outside any enclosing `for` loop",
                            ));
                        };
                        emit_load_stack(&mut self.asm, Gpr::Rax, off)?;
                        emit_test_rr(&mut self.asm, Gpr::Rax);
                        self.asm.jcc(CondCode::Ne, exit_label);
                        Ok(())
                    }
                    SlotLoc::Dead | SlotLoc::FusedCond => Err(CallError::new(
                        "E_REGALLOC_DEAD_READ",
                        format!("break_if cond_slot {cond_slot} has non-materialized {loc_c:?}"),
                    )),
                }
            }
        }
    }

    /// Emit the exact canonical linked x86-64 byte grammar validated by
    /// `X86_64RegAllocLinkedSem.validateRALinkedStmt` bit-for-bit:
    /// - zero `FusedCond`, zero `Dead`, zero branch elision (explicit `E9` on every `IfNz`),
    /// - canonical scratch-register (`rax`/`rcx`/`rdx`) ALU/load/store/bswap sequences,
    /// - exact `disp8` (`8..=120`), `0x80` (`128`), and `disp32` (`136..=32768`) spill encodings.
    fn emit_canonical_linked_stmt(&mut self, stmt: &StoreWorldStmt) -> Result<(), CallError> {
        match stmt {
            StoreWorldStmt::Nop => Ok(()),
            StoreWorldStmt::Pair(a, b) => {
                self.emit_canonical_linked_stmt(a)?;
                self.emit_canonical_linked_stmt(b)
            }
            StoreWorldStmt::SetConst { dst, imm } => match self.loc(*dst)? {
                SlotLoc::Const(c) => {
                    if c != *imm {
                        return Err(CallError::new(
                            "E_REGALLOC_CANONICAL_SLOT_LOC",
                            format!("constant slot {dst} mismatch ({c} != {imm})"),
                        ));
                    }
                    Ok(())
                }
                SlotLoc::Reg(r) => {
                    emit_mov_imm_canonical(&mut self.asm, r, *imm);
                    Ok(())
                }
                SlotLoc::Stack(off) => {
                    emit_mov_imm_canonical(&mut self.asm, Gpr::Rax, *imm);
                    emit_store_stack_canonical(&mut self.asm, off, Gpr::Rax)
                }
                SlotLoc::Dead | SlotLoc::FusedCond => Err(CallError::new(
                    "E_REGALLOC_CANONICAL_SLOT_LOC",
                    format!("CanonicalLinkedPcc setConst dst {dst} has non-canonical location"),
                )),
            },
            StoreWorldStmt::Copy { dst, src } => {
                let loc_src = self.loc(*src)?;
                match self.loc(*dst)? {
                    SlotLoc::Reg(r_dst) => emit_load_loc_canonical(&mut self.asm, r_dst, loc_src),
                    SlotLoc::Stack(d_dst) => {
                        emit_load_loc_canonical(&mut self.asm, Gpr::Rax, loc_src)?;
                        emit_store_stack_canonical(&mut self.asm, d_dst, Gpr::Rax)
                    }
                    other => Err(CallError::new(
                        "E_REGALLOC_CANONICAL_SLOT_LOC",
                        format!("CanonicalLinkedPcc copy dst {dst} has non-writable {other:?}"),
                    )),
                }
            }
            StoreWorldStmt::BinOp { op, dst, lhs, rhs } => {
                let loc_l = self.loc(*lhs)?;
                let loc_r = self.loc(*rhs)?;
                let loc_d = self.loc(*dst)?;
                emit_load_loc_canonical(&mut self.asm, Gpr::Rax, loc_l)?;
                emit_load_loc_canonical(&mut self.asm, Gpr::Rcx, loc_r)?;
                emit_binop_core_canonical(&mut self.asm, *op);
                emit_store_loc_canonical(&mut self.asm, Gpr::Rax, loc_d)
            }
            StoreWorldStmt::Load {
                rc,
                width,
                dst,
                base,
                idx,
            } => {
                if *rc != MemRegionClass::Ram {
                    return Err(CallError::new(
                        "E_REGALLOC_UNSUPPORTED_EFFECT",
                        "CanonicalLinkedPcc only supports Ram loads",
                    ));
                }
                let loc_b = self.loc(*base)?;
                let loc_i = self.loc(*idx)?;
                let loc_d = self.loc(*dst)?;
                emit_load_loc_canonical(&mut self.asm, Gpr::Rax, loc_b)?;
                emit_load_loc_canonical(&mut self.asm, Gpr::Rcx, loc_i)?;
                emit_load_mem_core_canonical(&mut self.asm, *width);
                emit_store_loc_canonical(&mut self.asm, Gpr::Rax, loc_d)
            }
            StoreWorldStmt::LoadBE {
                rc,
                width,
                dst,
                base,
                idx,
            } => {
                if *rc != MemRegionClass::Ram {
                    return Err(CallError::new(
                        "E_REGALLOC_UNSUPPORTED_EFFECT",
                        "CanonicalLinkedPcc only supports Ram loads",
                    ));
                }
                let loc_b = self.loc(*base)?;
                let loc_i = self.loc(*idx)?;
                let loc_d = self.loc(*dst)?;
                emit_load_loc_canonical(&mut self.asm, Gpr::Rax, loc_b)?;
                emit_load_loc_canonical(&mut self.asm, Gpr::Rcx, loc_i)?;
                emit_load_mem_core_canonical(&mut self.asm, *width);
                emit_bswap_load_canonical(&mut self.asm, *width);
                emit_store_loc_canonical(&mut self.asm, Gpr::Rax, loc_d)
            }
            StoreWorldStmt::Store {
                rc,
                width,
                base,
                idx,
                val,
            } => {
                if *rc != MemRegionClass::Ram {
                    return Err(CallError::new(
                        "E_REGALLOC_UNSUPPORTED_EFFECT",
                        "CanonicalLinkedPcc only supports Ram stores",
                    ));
                }
                let loc_b = self.loc(*base)?;
                let loc_i = self.loc(*idx)?;
                let loc_v = self.loc(*val)?;
                emit_load_loc_canonical(&mut self.asm, Gpr::Rax, loc_b)?;
                emit_load_loc_canonical(&mut self.asm, Gpr::Rcx, loc_i)?;
                emit_load_loc_canonical(&mut self.asm, Gpr::Rdx, loc_v)?;
                emit_store_mem_core_canonical(&mut self.asm, *width);
                Ok(())
            }
            StoreWorldStmt::StoreBE {
                rc,
                width,
                base,
                idx,
                val,
            } => {
                if *rc != MemRegionClass::Ram {
                    return Err(CallError::new(
                        "E_REGALLOC_UNSUPPORTED_EFFECT",
                        "CanonicalLinkedPcc only supports Ram stores",
                    ));
                }
                let loc_b = self.loc(*base)?;
                let loc_i = self.loc(*idx)?;
                let loc_v = self.loc(*val)?;
                emit_load_loc_canonical(&mut self.asm, Gpr::Rax, loc_b)?;
                emit_load_loc_canonical(&mut self.asm, Gpr::Rcx, loc_i)?;
                emit_load_loc_canonical(&mut self.asm, Gpr::Rdx, loc_v)?;
                emit_bswap_store_canonical(&mut self.asm, *width);
                emit_store_mem_core_canonical(&mut self.asm, *width);
                Ok(())
            }
            StoreWorldStmt::Call {
                dst,
                callee_idx,
                callee_hash,
                args,
            }
            | StoreWorldStmt::CallSW {
                dst,
                callee_idx,
                callee_hash,
                args,
            } => {
                let (call_ord, callee_arity, callee_expected_hash, callee_name, live_across_slots) = {
                    let Some(ref mut linked) = self.linked else {
                        return Err(CallError::new(
                            "E_REGALLOC_NON_LEAF",
                            "CanonicalLinkedPcc call requires linked state",
                        ));
                    };
                    let ord = linked.next_call_ord;
                    linked.next_call_ord += 1;
                    let entry = linked.callees.get(*callee_idx).ok_or_else(|| {
                        CallError::new(
                            "E_REGALLOC_UNKNOWN_CALLEE",
                            format!(
                                "callee index {callee_idx} missing from regalloc linked callee table"
                            ),
                        )
                    })?;
                    let live_set = linked
                        .liveness
                        .per_call_live_across
                        .get(&ord)
                        .cloned()
                        .unwrap_or_default();
                    (
                        ord,
                        entry.arity,
                        entry.callee_hash.clone(),
                        entry.name.clone(),
                        live_set,
                    )
                };

                if callee_expected_hash != callee_hash.as_str() {
                    return Err(CallError::new(
                        "E_REGALLOC_CALLEE_HASH_MISMATCH",
                        format!(
                            "call site #{call_ord} hash `{callee_hash}` != placed callee `{callee_name}` hash `{callee_expected_hash}`"
                        ),
                    ));
                }
                if args.len() != callee_arity || args.len() > ARG_REGS.len() {
                    return Err(CallError::new(
                        "E_REGALLOC_ARITY_MISMATCH",
                        format!(
                            "call to `{callee_name}` passes {} args, callee expects {callee_arity}",
                            args.len()
                        ),
                    ));
                }

                let dst_loc = self.loc(*dst)?;
                if !matches!(dst_loc, SlotLoc::Reg(_) | SlotLoc::Stack(_)) {
                    return Err(CallError::new(
                        "E_REGALLOC_INVALID_CALL_DST",
                        format!("call destination slot {dst} assigned non-writable {dst_loc:?}"),
                    ));
                }

                let mut live_across_homes = Vec::with_capacity(live_across_slots.len());
                for &live_slot in &live_across_slots {
                    let loc = self.loc(live_slot)?;
                    if !slot_loc_is_call_preserved(loc) {
                        return Err(CallError::new(
                            "E_REGALLOC_LIVE_CALLER_SAVED",
                            format!(
                                "call site #{call_ord}: live-across slot {live_slot} assigned caller-clobbered {loc:?}"
                            ),
                        ));
                    }
                    live_across_homes.push(slot_loc_to_entry(live_slot, loc));
                }

                let mut arg_homes = Vec::with_capacity(args.len());
                for (arg_i, &arg_slot) in args.iter().enumerate() {
                    let arg_loc = self.loc(arg_slot)?;
                    arg_homes.push(slot_loc_to_entry(arg_slot, arg_loc));
                    emit_load_loc_canonical(&mut self.asm, ARG_REGS[arg_i], arg_loc)?;
                }

                let call_id = self.asm.call_site();
                emit_store_loc_canonical(&mut self.asm, Gpr::Rax, dst_loc)?;

                let dst_home = slot_loc_to_entry(*dst, dst_loc);
                if let Some(ref mut linked) = self.linked {
                    linked.pending_calls.push(PendingCallPatch {
                        call_id,
                        callee_idx: *callee_idx,
                        arg_homes,
                        dst_home,
                        live_across_homes,
                    });
                }
                Ok(())
            }
            StoreWorldStmt::IfNz {
                cond,
                then_body,
                else_body,
            } => {
                let loc_c = self.loc(*cond)?;
                match loc_c {
                    SlotLoc::Reg(cr) => emit_test_rr(&mut self.asm, cr),
                    SlotLoc::Stack(_) | SlotLoc::Const(_) => {
                        emit_load_loc_canonical(&mut self.asm, Gpr::Rax, loc_c)?;
                        emit_test_rr(&mut self.asm, Gpr::Rax);
                    }
                    SlotLoc::Dead | SlotLoc::FusedCond => {
                        return Err(CallError::new(
                            "E_REGALLOC_CANONICAL_SLOT_LOC",
                            format!("CanonicalLinkedPcc ifNz cond {cond} has non-canonical {loc_c:?}"),
                        ));
                    }
                }
                let else_label = self.asm.new_label();
                let join_label = self.asm.new_label();
                // `je else_label` (`0f 84 rel32`)
                self.asm.jcc(CondCode::Eq, else_label);
                self.emit_canonical_linked_stmt(then_body)?;
                // Always emit explicit `jmp join_label` (`e9 rel32`) even when `else_body` is `Nop`.
                self.asm.jmp(join_label);
                self.asm.bind_label(else_label);
                self.emit_canonical_linked_stmt(else_body)?;
                self.asm.bind_label(join_label);
                Ok(())
            }
            StoreWorldStmt::ForLoop {
                count_slot,
                iter_slot,
                body,
            } => {
                if iter_slot == count_slot
                    || !sw_slot_not_written(*count_slot, body)
                    || !sw_slot_not_written(*iter_slot, body)
                {
                    return Err(CallError::new(
                        "E_REGALLOC_LOOP_ALIAS",
                        format!(
                            "CanonicalLinkedPcc forLoop requires distinct unwritten count ({count_slot}) and iter ({iter_slot})"
                        ),
                    ));
                }
                let iter_loc = self.loc(*iter_slot)?;
                let count_loc = self.loc(*count_slot)?;
                match iter_loc {
                    SlotLoc::Reg(ir) => emit_mov_imm_canonical(&mut self.asm, ir, 0),
                    SlotLoc::Stack(off) => {
                        emit_mov_imm_canonical(&mut self.asm, Gpr::Rax, 0);
                        emit_store_stack_canonical(&mut self.asm, off, Gpr::Rax)?;
                    }
                    other => {
                        return Err(CallError::new(
                            "E_REGALLOC_INVALID_ITER",
                            format!("CanonicalLinkedPcc forLoop iter_slot {iter_slot} is {other:?}"),
                        ));
                    }
                }
                let ordinal = self.next_loop;
                self.next_loop = self.next_loop.saturating_add(1);
                let head_label = self.asm.new_label();
                let exit_label = self.asm.new_label();
                self.asm.bind_label(head_label);
                emit_load_loc_canonical(&mut self.asm, Gpr::Rax, iter_loc)?;
                emit_load_loc_canonical(&mut self.asm, Gpr::Rcx, count_loc)?;
                self.asm.push(RegAllocInst::CmpRR {
                    lhs: Gpr::Rax,
                    rhs: Gpr::Rcx,
                });
                self.asm.jcc(CondCode::Uge, exit_label);
                self.loop_break_labels.push(exit_label);
                let body_res = self.emit_canonical_linked_stmt(body);
                let _ = self.loop_break_labels.pop();
                body_res?;
                match iter_loc {
                    SlotLoc::Reg(ir) => emit_inc_r(&mut self.asm, ir),
                    SlotLoc::Stack(off) => {
                        emit_load_stack_canonical(&mut self.asm, Gpr::Rax, off)?;
                        emit_inc_r(&mut self.asm, Gpr::Rax);
                        emit_store_stack_canonical(&mut self.asm, off, Gpr::Rax)?;
                    }
                    SlotLoc::Const(_) | SlotLoc::Dead | SlotLoc::FusedCond => unreachable!(),
                }
                self.asm.jmp(head_label);
                self.asm.bind_label(exit_label);
                self.loop_labels.push(PendingLoopLabels {
                    ordinal,
                    head_label,
                    exit_label,
                    iter_slot: *iter_slot,
                    count_slot: *count_slot,
                });
                Ok(())
            }
            StoreWorldStmt::BreakIf { cond_slot } => {
                let loc_c = self.loc(*cond_slot)?;
                match loc_c {
                    SlotLoc::Reg(cr) => emit_test_rr(&mut self.asm, cr),
                    SlotLoc::Stack(_) | SlotLoc::Const(_) => {
                        emit_load_loc_canonical(&mut self.asm, Gpr::Rax, loc_c)?;
                        emit_test_rr(&mut self.asm, Gpr::Rax);
                    }
                    SlotLoc::Dead | SlotLoc::FusedCond => {
                        return Err(CallError::new(
                            "E_REGALLOC_CANONICAL_SLOT_LOC",
                            format!(
                                "CanonicalLinkedPcc break_if cond {cond_slot} has non-canonical {loc_c:?}"
                            ),
                        ));
                    }
                }
                let Some(&exit_label) = self.loop_break_labels.last() else {
                    return Err(CallError::new(
                        "E_SW_BREAK_OUTSIDE_LOOP",
                        "CanonicalLinkedPcc break_if emitted outside any enclosing `for` loop",
                    ));
                };
                // `jnz exit_label` (`0f 85 rel32`)
                self.asm.jcc(CondCode::Ne, exit_label);
                Ok(())
            }
        }
    }
}

// ============================================================================
// Public Entry Points
// ============================================================================

/// Simultaneously transfer System V AMD64 entry arguments (`rdi, rsi, rdx, rcx, r8, r9`) into
/// their allocated slots without clobbering `r8`/`r9` before they are read.
///
/// Stack-spilled destinations are stored first (zero register clobbers); remaining register-to-
/// register moves are scheduled via parallel-move resolution using `rax` (disjoint from both
/// `SYSV_ARG_REGS` and `ALLOCATABLE_REGS`) solely as a cycle-breaking temporary.
fn emit_entry_arg_moves_sysv6(
    asm: &mut AsmProgram,
    arg_locs: &[SlotLoc],
    canonical_stack: bool,
) -> Result<(), CallError> {
    if arg_locs.len() > SYSV_ARG_REGS.len() {
        return Err(CallError::new(
            "E_REGALLOC_ARITY_MISMATCH",
            format!(
                "entry arg count {} exceeds System V 6-register limit",
                arg_locs.len()
            ),
        ));
    }
    let mut pending: Vec<(Gpr, Gpr)> = Vec::new();
    for (slot_idx, &loc) in arg_locs.iter().enumerate() {
        let src = SYSV_ARG_REGS[slot_idx];
        match loc {
            SlotLoc::Stack(off) => {
                if canonical_stack {
                    emit_store_stack_canonical(asm, off, src)?;
                } else {
                    emit_store_stack(asm, off, src)?;
                }
            }
            SlotLoc::Reg(dst) => {
                if pending.iter().any(|&(_, existing_dst)| existing_dst == dst) {
                    return Err(CallError::new(
                        "E_REGALLOC_INTERNAL",
                        format!("duplicate entry arg register destination {dst:?}"),
                    ));
                }
                if dst != src {
                    pending.push((src, dst));
                }
            }
            SlotLoc::Dead | SlotLoc::Const(_) | SlotLoc::FusedCond => {}
        }
    }
    while !pending.is_empty() {
        if let Some(pos) = pending
            .iter()
            .position(|&(_, dst)| !pending.iter().any(|&(src, _)| src == dst))
        {
            let (src, dst) = pending.remove(pos);
            emit_mov_rr(asm, dst, src);
        } else {
            let (src, _dst) = pending[0];
            emit_mov_rr(asm, Gpr::Rax, src);
            pending[0].0 = Gpr::Rax;
        }
    }
    Ok(())
}

/// Compile any leaf `StoreWorldSsaProgram` using loop-aware interval register allocation,
/// top-level constant propagation, fused `cmp + jcc` lowering, and compact `disp8` spills
/// into a standalone `-nostdlib` PIC x86-64 ELF64 `.so`.
pub fn compile_store_world_regalloc(
    prog: &StoreWorldSsaProgram,
) -> Result<RegallocStoreWorldArtifact, CallError> {
    if prog.body().call_count() > 0 {
        return Err(CallError::new(
            "E_REGALLOC_NON_LEAF",
            format!(
                "function `{}` has {} call sites; compile_store_world_regalloc supports leaf programs only",
                prog.fn_name(),
                prog.body().call_count()
            ),
        ));
    }

    let plan = plan_allocation(prog)?;
    let mut emitter = RegallocEmitter::new(&plan.slot_locs);

    // System V AMD64 Prologue: save ONLY callee-saved registers that were allocated,
    // plus `rbp` frame pointer when `frame_bytes > 0` (matches `X86_64RegAllocSem.validatePrologue`).
    for &reg in &plan.saved_callee_regs {
        emit_push(&mut emitter.asm, reg);
    }
    if plan.frame_bytes > 0 {
        emit_push(&mut emitter.asm, Gpr::Rbp);
        emit_mov_rr(&mut emitter.asm, Gpr::Rbp, Gpr::Rsp);
        emit_sub_rsp(&mut emitter.asm, plan.frame_bytes)?;
    }

    // Move live entry arguments (`rdi, rsi, rdx, rcx`, plus `r8, r9` for 5..=6-arg kernels)
    // into their allocated slots.
    if prog.arity() <= ARG_REGS.len() {
        for (slot_idx, &arg_reg) in ARG_REGS.iter().enumerate() {
            match plan.slot_locs[slot_idx] {
                SlotLoc::Reg(dr) => emit_mov_rr(&mut emitter.asm, dr, arg_reg),
                SlotLoc::Stack(off) => emit_store_stack(&mut emitter.asm, off, arg_reg)?,
                SlotLoc::Dead | SlotLoc::Const(_) | SlotLoc::FusedCond => {}
            }
        }
    } else {
        emit_entry_arg_moves_sysv6(&mut emitter.asm, &plan.slot_locs[..prog.arity()], false)?;
    }

    // Body.
    emitter.emit_stmt(prog.body())?;
    let epilogue_label = emitter.asm.new_label();
    emitter.asm.bind_label(epilogue_label);
    let pending_loops = std::mem::take(&mut emitter.loop_labels);

    // Epilogue: materialize return value into `rax`, release frame, restore callee-saved regs, `ret`
    // (matches `X86_64RegAllocSem.validateEpilogue`).
    emitter.load_slot_into(prog.ret_slot(), Gpr::Rax)?;
    if plan.frame_bytes > 0 {
        emit_add_rsp(&mut emitter.asm, plan.frame_bytes)?;
        emit_pop(&mut emitter.asm, Gpr::Rbp);
    }
    for &reg in plan.saved_callee_regs.iter().rev() {
        emit_pop(&mut emitter.asm, reg);
    }
    emitter.asm.push(RegAllocInst::Ret);

    let encoded = emitter
        .asm
        .encode_leaf(BranchRelaxPolicy::FixedRel32)
        .map_err(map_encode_error)?;
    let epilogue_offset = encoded.label_offset(epilogue_label).map_err(map_encode_error)?;
    let mut loops = Vec::with_capacity(pending_loops.len());
    for l in pending_loops {
        loops.push(EmittedLoop {
            ordinal: l.ordinal,
            head_offset: encoded.label_offset(l.head_label).map_err(map_encode_error)?,
            exit_offset: encoded.label_offset(l.exit_label).map_err(map_encode_error)?,
            iter_slot: l.iter_slot,
            count_slot: l.count_slot,
        });
    }
    let text_bytes = encoded.bytes;
    let elf_bytes = package_linked_pic_elf64_so(prog.fn_name(), &text_bytes, &[])?;
    let text_blake3 = hash_pcc_text_bytes(&text_bytes);
    let raw_text_blake3 = blake3::hash(&text_bytes).to_hex().to_string();
    let elf_blake3 = blake3::hash(&elf_bytes).to_hex().to_string();
    let frame_stack_bytes = if plan.frame_bytes > 0 {
        plan.frame_bytes.saturating_add(8)
    } else {
        0
    };
    let static_stack_bound_bytes = plan
        .saved_callee_regs
        .len()
        .saturating_mul(8)
        .saturating_add(frame_stack_bytes);
    let saved_callee_regs: Vec<String> = plan
        .saved_callee_regs
        .iter()
        .map(|r| r.name().to_string())
        .collect();
    let slot_locations: Vec<RegallocSlotEntry> = plan
        .slot_locs
        .iter()
        .enumerate()
        .map(|(slot, &loc)| slot_loc_to_entry(slot, loc))
        .collect();
    let alloc_map = RegallocAllocationMap {
        schema: "noble-regalloc-map/v1".to_string(),
        fn_name: prog.fn_name().to_string(),
        ssa_blake3: prog.ssa_blake3().to_string(),
        num_slots: prog.num_slots(),
        ret_slot: prog.ret_slot(),
        slot_locations,
        callee_saved_pushed: saved_callee_regs.clone(),
        frame_bytes: plan.frame_bytes,
        static_stack_bound_bytes,
        reg_pool: ALLOCATABLE_REGS
            .iter()
            .map(|r| r.name().to_string())
            .collect(),
        regs_allocated: plan.reg_allocated_slots,
        spilled_slots: plan.spilled_slots,
        spill_frame_slots: plan.spill_frame_slots,
        const_folded_slots: plan.const_folded_slots,
        fused_cond_slots: plan.fused_cond_slots,
        dead_slots: plan.dead_slots,
    };
    let locations = location_report(
        prog,
        ImageFacts {
            lowering: "regalloc",
            raw_text_blake3: raw_text_blake3.clone(),
            text_bytes: text_bytes.len(),
            saved_callee_regs: saved_callee_regs.clone(),
            frame_bytes: plan.frame_bytes,
            epilogue_offset,
        },
        plan.slot_locs.iter().map(|&loc| loc.report_location()).collect(),
        &loops,
        &|slot| plan.slot_locs.get(slot).and_then(|&loc| loc.const_value()),
    )?;

    Ok(RegallocStoreWorldArtifact {
        program: format!("ssa:{}", prog.fn_name()),
        fn_name: prog.fn_name().to_string(),
        ssa_blake3: prog.ssa_blake3().to_string(),
        num_slots: prog.num_slots(),
        reg_allocated_slots: plan.reg_allocated_slots,
        const_folded_slots: plan.const_folded_slots,
        fused_cond_slots: plan.fused_cond_slots,
        spilled_slots: plan.spilled_slots,
        spill_frame_slots: plan.spill_frame_slots,
        dead_slots: plan.dead_slots,
        saved_callee_regs,
        frame_bytes: plan.frame_bytes,
        static_stack_bound_bytes,
        text_len: text_bytes.len(),
        text_blake3,
        raw_text_blake3,
        elf_blake3,
        stmt_count: prog.body().stmt_count(),
        alloc_map,
        locations,
        text_bytes,
        elf_bytes,
    })
}

/// Parse and compile a leaf `StoreWorld` `.nssa` source string with the register-allocating backend.
pub fn compile_store_world_ssa_regalloc(
    ssa_src: &str,
    fn_name_override: Option<&str>,
) -> Result<RegallocStoreWorldArtifact, CallError> {
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let parsed = parse_store_world_ssa(ssa_src, &reg)?;
    let mut art = compile_store_world_regalloc(&parsed)?;
    if let Some(custom) = fn_name_override.map(str::trim).filter(|s| !s.is_empty()) {
        if custom != art.fn_name {
            art.fn_name = custom.to_string();
            art.alloc_map.fn_name = custom.to_string();
            art.locations.fn_name = custom.to_string();
            art.elf_bytes = package_linked_pic_elf64_so(custom, &art.text_bytes, &[])?;
            art.elf_blake3 = blake3::hash(&art.elf_bytes).to_hex().to_string();
        }
    }
    Ok(art)
}

fn validate_regalloc_callee_inputs(callees: &[RegallocCalleeInput]) -> Result<(), CallError> {
    for (idx, c) in callees.iter().enumerate() {
        let RegallocCalleeInput {
            callee_idx,
            name,
            selector_kind,
            abi_kind: _,
            callee_hash,
            ssa_blake3: _,
            raw_text_blake3,
            text_blake3,
            arity,
            static_stack_bytes,
            text_bytes,
        } = c;
        if *callee_idx != idx {
            return Err(CallError::new(
                "E_REGALLOC_INVALID_CALLEE_TABLE",
                format!("non-contiguous callee_idx {callee_idx} at position {idx}"),
            ));
        }
        if name.trim().is_empty() {
            return Err(CallError::new(
                "E_REGALLOC_INVALID_CALLEE_TABLE",
                format!("callee[{idx}] has empty name"),
            ));
        }
        if *arity > ARG_REGS.len() {
            return Err(CallError::new(
                "E_REGALLOC_ARITY_MISMATCH",
                format!("callee `{name}` arity {arity} exceeds System V 4-arg limit"),
            ));
        }
        if text_bytes.is_empty() {
            return Err(CallError::new(
                "E_REGALLOC_UNKNOWN_CALLEE",
                format!("callee `{name}` has empty machine code"),
            ));
        }
        if *static_stack_bytes > MAX_SW_STATIC_STACK_BYTES {
            return Err(CallError::new(
                "E_REGALLOC_STACK_OVERFLOW",
                format!(
                    "callee `{name}` static_stack_bytes ({static_stack_bytes}) exceeds limit {MAX_SW_STATIC_STACK_BYTES}"
                ),
            ));
        }
        let _ = Blake3Hex::parse(callee_hash).map_err(|_| {
            CallError::new(
                "E_REGALLOC_CALLEE_HASH_MISMATCH",
                format!("callee `{name}` callee_hash `{callee_hash}` is not valid 64-hex BLAKE3"),
            )
        })?;
        let actual_raw = blake3::hash(text_bytes).to_hex().to_string();
        if actual_raw != *raw_text_blake3 {
            return Err(CallError::new(
                "E_REGALLOC_CALLEE_HASH_MISMATCH",
                format!(
                    "callee `{name}` raw_text_blake3 mismatch (recorded={raw_text_blake3}, actual={actual_raw})"
                ),
            ));
        }
        if *selector_kind == RegallocCalleeSelectorKind::RawTextBlake3
            && callee_hash != raw_text_blake3
        {
            return Err(CallError::new(
                "E_REGALLOC_CALLEE_HASH_MISMATCH",
                format!(
                    "callee `{name}` selector_kind=raw_text_blake3 but callee_hash `{callee_hash}` != raw_text_blake3 `{raw_text_blake3}`"
                ),
            ));
        }
        let actual_text = hash_pcc_text_bytes(text_bytes);
        if actual_text != *text_blake3 {
            return Err(CallError::new(
                "E_REGALLOC_CALLEE_HASH_MISMATCH",
                format!(
                    "callee `{name}` text_blake3 mismatch (recorded={text_blake3}, actual={actual_text})"
                ),
            ));
        }
    }
    Ok(())
}

fn max_child_call_stack_checked(
    stmt: &StoreWorldStmt,
    callees: &[RegallocCalleeInput],
) -> Result<usize, CallError> {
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
        }
        | StoreWorldStmt::BreakIf { cond_slot: _ } => Ok(0),
        StoreWorldStmt::Call {
            dst: _,
            callee_idx,
            callee_hash: _,
            args: _,
        }
        | StoreWorldStmt::CallSW {
            dst: _,
            callee_idx,
            callee_hash: _,
            args: _,
        } => {
            let entry = callees.get(*callee_idx).ok_or_else(|| {
                CallError::new(
                    "E_REGALLOC_UNKNOWN_CALLEE",
                    format!("callee index {callee_idx} missing from regalloc linked callee table"),
                )
            })?;
            8usize.checked_add(entry.static_stack_bytes).ok_or_else(|| {
                CallError::new(
                    "E_REGALLOC_STACK_OVERFLOW",
                    format!(
                        "call overhead + callee `{}` stack ({}) overflow",
                        entry.name, entry.static_stack_bytes
                    ),
                )
            })
        }
        StoreWorldStmt::IfNz {
            cond: _,
            then_body,
            else_body,
        } => {
            let t = max_child_call_stack_checked(then_body, callees)?;
            let e = max_child_call_stack_checked(else_body, callees)?;
            Ok(t.max(e))
        }
        StoreWorldStmt::ForLoop {
            count_slot: _,
            iter_slot: _,
            body,
        } => max_child_call_stack_checked(body, callees),
        StoreWorldStmt::Pair(a, b) => {
            let ma = max_child_call_stack_checked(a, callees)?;
            let mb = max_child_call_stack_checked(b, callees)?;
            Ok(ma.max(mb))
        }
    }
}

/// Compile and link any `StoreWorldSsaProgram` (including `Call` / `CallSW` sites to mixed
/// stack-ABI, regalloc-ABI, and builtin leaf callees) in the requested [`RegallocEmitMode`]:
/// - [`RegallocEmitMode::OptimizedLeaf`]: compact peephole lowering (`FusedCond`, imm folding).
/// - [`RegallocEmitMode::CanonicalLinkedPcc`]: exact canonical linked x86-64 byte grammar
///   validated bit-for-bit by `X86_64RegAllocLinkedSem.validateRALinked`, plus strictly data-only
///   `noble-regalloc-linked-map/v1` (`linked_alloc_map = Some(...)`).
///
/// Strictly **UNTRUSTED**: emits ZERO Lean source code, ZERO tactics, and ZERO proof claims.
pub fn compile_store_world_regalloc_linked_with_mode(
    prog: &StoreWorldSsaProgram,
    callees: &[RegallocCalleeInput],
    emit_mode: RegallocEmitMode,
) -> Result<RegallocLinkedArtifact, CallError> {
    let view = RegallocProgRef::from_program(prog);
    compile_store_world_regalloc_linked_core(&view, Some(prog), callees, emit_mode)
}

/// Backwards-compatible entry point compiling linked `StoreWorldSsaProgram` in
/// [`RegallocEmitMode::OptimizedLeaf`] mode.
pub fn compile_store_world_regalloc_linked(
    prog: &StoreWorldSsaProgram,
    callees: &[RegallocCalleeInput],
) -> Result<RegallocLinkedArtifact, CallError> {
    compile_store_world_regalloc_linked_with_mode(prog, callees, RegallocEmitMode::OptimizedLeaf)
}

fn prog_ref_emitted_loops(stmt: &StoreWorldStmt, fold: ConstFold<'_>) -> usize {
    match stmt {
        StoreWorldStmt::ForLoop { body, .. } => prog_ref_emitted_loops(body, fold).saturating_add(1),
        StoreWorldStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => match fold(*cond) {
            Some(v) if v != 0 => prog_ref_emitted_loops(then_body, fold),
            Some(_) => prog_ref_emitted_loops(else_body, fold),
            None => prog_ref_emitted_loops(then_body, fold)
                .saturating_add(prog_ref_emitted_loops(else_body, fold)),
        },
        StoreWorldStmt::Pair(a, b) => prog_ref_emitted_loops(a, fold)
            .saturating_add(prog_ref_emitted_loops(b, fold)),
        StoreWorldStmt::Nop
        | StoreWorldStmt::SetConst { .. }
        | StoreWorldStmt::Copy { .. }
        | StoreWorldStmt::BinOp { .. }
        | StoreWorldStmt::Load { .. }
        | StoreWorldStmt::LoadBE { .. }
        | StoreWorldStmt::Store { .. }
        | StoreWorldStmt::StoreBE { .. }
        | StoreWorldStmt::Call { .. }
        | StoreWorldStmt::CallSW { .. }
        | StoreWorldStmt::BreakIf { .. } => 0,
    }
}

fn prog_ref_written_slots(stmt: &StoreWorldStmt, fold: ConstFold<'_>, out: &mut BTreeSet<usize>) {
    match stmt {
        StoreWorldStmt::SetConst { dst, .. }
        | StoreWorldStmt::Copy { dst, .. }
        | StoreWorldStmt::BinOp { dst, .. }
        | StoreWorldStmt::Load { dst, .. }
        | StoreWorldStmt::LoadBE { dst, .. }
        | StoreWorldStmt::Call { dst, .. }
        | StoreWorldStmt::CallSW { dst, .. } => {
            out.insert(*dst);
        }
        StoreWorldStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => match fold(*cond) {
            Some(v) if v != 0 => prog_ref_written_slots(then_body, fold, out),
            Some(_) => prog_ref_written_slots(else_body, fold, out),
            None => {
                prog_ref_written_slots(then_body, fold, out);
                prog_ref_written_slots(else_body, fold, out);
            }
        },
        StoreWorldStmt::ForLoop { iter_slot, body, .. } => {
            out.insert(*iter_slot);
            prog_ref_written_slots(body, fold, out);
        }
        StoreWorldStmt::Pair(a, b) => {
            prog_ref_written_slots(a, fold, out);
            prog_ref_written_slots(b, fold, out);
        }
        StoreWorldStmt::Nop
        | StoreWorldStmt::Store { .. }
        | StoreWorldStmt::StoreBE { .. }
        | StoreWorldStmt::BreakIf { .. } => {}
    }
}

fn prog_ref_loop_head_live(
    body: &StoreWorldStmt,
    count_slot: usize,
    iter_slot: usize,
    live_after: &BTreeSet<usize>,
    fold: ConstFold<'_>,
) -> BTreeSet<usize> {
    let mut head = live_after.clone();
    head.insert(count_slot);
    head.insert(iter_slot);
    loop {
        let mut next = live_before(body, &head, Some(live_after), fold);
        next.extend(live_after.iter().copied());
        next.insert(count_slot);
        next.insert(iter_slot);
        if next == head {
            return head;
        }
        head = next;
    }
}

fn prog_ref_record_heads(
    stmt: &StoreWorldStmt,
    live_after: &BTreeSet<usize>,
    loop_exit_live: Option<&BTreeSet<usize>>,
    fold: ConstFold<'_>,
    ordinal: usize,
    heads: &mut BTreeMap<usize, (usize, usize, BTreeSet<usize>, BTreeSet<usize>, BTreeSet<usize>)>,
) -> BTreeSet<usize> {
    match stmt {
        StoreWorldStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => match fold(*cond) {
            Some(v) if v != 0 => {
                prog_ref_record_heads(then_body, live_after, loop_exit_live, fold, ordinal, heads)
            }
            Some(_) => {
                prog_ref_record_heads(else_body, live_after, loop_exit_live, fold, ordinal, heads)
            }
            None => {
                let else_ordinal = ordinal.saturating_add(prog_ref_emitted_loops(then_body, fold));
                let mut out = prog_ref_record_heads(
                    then_body,
                    live_after,
                    loop_exit_live,
                    fold,
                    ordinal,
                    heads,
                );
                out.extend(prog_ref_record_heads(
                    else_body,
                    live_after,
                    loop_exit_live,
                    fold,
                    else_ordinal,
                    heads,
                ));
                out.insert(*cond);
                out
            }
        },
        StoreWorldStmt::ForLoop {
            count_slot,
            iter_slot,
            body,
        } => {
            let head = prog_ref_loop_head_live(body, *count_slot, *iter_slot, live_after, fold);
            let _ = prog_ref_record_heads(
                body,
                &head,
                Some(live_after),
                fold,
                ordinal.saturating_add(1),
                heads,
            );
            let mut written = BTreeSet::new();
            written.insert(*iter_slot);
            prog_ref_written_slots(body, fold, &mut written);
            heads.insert(
                ordinal,
                (*iter_slot, *count_slot, head.clone(), live_after.clone(), written),
            );
            let mut out = head;
            out.remove(iter_slot);
            out.insert(*count_slot);
            out
        }
        StoreWorldStmt::Pair(a, b) => {
            let b_ordinal = ordinal.saturating_add(prog_ref_emitted_loops(a, fold));
            let mid = prog_ref_record_heads(b, live_after, loop_exit_live, fold, b_ordinal, heads);
            prog_ref_record_heads(a, &mid, loop_exit_live, fold, ordinal, heads)
        }
        StoreWorldStmt::Nop
        | StoreWorldStmt::SetConst { .. }
        | StoreWorldStmt::Copy { .. }
        | StoreWorldStmt::BinOp { .. }
        | StoreWorldStmt::Load { .. }
        | StoreWorldStmt::LoadBE { .. }
        | StoreWorldStmt::Store { .. }
        | StoreWorldStmt::StoreBE { .. }
        | StoreWorldStmt::Call { .. }
        | StoreWorldStmt::CallSW { .. }
        | StoreWorldStmt::BreakIf { .. } => live_before(stmt, live_after, loop_exit_live, fold),
    }
}

fn build_prog_ref_location_report(
    prog: &RegallocProgRef<'_>,
    image: ImageFacts,
    slots: Vec<SlotLocation>,
    loops: &[EmittedLoop],
    fold: ConstFold<'_>,
) -> Result<LocationReport, CallError> {
    let mut exit_live = BTreeSet::new();
    exit_live.insert(prog.ret_slot);
    let mut heads = BTreeMap::new();
    let _ = prog_ref_record_heads(prog.body, &exit_live, None, fold, 0, &mut heads);
    let mut reported = Vec::with_capacity(loops.len());
    for lp in loops {
        let Some((iter_slot, count_slot, live, exit_lv, written)) = heads.get(&lp.ordinal) else {
            return Err(CallError::new(
                "E_LOCATIONS_LOOP_ORDER",
                format!(
                    "emitted loop {} (iter {}, count {}) missing from linked statement tree",
                    lp.ordinal, lp.iter_slot, lp.count_slot
                ),
            ));
        };
        if *iter_slot != lp.iter_slot || *count_slot != lp.count_slot {
            return Err(CallError::new(
                "E_LOCATIONS_LOOP_ORDER",
                format!(
                    "emitted loop {} (iter {}, count {}) disagrees with statement tree ({}, {})",
                    lp.ordinal, lp.iter_slot, lp.count_slot, iter_slot, count_slot
                ),
            ));
        }
        reported.push(LoopHeadReport {
            ordinal: lp.ordinal,
            head_offset: lp.head_offset,
            exit_offset: lp.exit_offset,
            iter_slot: lp.iter_slot,
            count_slot: lp.count_slot,
            live_slots: live.iter().copied().collect(),
            exit_live_slots: exit_lv.iter().copied().collect(),
            written_slots: written.iter().copied().collect(),
        });
    }
    reported.sort_by_key(|l| l.ordinal);
    Ok(LocationReport {
        schema: LOCATIONS_SCHEMA.to_string(),
        trust_role: "untrusted_compiler_zero_lean_emission".to_string(),
        lowering: image.lowering.to_string(),
        fn_name: prog.fn_name.to_string(),
        ssa_blake3: prog.ssa_blake3.to_string(),
        raw_text_blake3: image.raw_text_blake3,
        text_bytes: image.text_bytes,
        saved_callee_regs: image.saved_callee_regs,
        frame_pointer: image.frame_bytes > 0,
        frame_bytes: image.frame_bytes,
        arity: prog.arity,
        num_slots: prog.num_slots,
        ret_slot: prog.ret_slot,
        epilogue_offset: image.epilogue_offset,
        slots: slots
            .into_iter()
            .enumerate()
            .map(|(slot, location)| SlotLocationEntry { slot, location })
            .collect(),
        loops: reported,
        body: prog.body.clone(),
    })
}

fn compile_store_world_regalloc_linked_core(
    prog: &RegallocProgRef<'_>,
    source_prog: Option<&StoreWorldSsaProgram>,
    callees: &[RegallocCalleeInput],
    emit_mode: RegallocEmitMode,
) -> Result<RegallocLinkedArtifact, CallError> {
    check_supported_linked_effects(prog.body)?;
    validate_regalloc_callee_inputs(callees)?;

    let liveness = compute_call_liveness_for_mode(prog.body, prog.ret_slot, emit_mode);
    let plan = plan_allocation_inner(prog, Some(&liveness), emit_mode)?;
    let has_calls = prog.body.call_count() > 0;
    let caller_stack_bytes =
        verify_pre_call_rsp_alignment(plan.saved_callee_regs.len(), plan.frame_bytes, has_calls)?;
    let max_child_call_stack_bytes = max_child_call_stack_checked(prog.body, callees)?;
    let static_stack_bound_bytes = caller_stack_bytes
        .checked_add(max_child_call_stack_bytes)
        .ok_or_else(|| {
            CallError::new(
                "E_REGALLOC_STACK_OVERFLOW",
                "caller_stack_bytes + max_child_call_stack_bytes overflow",
            )
        })?;
    if static_stack_bound_bytes > MAX_SW_STATIC_STACK_BYTES {
        return Err(CallError::new(
            "E_REGALLOC_STACK_OVERFLOW",
            format!(
                "static_stack_bound_bytes ({static_stack_bound_bytes}) exceeds limit {MAX_SW_STATIC_STACK_BYTES}"
            ),
        ));
    }

    let mut emitter = RegallocEmitter::new_linked(&plan.slot_locs, callees, &liveness);

    // System V AMD64 Prologue: save allocated callee-saved regs + `rbp` frame if `frame_bytes > 0`.
    for &reg in &plan.saved_callee_regs {
        emit_push(&mut emitter.asm, reg);
    }
    if plan.frame_bytes > 0 {
        emit_push(&mut emitter.asm, Gpr::Rbp);
        emit_mov_rr(&mut emitter.asm, Gpr::Rbp, Gpr::Rsp);
        match emit_mode {
            RegallocEmitMode::OptimizedLeaf => emit_sub_rsp(&mut emitter.asm, plan.frame_bytes)?,
            RegallocEmitMode::CanonicalLinkedPcc => {
                emit_sub_rsp_canonical(&mut emitter.asm, plan.frame_bytes)?;
            }
        }
    }

    // Move live entry arguments into their allocated slots.
    match emit_mode {
        RegallocEmitMode::OptimizedLeaf => {
            if prog.arity <= ARG_REGS.len() {
                for (slot_idx, &arg_reg) in ARG_REGS.iter().enumerate() {
                    match plan.slot_locs[slot_idx] {
                        SlotLoc::Reg(dr) => emit_mov_rr(&mut emitter.asm, dr, arg_reg),
                        SlotLoc::Stack(off) => emit_store_stack(&mut emitter.asm, off, arg_reg)?,
                        SlotLoc::Dead | SlotLoc::Const(_) | SlotLoc::FusedCond => {}
                    }
                }
            } else {
                emit_entry_arg_moves_sysv6(&mut emitter.asm, &plan.slot_locs[..prog.arity], false)?;
            }
        }
        RegallocEmitMode::CanonicalLinkedPcc => {
            if prog.arity <= ARG_REGS.len() {
                for (slot_idx, &arg_reg) in ARG_REGS.iter().take(prog.arity).enumerate() {
                    emit_store_loc_canonical(&mut emitter.asm, arg_reg, plan.slot_locs[slot_idx])?;
                }
            } else {
                emit_entry_arg_moves_sysv6(&mut emitter.asm, &plan.slot_locs[..prog.arity], true)?;
            }
        }
    }

    // Body (emitting typed symbolic `CallSite` items resolved after caller layout).
    match emit_mode {
        RegallocEmitMode::OptimizedLeaf => emitter.emit_stmt(prog.body)?,
        RegallocEmitMode::CanonicalLinkedPcc => emitter.emit_canonical_linked_stmt(prog.body)?,
    }
    let epilogue_label = emitter.asm.new_label();
    emitter.asm.bind_label(epilogue_label);
    let pending_loops = std::mem::take(&mut emitter.loop_labels);

    // Epilogue: materialize return value into `rax`, release frame, restore callee-saved regs, `ret`.
    match emit_mode {
        RegallocEmitMode::OptimizedLeaf => {
            emitter.load_slot_into(prog.ret_slot, Gpr::Rax)?;
            if plan.frame_bytes > 0 {
                emit_add_rsp(&mut emitter.asm, plan.frame_bytes)?;
                emit_pop(&mut emitter.asm, Gpr::Rbp);
            }
        }
        RegallocEmitMode::CanonicalLinkedPcc => {
            emit_load_loc_canonical(&mut emitter.asm, Gpr::Rax, plan.slot_locs[prog.ret_slot])?;
            if plan.frame_bytes > 0 {
                emit_add_rsp_canonical(&mut emitter.asm, plan.frame_bytes)?;
                emit_pop(&mut emitter.asm, Gpr::Rbp);
            }
        }
    }
    for &reg in plan.saved_callee_regs.iter().rev() {
        emit_pop(&mut emitter.asm, reg);
    }
    emitter.asm.push(RegAllocInst::Ret);

    let pending_calls = emitter
        .linked
        .take()
        .map(|s| s.pending_calls)
        .unwrap_or_default();
    let layout = emitter
        .asm
        .compute_layout(BranchRelaxPolicy::FixedRel32)
        .map_err(map_encode_error)?;
    let caller_len = layout.total_bytes;

    // Place all callees contiguously at 16-byte-aligned offsets after `caller_bytes`.
    let mut cursor = align_up_16(caller_len);
    let mut placed_callees = Vec::with_capacity(callees.len());
    for c in callees {
        let target_offset = cursor;
        let target_vaddr = REGALLOC_LINKED_TEXT_BASE_VADDR
            .checked_add(target_offset as u64)
            .ok_or_else(|| {
                CallError::new("E_REGALLOC_REL32_RANGE", "callee target_vaddr overflow")
            })?;
        placed_callees.push(RegallocPlacedCallee {
            callee_idx: c.callee_idx,
            name: c.name.clone(),
            selector_kind: c.selector_kind,
            abi_kind: c.abi_kind,
            callee_hash: c.callee_hash.clone(),
            ssa_blake3: c.ssa_blake3.clone(),
            raw_text_blake3: c.raw_text_blake3.clone(),
            text_blake3: c.text_blake3.clone(),
            target_offset,
            target_vaddr,
            byte_len: c.text_bytes.len(),
            arity: c.arity,
            static_stack_bytes: c.static_stack_bytes,
        });
        let end_off = target_offset.checked_add(c.text_bytes.len()).ok_or_else(|| {
            CallError::new("E_REGALLOC_REL32_RANGE", "linked image size overflow")
        })?;
        cursor = align_up_16(end_off);
    }

    // Bind every symbolic `CallSiteId` to its exact placed callee entry and run the single typed encode pass.
    let mut call_targets: BTreeMap<CallSiteId, usize> = BTreeMap::new();
    for pending in &pending_calls {
        let placed = placed_callees.get(pending.callee_idx).ok_or_else(|| {
            CallError::new(
                "E_REGALLOC_UNKNOWN_CALLEE",
                format!(
                    "callee_idx {} missing during call resolution",
                    pending.callee_idx
                ),
            )
        })?;
        call_targets.insert(pending.call_id, placed.target_offset);
    }
    let encoded = emitter
        .asm
        .encode_with_layout(&layout, &call_targets)
        .map_err(map_encode_error)?;
    let epilogue_offset = encoded
        .label_offset(epilogue_label)
        .map_err(map_encode_error)?;
    let mut emitted_loops = Vec::with_capacity(pending_loops.len());
    for l in pending_loops {
        emitted_loops.push(EmittedLoop {
            ordinal: l.ordinal,
            head_offset: encoded.label_offset(l.head_label).map_err(map_encode_error)?,
            exit_offset: encoded.label_offset(l.exit_label).map_err(map_encode_error)?,
            iter_slot: l.iter_slot,
            count_slot: l.count_slot,
        });
    }
    let caller_bytes = encoded.bytes;

    let mut call_sites = Vec::with_capacity(pending_calls.len());
    for pending in pending_calls {
        let PendingCallPatch {
            call_id,
            callee_idx,
            arg_homes,
            dst_home,
            live_across_homes,
        } = pending;
        let placed = placed_callees.get(callee_idx).ok_or_else(|| {
            CallError::new(
                "E_REGALLOC_UNKNOWN_CALLEE",
                format!("callee_idx {callee_idx} missing during call site recording"),
            )
        })?;
        let (call_offset, disp32) = encoded
            .call_site_offsets
            .get(&call_id)
            .copied()
            .ok_or_else(|| {
                CallError::new(
                    "E_REGALLOC_ENCODE",
                    format!("missing encoded call site C{}", call_id.0),
                )
            })?;
        call_sites.push(RegallocLinkedCallSite {
            call_offset,
            target_offset: placed.target_offset,
            target_vaddr: placed.target_vaddr,
            disp32,
            callee_idx,
            callee_name: placed.name.clone(),
            abi_kind: placed.abi_kind,
            callee_blake3: placed.raw_text_blake3.clone(),
            arg_homes,
            dst_home,
            live_across_homes,
            callee_peak_stack: placed.static_stack_bytes,
        });
    }

    // Assemble contiguous linked `.text` image with typed `Int3` (`0xCC`) trap padding between functions.
    let placed_slices: Vec<(usize, &[u8])> = placed_callees
        .iter()
        .zip(callees.iter())
        .map(|(placed, inp)| (placed.target_offset, inp.text_bytes.as_slice()))
        .collect();
    let linked_text_bytes =
        assemble_linked_text(&caller_bytes, &placed_slices, cursor).map_err(map_encode_error)?;

    let extra_syms: Vec<ExportedTextSymbol> = placed_callees
        .iter()
        .map(|p| ExportedTextSymbol {
            name: p.name.clone(),
            offset_in_text: p.target_offset,
            size: p.byte_len,
        })
        .collect();
    let elf_bytes = package_linked_pic_elf64_so(prog.fn_name, &linked_text_bytes, &extra_syms)?;

    let caller_blake3 = hash_pcc_text_bytes(&caller_bytes);
    let raw_caller_blake3 = blake3::hash(&caller_bytes).to_hex().to_string();
    let linked_text_blake3 = hash_pcc_text_bytes(&linked_text_bytes);
    let raw_linked_text_blake3 = blake3::hash(&linked_text_bytes).to_hex().to_string();
    let elf_blake3 = blake3::hash(&elf_bytes).to_hex().to_string();

    let max_spill_off = plan
        .slot_locs
        .iter()
        .filter_map(|&loc| match loc {
            SlotLoc::Stack(off) => Some(off),
            _ => None,
        })
        .max()
        .unwrap_or(0);
    let wide_spills_triggered = max_spill_off > 0 && !spill_off_fits_disp8(max_spill_off);

    let saved_callee_regs: Vec<String> = plan
        .saved_callee_regs
        .iter()
        .map(|r| r.name().to_string())
        .collect();
    let slot_locations: Vec<RegallocSlotEntry> = plan
        .slot_locs
        .iter()
        .enumerate()
        .map(|(slot, &loc)| slot_loc_to_entry(slot, loc))
        .collect();
    let reg_pool: Vec<String> = ALLOCATABLE_REGS
        .iter()
        .map(|r| r.name().to_string())
        .collect();
    let alloc_map = RegallocAllocationMap {
        schema: "noble-regalloc-map/v1".to_string(),
        fn_name: prog.fn_name.to_string(),
        ssa_blake3: prog.ssa_blake3.to_string(),
        num_slots: prog.num_slots,
        ret_slot: prog.ret_slot,
        slot_locations,
        callee_saved_pushed: saved_callee_regs.clone(),
        frame_bytes: plan.frame_bytes,
        static_stack_bound_bytes,
        reg_pool: reg_pool.clone(),
        regs_allocated: plan.reg_allocated_slots,
        spilled_slots: plan.spilled_slots,
        spill_frame_slots: plan.spill_frame_slots,
        const_folded_slots: plan.const_folded_slots,
        fused_cond_slots: plan.fused_cond_slots,
        dead_slots: plan.dead_slots,
    };

    let pre_call_rsp_16_aligned = !has_calls || caller_stack_bytes % 16 == 8;
    let linked_alloc_map = if emit_mode == RegallocEmitMode::CanonicalLinkedPcc {
        let mut linked_slots = Vec::with_capacity(plan.slot_locs.len());
        for (slot, &loc) in plan.slot_locs.iter().enumerate() {
            linked_slots.push(slot_loc_to_linked_entry(slot, loc)?);
        }
        let callee_placements = placed_callees
            .iter()
            .map(|p| RegallocLinkedCalleePlacement {
                callee_idx: p.callee_idx,
                name: p.name.clone(),
                selector_kind: p.selector_kind,
                callee_hash: p.callee_hash.clone(),
                abi_kind: p.abi_kind,
                target_offset: p.target_offset,
                byte_len: p.byte_len,
                arity: p.arity,
                static_stack_bytes: p.static_stack_bytes,
                raw_text_blake3: p.raw_text_blake3.clone(),
            })
            .collect();
        Some(RegallocLinkedAllocationMap {
            schema: REGALLOC_LINKED_MAP_SCHEMA.to_string(),
            emit_mode,
            fn_name: prog.fn_name.to_string(),
            ssa_blake3: prog.ssa_blake3.to_string(),
            arg_count: prog.arity,
            num_slots: prog.num_slots,
            ret_slot: prog.ret_slot,
            slot_locations: linked_slots,
            callee_saved_pushed: saved_callee_regs.clone(),
            frame_bytes: plan.frame_bytes,
            max_spill_off,
            wide_spills_triggered,
            caller_stack_bytes,
            max_child_call_stack_bytes,
            static_stack_bound_bytes,
            pre_call_rsp_16_aligned,
            reg_pool,
            regs_allocated: plan.reg_allocated_slots,
            spilled_slots: plan.spilled_slots,
            spill_frame_slots: plan.spill_frame_slots,
            const_folded_slots: plan.const_folded_slots,
            callee_placements,
        })
    } else {
        None
    };

    let locations = {
        let lowering_name = match emit_mode {
            RegallocEmitMode::OptimizedLeaf => "regalloc_linked_opt",
            RegallocEmitMode::CanonicalLinkedPcc => "regalloc_linked_canonical",
        };
        let image = ImageFacts {
            lowering: lowering_name,
            raw_text_blake3: raw_caller_blake3.clone(),
            text_bytes: caller_bytes.len(),
            saved_callee_regs: saved_callee_regs.clone(),
            frame_bytes: plan.frame_bytes,
            epilogue_offset,
        };
        let report_slots: Vec<SlotLocation> = plan
            .slot_locs
            .iter()
            .map(|&loc| loc.report_location())
            .collect();
        let rep = match (source_prog, emit_mode) {
            (Some(sp), RegallocEmitMode::OptimizedLeaf) => location_report(
                sp,
                image,
                report_slots,
                &emitted_loops,
                &|slot| plan.slot_locs.get(slot).and_then(|&loc| loc.const_value()),
            )?,
            (Some(sp), RegallocEmitMode::CanonicalLinkedPcc) => {
                location_report(sp, image, report_slots, &emitted_loops, &no_fold)?
            }
            (None, RegallocEmitMode::OptimizedLeaf) => build_prog_ref_location_report(
                prog,
                image,
                report_slots,
                &emitted_loops,
                &|slot| plan.slot_locs.get(slot).and_then(|&loc| loc.const_value()),
            )?,
            (None, RegallocEmitMode::CanonicalLinkedPcc) => {
                build_prog_ref_location_report(prog, image, report_slots, &emitted_loops, &no_fold)?
            }
        };
        Some(rep)
    };

    Ok(RegallocLinkedArtifact {
        program: format!("ssa:{}", prog.fn_name),
        emit_mode,
        fn_name: prog.fn_name.to_string(),
        ssa_blake3: prog.ssa_blake3.to_string(),
        num_slots: prog.num_slots,
        reg_allocated_slots: plan.reg_allocated_slots,
        const_folded_slots: plan.const_folded_slots,
        fused_cond_slots: plan.fused_cond_slots,
        spilled_slots: plan.spilled_slots,
        spill_frame_slots: plan.spill_frame_slots,
        dead_slots: plan.dead_slots,
        saved_callee_regs,
        frame_bytes: plan.frame_bytes,
        max_spill_off,
        wide_spills_triggered,
        caller_stack_bytes,
        max_child_call_stack_bytes,
        static_stack_bound_bytes,
        pre_call_rsp_16_aligned,
        caller_len,
        linked_text_len: linked_text_bytes.len(),
        caller_blake3,
        raw_caller_blake3,
        linked_text_blake3,
        raw_linked_text_blake3,
        elf_blake3,
        stmt_count: prog.body.stmt_count(),
        call_site_count: call_sites.len(),
        alloc_map,
        linked_alloc_map,
        callees: placed_callees,
        call_sites,
        locations,
        caller_bytes,
        linked_text_bytes,
        elf_bytes,
    })
}

/// Resolve callees from untrusted [`SwLinkInputTable`] + builtin [`CalleeRegistry`] and compile
/// in the requested [`RegallocEmitMode`] (zero fabricated proof records).
pub fn compile_store_world_regalloc_linked_with_tables_and_mode(
    prog: &StoreWorldSsaProgram,
    reg: &CalleeRegistry,
    sw_links: Option<&SwLinkInputTable>,
    default_sw_abi: RegallocCalleeAbiKind,
    emit_mode: RegallocEmitMode,
) -> Result<RegallocLinkedArtifact, CallError> {
    let mut entries: Vec<RegallocCalleeInput> = Vec::new();
    for c in prog.callees() {
        let rec = reg.find_by_name(&c.canonical_name).ok_or_else(|| {
            CallError::new(
                "E_REGALLOC_UNKNOWN_CALLEE",
                format!("builtin callee `{}` not found in registry", c.canonical_name),
            )
        })?;
        CalleeRegistry::verify_record_integrity(rec)?;
        entries.push(RegallocCalleeInput {
            callee_idx: c.callee_idx,
            name: rec.canonical_name.clone(),
            selector_kind: RegallocCalleeSelectorKind::RawTextBlake3,
            abi_kind: RegallocCalleeAbiKind::BuiltinLeaf,
            callee_hash: rec.raw_text_blake3.clone(),
            ssa_blake3: rec.ssa_blake3.clone(),
            raw_text_blake3: rec.raw_text_blake3.clone(),
            text_blake3: rec.text_blake3.clone(),
            arity: rec.arity,
            static_stack_bytes: rec.static_stack_bytes,
            text_bytes: rec.text_bytes.clone(),
        });
    }
    if !prog.sw_imports().is_empty() || !prog.sw_callees().is_empty() {
        let table = sw_links.ok_or_else(|| {
            CallError::new(
                "E_REGALLOC_UNKNOWN_CALLEE",
                "StoreWorld callees require a SwLinkInputTable",
            )
        })?;
        for (callee_idx, inp) in table.resolve_for_program(prog)? {
            entries.push(RegallocCalleeInput::from_sw_link_input(
                callee_idx,
                default_sw_abi,
                inp,
            ));
        }
    }
    entries.sort_by_key(|e| e.callee_idx);
    compile_store_world_regalloc_linked_with_mode(prog, &entries, emit_mode)
}

/// Resolve callees from untrusted [`SwLinkInputTable`] + builtin [`CalleeRegistry`] and compile
/// with [`compile_store_world_regalloc_linked`] (zero fabricated proof records).
pub fn compile_store_world_regalloc_linked_with_tables(
    prog: &StoreWorldSsaProgram,
    reg: &CalleeRegistry,
    sw_links: Option<&SwLinkInputTable>,
    default_sw_abi: RegallocCalleeAbiKind,
) -> Result<RegallocLinkedArtifact, CallError> {
    compile_store_world_regalloc_linked_with_tables_and_mode(
        prog,
        reg,
        sw_links,
        default_sw_abi,
        RegallocEmitMode::OptimizedLeaf,
    )
}

/// Resolve callees from a certified [`StoreWorldCalleeStore`] (downgrading strictly to untrusted
/// link material) + builtin [`CalleeRegistry`] and compile in the requested [`RegallocEmitMode`].
pub fn compile_store_world_regalloc_linked_with_store_and_mode(
    prog: &StoreWorldSsaProgram,
    reg: &CalleeRegistry,
    sw_store: Option<&StoreWorldCalleeStore>,
    emit_mode: RegallocEmitMode,
) -> Result<RegallocLinkedArtifact, CallError> {
    let unified = prog.unified_link_callees();
    let mut entries = Vec::with_capacity(unified.len());
    for entry in unified {
        match entry {
            UnifiedStoreWorldCallee::Builtin(c) => {
                let rec = reg.find_by_name(&c.canonical_name).ok_or_else(|| {
                    CallError::new(
                        "E_REGALLOC_UNKNOWN_CALLEE",
                        format!("builtin callee `{}` not found in registry", c.canonical_name),
                    )
                })?;
                CalleeRegistry::verify_record_integrity(rec)?;
                entries.push(RegallocCalleeInput {
                    callee_idx: c.callee_idx,
                    name: rec.canonical_name.clone(),
                    selector_kind: RegallocCalleeSelectorKind::RawTextBlake3,
                    abi_kind: RegallocCalleeAbiKind::BuiltinLeaf,
                    callee_hash: rec.raw_text_blake3.clone(),
                    ssa_blake3: rec.ssa_blake3.clone(),
                    raw_text_blake3: rec.raw_text_blake3.clone(),
                    text_blake3: rec.text_blake3.clone(),
                    arity: rec.arity,
                    static_stack_bytes: rec.static_stack_bytes,
                    text_bytes: rec.text_bytes.clone(),
                });
            }
            UnifiedStoreWorldCallee::StoreWorld(sw) => {
                let store = sw_store.ok_or_else(|| {
                    CallError::new(
                        "E_REGALLOC_UNKNOWN_CALLEE",
                        format!(
                            "StoreWorld callee `{}` requires callee store",
                            sw.canonical_name
                        ),
                    )
                })?;
                let rec = store
                    .find_by_ssa_and_raw_hash(sw.ssa_blake3.as_str(), sw.raw_text_blake3.as_str())
                    .ok_or_else(|| {
                        CallError::new(
                            "E_REGALLOC_UNKNOWN_CALLEE",
                            format!(
                                "StoreWorld callee `{}` missing from callee store",
                                sw.canonical_name
                            ),
                        )
                    })?;
                StoreWorldCalleeStore::verify_record_integrity(rec)?;
                entries.push(RegallocCalleeInput {
                    callee_idx: sw.callee_idx,
                    name: rec.canonical_name.clone(),
                    selector_kind: RegallocCalleeSelectorKind::RawTextBlake3,
                    abi_kind: RegallocCalleeAbiKind::StackStoreWorld,
                    callee_hash: rec.raw_text_blake3.as_str().to_string(),
                    ssa_blake3: rec.ssa_blake3.as_str().to_string(),
                    raw_text_blake3: rec.raw_text_blake3.as_str().to_string(),
                    text_blake3: rec.text_blake3.as_str().to_string(),
                    arity: rec.arity,
                    static_stack_bytes: rec.static_stack_bytes,
                    text_bytes: rec.text_bytes.clone(),
                });
            }
        }
    }
    compile_store_world_regalloc_linked_with_mode(prog, &entries, emit_mode)
}

/// Resolve callees from a certified [`StoreWorldCalleeStore`] (downgrading strictly to untrusted
/// link material) + builtin [`CalleeRegistry`] and compile with [`compile_store_world_regalloc_linked`].
pub fn compile_store_world_regalloc_linked_with_store(
    prog: &StoreWorldSsaProgram,
    reg: &CalleeRegistry,
    sw_store: Option<&StoreWorldCalleeStore>,
) -> Result<RegallocLinkedArtifact, CallError> {
    compile_store_world_regalloc_linked_with_store_and_mode(
        prog,
        reg,
        sw_store,
        RegallocEmitMode::OptimizedLeaf,
    )
}

// ============================================================================
// Untrusted Link-Table JSON Loader & `.nssa` Parser for `--callee-link-table`
// ============================================================================

#[derive(Deserialize)]
#[serde(untagged)]
enum SwLinkTableFilePayload {
    List(Vec<SwLinkCalleeInput>),
    CalleesWrapper { callees: Vec<SwLinkCalleeInput> },
    InputsWrapper { inputs: Vec<SwLinkCalleeInput> },
    Single(Box<SwLinkCalleeInput>),
}

/// Load an untrusted [`SwLinkInputTable`] from a JSON file (array, `{ "callees": [...] }`,
/// `{ "inputs": [...] }`, or single [`SwLinkCalleeInput`]) or a directory of `.json` files.
/// Verifies link integrity and recursive dependency closure fail-closed.
pub fn load_sw_link_input_table_from_path(path: &Path) -> Result<SwLinkInputTable, CallError> {
    let mut table = SwLinkInputTable::new();
    let mut load_file = |file_path: &Path| -> Result<(), CallError> {
        let raw = std::fs::read_to_string(file_path).map_err(|e| {
            CallError::new(
                "E_REGALLOC_IO",
                format!("failed reading callee link table {}: {e}", file_path.display()),
            )
        })?;
        let payload: SwLinkTableFilePayload = serde_json::from_str(&raw).map_err(|e| {
            CallError::new(
                "E_REGALLOC_INVALID_CALLEE_TABLE",
                format!(
                    "failed parsing SwLinkInputTable JSON {}: {e}",
                    file_path.display()
                ),
            )
        })?;
        let items = match payload {
            SwLinkTableFilePayload::List(v) => v,
            SwLinkTableFilePayload::CalleesWrapper { callees } => callees,
            SwLinkTableFilePayload::InputsWrapper { inputs } => inputs,
            SwLinkTableFilePayload::Single(one) => vec![*one],
        };
        for inp in items {
            table.register(inp)?;
        }
        Ok(())
    };

    if path.is_dir() {
        let mut files: Vec<std::path::PathBuf> = std::fs::read_dir(path)
            .map_err(|e| {
                CallError::new(
                    "E_REGALLOC_IO",
                    format!("failed reading directory {}: {e}", path.display()),
                )
            })?
            .filter_map(|entry| entry.ok().map(|e| e.path()))
            .filter(|p| p.extension().is_some_and(|ext| ext == "json"))
            .collect();
        files.sort();
        for f in files {
            load_file(&f)?;
        }
    } else {
        load_file(path)?;
    }

    table.verify_recursive_dependencies()?;
    Ok(table)
}

struct RegallocSwLinkEntry<'a> {
    callee_idx: usize,
    is_v2_import: bool,
    expected_call_hash: Blake3Hex,
    input: &'a SwLinkCalleeInput,
}

struct RegallocParsedLinkProg<'a> {
    fn_name: String,
    arity: usize,
    num_slots: usize,
    ret_slot: usize,
    body: StoreWorldStmt,
    builtin_callees: Vec<ResolvedCallee>,
    sw_link_entries: Vec<RegallocSwLinkEntry<'a>>,
    ssa_blake3: String,
}

fn push_checked_u32_regalloc(val: usize, label: &str, out: &mut Vec<u8>) -> Result<(), CallError> {
    let u = u32::try_from(val).map_err(|_| {
        CallError::new(
            "E_SW_PARSE",
            format!("StoreWorld hash field `{label}` ({val}) exceeds u32"),
        )
    })?;
    out.extend_from_slice(&u.to_le_bytes());
    Ok(())
}

fn encode_sw_stmt_for_regalloc_hash(
    stmt: &StoreWorldStmt,
    out: &mut Vec<u8>,
) -> Result<(), CallError> {
    match stmt {
        StoreWorldStmt::Nop => out.push(0),
        StoreWorldStmt::SetConst { dst, imm } => {
            out.push(1);
            push_checked_u32_regalloc(*dst, "dst", out)?;
            out.extend_from_slice(&imm.to_le_bytes());
        }
        StoreWorldStmt::Copy { dst, src } => {
            out.push(2);
            push_checked_u32_regalloc(*dst, "dst", out)?;
            push_checked_u32_regalloc(*src, "src", out)?;
        }
        StoreWorldStmt::BinOp { op, dst, lhs, rhs } => {
            out.push(3);
            out.push(op.canonical_tag());
            push_checked_u32_regalloc(*dst, "dst", out)?;
            push_checked_u32_regalloc(*lhs, "lhs", out)?;
            push_checked_u32_regalloc(*rhs, "rhs", out)?;
        }
        StoreWorldStmt::Load {
            rc,
            width,
            dst,
            base,
            idx,
        } => {
            out.push(4);
            out.push(rc.canonical_tag());
            out.push(width.canonical_tag());
            push_checked_u32_regalloc(*dst, "dst", out)?;
            push_checked_u32_regalloc(*base, "base", out)?;
            push_checked_u32_regalloc(*idx, "idx", out)?;
        }
        StoreWorldStmt::LoadBE {
            rc,
            width,
            dst,
            base,
            idx,
        } => {
            out.push(5);
            out.push(rc.canonical_tag());
            out.push(width.canonical_tag());
            push_checked_u32_regalloc(*dst, "dst", out)?;
            push_checked_u32_regalloc(*base, "base", out)?;
            push_checked_u32_regalloc(*idx, "idx", out)?;
        }
        StoreWorldStmt::Store {
            rc,
            width,
            base,
            idx,
            val,
        } => {
            out.push(6);
            out.push(rc.canonical_tag());
            out.push(width.canonical_tag());
            push_checked_u32_regalloc(*base, "base", out)?;
            push_checked_u32_regalloc(*idx, "idx", out)?;
            push_checked_u32_regalloc(*val, "val", out)?;
        }
        StoreWorldStmt::StoreBE {
            rc,
            width,
            base,
            idx,
            val,
        } => {
            out.push(7);
            out.push(rc.canonical_tag());
            out.push(width.canonical_tag());
            push_checked_u32_regalloc(*base, "base", out)?;
            push_checked_u32_regalloc(*idx, "idx", out)?;
            push_checked_u32_regalloc(*val, "val", out)?;
        }
        StoreWorldStmt::Call {
            dst,
            callee_idx,
            callee_hash,
            args,
        } => {
            out.push(8);
            push_checked_u32_regalloc(*dst, "dst", out)?;
            push_checked_u32_regalloc(*callee_idx, "callee_idx", out)?;
            out.extend_from_slice(callee_hash.as_bytes());
            out.push(0);
            push_checked_u32_regalloc(args.len(), "args.len", out)?;
            for &a in args {
                push_checked_u32_regalloc(a, "arg", out)?;
            }
        }
        StoreWorldStmt::CallSW {
            dst,
            callee_idx,
            callee_hash,
            args,
        } => {
            out.push(12);
            push_checked_u32_regalloc(*dst, "dst", out)?;
            push_checked_u32_regalloc(*callee_idx, "callee_idx", out)?;
            out.extend_from_slice(callee_hash.as_bytes());
            out.push(0);
            push_checked_u32_regalloc(args.len(), "args.len", out)?;
            for &a in args {
                push_checked_u32_regalloc(a, "arg", out)?;
            }
        }
        StoreWorldStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => {
            out.push(9);
            push_checked_u32_regalloc(*cond, "cond", out)?;
            encode_sw_stmt_for_regalloc_hash(then_body, out)?;
            encode_sw_stmt_for_regalloc_hash(else_body, out)?;
        }
        StoreWorldStmt::ForLoop {
            count_slot,
            iter_slot,
            body,
        } => {
            out.push(10);
            push_checked_u32_regalloc(*count_slot, "count_slot", out)?;
            push_checked_u32_regalloc(*iter_slot, "iter_slot", out)?;
            encode_sw_stmt_for_regalloc_hash(body, out)?;
        }
        StoreWorldStmt::BreakIf { cond_slot } => {
            out.push(13);
            push_checked_u32_regalloc(*cond_slot, "cond_slot", out)?;
        }
        StoreWorldStmt::Pair(a, b) => {
            out.push(11);
            encode_sw_stmt_for_regalloc_hash(a, out)?;
            encode_sw_stmt_for_regalloc_hash(b, out)?;
        }
    }
    Ok(())
}

struct RegallocLinkHashInput<'a> {
    arity: usize,
    num_slots: usize,
    frame_bytes: usize,
    ret_slot: usize,
    body: &'a StoreWorldStmt,
    entry_pre: &'a StoreWorldEntryPre,
    builtin_callees: &'a [ResolvedCallee],
    sw_link_entries: &'a [RegallocSwLinkEntry<'a>],
}

fn compute_regalloc_link_ssa_blake3(input: &RegallocLinkHashInput<'_>) -> Result<String, CallError> {
    let RegallocLinkHashInput {
        arity,
        num_slots,
        frame_bytes,
        ret_slot,
        body,
        entry_pre,
        builtin_callees,
        sw_link_entries,
    } = input;
    let StoreWorldEntryPre {
        readable_const,
        writable_const,
        readable_slices,
        writable_tables,
        arg_bounds,
        has_world_token,
    } = entry_pre;
    let mut buf = Vec::with_capacity(512);
    push_checked_u32_regalloc(*arity, "arity", &mut buf)?;
    push_checked_u32_regalloc(*num_slots, "num_slots", &mut buf)?;
    push_checked_u32_regalloc(*frame_bytes, "frame_bytes", &mut buf)?;
    push_checked_u32_regalloc(*ret_slot, "ret_slot", &mut buf)?;
    buf.push(u8::from(*has_world_token));
    push_checked_u32_regalloc(readable_const.len(), "readable_const.len", &mut buf)?;
    for &(a, n) in readable_const {
        push_checked_u32_regalloc(a, "readable_const.arg", &mut buf)?;
        buf.extend_from_slice(&n.to_le_bytes());
    }
    push_checked_u32_regalloc(writable_const.len(), "writable_const.len", &mut buf)?;
    for &(a, n) in writable_const {
        push_checked_u32_regalloc(a, "writable_const.arg", &mut buf)?;
        buf.extend_from_slice(&n.to_le_bytes());
    }
    push_checked_u32_regalloc(readable_slices.len(), "readable_slices.len", &mut buf)?;
    for &(p, l, m) in readable_slices {
        push_checked_u32_regalloc(p, "readable_slices.ptr", &mut buf)?;
        push_checked_u32_regalloc(l, "readable_slices.len_arg", &mut buf)?;
        buf.extend_from_slice(&m.to_le_bytes());
    }
    push_checked_u32_regalloc(writable_tables.len(), "writable_tables.len", &mut buf)?;
    for t in writable_tables {
        let WritableTableExtent {
            ptr_arg,
            cap_arg,
            elem_stride,
            max_cap,
        } = t;
        push_checked_u32_regalloc(*ptr_arg, "writable_tables.ptr_arg", &mut buf)?;
        push_checked_u32_regalloc(*cap_arg, "writable_tables.cap_arg", &mut buf)?;
        buf.extend_from_slice(&elem_stride.to_le_bytes());
        buf.extend_from_slice(&max_cap.to_le_bytes());
    }
    push_checked_u32_regalloc(arg_bounds.len(), "arg_bounds.len", &mut buf)?;
    for &(a, lo, hi) in arg_bounds {
        push_checked_u32_regalloc(a, "arg_bounds.arg", &mut buf)?;
        buf.extend_from_slice(&lo.to_le_bytes());
        buf.extend_from_slice(&hi.to_le_bytes());
    }
    push_checked_u32_regalloc(builtin_callees.len(), "callees.len", &mut buf)?;
    for c in *builtin_callees {
        let builtin_kind_tag = match c.origin {
            CalleeOrigin::Builtin { kind } => kind.canonical_tag(),
            _ => {
                return Err(CallError::new(
                    "E_SW_BUILTIN_METADATA_MISMATCH",
                    format!(
                        "non-builtin callee `{}` in StoreWorld callees list",
                        c.canonical_name
                    ),
                ));
            }
        };
        buf.push(builtin_kind_tag);
        buf.extend_from_slice(c.ssa_blake3.as_bytes());
        buf.push(0);
        buf.extend_from_slice(c.raw_text_blake3.as_bytes());
        buf.push(0);
    }
    let v1_entries: Vec<&RegallocSwLinkEntry<'_>> = sw_link_entries
        .iter()
        .filter(|e| !e.is_v2_import)
        .collect();
    if !v1_entries.is_empty() {
        buf.push(0xFE);
        push_checked_u32_regalloc(v1_entries.len(), "sw_callees.len", &mut buf)?;
        for e in v1_entries {
            push_checked_u32_regalloc(e.callee_idx, "sw_callees.callee_idx", &mut buf)?;
            buf.extend_from_slice(e.input.ssa_blake3.as_bytes());
            buf.push(0);
            buf.extend_from_slice(e.input.raw_text_blake3.as_bytes());
            buf.push(0);
        }
    }
    let v2_entries: Vec<&RegallocSwLinkEntry<'_>> = sw_link_entries
        .iter()
        .filter(|e| e.is_v2_import)
        .collect();
    if !v2_entries.is_empty() {
        buf.push(0xFD);
        push_checked_u32_regalloc(v2_entries.len(), "sw_imports.len", &mut buf)?;
        for e in v2_entries {
            push_checked_u32_regalloc(e.callee_idx, "sw_imports.callee_idx", &mut buf)?;
            push_checked_u32_regalloc(e.input.arity, "sw_imports.arity", &mut buf)?;
            buf.extend_from_slice(e.expected_call_hash.as_bytes());
            buf.push(0);
        }
    }
    encode_sw_stmt_for_regalloc_hash(body, &mut buf)?;
    Ok(blake3_domain(STORE_WORLD_SSA_DOMAIN, &buf))
}

fn strip_regalloc_sw_comment(line: &str) -> &str {
    match line.find("//") {
        Some(idx) => &line[..idx],
        None => line,
    }
}

fn validate_regalloc_sw_ident(name: &str, line_no: usize) -> Result<String, CallError> {
    let trimmed = name.trim();
    let mut chars = trimmed.chars();
    let Some(first) = chars.next() else {
        return Err(CallError::new(
            "E_SW_PARSE",
            format!("line {line_no}: empty function identifier"),
        ));
    };
    if !(first.is_ascii_alphabetic() || first == '_')
        || !chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
    {
        return Err(CallError::new(
            "E_SW_PARSE",
            format!("line {line_no}: invalid function identifier `{trimmed}`"),
        ));
    }
    Ok(trimmed.to_string())
}

fn validate_regalloc_sw_var(name: &str, line_no: usize) -> Result<String, CallError> {
    let trimmed = name.trim();
    let Some(rest) = trimmed.strip_prefix('%') else {
        return Err(CallError::new(
            "E_SW_PARSE",
            format!("line {line_no}: expected SSA variable starting with `%`, got `{trimmed}`"),
        ));
    };
    if rest.is_empty()
        || !rest
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '.')
    {
        return Err(CallError::new(
            "E_SW_PARSE",
            format!("line {line_no}: invalid SSA variable name `{trimmed}`"),
        ));
    }
    Ok(trimmed.to_string())
}

fn parse_regalloc_sw_u64_imm(tok: &str, line_no: usize) -> Result<u64, CallError> {
    let s = tok.trim().replace('_', "");
    if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        u64::from_str_radix(hex, 16).map_err(|e| {
            CallError::new(
                "E_SW_PARSE",
                format!("line {line_no}: invalid hex immediate `{tok}`: {e}"),
            )
        })
    } else if let Some(neg) = s.strip_prefix('-') {
        let mag = neg.parse::<u64>().map_err(|e| {
            CallError::new(
                "E_SW_PARSE",
                format!("line {line_no}: invalid negative immediate `{tok}`: {e}"),
            )
        })?;
        Ok(0u64.wrapping_sub(mag))
    } else {
        s.parse::<u64>().map_err(|e| {
            CallError::new(
                "E_SW_PARSE",
                format!("line {line_no}: invalid integer immediate `{tok}`: {e}"),
            )
        })
    }
}

struct RegallocLinkTableParser<'a> {
    lines: Vec<(usize, String)>,
    pos: usize,
    registry: &'a CalleeRegistry,
    link_table: &'a SwLinkInputTable,
    entry_pre: StoreWorldEntryPre,
    slots: BTreeMap<String, usize>,
    defined: BTreeSet<String>,
    nesting_depth: usize,
    loop_depth: usize,
    next_slot: usize,
    builtin_callees: Vec<ResolvedCallee>,
    sw_link_entries: Vec<RegallocSwLinkEntry<'a>>,
    builtin_by_hash: BTreeMap<String, usize>,
    sw_v1_by_key: BTreeMap<(String, String), usize>,
    sw_v2_by_import: BTreeMap<String, usize>,
}

impl<'a> RegallocLinkTableParser<'a> {
    fn new(src: &str, registry: &'a CalleeRegistry, link_table: &'a SwLinkInputTable) -> Self {
        let mut lines = Vec::new();
        for (idx, raw) in src.lines().enumerate() {
            let clean = strip_regalloc_sw_comment(raw).trim();
            if !clean.is_empty() {
                lines.push((idx + 1, clean.to_string()));
            }
        }
        Self {
            lines,
            pos: 0,
            registry,
            link_table,
            entry_pre: StoreWorldEntryPre::default(),
            slots: BTreeMap::new(),
            defined: BTreeSet::new(),
            nesting_depth: 0,
            loop_depth: 0,
            next_slot: 4,
            builtin_callees: Vec::new(),
            sw_link_entries: Vec::new(),
            builtin_by_hash: BTreeMap::new(),
            sw_v1_by_key: BTreeMap::new(),
            sw_v2_by_import: BTreeMap::new(),
        }
    }

    fn next_unified_callee_idx(&self) -> usize {
        self.builtin_callees.len() + self.sw_link_entries.len()
    }

    fn alloc_temp_slot(&mut self) -> usize {
        let s = self.next_slot;
        self.next_slot += 1;
        s
    }

    fn define_var(&mut self, name: &str, line_no: usize) -> Result<usize, CallError> {
        let key = validate_regalloc_sw_var(name, line_no)?;
        let slot = if let Some(&s) = self.slots.get(&key) {
            s
        } else {
            let s = self.next_slot;
            self.next_slot += 1;
            self.slots.insert(key.clone(), s);
            s
        };
        self.defined.insert(key);
        Ok(slot)
    }

    fn lookup_var(&self, name: &str, line_no: usize) -> Result<usize, CallError> {
        let key = validate_regalloc_sw_var(name, line_no)?;
        if !self.defined.contains(&key) {
            return Err(CallError::new(
                "E_SW_UNINIT_VAR",
                format!("line {line_no}: read of unassigned SSA variable `{name}`"),
            ));
        }
        self.slots.get(&key).copied().ok_or_else(|| {
            CallError::new(
                "E_SW_UNINIT_VAR",
                format!("line {line_no}: undefined SSA variable `{name}`"),
            )
        })
    }

    fn resolve_operand(
        &mut self,
        tok: &str,
        line_no: usize,
        stmts: &mut Vec<StoreWorldStmt>,
    ) -> Result<usize, CallError> {
        let t = tok.trim();
        if t.starts_with('%') {
            self.lookup_var(t, line_no)
        } else {
            let imm = parse_regalloc_sw_u64_imm(t, line_no)?;
            let tmp = self.alloc_temp_slot();
            stmts.push(StoreWorldStmt::SetConst { dst: tmp, imm });
            Ok(tmp)
        }
    }

    fn resolve_builtin_callee(
        &mut self,
        hash_selector: &str,
        arity: usize,
    ) -> Result<(usize, Blake3Hex), CallError> {
        let rec = self.registry.resolve_by_hash(hash_selector, arity)?;
        let raw_hex = Blake3Hex::parse(&rec.raw_text_blake3)?;
        if let Some(&idx) = self.builtin_by_hash.get(&rec.raw_text_blake3) {
            return Ok((idx, raw_hex));
        }
        let idx = self.next_unified_callee_idx();
        self.builtin_callees.push(ResolvedCallee {
            callee_idx: idx,
            origin: rec.origin.clone(),
            depth: rec.depth,
            canonical_name: rec.canonical_name.clone(),
            ssa_blake3: rec.ssa_blake3.clone(),
            raw_text_blake3: rec.raw_text_blake3.clone(),
            text_blake3: rec.text_blake3.clone(),
            lean_contract_ident: rec.lean_contract_ident.clone(),
            arity: rec.arity,
            static_stack_bytes: rec.static_stack_bytes,
            text_bytes: rec.text_bytes.clone(),
            body_subranges: rec.body_subranges.clone(),
            contract_blake3: None,
            contract_max_stack_bytes: None,
            isa_required: rec.isa_required,
        });
        self.builtin_by_hash
            .insert(rec.raw_text_blake3.clone(), idx);
        Ok((idx, raw_hex))
    }

    fn resolve_sw_link_callee(
        &mut self,
        hash_selector: &str,
        arity: usize,
        line_no: usize,
    ) -> Result<(usize, Blake3Hex), CallError> {
        let exact = Blake3Hex::parse(hash_selector).map_err(|_| {
            CallError::new(
                "E_OS_INVALID_IMPORT_SELECTOR",
                format!(
                    "line {line_no}: `call_sw` selector `{hash_selector}` rejected (exact 64-char lowercase hex required)"
                ),
            )
        })?;
        let (inp, is_v2_import, call_hash) =
            if self.link_table.find_by_import_id(exact.as_str()).is_some() {
                let inp = self
                    .link_table
                    .resolve_exact_import_id(exact.as_str(), arity)?;
                (inp, true, exact)
            } else {
                let inp = self
                    .link_table
                    .resolve_exact_raw_hash(exact.as_str(), arity)?;
                (inp, false, inp.raw_text_blake3.clone())
            };

        let callee_writes = !inp.entry_pre.writable_const.is_empty()
            || !inp.entry_pre.writable_tables.is_empty();
        if callee_writes {
            let caller_has_writable = !self.entry_pre.writable_const.is_empty()
                || !self.entry_pre.writable_tables.is_empty();
            if !self.entry_pre.has_world_token || !caller_has_writable {
                return Err(CallError::new(
                    "E_SW_WRITABLE_EXTENT_ESCAPE",
                    format!(
                        "line {line_no}: `call_sw` to mutating link input `{}` requires caller world token and writable extent/table",
                        inp.canonical_name
                    ),
                ));
            }
        }

        if is_v2_import {
            if let Some(&idx) = self.sw_v2_by_import.get(call_hash.as_str()) {
                return Ok((idx, call_hash));
            }
            let idx = self.next_unified_callee_idx();
            self.sw_v2_by_import
                .insert(call_hash.as_str().to_string(), idx);
            self.sw_link_entries.push(RegallocSwLinkEntry {
                callee_idx: idx,
                is_v2_import: true,
                expected_call_hash: call_hash.clone(),
                input: inp,
            });
            Ok((idx, call_hash))
        } else {
            let key = (
                inp.ssa_blake3.as_str().to_string(),
                inp.raw_text_blake3.as_str().to_string(),
            );
            if let Some(&idx) = self.sw_v1_by_key.get(&key) {
                return Ok((idx, call_hash));
            }
            let idx = self.next_unified_callee_idx();
            self.sw_v1_by_key.insert(key, idx);
            self.sw_link_entries.push(RegallocSwLinkEntry {
                callee_idx: idx,
                is_v2_import: false,
                expected_call_hash: call_hash.clone(),
                input: inp,
            });
            Ok((idx, call_hash))
        }
    }

    fn parse_pre_directive(
        entry_pre: &mut StoreWorldEntryPre,
        rest: &str,
        line_no: usize,
    ) -> Result<(), CallError> {
        let tokens: Vec<&str> = rest.split_whitespace().collect();
        let Some(&kind) = tokens.first() else {
            return Err(CallError::new(
                "E_SW_PARSE",
                format!("line {line_no}: empty `@pre` directive"),
            ));
        };
        let parse_arg_idx = |tok: &str| -> Result<usize, CallError> {
            let v = parse_regalloc_sw_u64_imm(tok, line_no)? as usize;
            if v >= 4 {
                return Err(CallError::new(
                    "E_SW_PARSE",
                    format!("line {line_no}: @pre arg index {v} out of range (0..4)"),
                ));
            }
            Ok(v)
        };
        match kind {
            "readable_const" => {
                if tokens.len() != 3 {
                    return Err(CallError::new(
                        "E_SW_PARSE",
                        format!("line {line_no}: expected `@pre readable_const <arg_idx> <bytes>`"),
                    ));
                }
                let a = parse_arg_idx(tokens[1])?;
                let n = parse_regalloc_sw_u64_imm(tokens[2], line_no)?;
                if n >= (1u64 << 62) {
                    return Err(CallError::new(
                        "E_SW_PARSE",
                        format!("line {line_no}: readable_const size {n} must be < 2^62"),
                    ));
                }
                entry_pre.readable_const.push((a, n));
            }
            "writable_const" => {
                if tokens.len() != 3 {
                    return Err(CallError::new(
                        "E_SW_PARSE",
                        format!("line {line_no}: expected `@pre writable_const <arg_idx> <bytes>`"),
                    ));
                }
                let a = parse_arg_idx(tokens[1])?;
                let n = parse_regalloc_sw_u64_imm(tokens[2], line_no)?;
                if n >= (1u64 << 62) {
                    return Err(CallError::new(
                        "E_SW_PARSE",
                        format!("line {line_no}: writable_const size {n} must be < 2^62"),
                    ));
                }
                entry_pre.writable_const.push((a, n));
            }
            "readable_slice" => {
                if tokens.len() != 4 {
                    return Err(CallError::new(
                        "E_SW_PARSE",
                        format!(
                            "line {line_no}: expected `@pre readable_slice <ptr_arg> <len_arg> <max_len>`"
                        ),
                    ));
                }
                let p = parse_arg_idx(tokens[1])?;
                let l = parse_arg_idx(tokens[2])?;
                let m = parse_regalloc_sw_u64_imm(tokens[3], line_no)?;
                if m >= (1u64 << 62) {
                    return Err(CallError::new(
                        "E_SW_PARSE",
                        format!("line {line_no}: readable_slice max_len {m} must be < 2^62"),
                    ));
                }
                entry_pre.readable_slices.push((p, l, m));
            }
            "writable_table" => {
                if tokens.len() != 5 {
                    return Err(CallError::new(
                        "E_SW_PARSE",
                        format!(
                            "line {line_no}: expected `@pre writable_table <ptr_arg> <cap_arg> <stride> <max_cap>`"
                        ),
                    ));
                }
                let ptr_arg = parse_arg_idx(tokens[1])?;
                let cap_arg = parse_arg_idx(tokens[2])?;
                let elem_stride = parse_regalloc_sw_u64_imm(tokens[3], line_no)?;
                let max_cap = parse_regalloc_sw_u64_imm(tokens[4], line_no)?;
                let ext = WritableTableExtent {
                    ptr_arg,
                    cap_arg,
                    elem_stride,
                    max_cap,
                };
                let _ = ext.stride_shift()?;
                entry_pre.writable_tables.push(ext);
            }
            "arg_bounds" | "arg_bound" => {
                if tokens.len() != 4 {
                    return Err(CallError::new(
                        "E_SW_PARSE",
                        format!("line {line_no}: expected `@pre arg_bounds <arg_idx> <lo> <hi>`"),
                    ));
                }
                let a = parse_arg_idx(tokens[1])?;
                let lo = parse_regalloc_sw_u64_imm(tokens[2], line_no)?;
                let hi = parse_regalloc_sw_u64_imm(tokens[3], line_no)?;
                if lo > hi {
                    return Err(CallError::new(
                        "E_SW_PARSE",
                        format!("line {line_no}: arg_bounds lo ({lo}) > hi ({hi})"),
                    ));
                }
                entry_pre.arg_bounds.push((a, lo, hi));
            }
            "has_world_token" => {
                if tokens.len() != 2 {
                    return Err(CallError::new(
                        "E_SW_PARSE",
                        format!("line {line_no}: expected `@pre has_world_token <true|false>`"),
                    ));
                }
                entry_pre.has_world_token = match tokens[1] {
                    "true" => true,
                    "false" => false,
                    other => {
                        return Err(CallError::new(
                            "E_SW_PARSE",
                            format!("line {line_no}: expected true|false, got `{other}`"),
                        ));
                    }
                };
            }
            other => {
                return Err(CallError::new(
                    "E_SW_PARSE",
                    format!("line {line_no}: unsupported `@pre` directive `{other}`"),
                ));
            }
        }
        Ok(())
    }

    fn parse_program(mut self) -> Result<RegallocParsedLinkProg<'a>, CallError> {
        let mut entry_pre = StoreWorldEntryPre::default();
        while let Some((line_no, line)) = self.lines.get(self.pos).cloned() {
            if let Some(rest) = line.strip_prefix("@pre ") {
                Self::parse_pre_directive(&mut entry_pre, rest.trim(), line_no)?;
                self.pos += 1;
            } else {
                break;
            }
        }
        self.entry_pre = entry_pre.clone();

        let (line_no, header) = self
            .lines
            .get(self.pos)
            .cloned()
            .ok_or_else(|| CallError::new("E_SW_PARSE", "empty StoreWorld .nssa source"))?;
        self.pos += 1;

        let rest = header.strip_prefix("fn ").ok_or_else(|| {
            CallError::new(
                "E_SW_PARSE",
                format!("line {line_no}: expected `fn <name>(...) -> i64 {{`"),
            )
        })?;
        let open_paren = rest.find('(').ok_or_else(|| {
            CallError::new("E_SW_PARSE", format!("line {line_no}: missing `(` in fn header"))
        })?;
        let close_paren = rest.find(')').ok_or_else(|| {
            CallError::new("E_SW_PARSE", format!("line {line_no}: missing `)` in fn header"))
        })?;
        if close_paren < open_paren {
            return Err(CallError::new(
                "E_SW_PARSE",
                format!("line {line_no}: malformed parameter list in fn header"),
            ));
        }
        let fn_name = validate_regalloc_sw_ident(&rest[..open_paren], line_no)?;
        let after_paren = rest[close_paren + 1..].trim();
        let ret_part = after_paren.strip_suffix('{').ok_or_else(|| {
            CallError::new(
                "E_SW_PARSE",
                format!("line {line_no}: function header must end with `{{`"),
            )
        })?;
        let ret_ty = ret_part
            .trim()
            .strip_prefix("->")
            .map(str::trim)
            .ok_or_else(|| {
                CallError::new(
                    "E_SW_PARSE",
                    format!("line {line_no}: function header must specify `-> i64 {{`"),
                )
            })?;
        if ret_ty != "i64" {
            return Err(CallError::new(
                "E_SW_PARSE",
                format!("line {line_no}: StoreWorld functions must return `i64`, got `{ret_ty}`"),
            ));
        }

        let params_str = rest[open_paren + 1..close_paren].trim();
        if params_str.is_empty() {
            return Err(CallError::new(
                "E_SW_PARSE",
                format!("line {line_no}: function must declare 1..6 parameters"),
            ));
        }
        let mut arity = 0usize;
        for (slot_idx, raw_param) in params_str.split(',').enumerate() {
            if slot_idx >= 6 {
                return Err(CallError::new(
                    "E_SW_PARSE",
                    format!("line {line_no}: System V ABI supports at most 6 register parameters"),
                ));
            }
            arity = slot_idx + 1;
            let p = raw_param.trim();
            let name = if let Some(v) = p.strip_prefix("buf.u8 ") {
                v.trim()
            } else if let Some(v) = p.strip_prefix("buf ") {
                v.trim()
            } else if let Some((v, ty)) = p.split_once(':') {
                let ty = ty.trim();
                if ty != "i64" {
                    return Err(CallError::new(
                        "E_SW_PARSE",
                        format!("line {line_no}: unsupported parameter type `{ty}`"),
                    ));
                }
                v.trim()
            } else {
                return Err(CallError::new(
                    "E_SW_PARSE",
                    format!("line {line_no}: invalid parameter syntax `{p}`"),
                ));
            };
            let vname = validate_regalloc_sw_var(name, line_no)?;
            if self.slots.insert(vname.clone(), slot_idx).is_some() {
                return Err(CallError::new(
                    "E_SW_PARSE",
                    format!("line {line_no}: duplicate parameter `{vname}`"),
                ));
            }
            self.defined.insert(vname);
        }
        self.next_slot = self.next_slot.max(arity);

        let (stmts, ret_opt) = self.parse_block(true)?;
        if let Some((trail_line, trailing)) = self.lines.get(self.pos) {
            return Err(CallError::new(
                "E_SW_TRAILING_SOURCE",
                format!(
                    "line {trail_line}: unexpected trailing source after top-level `}}`: `{trailing}`"
                ),
            ));
        }
        let ret_slot = ret_opt.ok_or_else(|| {
            CallError::new("E_SW_PARSE", "function body missing terminal `ret <operand>`")
        })?;

        let num_slots = self.next_slot.max(arity).max(4);
        if num_slots > MAX_SW_SLOTS {
            return Err(CallError::new(
                "E_SW_PARSE",
                format!("function uses {num_slots} slots (exceeds cap {MAX_SW_SLOTS})"),
            ));
        }
        let frame_bytes = num_slots
            .checked_mul(8)
            .map(|b| b.div_ceil(16) * 16)
            .ok_or_else(|| CallError::new("E_SW_PARSE", "frame_bytes overflow"))?;
        let body = seq_sw_stmts(stmts);
        let ssa_blake3 = compute_regalloc_link_ssa_blake3(&RegallocLinkHashInput {
            arity,
            num_slots,
            frame_bytes,
            ret_slot,
            body: &body,
            entry_pre: &entry_pre,
            builtin_callees: &self.builtin_callees,
            sw_link_entries: &self.sw_link_entries,
        })?;

        Ok(RegallocParsedLinkProg {
            fn_name,
            arity,
            num_slots,
            ret_slot,
            body,
            builtin_callees: self.builtin_callees,
            sw_link_entries: self.sw_link_entries,
            ssa_blake3,
        })
    }

    fn parse_block(
        &mut self,
        is_top_level: bool,
    ) -> Result<(Vec<StoreWorldStmt>, Option<usize>), CallError> {
        let mut stmts = Vec::new();
        let mut ret_slot: Option<usize> = None;

        while self.pos < self.lines.len() {
            let (line_no, line) = self.lines[self.pos].clone();
            self.pos += 1;

            if line == "}" {
                return Ok((stmts, ret_slot));
            }
            if line.starts_with("} else") {
                if is_top_level {
                    return Err(CallError::new(
                        "E_SW_TRAILING_SOURCE",
                        format!(
                            "line {line_no}: unexpected trailing source after top-level `}}`: `{line}`"
                        ),
                    ));
                }
                self.pos -= 1;
                return Ok((stmts, ret_slot));
            }
            if line.starts_with('}') {
                if is_top_level {
                    return Err(CallError::new(
                        "E_SW_TRAILING_SOURCE",
                        format!(
                            "line {line_no}: unexpected trailing source after top-level `}}`: `{line}`"
                        ),
                    ));
                }
                return Err(CallError::new(
                    "E_SW_PARSE",
                    format!("line {line_no}: unexpected tokens after `}}`: `{line}`"),
                ));
            }
            if is_top_level && ret_slot.is_some() {
                return Err(CallError::new(
                    "E_SW_UNREACHABLE_AFTER_RET",
                    format!(
                        "line {line_no}: statement `{line}` after terminal `ret` is unreachable"
                    ),
                ));
            }
            if let Some(arg) = line.strip_prefix("ret ") {
                if !is_top_level {
                    return Err(CallError::new(
                        "E_SW_PARSE",
                        format!("line {line_no}: `ret` is only permitted at function top level"),
                    ));
                }
                let s = self.resolve_operand(arg, line_no, &mut stmts)?;
                ret_slot = Some(s);
                continue;
            }
            if line == "ret" {
                return Err(CallError::new(
                    "E_SW_PARSE",
                    format!("line {line_no}: `ret` requires a return operand"),
                ));
            }
            if let Some(rest) = line.strip_prefix("if ") {
                let stmt = self.parse_if_stmt(rest, line_no, &mut stmts)?;
                stmts.push(stmt);
                continue;
            }
            if let Some(rest) = line.strip_prefix("for ") {
                let stmt = self.parse_for_stmt(rest, line_no, &mut stmts)?;
                stmts.push(stmt);
                continue;
            }
            if line == "break_if" {
                return Err(CallError::new(
                    "E_SW_PARSE",
                    format!("line {line_no}: `break_if` requires a condition operand"),
                ));
            }
            if let Some(arg) = line.strip_prefix("break_if ") {
                if self.loop_depth == 0 {
                    return Err(CallError::new(
                        "E_SW_BREAK_OUTSIDE_LOOP",
                        format!("line {line_no}: `break_if` is only permitted inside a `for` loop"),
                    ));
                }
                let cond_slot = self.resolve_operand(arg, line_no, &mut stmts)?;
                stmts.push(StoreWorldStmt::BreakIf { cond_slot });
                continue;
            }
            if let Some(rest) = line.strip_prefix("buf.store_be.") {
                self.parse_buf_store(true, rest, line_no, &mut stmts)?;
                continue;
            }
            if let Some(rest) = line.strip_prefix("buf.store.") {
                self.parse_buf_store(false, rest, line_no, &mut stmts)?;
                continue;
            }
            let assign_line = line
                .strip_prefix("let mut ")
                .or_else(|| line.strip_prefix("set "))
                .unwrap_or(&line);
            if let Some((lhs_raw, rhs_raw)) = assign_line.split_once('=') {
                self.parse_assignment(lhs_raw.trim(), rhs_raw.trim(), line_no, &mut stmts)?;
                continue;
            }
            return Err(CallError::new(
                "E_SW_PARSE",
                format!("line {line_no}: unrecognized statement `{line}`"),
            ));
        }

        Err(CallError::new("E_SW_PARSE", "unexpected EOF before closing `}`"))
    }

    fn parse_assignment(
        &mut self,
        lhs: &str,
        rhs: &str,
        line_no: usize,
        stmts: &mut Vec<StoreWorldStmt>,
    ) -> Result<(), CallError> {
        if let Some(rest) = rhs.strip_prefix("call_sw ") {
            let stmt = self.parse_call_sw_rhs(lhs, rest.trim(), line_no, stmts)?;
            stmts.push(stmt);
            return Ok(());
        }
        if let Some(rest) = rhs.strip_prefix("call ") {
            let stmt = self.parse_call_rhs(lhs, rest.trim(), line_no, stmts)?;
            stmts.push(stmt);
            return Ok(());
        }
        if let Some(rest) = rhs.strip_prefix("buf.load_be.") {
            return self.parse_buf_load(true, lhs, rest, line_no, stmts);
        }
        if let Some(rest) = rhs.strip_prefix("buf.load.") {
            return self.parse_buf_load(false, lhs, rest, line_no, stmts);
        }
        if let Some(rest) = rhs.strip_prefix("i64.") {
            return self.parse_i64_binop(lhs, rest, line_no, stmts);
        }
        if let Some(imm_str) = rhs.strip_prefix("const ") {
            let imm = parse_regalloc_sw_u64_imm(imm_str.trim(), line_no)?;
            let dst = self.define_var(lhs, line_no)?;
            stmts.push(StoreWorldStmt::SetConst { dst, imm });
            return Ok(());
        }
        if let Some(src_str) = rhs.strip_prefix("copy ") {
            let src = self.lookup_var(src_str.trim(), line_no)?;
            let dst = self.define_var(lhs, line_no)?;
            stmts.push(StoreWorldStmt::Copy { dst, src });
            return Ok(());
        }
        if rhs.starts_with('%') {
            let src = self.lookup_var(rhs, line_no)?;
            let dst = self.define_var(lhs, line_no)?;
            stmts.push(StoreWorldStmt::Copy { dst, src });
            return Ok(());
        }
        let imm = parse_regalloc_sw_u64_imm(rhs, line_no)?;
        let dst = self.define_var(lhs, line_no)?;
        stmts.push(StoreWorldStmt::SetConst { dst, imm });
        Ok(())
    }

    fn parse_call_rhs(
        &mut self,
        lhs: &str,
        call_expr: &str,
        line_no: usize,
        stmts: &mut Vec<StoreWorldStmt>,
    ) -> Result<StoreWorldStmt, CallError> {
        let open = call_expr.find('(').ok_or_else(|| {
            CallError::new(
                "E_SW_PARSE",
                format!("line {line_no}: expected `(` in call `{call_expr}`"),
            )
        })?;
        let close = call_expr.rfind(')').ok_or_else(|| {
            CallError::new(
                "E_SW_PARSE",
                format!("line {line_no}: expected `)` in call `{call_expr}`"),
            )
        })?;
        if close < open || !call_expr[close + 1..].trim().is_empty() {
            return Err(CallError::new(
                "E_SW_PARSE",
                format!("line {line_no}: malformed call expression `{call_expr}`"),
            ));
        }
        let target = call_expr[..open].trim();
        let (_, hash_selector) = target.split_once('#').ok_or_else(|| {
            CallError::new(
                "E_CALL_UNKNOWN_HASH",
                format!(
                    "line {line_no}: call target `{target}` missing mandatory `#<blake3>` hash binding"
                ),
            )
        })?;
        let args_str = call_expr[open + 1..close].trim();
        let mut arg_slots = Vec::new();
        if !args_str.is_empty() {
            for raw_arg in args_str.split(',') {
                arg_slots.push(self.resolve_operand(raw_arg.trim(), line_no, stmts)?);
            }
        }
        if arg_slots.len() > 4 {
            return Err(CallError::new(
                "E_CALL_ARITY_MISMATCH",
                format!(
                    "line {line_no}: call passes {} args (System V ABI max is 4)",
                    arg_slots.len()
                ),
            ));
        }
        let (callee_idx, callee_hash) =
            self.resolve_builtin_callee(hash_selector.trim(), arg_slots.len())?;
        let dst = self.define_var(lhs, line_no)?;
        Ok(StoreWorldStmt::Call {
            dst,
            callee_idx,
            callee_hash,
            args: arg_slots,
        })
    }

    fn parse_call_sw_rhs(
        &mut self,
        lhs: &str,
        call_expr: &str,
        line_no: usize,
        stmts: &mut Vec<StoreWorldStmt>,
    ) -> Result<StoreWorldStmt, CallError> {
        let open = call_expr.find('(').ok_or_else(|| {
            CallError::new(
                "E_SW_PARSE",
                format!("line {line_no}: expected `(` in call_sw `{call_expr}`"),
            )
        })?;
        let close = call_expr.rfind(')').ok_or_else(|| {
            CallError::new(
                "E_SW_PARSE",
                format!("line {line_no}: expected `)` in call_sw `{call_expr}`"),
            )
        })?;
        if close < open || !call_expr[close + 1..].trim().is_empty() {
            return Err(CallError::new(
                "E_SW_PARSE",
                format!("line {line_no}: malformed call_sw expression `{call_expr}`"),
            ));
        }
        let target = call_expr[..open].trim();
        let (_, hash_selector) = target.split_once('#').ok_or_else(|| {
            CallError::new(
                "E_OS_INVALID_IMPORT_SELECTOR",
                format!(
                    "line {line_no}: call_sw target `{target}` missing mandatory `#<blake3>` hash binding"
                ),
            )
        })?;
        let args_str = call_expr[open + 1..close].trim();
        let mut arg_slots = Vec::new();
        if !args_str.is_empty() {
            for raw_arg in args_str.split(',') {
                arg_slots.push(self.resolve_operand(raw_arg.trim(), line_no, stmts)?);
            }
        }
        if arg_slots.is_empty() || arg_slots.len() > 4 {
            return Err(CallError::new(
                "E_SW_CALLEE_ARITY_MISMATCH",
                format!(
                    "line {line_no}: call_sw passes {} args (System V ABI requires 1..=4)",
                    arg_slots.len()
                ),
            ));
        }
        let (callee_idx, callee_hash) =
            self.resolve_sw_link_callee(hash_selector.trim(), arg_slots.len(), line_no)?;
        let dst = self.define_var(lhs, line_no)?;
        Ok(StoreWorldStmt::CallSW {
            dst,
            callee_idx,
            callee_hash,
            args: arg_slots,
        })
    }

    fn parse_buf_load(
        &mut self,
        is_be: bool,
        lhs: &str,
        rest: &str,
        line_no: usize,
        stmts: &mut Vec<StoreWorldStmt>,
    ) -> Result<(), CallError> {
        let (rc, rest) = if let Some(after_vol) = rest.strip_prefix("volatile.") {
            (MemRegionClass::MmioVolatile, after_vol)
        } else {
            (MemRegionClass::Ram, rest)
        };
        let (width_tok, ops) = rest.split_once(char::is_whitespace).ok_or_else(|| {
            CallError::new(
                "E_SW_PARSE",
                format!("line {line_no}: invalid load syntax `{rest}`"),
            )
        })?;
        let width = match width_tok.trim() {
            "u8" => LoadWidth::U8,
            "u16" => LoadWidth::U16,
            "u32" => LoadWidth::U32,
            "u64" => LoadWidth::U64,
            other => {
                return Err(CallError::new(
                    "E_SW_PARSE",
                    format!("line {line_no}: unsupported load width `{other}`"),
                ));
            }
        };
        let parts: Vec<&str> = ops.split(',').collect();
        if parts.len() != 2 {
            return Err(CallError::new(
                "E_SW_PARSE",
                format!("line {line_no}: buf.load expects `<base>, <idx>`"),
            ));
        }
        let base = self.resolve_operand(parts[0], line_no, stmts)?;
        let idx = self.resolve_operand(parts[1], line_no, stmts)?;
        let dst = self.define_var(lhs, line_no)?;
        if is_be {
            stmts.push(StoreWorldStmt::LoadBE {
                rc,
                width,
                dst,
                base,
                idx,
            });
        } else {
            stmts.push(StoreWorldStmt::Load {
                rc,
                width,
                dst,
                base,
                idx,
            });
        }
        Ok(())
    }

    fn parse_buf_store(
        &mut self,
        is_be: bool,
        rest: &str,
        line_no: usize,
        stmts: &mut Vec<StoreWorldStmt>,
    ) -> Result<(), CallError> {
        let (rc, rest) = if let Some(after_vol) = rest.strip_prefix("volatile.") {
            (MemRegionClass::MmioVolatile, after_vol)
        } else {
            (MemRegionClass::Ram, rest)
        };
        let (width_tok, ops) = rest.split_once(char::is_whitespace).ok_or_else(|| {
            CallError::new(
                "E_SW_PARSE",
                format!("line {line_no}: invalid store syntax `{rest}`"),
            )
        })?;
        let width = match width_tok.trim() {
            "u8" => StoreWidth::U8,
            "u16" => StoreWidth::U16,
            "u32" => StoreWidth::U32,
            "u64" => StoreWidth::U64,
            other => {
                return Err(CallError::new(
                    "E_SW_PARSE",
                    format!("line {line_no}: unsupported store width `{other}`"),
                ));
            }
        };
        let parts: Vec<&str> = ops.split(',').collect();
        if parts.len() != 3 {
            return Err(CallError::new(
                "E_SW_PARSE",
                format!("line {line_no}: buf.store expects `<base>, <idx>, <val>`"),
            ));
        }
        let base = self.resolve_operand(parts[0], line_no, stmts)?;
        let idx = self.resolve_operand(parts[1], line_no, stmts)?;
        let val = self.resolve_operand(parts[2], line_no, stmts)?;
        if is_be {
            stmts.push(StoreWorldStmt::StoreBE {
                rc,
                width,
                base,
                idx,
                val,
            });
        } else {
            stmts.push(StoreWorldStmt::Store {
                rc,
                width,
                base,
                idx,
                val,
            });
        }
        Ok(())
    }

    fn parse_i64_binop(
        &mut self,
        lhs_var: &str,
        rest: &str,
        line_no: usize,
        stmts: &mut Vec<StoreWorldStmt>,
    ) -> Result<(), CallError> {
        let (op_name, ops) = rest.split_once(char::is_whitespace).ok_or_else(|| {
            CallError::new("E_SW_PARSE", format!("line {line_no}: invalid `i64.{rest}`"))
        })?;
        let parts: Vec<&str> = ops.split(',').collect();
        if parts.len() != 2 {
            return Err(CallError::new(
                "E_SW_PARSE",
                format!("line {line_no}: `i64.{op_name}` expects two comma-separated operands"),
            ));
        }
        let lhs = self.resolve_operand(parts[0], line_no, stmts)?;
        let rhs = self.resolve_operand(parts[1], line_no, stmts)?;
        let (op, a, b) = match op_name.trim() {
            "add" => (ScalarBinOp::Add, lhs, rhs),
            "sub" => (ScalarBinOp::Sub, lhs, rhs),
            "mul" => (ScalarBinOp::Mul, lhs, rhs),
            "and" => (ScalarBinOp::Band, lhs, rhs),
            "or" => (ScalarBinOp::Bor, lhs, rhs),
            "xor" => (ScalarBinOp::Bxor, lhs, rhs),
            "shl" => (ScalarBinOp::Shl, lhs, rhs),
            "shr" => (ScalarBinOp::Shr, lhs, rhs),
            "eq" => (ScalarBinOp::Eq, lhs, rhs),
            "ne" => (ScalarBinOp::Ne, lhs, rhs),
            "ult" => (ScalarBinOp::Ult, lhs, rhs),
            "ule" => (ScalarBinOp::Ule, lhs, rhs),
            "ugt" => (ScalarBinOp::Ult, rhs, lhs),
            "uge" => (ScalarBinOp::Ule, rhs, lhs),
            "lt" | "slt" => (ScalarBinOp::Slt, lhs, rhs),
            "le" | "sle" => (ScalarBinOp::Sle, lhs, rhs),
            "gt" | "sgt" => (ScalarBinOp::Slt, rhs, lhs),
            "ge" | "sge" => (ScalarBinOp::Sle, rhs, lhs),
            other => {
                return Err(CallError::new(
                    "E_SW_PARSE",
                    format!("line {line_no}: unsupported binary op `i64.{other}`"),
                ));
            }
        };
        let dst = self.define_var(lhs_var, line_no)?;
        stmts.push(StoreWorldStmt::BinOp {
            op,
            dst,
            lhs: a,
            rhs: b,
        });
        Ok(())
    }

    fn parse_if_stmt(
        &mut self,
        rest: &str,
        line_no: usize,
        outer_stmts: &mut Vec<StoreWorldStmt>,
    ) -> Result<StoreWorldStmt, CallError> {
        if self.nesting_depth >= MAX_SW_NESTING_DEPTH {
            return Err(CallError::new(
                "E_SW_NESTING_TOO_DEEP",
                format!(
                    "line {line_no}: control-flow nesting depth exceeds maximum {MAX_SW_NESTING_DEPTH}"
                ),
            ));
        }
        let cond_str = rest
            .strip_suffix('{')
            .ok_or_else(|| {
                CallError::new(
                    "E_SW_PARSE",
                    format!("line {line_no}: `if` header must end with `{{`"),
                )
            })?
            .trim();
        let cond = self.resolve_operand(cond_str, line_no, outer_stmts)?;
        let pre_defined = self.defined.clone();
        self.nesting_depth += 1;
        let (then_stmts, _) = match self.parse_block(false) {
            Ok(v) => v,
            Err(e) => {
                self.nesting_depth -= 1;
                return Err(e);
            }
        };
        let then_defined = self.defined.clone();
        let else_body = if let Some((_, next_line)) = self.lines.get(self.pos) {
            if next_line == "} else {" {
                self.pos += 1;
                self.defined = pre_defined.clone();
                let (else_stmts, _) = match self.parse_block(false) {
                    Ok(v) => v,
                    Err(e) => {
                        self.nesting_depth -= 1;
                        return Err(e);
                    }
                };
                let else_defined = self.defined.clone();
                self.defined = then_defined
                    .intersection(&else_defined)
                    .cloned()
                    .collect();
                seq_sw_stmts(else_stmts)
            } else {
                self.defined = pre_defined;
                StoreWorldStmt::Nop
            }
        } else {
            self.defined = pre_defined;
            StoreWorldStmt::Nop
        };
        self.nesting_depth -= 1;
        Ok(StoreWorldStmt::IfNz {
            cond,
            then_body: Box::new(seq_sw_stmts(then_stmts)),
            else_body: Box::new(else_body),
        })
    }

    fn parse_for_stmt(
        &mut self,
        rest: &str,
        line_no: usize,
        outer_stmts: &mut Vec<StoreWorldStmt>,
    ) -> Result<StoreWorldStmt, CallError> {
        if self.nesting_depth >= MAX_SW_NESTING_DEPTH {
            return Err(CallError::new(
                "E_SW_NESTING_TOO_DEEP",
                format!(
                    "line {line_no}: control-flow nesting depth exceeds maximum {MAX_SW_NESTING_DEPTH}"
                ),
            ));
        }
        let header = rest
            .strip_suffix('{')
            .ok_or_else(|| {
                CallError::new(
                    "E_SW_PARSE",
                    format!("line {line_no}: `for` header must end with `{{`"),
                )
            })?
            .trim();
        let (iter_raw, range_raw) = header.split_once(" in ").ok_or_else(|| {
            CallError::new(
                "E_SW_PARSE",
                format!("line {line_no}: expected `for %i in 0..<count> {{`"),
            )
        })?;
        let count_tok = range_raw.trim().strip_prefix("0..").ok_or_else(|| {
            CallError::new(
                "E_SW_PARSE",
                format!("line {line_no}: `for` range must start with `0..`, got `{range_raw}`"),
            )
        })?;
        let count_slot = self.resolve_operand(count_tok.trim(), line_no, outer_stmts)?;
        let pre_defined = self.defined.clone();
        let iter_slot = self.define_var(iter_raw.trim(), line_no)?;
        if iter_slot == count_slot {
            self.defined = pre_defined;
            return Err(CallError::new(
                "E_SW_PARSE",
                format!("line {line_no}: `for` iterator slot must differ from count slot"),
            ));
        }
        self.nesting_depth += 1;
        self.loop_depth += 1;
        let body_res = self.parse_block(false);
        self.loop_depth -= 1;
        self.nesting_depth -= 1;
        let (body_stmts, _) = body_res?;
        self.defined = pre_defined;
        Ok(StoreWorldStmt::ForLoop {
            count_slot,
            iter_slot,
            body: Box::new(seq_sw_stmts(body_stmts)),
        })
    }
}

/// Parse and compile a `StoreWorld` `.nssa` program (including `call` and `call_sw`) strictly via
/// untrusted [`SwLinkInputTable`] + builtin [`CalleeRegistry`] in the requested [`RegallocEmitMode`].
/// ZERO synthetic proof records, ZERO Lean emission!
pub fn compile_store_world_regalloc_ssa_with_link_table(
    ssa_src: &str,
    fn_name_override: Option<&str>,
    link_table: &SwLinkInputTable,
    default_sw_abi: RegallocCalleeAbiKind,
    emit_mode: RegallocEmitMode,
) -> Result<RegallocLinkedArtifact, CallError> {
    if ssa_src.len() > MAX_STORE_WORLD_SSA_BYTES {
        return Err(CallError::new(
            "E_SW_PARSE",
            format!(
                "StoreWorld .nssa source size {} exceeds limit {}",
                ssa_src.len(),
                MAX_STORE_WORLD_SSA_BYTES
            ),
        ));
    }
    link_table.verify_recursive_dependencies()?;
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let parsed = RegallocLinkTableParser::new(ssa_src, &reg, link_table).parse_program()?;

    let mut entries: Vec<RegallocCalleeInput> =
        Vec::with_capacity(parsed.builtin_callees.len() + parsed.sw_link_entries.len());
    for c in &parsed.builtin_callees {
        entries.push(RegallocCalleeInput {
            callee_idx: c.callee_idx,
            name: c.canonical_name.clone(),
            selector_kind: RegallocCalleeSelectorKind::RawTextBlake3,
            abi_kind: RegallocCalleeAbiKind::BuiltinLeaf,
            callee_hash: c.raw_text_blake3.clone(),
            ssa_blake3: c.ssa_blake3.clone(),
            raw_text_blake3: c.raw_text_blake3.clone(),
            text_blake3: c.text_blake3.clone(),
            arity: c.arity,
            static_stack_bytes: c.static_stack_bytes,
            text_bytes: c.text_bytes.clone(),
        });
    }
    for e in &parsed.sw_link_entries {
        let selector_kind = if e.is_v2_import {
            RegallocCalleeSelectorKind::SwImportId
        } else {
            RegallocCalleeSelectorKind::RawTextBlake3
        };
        entries.push(RegallocCalleeInput {
            callee_idx: e.callee_idx,
            name: e.input.canonical_name.clone(),
            selector_kind,
            abi_kind: default_sw_abi,
            callee_hash: e.expected_call_hash.as_str().to_string(),
            ssa_blake3: e.input.ssa_blake3.as_str().to_string(),
            raw_text_blake3: e.input.raw_text_blake3.as_str().to_string(),
            text_blake3: e.input.text_blake3.as_str().to_string(),
            arity: e.input.arity,
            static_stack_bytes: e.input.static_stack_bytes,
            text_bytes: e.input.text_bytes.clone(),
        });
    }
    entries.sort_by_key(|e| e.callee_idx);

    let effective_fn_name = fn_name_override
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .unwrap_or(&parsed.fn_name);
    let view = RegallocProgRef {
        fn_name: effective_fn_name,
        ssa_blake3: &parsed.ssa_blake3,
        arity: parsed.arity,
        num_slots: parsed.num_slots,
        ret_slot: parsed.ret_slot,
        body: &parsed.body,
    };
    compile_store_world_regalloc_linked_core(&view, None, &entries, emit_mode)
}

/// Independent self-audit verifying that a [`RegallocLinkedAllocationMap`] satisfies every
/// consumer alloc-map invariant (schema, slot ordering, register pool, callee-saved coverage,
/// and exact top-level constant-slot provenance — zero `E_PCC_REGALLOC_ALLOC_MAP_INVALID` gaps).
pub fn validate_regalloc_linked_alloc_map_invariants(
    prog: &StoreWorldSsaProgram,
    map: &RegallocLinkedAllocationMap,
) -> Result<(), CallError> {
    if map.schema != REGALLOC_LINKED_MAP_SCHEMA
        || map.fn_name != prog.fn_name()
        || map.ssa_blake3 != prog.ssa_blake3()
        || map.arg_count != prog.arity()
        || map.num_slots != prog.num_slots()
        || map.ret_slot != prog.ret_slot()
        || map.slot_locations.len() != prog.num_slots()
    {
        return Err(CallError::new(
            "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
            format!("linked alloc_map header mismatch for `{}`", prog.fn_name()),
        ));
    }
    let mut analysis = SlotAnalysis::new(prog.num_slots(), prog.arity());
    analysis.walk(prog.body(), 0, false);
    let exit_pos = analysis.pos;
    analysis.note_read(prog.ret_slot(), 1, exit_pos);
    analysis.finalize_loop_liveness(prog.ret_slot());
    let mut seen_read = vec![false; prog.num_slots()];
    let mut top_consts = vec![None; prog.num_slots()];
    collect_top_level_consts(
        prog.body(),
        &analysis,
        prog.arity().max(4),
        &mut seen_read,
        &mut top_consts,
    );

    for (idx, entry) in map.slot_locations.iter().enumerate() {
        if entry.slot != idx {
            return Err(CallError::new(
                "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
                format!("slot index mismatch at {idx}: got {}", entry.slot),
            ));
        }
        match &entry.location {
            RegallocLinkedSlotLocation::Reg { reg } => {
                if !map.reg_pool.contains(reg) {
                    return Err(CallError::new(
                        "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
                        format!("slot {idx} reg `{reg}` outside allocatable pool"),
                    ));
                }
            }
            RegallocLinkedSlotLocation::Spill { disp, fits_disp8 } => {
                if *disp < 8
                    || (*disp as usize) > map.frame_bytes
                    || !disp.is_multiple_of(8)
                    || *fits_disp8 != spill_off_fits_disp8(*disp)
                {
                    return Err(CallError::new(
                        "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
                        format!("slot {idx} invalid spill disp={disp} (frame={})", map.frame_bytes),
                    ));
                }
            }
            RegallocLinkedSlotLocation::Const { value } => {
                if idx < prog.arity()
                    || analysis.writes[idx] != 1
                    || analysis.written_in_cf[idx]
                    || top_consts[idx] != Some(*value)
                {
                    return Err(CallError::new(
                        "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
                        format!("slot {idx} invalid folded const {value} (writes={})", analysis.writes[idx]),
                    ));
                }
            }
        }
    }
    Ok(())
}

/// Decode an emitted x86-64 regalloc `.text` byte stream via bidirectional LAP (`RegAllocInst`)
/// and run the proof-carrying fixed-point rewrite-trace optimizer + optional CT verification.
pub fn optimize_regalloc_text_with_rewrite_trace(
    text_bytes: &[u8],
    secret_regs_for_ct: Option<&[Gpr]>,
) -> Result<X86RewriteOptResult, CallError> {
    let insts = decode_stream_regalloc(text_bytes).map_err(|e| {
        CallError::new(
            "E_REGALLOC_REWRITE_OPT_DECODE",
            format!("LAP decode failed before rewrite_opt: {e}"),
        )
    })?;
    optimize_x86_stream(&insts, DEFAULT_REWRITE_STEP_BUDGET, secret_regs_for_ct).map_err(|e| {
        CallError::new(e.code(), e.to_string())
    })
}

/// Parse and compile a `StoreWorld` `.nssa` program via an optional [`StoreWorldCalleeStore`]
/// (downgraded to untrusted link material) in the requested [`RegallocEmitMode`].
pub fn compile_store_world_regalloc_ssa_with_store(
    ssa_src: &str,
    fn_name_override: Option<&str>,
    sw_store: Option<&StoreWorldCalleeStore>,
    emit_mode: RegallocEmitMode,
) -> Result<RegallocLinkedArtifact, CallError> {
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let parsed = parse_store_world_ssa_with_sw_store(ssa_src, &reg, sw_store)?;
    let mut art =
        compile_store_world_regalloc_linked_with_store_and_mode(&parsed, &reg, sw_store, emit_mode)?;
    if let Some(custom) = fn_name_override.map(str::trim).filter(|s| !s.is_empty()) {
        if custom != art.fn_name {
            let extra_syms: Vec<ExportedTextSymbol> = art
                .callees
                .iter()
                .map(|p| ExportedTextSymbol {
                    name: p.name.clone(),
                    offset_in_text: p.target_offset,
                    size: p.byte_len,
                })
                .collect();
            art.fn_name = custom.to_string();
            art.program = format!("ssa:{custom}");
            art.alloc_map.fn_name = custom.to_string();
            if let Some(ref mut lm) = art.linked_alloc_map {
                lm.fn_name = custom.to_string();
            }
            if let Some(ref mut locs) = art.locations {
                locs.fn_name = custom.to_string();
            }
            art.elf_bytes =
                package_linked_pic_elf64_so(custom, &art.linked_text_bytes, &extra_syms)?;
            art.elf_blake3 = blake3::hash(&art.elf_bytes).to_hex().to_string();
        }
    }
    Ok(art)
}

/// Summary report emitted by [`run_r5_composed_nvme_guarded_silicon_parity`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ComposedNvmeGuardedSiliconParityReport {
    pub total_calls: usize,
    pub epochs: usize,
    pub mismatches: usize,
    pub clobbers: usize,
    pub canonical_linked_bytes_len: usize,
    pub baseline_linked_bytes_len: usize,
    pub stdout_summary: String,
}

/// Parameterized live AMD Zen 5 `PROT_NONE` guarded + 4 KiB stack-poisoned (`0xA5A5A5A5DEADBEEF`)
/// differential silicon parity harness for the shipping Step 2/3 composed root
/// (`os_step_root_nvme_auth_v2`) linked with **ANY candidate Child 3 NVMe queue `.nssa` source**.
///
/// Compiles BOTH `RegallocEmitMode::CanonicalLinkedPcc` and baseline stack-slot binaries over
/// the exact same candidate Child 3 `.nssa`, maps RX & RW buffers flush against `PROT_NONE` guard
/// pages, poisons 4 KiB of stack below `RSP` before every single call, verifies exact callee-saved
/// GPR (`rbx, rbp, r12..r15`) & `RSP` preservation, asserts exact behavioral return codes across
/// all 12 in-scope dossier rows (including wrapping u64 `submit_full`, `poll_error_cqe`,
/// `poll_ok_sf_zero`, `submit_bad_cmd` across all 6 invalid-cmd modes, and post-revoke denial),
/// and verifies byte-for-byte parity across all `16,384 B` `world` + `128 B` `io` bytes.
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub fn run_r5_composed_nvme_guarded_silicon_parity(
    nvme_queue_ssa: &str,
    total_calls: usize,
) -> Result<ComposedNvmeGuardedSiliconParityReport, CallError> {
    use std::process::Command;
    use std::sync::atomic::{AtomicU64, Ordering};

    static HARNESS_COUNTER: AtomicU64 = AtomicU64::new(0);

    if total_calls == 0 {
        return Err(CallError::new(
            "E_SILICON_PARITY_USAGE",
            "total_calls must be > 0",
        ));
    }

    let (canon_bytes, base_bytes) =
        crate::pure_noble_os::compile_r5_composed_root_pair_with_nvme_ssa(nvme_queue_ssa)?;
    let canonical_linked_bytes_len = canon_bytes.len();
    let baseline_linked_bytes_len = base_bytes.len();

    let run_id = HARNESS_COUNTER.fetch_add(1, Ordering::Relaxed);
    let tmp_dir = std::env::temp_dir().join(format!(
        "noble-r5-composed-silicon-{}-{run_id}-{total_calls}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&tmp_dir);
    std::fs::create_dir_all(&tmp_dir).map_err(|e| {
        CallError::new(
            "E_SILICON_PARITY_IO",
            format!("failed creating temp dir `{}`: {e}", tmp_dir.display()),
        )
    })?;

    let canon_bin = tmp_dir.join("r5_composed_canonical.bin");
    let base_bin = tmp_dir.join("r5_composed_baseline.bin");
    let tramp_s = tmp_dir.join("trampoline.S");
    let harness_c = tmp_dir.join("harness.c");
    let harness_bin = tmp_dir.join("composed_nvme_silicon_harness");

    let tramp_src = r#"
.text
.globl call_abi_checked
.type call_abi_checked, @function
call_abi_checked:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    pushq %r14
    pushq %r15
    subq $24, %rsp
    movq %rdi, 0(%rsp)
    movq %rsp, 8(%rsp)
    movq %r9, 16(%rsp)

    movq %rsi, %rdi
    movq %rdx, %rsi
    movq %rcx, %rdx
    movq %r8,  %rcx

    movabsq $0xA5A5A5A5DEADBEEF, %rax
    leaq -4096(%rsp), %r11
    movq $512, %rbx
.Lpoison_loop:
    movq %rax, (%r11)
    addq $8, %r11
    decq %rbx
    jnz .Lpoison_loop

    movabsq $0x1111222233334444, %rbx
    movabsq $0x2222333344445555, %rbp
    movabsq $0x3333444455556666, %r12
    movabsq $0x4444555566667777, %r13
    movabsq $0x5555666677778888, %r14
    movabsq $0x6666777788889999, %r15

    movq 0(%rsp), %r10
    call *%r10

    xorq %rcx, %rcx
    movabsq $0x1111222233334444, %rdx
    cmpq %rdx, %rbx
    je .Lok_rbx
    orq $1, %rcx
.Lok_rbx:
    movabsq $0x2222333344445555, %rdx
    cmpq %rdx, %rbp
    je .Lok_rbp
    orq $2, %rcx
.Lok_rbp:
    movabsq $0x3333444455556666, %rdx
    cmpq %rdx, %r12
    je .Lok_r12
    orq $4, %rcx
.Lok_r12:
    movabsq $0x4444555566667777, %rdx
    cmpq %rdx, %r13
    je .Lok_r13
    orq $8, %rcx
.Lok_r13:
    movabsq $0x5555666677778888, %rdx
    cmpq %rdx, %r14
    je .Lok_r14
    orq $16, %rcx
.Lok_r14:
    movabsq $0x6666777788889999, %rdx
    cmpq %rdx, %r15
    je .Lok_r15
    orq $32, %rcx
.Lok_r15:
    cmpq 8(%rsp), %rsp
    je .Lok_rsp
    orq $64, %rcx
.Lok_rsp:
    movq 16(%rsp), %r9
    movq %rcx, (%r9)

    addq $24, %rsp
    popq %r15
    popq %r14
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    ret
.size call_abi_checked, .-call_abi_checked
.section .note.GNU-stack,"",@progbits
"#;

    let harness_src = r#"
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

extern uint64_t call_abi_checked(
    void *fn,
    uint64_t a0,
    uint64_t a1,
    uint64_t a2,
    uint64_t a3,
    uint64_t *clobber_mask
);

typedef struct {
    uint8_t *base;
    uint8_t *data;
    size_t data_size;
    size_t total_size;
} GuardedMem;

static GuardedMem alloc_guarded_rw(size_t data_pages_bytes) {
    const size_t page = 4096;
    size_t total = page + data_pages_bytes + page;
    void *raw = mmap(NULL, total, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (raw == MAP_FAILED) {
        perror("mmap guarded rw");
        exit(2);
    }
    uint8_t *b = (uint8_t *)raw;
    if (mprotect(b, page, PROT_NONE) != 0) {
        perror("mprotect lo");
        exit(2);
    }
    if (mprotect(b + page + data_pages_bytes, page, PROT_NONE) != 0) {
        perror("mprotect hi");
        exit(2);
    }
    GuardedMem g;
    g.base = b;
    g.data = b + page;
    g.data_size = data_pages_bytes;
    g.total_size = total;
    return g;
}

static GuardedMem load_guarded_rx(const char *path) {
    FILE *f = fopen(path, "rb");
    if (!f) {
        perror(path);
        exit(2);
    }
    if (fseek(f, 0, SEEK_END) != 0) {
        perror("fseek");
        exit(2);
    }
    long sz = ftell(f);
    if (sz <= 0) {
        fprintf(stderr, "empty binary: %s\n", path);
        exit(2);
    }
    rewind(f);
    size_t n = (size_t)sz;
    size_t data_pages = ((n + 4095) / 4096) * 4096;
    GuardedMem g = alloc_guarded_rw(data_pages);
    memset(g.data, 0xCC, data_pages);
    if (fread(g.data, 1, n, f) != n) {
        perror("fread");
        exit(2);
    }
    fclose(f);
    if (mprotect(g.data, data_pages, PROT_READ | PROT_EXEC) != 0) {
        perror("mprotect RX");
        exit(2);
    }
    return g;
}

static uint64_t xorshift64(uint64_t *st) {
    uint64_t x = *st;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *st = x;
    return x;
}

static void write_u64_le(uint8_t *buf, size_t off, uint64_t v) {
    memcpy(buf + off, &v, 8);
}

static void write_u16_le(uint8_t *buf, size_t off, uint16_t v) {
    memcpy(buf + off, &v, 2);
}

static uint64_t read_u64_le(const uint8_t *buf, size_t off) {
    uint64_t v = 0;
    memcpy(&v, buf + off, 8);
    return v;
}

int main(int argc, char **argv) {
    if (argc != 4) {
        fprintf(stderr, "usage: %s <canon_bin> <base_bin> <total_calls>\n", argv[0]);
        return 2;
    }

    GuardedMem canon_rx = load_guarded_rx(argv[1]);
    GuardedMem base_rx  = load_guarded_rx(argv[2]);
    uint64_t target_calls = strtoull(argv[3], NULL, 10);
    if (target_calls == 0) {
        fprintf(stderr, "invalid total_calls\n");
        return 2;
    }

    /* 16,384 B world flush simultaneously against BOTH lo and hi PROT_NONE pages;
     * 128 B io alternating lo-guard and hi-guard PROT_NONE flush on every call. */
    GuardedMem world_c = alloc_guarded_rw(16384);
    GuardedMem world_b = alloc_guarded_rw(16384);
    GuardedMem io_c_mem = alloc_guarded_rw(4096);
    GuardedMem io_b_mem = alloc_guarded_rw(4096);

    const uint64_t EVENTS_PER_EPOCH = 20;
    uint64_t rng = 0xD1B54A32D192ED03ULL;
    uint64_t calls = 0;
    uint64_t epochs = 0;
    uint64_t mismatches = 0;
    uint64_t clobbers = 0;

    while (calls < target_calls) {
        uint64_t ep = epochs++;
        memset(world_c.data, 0, 16384);
        memset(world_b.data, 0, 16384);

        uint64_t max_lba = 2048 + (ep & 0x3FF);
        uint64_t rw_slot = 0, rw_epoch = 0;
        uint64_t ro_slot = 0, ro_epoch = 0;
        uint64_t gpu_slot = 0, gpu_epoch = 0;

        for (uint64_t step = 0; step < EVENTS_PER_EPOCH && calls < target_calls; step++) {
            uint64_t hi = (calls & 1);
            uint8_t *io_c = hi ? (io_c_mem.data + 4096 - 128) : io_c_mem.data;
            uint8_t *io_b = hi ? (io_b_mem.data + 4096 - 128) : io_b_mem.data;
            memset(io_c, 0, 128);
            memset(io_b, 0, 128);

            uint64_t ev = 0;
            uint64_t arg = 0;
            int check_exp_rc = 1;
            int64_t exp_rc = 0;

            if (step == 0) {
                /* Unbooted NVMe submit -> -30 */
                ev = 3;
                write_u64_le(io_c, 24, 1);
                write_u64_le(io_c, 32, 1);
                exp_rc = -30;
            } else if (step == 1) {
                /* BOOT_INIT -> 0 */
                ev = 0;
                arg = max_lba;
                exp_rc = 0;
            } else if (step == 2) {
                /* MINT BLK RW capability (scheme=5, rights=3) -> 0 */
                gpu_slot = read_u64_le(world_c.data, 2240 + 40);
                gpu_epoch = read_u64_le(world_c.data, 2240 + 48);
                ev = 1;
                write_u64_le(io_c, 24, 1);
                write_u64_le(io_c, 32, 5);
                write_u64_le(io_c, 40, 3);
                exp_rc = 0;
            } else if (step == 3) {
                /* MINT BLK RO capability (scheme=5, rights=1) -> 0 */
                ev = 1;
                write_u64_le(io_c, 24, 1);
                write_u64_le(io_c, 32, 5);
                write_u64_le(io_c, 40, 1);
                exp_rc = 0;
            } else if (step == 4) {
                /* FLUSH (opcode=0) with RO cap -> -30 (submit_flush_requires_write) */
                ev = 3;
                write_u64_le(io_c, 0, ro_slot);
                write_u64_le(io_c, 8, ro_epoch);
                write_u64_le(io_c, 24, 1);
                write_u64_le(io_c, 32, 0);
                write_u64_le(io_c, 40, 1);
                write_u64_le(io_c, 48, 0);
                write_u64_le(io_c, 56, 1);
                write_u64_le(io_c, 64, 0x20000);
                exp_rc = -30;
            } else if (step == 5) {
                /* WRITE (opcode=1) with RO cap -> -30 (insufficient_rights) */
                ev = 3;
                write_u64_le(io_c, 0, ro_slot);
                write_u64_le(io_c, 8, ro_epoch);
                write_u64_le(io_c, 24, 1);
                write_u64_le(io_c, 32, 1);
                write_u64_le(io_c, 40, 1);
                write_u64_le(io_c, 48, 0);
                write_u64_le(io_c, 56, 1);
                write_u64_le(io_c, 64, 0x20000);
                exp_rc = -30;
            } else if (step == 6) {
                /* Stale epoch -> -30 (stale_or_revoked_cap) */
                ev = 3;
                write_u64_le(io_c, 0, rw_slot);
                write_u64_le(io_c, 8, rw_epoch + 7);
                write_u64_le(io_c, 24, 1);
                write_u64_le(io_c, 32, 1);
                write_u64_le(io_c, 40, 1);
                write_u64_le(io_c, 48, 0);
                write_u64_le(io_c, 56, 1);
                write_u64_le(io_c, 64, 0x20000);
                exp_rc = -30;
            } else if (step == 7) {
                /* Booted invalid sub_op -> -2 */
                ev = 3;
                write_u64_le(io_c, 0, rw_slot);
                write_u64_le(io_c, 8, rw_epoch);
                write_u64_le(io_c, 24, 9);
                exp_rc = -2;
            } else if (step == 8) {
                /* submit_bad_cmd rotating across all 6 invalid-cmd modes -> -95 */
                ev = 3;
                write_u64_le(io_c, 0, rw_slot);
                write_u64_le(io_c, 8, rw_epoch);
                write_u64_le(io_c, 24, 1);
                uint64_t opc = 1, nsid = 1, slba = 0, nlb = 1, prp1 = 0x20000;
                switch (ep % 6) {
                    case 0: opc = 9; break;
                    case 1: nsid = (ep & 1) ? 0 : 2; break;
                    case 2: prp1 = 0x20001 + (ep & 0x7FE); break;
                    case 3: nlb = (ep & 1) ? 0 : 9; break;
                    case 4: slba = max_lba + 1 + (ep & 15); break;
                    default: slba = max_lba; nlb = 1; break;
                }
                write_u64_le(io_c, 32, opc);
                write_u64_le(io_c, 40, nsid);
                write_u64_le(io_c, 48, slba);
                write_u64_le(io_c, 56, nlb);
                write_u64_le(io_c, 64, prp1);
                exp_rc = -95;
            } else if (step == 9) {
                /* submit_accept READ with RO cap across all 16 SQ slots + tail wrap -> 0 */
                uint64_t tail = ep & 15;
                write_u64_le(world_c.data, 8192 + 8, tail);
                write_u64_le(world_b.data, 8192 + 8, tail);
                ev = 3;
                write_u64_le(io_c, 0, ro_slot);
                write_u64_le(io_c, 8, ro_epoch);
                write_u64_le(io_c, 24, 1);
                write_u64_le(io_c, 32, 2);
                write_u64_le(io_c, 40, 1);
                write_u64_le(io_c, 48, ep & 63);
                write_u64_le(io_c, 56, 1 + (ep & 7));
                write_u64_le(io_c, 64, 0x20000);
                exp_rc = 0;
            } else if (step == 10) {
                /* submit_accept WRITE with RW cap -> 0 */
                ev = 3;
                write_u64_le(io_c, 0, rw_slot);
                write_u64_le(io_c, 8, rw_epoch);
                write_u64_le(io_c, 24, 1);
                write_u64_le(io_c, 32, 1);
                write_u64_le(io_c, 40, 1);
                write_u64_le(io_c, 48, ep & 63);
                write_u64_le(io_c, 56, 1 + (ep & 7));
                write_u64_le(io_c, 64, 0x24000);
                exp_rc = 0;
            } else if (step == 11) {
                /* submit_accept FLUSH with RW cap -> 0 */
                ev = 3;
                write_u64_le(io_c, 0, rw_slot);
                write_u64_le(io_c, 8, rw_epoch);
                write_u64_le(io_c, 24, 1);
                write_u64_le(io_c, 32, 0);
                write_u64_le(io_c, 40, 1);
                write_u64_le(io_c, 48, 0);
                write_u64_le(io_c, 56, 1);
                write_u64_le(io_c, 64, 0x28000);
                exp_rc = 0;
            } else if (step == 12) {
                /* poll_stale_cqe across all 16 CQ slots & both phases -> 1 */
                uint64_t cqh = ep & 15;
                uint64_t cqp = ep & 1;
                size_t cqe_off = 8192 + 1088 + (size_t)cqh * 16;
                uint16_t stale_stat = (uint16_t)(((ep & 0x7F) << 1) | (cqp ^ 1));
                write_u64_le(world_c.data, 8192 + 16, cqh);
                write_u64_le(world_b.data, 8192 + 16, cqh);
                write_u64_le(world_c.data, 8192 + 24, cqp);
                write_u64_le(world_b.data, 8192 + 24, cqp);
                write_u16_le(world_c.data, cqe_off + 12, (uint16_t)(ep & 0xFFFF));
                write_u16_le(world_b.data, cqe_off + 12, (uint16_t)(ep & 0xFFFF));
                write_u16_le(world_c.data, cqe_off + 14, stale_stat);
                write_u16_le(world_b.data, cqe_off + 14, stale_stat);
                ev = 3;
                write_u64_le(io_c, 0, ro_slot);
                write_u64_le(io_c, 8, ro_epoch);
                write_u64_le(io_c, 24, 2);
                exp_rc = 1;
            } else if (step == 13) {
                /* poll_ok_sf_zero (incl. head wrap 15->0 & phase flip) -> 0 */
                uint64_t cqh = read_u64_le(world_c.data, 8192 + 16) & 15;
                uint64_t cqp = read_u64_le(world_c.data, 8192 + 24) & 1;
                size_t cqe_off = 8192 + 1088 + (size_t)cqh * 16;
                write_u16_le(world_c.data, cqe_off + 14, (uint16_t)cqp);
                write_u16_le(world_b.data, cqe_off + 14, (uint16_t)cqp);
                ev = 3;
                write_u64_le(io_c, 0, ro_slot);
                write_u64_le(io_c, 8, ro_epoch);
                write_u64_le(io_c, 24, 2);
                exp_rc = 0;
            } else if (step == 14) {
                /* poll_error_cqe (incl. u64::MAX completed wrap & phase flip) -> -96 */
                uint64_t cqh = read_u64_le(world_c.data, 8192 + 16) & 15;
                uint64_t cqp = read_u64_le(world_c.data, 8192 + 24) & 1;
                if ((ep & 1) == 0) {
                    write_u64_le(world_c.data, 8192 + 48, UINT64_MAX);
                    write_u64_le(world_b.data, 8192 + 48, UINT64_MAX);
                }
                size_t cqe_off = 8192 + 1088 + (size_t)cqh * 16;
                uint16_t err_stat = (uint16_t)((0x12U << 1) | cqp);
                write_u16_le(world_c.data, cqe_off + 14, err_stat);
                write_u16_le(world_b.data, cqe_off + 14, err_stat);
                ev = 3;
                write_u64_le(io_c, 0, ro_slot);
                write_u64_le(io_c, 8, ro_epoch);
                write_u64_le(io_c, 24, 2);
                exp_rc = -96;
            } else if (step == 15) {
                /* submit_full with unsigned u64 wraparound (5 - (2^64-11) == 16) -> -97 */
                write_u64_le(world_c.data, 8192 + 40, 5);
                write_u64_le(world_b.data, 8192 + 40, 5);
                write_u64_le(world_c.data, 8192 + 48, UINT64_MAX - 10);
                write_u64_le(world_b.data, 8192 + 48, UINT64_MAX - 10);
                ev = 3;
                write_u64_le(io_c, 0, rw_slot);
                write_u64_le(io_c, 8, rw_epoch);
                write_u64_le(io_c, 24, 1);
                write_u64_le(io_c, 32, 1);
                write_u64_le(io_c, 40, 1);
                write_u64_le(io_c, 48, 0);
                write_u64_le(io_c, 56, 1);
                write_u64_le(io_c, 64, 0x20000);
                exp_rc = -97;
            } else if (step == 16) {
                /* GPU_AUTH_DRAW valid FILL (verifies sibling child parity) */
                ev = 2;
                write_u64_le(io_c, 0, gpu_slot);
                write_u64_le(io_c, 8, gpu_epoch);
                write_u64_le(io_c, 24, 1);
                write_u64_le(io_c, 32, ep & 7);
                write_u64_le(io_c, 40, ep & 7);
                write_u64_le(io_c, 48, 2);
                write_u64_le(io_c, 56, 2);
                write_u64_le(io_c, 64, 0x00AABBCCULL ^ ep);
                check_exp_rc = 0;
            } else if (step == 17) {
                /* REVOKE RW capability -> 0 */
                ev = 1;
                write_u64_le(io_c, 0, rw_slot);
                write_u64_le(io_c, 8, rw_epoch);
                write_u64_le(io_c, 24, 4);
                exp_rc = 0;
            } else if (step == 18) {
                /* Post-revocation WRITE with revoked RW cap -> -30 */
                ev = 3;
                write_u64_le(io_c, 0, rw_slot);
                write_u64_le(io_c, 8, rw_epoch);
                write_u64_le(io_c, 24, 1);
                write_u64_le(io_c, 32, 1);
                write_u64_le(io_c, 40, 1);
                write_u64_le(io_c, 48, 0);
                write_u64_le(io_c, 56, 1);
                write_u64_le(io_c, 64, 0x20000);
                exp_rc = -30;
            } else {
                /* Out-of-scope bad_event (event=4) -> -2 */
                ev = 4;
                arg = xorshift64(&rng);
                exp_rc = -2;
            }

            memcpy(io_b, io_c, 128);

            uint64_t clob_c = 0, clob_b = 0;
            uint64_t rc_u = call_abi_checked(
                canon_rx.data, (uint64_t)(uintptr_t)world_c.data, (uint64_t)(uintptr_t)io_c, ev, arg, &clob_c
            );
            uint64_t rb_u = call_abi_checked(
                base_rx.data, (uint64_t)(uintptr_t)world_b.data, (uint64_t)(uintptr_t)io_b, ev, arg, &clob_b
            );
            calls++;

            if (step == 2) {
                rw_slot = read_u64_le(io_c, 96);
                rw_epoch = read_u64_le(io_c, 104);
            } else if (step == 3) {
                ro_slot = read_u64_le(io_c, 96);
                ro_epoch = read_u64_le(io_c, 104);
            }

            if (clob_c != 0 || clob_b != 0) {
                fprintf(stderr, "composed_nvme call %llu clobber canon=0x%llx base=0x%llx\n",
                        (unsigned long long)calls, (unsigned long long)clob_c, (unsigned long long)clob_b);
                clobbers++;
            }
            if (rc_u != rb_u
                || (check_exp_rc && (int64_t)rc_u != exp_rc)
                || memcmp(world_c.data, world_b.data, 16384) != 0
                || memcmp(io_c, io_b, 128) != 0) {
                fprintf(stderr, "composed_nvme ep=%llu step=%llu mismatch rc=%lld rb=%lld exp=%lld\n",
                        (unsigned long long)ep, (unsigned long long)step,
                        (long long)(int64_t)rc_u, (long long)(int64_t)rb_u, (long long)exp_rc);
                mismatches++;
            }
        }
    }

    printf("COMPOSED_NVME_GUARDED_SILICON_PARITY_PASS total_calls=%llu epochs=%llu mismatches=%llu clobbers=%llu\n",
           (unsigned long long)calls,
           (unsigned long long)epochs,
           (unsigned long long)mismatches,
           (unsigned long long)clobbers);
    return (mismatches == 0 && clobbers == 0) ? 0 : 1;
}
"#;

    let write_tmp = |path: &std::path::Path, data: &[u8]| -> Result<(), CallError> {
        std::fs::write(path, data).map_err(|e| {
            CallError::new(
                "E_SILICON_PARITY_IO",
                format!("failed writing `{}`: {e}", path.display()),
            )
        })
    };
    write_tmp(&canon_bin, &canon_bytes)?;
    write_tmp(&base_bin, &base_bytes)?;
    write_tmp(&tramp_s, tramp_src.as_bytes())?;
    write_tmp(&harness_c, harness_src.as_bytes())?;

    let cc = std::env::var("CC")
        .ok()
        .filter(|s| !s.trim().is_empty())
        .or_else(|| {
            let nix_clang =
                "/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang";
            if std::path::Path::new(nix_clang).is_file() {
                Some(nix_clang.to_string())
            } else {
                Some("cc".to_string())
            }
        })
        .ok_or_else(|| CallError::new("E_SILICON_PARITY_CC", "unable to resolve host C compiler"))?;

    let compile = Command::new(&cc)
        .args(["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"])
        .arg(&harness_c)
        .arg(&tramp_s)
        .arg("-o")
        .arg(&harness_bin)
        .output()
        .map_err(|e| {
            let _ = std::fs::remove_dir_all(&tmp_dir);
            CallError::new(
                "E_SILICON_PARITY_CC",
                format!("failed spawning `{cc}`: {e}"),
            )
        })?;
    if !compile.status.success() {
        let _ = std::fs::remove_dir_all(&tmp_dir);
        return Err(CallError::new(
            "E_SILICON_PARITY_CC",
            format!(
                "failed compiling composed silicon harness with `{cc}`:\nstdout:\n{}\nstderr:\n{}",
                String::from_utf8_lossy(&compile.stdout),
                String::from_utf8_lossy(&compile.stderr)
            ),
        ));
    }

    let run = Command::new(&harness_bin)
        .arg(&canon_bin)
        .arg(&base_bin)
        .arg(total_calls.to_string())
        .output()
        .map_err(|e| {
            let _ = std::fs::remove_dir_all(&tmp_dir);
            CallError::new(
                "E_SILICON_PARITY_RUN",
                format!("failed running composed silicon harness: {e}"),
            )
        })?;
    let stdout = String::from_utf8_lossy(&run.stdout).trim().to_string();
    let stderr = String::from_utf8_lossy(&run.stderr).trim().to_string();
    let _ = std::fs::remove_dir_all(&tmp_dir);

    let expected_epochs = total_calls.div_ceil(20);
    let expected_banner = format!(
        "COMPOSED_NVME_GUARDED_SILICON_PARITY_PASS total_calls={total_calls} epochs={expected_epochs} mismatches=0 clobbers=0"
    );
    if !run.status.success() || !stdout.contains(&expected_banner) {
        return Err(CallError::new(
            "E_SILICON_PARITY_FAIL",
            format!(
                "composed NVMe guarded silicon parity failed (exit {:?}):\nstdout:\n{stdout}\nstderr:\n{stderr}",
                run.status.code()
            ),
        ));
    }

    Ok(ComposedNvmeGuardedSiliconParityReport {
        total_calls,
        epochs: expected_epochs,
        mismatches: 0,
        clobbers: 0,
        canonical_linked_bytes_len,
        baseline_linked_bytes_len,
        stdout_summary: stdout,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::store_world_emit::compile_store_world_ssa_to_linked_elf;

    const PURE_NOBLE_OS_KERNELS: &[(&str, &str)] = &[
        (
            "os_cap_arena",
            include_str!("../../../kernels/os/os_cap_arena.nssa"),
        ),
        (
            "os_linear_ring",
            include_str!("../../../kernels/os/os_linear_ring.nssa"),
        ),
        (
            "os_cafs_engine",
            include_str!("../../../kernels/os/os_cafs_engine.nssa"),
        ),
        (
            "os_sip_exec",
            include_str!("../../../kernels/os/os_sip_exec.nssa"),
        ),
        (
            "os_mesh_proto",
            include_str!("../../../kernels/os/os_mesh_proto.nssa"),
        ),
        (
            "os_net_frame",
            include_str!("../../../kernels/os/os_net_frame.nssa"),
        ),
        (
            "os_kv_engine",
            include_str!("../../../kernels/os/os_kv_engine.nssa"),
        ),
        (
            "os_virtio_blk_ring",
            include_str!("../../../kernels/os/os_virtio_blk_ring.nssa"),
        ),
        (
            "os_shell_parse",
            include_str!("../../../kernels/os/os_shell_parse.nssa"),
        ),
        (
            "os_blake3_auth",
            include_str!("../../../kernels/os/os_blake3_auth.nssa"),
        ),
        (
            "os_smp_sched",
            include_str!("../../../kernels/os/os_smp_sched.nssa"),
        ),
        (
            "os_gossip_peer",
            include_str!("../../../kernels/os/os_gossip_peer.nssa"),
        ),
        (
            "os_aead_chacha",
            include_str!("../../../kernels/os/os_aead_chacha.nssa"),
        ),
        (
            "os_merkle_cafs",
            include_str!("../../../kernels/os/os_merkle_cafs.nssa"),
        ),
        (
            "os_sandbox_policy",
            include_str!("../../../kernels/os/os_sandbox_policy.nssa"),
        ),
        (
            "os_curve25519_id",
            include_str!("../../../kernels/os/os_curve25519_id.nssa"),
        ),
        (
            "os_http1_router",
            include_str!("../../../kernels/os/os_http1_router.nssa"),
        ),
    ];

    #[test]
    fn regalloc_contains_zero_lean_source_or_tactics() {
        let full_src = include_str!("store_world_regalloc.rs");
        let prod_src = full_src.split("#[cfg(test)]").next().unwrap_or(full_src);
        let code_only: String = prod_src
            .lines()
            .filter(|line| {
                let t = line.trim_start();
                !t.starts_with("//!") && !t.starts_with("///") && !t.starts_with("//")
            })
            .collect::<Vec<_>>()
            .join("\n");
        for forbidden in [
            "import X86_64StoreWorldSem",
            "validateStoreWorldLinked_sound",
            "#print axioms",
            "theorem ",
            "independent_kernel_verified",
        ] {
            assert!(
                !code_only.contains(forbidden),
                "TCB VIOLATION: untrusted store_world_regalloc.rs must NEVER emit Lean token `{forbidden}`"
            );
        }
    }

    #[test]
    fn regalloc_shrinks_all_17_leaf_pure_noble_os_kernels_and_produces_valid_elf_and_alloc_map() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let mut total_base_bytes = 0usize;
        let mut total_opt_bytes = 0usize;

        let dump_dir = std::env::var_os("NOBLE_R3_REGALLOC_OUT_DIR").map(std::path::PathBuf::from);
        if let Some(ref dir) = dump_dir {
            std::fs::create_dir_all(dir).expect("create NOBLE_R3_REGALLOC_OUT_DIR");
        }
        let mut dump_rows = Vec::new();

        for &(label, src) in PURE_NOBLE_OS_KERNELS {
            let parsed = parse_store_world_ssa(src, &reg)
                .unwrap_or_else(|e| panic!("parse {label} failed: {e}"));
            let base = compile_store_world_ssa_to_linked_elf(src, None)
                .unwrap_or_else(|e| panic!("baseline compile {label} failed: {e}"));
            let opt = compile_store_world_regalloc(&parsed)
                .unwrap_or_else(|e| panic!("regalloc compile {label} failed: {e}"));

            assert_eq!(opt.fn_name, base.fn_name);
            assert_eq!(opt.ssa_blake3, base.ssa_blake3.as_deref().unwrap_or(""));
            assert!(
                opt.text_len < base.caller_len,
                "{label}: expected regalloc ({}) < baseline ({})",
                opt.text_len,
                base.caller_len
            );
            assert!(
                opt.text_len * 2 <= base.caller_len,
                "{label}: expected >= 50% reduction (>= 2x), got regalloc={} vs baseline={}",
                opt.text_len,
                base.caller_len
            );
            assert!(
                opt.frame_bytes < base.frame_bytes,
                "{label}: expected smaller stack frame ({}) < baseline ({})",
                opt.frame_bytes,
                base.frame_bytes
            );
            assert!(
                opt.reg_allocated_slots > 0,
                "{label}: expected hardware registers allocated"
            );

            // Verify allocation map invariants matching `X86_64RegAllocSem.lean`
            assert_eq!(opt.alloc_map.schema, "noble-regalloc-map/v1");
            assert_eq!(opt.alloc_map.fn_name, opt.fn_name);
            assert_eq!(opt.alloc_map.ssa_blake3, opt.ssa_blake3);
            assert_eq!(opt.alloc_map.slot_locations.len(), opt.num_slots);
            assert_eq!(opt.alloc_map.callee_saved_pushed, opt.saved_callee_regs);
            assert_eq!(opt.alloc_map.frame_bytes, opt.frame_bytes);
            assert_eq!(opt.alloc_map.regs_allocated, opt.reg_allocated_slots);
            assert_eq!(opt.alloc_map.spilled_slots, opt.spilled_slots);
            for (idx, entry) in opt.alloc_map.slot_locations.iter().enumerate() {
                assert_eq!(entry.slot, idx);
                if let RegallocSlotLocation::Reg { ref reg } = entry.location {
                    assert!(
                        opt.alloc_map.reg_pool.contains(reg),
                        "{label}: allocated register `{reg}` not in allocatable pool"
                    );
                    if matches!(reg.as_str(), "rbx" | "r12" | "r13" | "r14" | "r15") {
                        assert!(
                            opt.alloc_map.callee_saved_pushed.contains(reg),
                            "{label}: callee-saved register `{reg}` allocated but missing from callee_saved_pushed"
                        );
                    }
                }
            }

            let cli_out = build_regalloc_cli_output(
                &opt,
                base.caller_len,
                base.frame_bytes,
                RegallocCliOutputs {
                    elf_path: None,
                    bin_path: None,
                    alloc_map_path: None,
                    locations_path: None,
                },
            );
            assert_eq!(cli_out.status, "ok");
            assert!(
                cli_out.size_reduction_pct >= 50.0,
                "{label}: expected >= 50% size reduction, got {:.2}%",
                cli_out.size_reduction_pct
            );
            assert!(cli_out.compression_ratio >= 2.0);
            assert_eq!(cli_out.elf_blake3.len(), 64);

            assert_eq!(&opt.elf_bytes[0..4], b"\x7fELF");
            let extracted = noble_pcc::pcc_elf::extract_elf_symbol_text_with_max_bytes(
                &opt.elf_bytes,
                &opt.fn_name,
                noble_pcc::pcc_elf::MAX_PCC_LINKED_TEXT_BYTES,
            )
            .unwrap_or_else(|e| panic!("loader-view ELF extraction failed for {label}: {e}"));
            assert_eq!(extracted.bytes, opt.text_bytes);

            if let Some(ref dir) = dump_dir {
                std::fs::write(dir.join(format!("baseline_{label}.so")), &base.elf_bytes)
                    .expect("write baseline .so");
                std::fs::write(dir.join(format!("regalloc_{label}.so")), &opt.elf_bytes)
                    .expect("write regalloc .so");
                dump_rows.push(serde_json::json!({
                    "kernel": label,
                    "fn_name": opt.fn_name,
                    "ssa_blake3": opt.ssa_blake3,
                    "num_slots": opt.num_slots,
                    "reg_allocated_slots": opt.reg_allocated_slots,
                    "const_folded_slots": opt.const_folded_slots,
                    "fused_cond_slots": opt.fused_cond_slots,
                    "spilled_slots": opt.spilled_slots,
                    "spill_frame_slots": opt.spill_frame_slots,
                    "dead_slots": opt.dead_slots,
                    "saved_callee_regs": opt.saved_callee_regs,
                    "baseline_text_bytes": base.caller_len,
                    "regalloc_text_bytes": opt.text_len,
                    "size_reduction_pct": ((base.caller_len - opt.text_len) as f64 * 100.0) / (base.caller_len as f64),
                    "compression_ratio": (base.caller_len as f64) / (opt.text_len as f64),
                    "baseline_frame_bytes": base.frame_bytes,
                    "regalloc_frame_bytes": opt.frame_bytes,
                    "baseline_text_blake3": base.caller_blake3,
                    "regalloc_text_blake3": opt.text_blake3,
                }));
            }

            total_base_bytes += base.caller_len;
            total_opt_bytes += opt.text_len;
        }

        if let Some(ref dir) = dump_dir {
            let summary = serde_json::json!({
                "total_baseline_text_bytes": total_base_bytes,
                "total_regalloc_text_bytes": total_opt_bytes,
                "aggregate_size_reduction_pct": ((total_base_bytes - total_opt_bytes) as f64 * 100.0) / (total_base_bytes as f64),
                "aggregate_compression_ratio": (total_base_bytes as f64) / (total_opt_bytes as f64),
                "kernels": dump_rows,
            });
            std::fs::write(
                dir.join("regalloc-stats.json"),
                serde_json::to_string_pretty(&summary).expect("serialize stats"),
            )
            .expect("write regalloc-stats.json");
        }

        assert!(
            total_opt_bytes * 2 < total_base_bytes,
            "aggregate regalloc ({total_opt_bytes} B) should be > 2x smaller than baseline ({total_base_bytes} B)"
        );
    }

    #[test]
    fn regalloc_handles_small_zero_spill_leaf_with_zero_callee_saves() {
        let src = r#"
@pre writable_const 0 64
fn tiny_leaf(buf.u8 %buf, %a: i64, %b: i64, %c: i64) -> i64 {
  %c0 = const 0
  %c8 = const 8
  %x = i64.add %a, %b
  buf.store_be.u64 %buf, %c0, %x
  ret %x
}
"#;
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let parsed = parse_store_world_ssa(src, &reg).expect("parse tiny_leaf");
        let base = compile_store_world_ssa_to_linked_elf(src, None).expect("baseline tiny_leaf");
        let opt = compile_store_world_regalloc(&parsed).expect("regalloc tiny_leaf");

        assert_eq!(opt.spilled_slots, 0);
        assert_eq!(opt.frame_bytes, 0);
        assert!(opt.text_len * 2 < base.caller_len);
        assert!(
            opt.saved_callee_regs.is_empty(),
            "expected zero callee-saved pushes for tiny_leaf, got {:?}",
            opt.saved_callee_regs
        );
    }

    #[test]
    fn regalloc_rejects_non_leaf_store_world_program() {
        let src = include_str!("../../../kernels/nssa2/counter_ring_tx.nssa");
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let parsed = parse_store_world_ssa(src, &reg).expect("parse counter_ring_tx");
        let err = compile_store_world_regalloc(&parsed)
            .expect_err("non-leaf program must be rejected");
        assert_eq!(err.code, "E_REGALLOC_NON_LEAF");
    }

    #[test]
    fn regalloc_covers_all_widths_binops_shifts_and_be_load_store() {
        let src = r#"
@pre writable_const 0 64
@pre writable_const 1 64
fn all_ops_test(buf.u8 %in_b, buf.u8 %out_b, %x: i64, %y: i64) -> i64 {
  %c0 = const 0
  %c1 = const 1
  %c2 = const 2
  %c4 = const 4
  %c8 = const 8
  %c16 = const 16
  %c32 = const 32
  %c40 = const 40
  %v8 = buf.load.u8 %in_b, %c0
  %v16 = buf.load_be.u16 %in_b, %c2
  %v32 = buf.load_be.u32 %in_b, %c4
  %v64 = buf.load_be.u64 %in_b, %c8
  %s0 = i64.add %v8, %v16
  %s1 = i64.sub %v32, %s0
  %s2 = i64.mul %s1, %x
  %s3 = i64.and %s2, %y
  %s4 = i64.or %s3, %v64
  %s5 = i64.xor %s4, %x
  %s6 = i64.shl %s5, %c2
  %s7 = i64.shr %s6, %y
  %e0 = i64.eq %s7, %x
  %e1 = i64.ne %s7, %y
  %e2 = i64.ult %x, %y
  %e3 = i64.ule %x, %y
  %e4 = i64.slt %x, %y
  %e5 = i64.sle %x, %y
  %t0 = i64.add %e0, %e1
  %t1 = i64.add %e2, %e3
  %t2 = i64.add %e4, %e5
  %t3 = i64.add %t0, %t1
  %t4 = i64.add %t3, %t2
  buf.store.u8 %out_b, %c0, %v8
  buf.store_be.u16 %out_b, %c2, %v16
  buf.store_be.u32 %out_b, %c4, %v32
  buf.store_be.u64 %out_b, %c8, %s7
  buf.store.u16 %out_b, %c16, %v16
  buf.store.u32 %out_b, %c32, %v32
  buf.store.u64 %out_b, %c40, %t4
  let mut %acc = copy %t4
  for %i in 0..%c4 {
    %acc = i64.add %acc, %i
  }
  ret %acc
}
"#;
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let parsed = parse_store_world_ssa(src, &reg).expect("parse all_ops_test");
        let base = compile_store_world_ssa_to_linked_elf(src, None).expect("baseline all_ops_test");
        let opt = compile_store_world_regalloc(&parsed).expect("regalloc all_ops_test");
        assert!(opt.text_len * 2 < base.caller_len);
        let extracted = noble_pcc::pcc_elf::extract_elf_symbol_text_with_max_bytes(
            &opt.elf_bytes,
            "all_ops_test",
            noble_pcc::pcc_elf::MAX_PCC_LINKED_TEXT_BYTES,
        )
        .expect("extract all_ops_test");
        assert_eq!(extracted.bytes, opt.text_bytes);
    }

    fn make_test_sw_record(
        parsed: &StoreWorldSsaProgram,
        art: &CompiledStoreWorldArtifact,
        depth: usize,
        deps: Vec<String>,
    ) -> noble_ssa::nssa_store_world_ir::StoreWorldCalleeRecord {
        use noble_ssa::nssa_store_world_ir::{
            CodeBodySubrange, StoreWorldCalleeOrigin, StoreWorldCalleeRecord,
        };
        use noble_ssa::pcc_ssa::bytes_to_hex;

        let callee_target_offsets: Vec<(usize, usize)> = art
            .witness
            .callees
            .iter()
            .map(|c| (c.callee_idx, c.target_offset))
            .collect();
        let mut body_subranges = vec![CodeBodySubrange {
            start_offset: 0,
            end_offset: art.caller_len as u64,
        }];
        for c in &art.witness.callees {
            body_subranges.push(CodeBodySubrange {
                start_offset: c.target_offset as u64,
                end_offset: (c.target_offset + c.byte_len) as u64,
            });
        }
        StoreWorldCalleeRecord {
            origin: StoreWorldCalleeOrigin::CertifiedStoreWorld {
                depth,
                lean_module: format!("TestSw_{}", parsed.fn_name()),
                lean_callee_fn: format!("test_sw_{}", parsed.fn_name()),
                lean_contract_theorem: format!("test_sw_{}_contract", parsed.fn_name()),
                lean_frame_theorem: format!("test_sw_{}_frame", parsed.fn_name()),
                lean_resource_theorem: format!("test_sw_{}_res", parsed.fn_name()),
                olean_dir: None,
                olean_blake3: None,
                callee_target_offsets,
                parsed_prog: Box::new(parsed.clone()),
            },
            program: format!("ssa:{}", parsed.fn_name()),
            canonical_name: parsed.fn_name().to_string(),
            depth,
            arity: parsed.arity(),
            frame_bytes: art.frame_bytes,
            static_stack_bytes: art.static_stack_bound_bytes,
            isa_required: parsed.derived_isa_required(),
            ssa_blake3: Blake3Hex::parse(parsed.ssa_blake3()).expect("valid ssa_blake3"),
            stmt_blake3: blake3::hash(
                format!("test-sw-stmt:{}:{}", parsed.ssa_blake3(), art.raw_linked_text_blake3)
                    .as_bytes(),
            )
            .to_hex()
            .to_string(),
            raw_text_blake3: Blake3Hex::parse(&art.raw_linked_text_blake3)
                .expect("valid raw_text_blake3"),
            text_blake3: Blake3Hex::parse(&art.linked_text_blake3).expect("valid text_blake3"),
            text_bytes: art.linked_text_bytes.clone(),
            text_hex: bytes_to_hex(&art.linked_text_bytes),
            body_subranges,
            entry_pre: parsed.entry_pre().clone(),
            independent_kernel_verified: false,
            trust_model: "untrusted-test-link-fixture".to_string(),
            export_blake3: None,
            semantics_closure_blake3: "aa".repeat(32),
            dependency_sw_hashes: deps,
        }
    }

    fn test_portable_contract(
        prog: &StoreWorldSsaProgram,
        param_kinds: Vec<noble_ssa::os_roles::ParamContractKind>,
    ) -> noble_ssa::os_roles::PortableSwContract {
        use noble_ssa::os_roles::{PermitProductionSpec, PortableSwContract};
        PortableSwContract {
            spec_id: Blake3Hex::parse(&blake3::hash(prog.fn_name().as_bytes()).to_hex())
                .expect("valid spec_id"),
            contract_name: format!("test_contract_{}", prog.fn_name()),
            arity: prog.arity(),
            param_kinds,
            entry_pre: prog.entry_pre().clone(),
            produces_permit: PermitProductionSpec::None,
            consumes_permit: None,
        }
    }

    fn test_empty_effects() -> noble_ssa::os_roles::OwnedEffectSet {
        noble_ssa::os_roles::OwnedEffectSet {
            owned_regions: Vec::new(),
            allows_mmio_volatile: false,
            exported_permits: Vec::new(),
            consumed_permits: Vec::new(),
            required_authorities: Vec::new(),
        }
    }

    #[test]
    fn regalloc_linked_nested_kv_and_diamond_codegen_and_export() {
        use crate::store_world_emit::compile_store_world_ssa_with_sw_store;
        use noble_ssa::nssa_store_world_ir::parse_store_world_ssa_with_exact_imports;
        use noble_ssa::os_roles::{ExactImportCatalog, ParamContractKind};

        let reg = CalleeRegistry::with_builtin_proved_kernels();

        // Layer 1: `kv_slot_commit` (exact production kernel from `kernels/nssa2/kv_slot_commit.nssa`)
        let slot_commit_src = include_str!("../../../kernels/nssa2/kv_slot_commit.nssa");
        let slot_commit_parsed =
            parse_store_world_ssa(slot_commit_src, &reg).expect("parse kv_slot_commit");
        let slot_commit_regalloc =
            compile_store_world_regalloc(&slot_commit_parsed).expect("regalloc kv_slot_commit");
        let slot_commit_stack = compile_store_world_ssa_to_linked_elf(slot_commit_src, None)
            .expect("stack kv_slot_commit");

        assert!(slot_commit_regalloc.text_len < slot_commit_stack.caller_len);

        // Register Layer 1 in ExactImportCatalog (portable v2 SwImportId — zero fake proof records!)
        let mut catalog = ExactImportCatalog::new();
        let slot_commit_import_id = catalog
            .register(
                "kv_slot_commit",
                &slot_commit_parsed,
                test_portable_contract(
                    &slot_commit_parsed,
                    vec![
                        ParamContractKind::WritableBuffer { byte_len: 64 },
                        ParamContractKind::Scalar,
                        ParamContractKind::Scalar,
                        ParamContractKind::Scalar,
                    ],
                ),
                test_empty_effects(),
            )
            .expect("register kv_slot_commit in ExactImportCatalog");
        let slot_commit_imp_hex = slot_commit_import_id.to_blake3_hex();

        // Layer 2: `kv_batch_apply` (calls `kv_slot_commit` TWICE — shared-child + live `%slot`, `%delta`)
        let batch_apply_v2_src = format!(
            r#"
@pre writable_const 0 64
@pre readable_const 1 16
fn kv_batch_apply(buf.u8 %slot, buf.u8 %wire) -> i64 {{
  %c0 = const 0
  %c1 = const 1
  %c8 = const 8
  %val = buf.load_be.u64 %wire, %c0
  %delta = buf.load_be.u64 %wire, %c8
  %v1 = call_sw @kv_slot_commit#{slot_commit_imp_hex}(%slot, %c1, %val, %delta)
  %v2 = call_sw @kv_slot_commit#{slot_commit_imp_hex}(%slot, %c1, %v1, %delta)
  ret %v2
}}
"#
        );
        let batch_apply_parsed =
            parse_store_world_ssa_with_exact_imports(&batch_apply_v2_src, &reg, &catalog)
                .expect("parse kv_batch_apply v2");

        // Compile Layer 2 with REGALLOC child AND with STACK-ABI child (mixed-ABI composition!).
        let l1_reg_input = RegallocCalleeInput::from_regalloc_leaf(
            0,
            slot_commit_imp_hex.as_str(),
            4,
            &slot_commit_regalloc,
        );
        let l1_stack_input = RegallocCalleeInput::from_stack_store_world(
            0,
            slot_commit_imp_hex.as_str(),
            4,
            &slot_commit_stack,
        );
        let batch_apply_reg_on_reg = compile_store_world_regalloc_linked(
            &batch_apply_parsed,
            std::slice::from_ref(&l1_reg_input),
        )
        .expect("compile kv_batch_apply (regalloc -> regalloc)");
        let batch_apply_reg_on_stack =
            compile_store_world_regalloc_linked(&batch_apply_parsed, &[l1_stack_input])
                .expect("compile kv_batch_apply (regalloc -> stack)");

        assert_eq!(batch_apply_reg_on_reg.call_site_count, 2);
        assert!(batch_apply_reg_on_reg.pre_call_rsp_16_aligned);
        assert_eq!(batch_apply_reg_on_reg.caller_stack_bytes % 16, 8);
        assert_eq!(
            batch_apply_reg_on_reg.static_stack_bound_bytes,
            batch_apply_reg_on_reg.caller_stack_bytes + 8 + slot_commit_regalloc.static_stack_bound_bytes
        );
        assert_eq!(batch_apply_reg_on_reg.callees.len(), 1);
        assert_eq!(
            batch_apply_reg_on_reg.call_sites[0].target_vaddr,
            batch_apply_reg_on_reg.call_sites[1].target_vaddr,
            "both calls to kv_slot_commit must share the single placed entry"
        );
        // Verify live-across-call homes at call site 0 contain NO caller-saved regs (`r8..r11`)!
        assert!(
            !batch_apply_reg_on_reg.call_sites[0]
                .live_across_homes
                .is_empty(),
            "call 0 in kv_batch_apply must preserve live %slot and %delta across the call"
        );
        for entry in &batch_apply_reg_on_reg.call_sites[0].live_across_homes {
            if let RegallocSlotLocation::Reg { ref reg } = entry.location {
                assert!(
                    matches!(reg.as_str(), "rbx" | "r12" | "r13" | "r14" | "r15"),
                    "live-across slot {} illegally in caller-saved reg `{reg}`",
                    entry.slot
                );
            }
        }
        assert!(batch_apply_reg_on_stack.pre_call_rsp_16_aligned);
        assert_eq!(
            batch_apply_reg_on_stack.callees[0].abi_kind,
            RegallocCalleeAbiKind::StackStoreWorld
        );

        // Register Layer 2 in ExactImportCatalog and compile Layer 3 (`kv_batch_outer`)!
        let batch_apply_import_id = catalog
            .register(
                "kv_batch_apply",
                &batch_apply_parsed,
                test_portable_contract(
                    &batch_apply_parsed,
                    vec![
                        ParamContractKind::WritableBuffer { byte_len: 64 },
                        ParamContractKind::ReadableBuffer { byte_len: 16 },
                    ],
                ),
                test_empty_effects(),
            )
            .expect("register kv_batch_apply in ExactImportCatalog");
        let batch_apply_imp_hex = batch_apply_import_id.to_blake3_hex();

        let batch_outer_v2_src = format!(
            r#"
@pre writable_const 0 64
@pre readable_const 1 16
fn kv_batch_outer(buf.u8 %slot, buf.u8 %wire) -> i64 {{
  %c1 = const 1
  %v = call_sw @kv_batch_apply#{batch_apply_imp_hex}(%slot, %wire)
  %out = i64.add %v, %c1
  ret %out
}}
"#
        );
        let batch_outer_parsed =
            parse_store_world_ssa_with_exact_imports(&batch_outer_v2_src, &reg, &catalog)
                .expect("parse kv_batch_outer v2");

        // Canonical stack-ABI reference chain (Layer 1 -> Layer 2 -> Layer 3) for differential parity!
        let mut canon_store = StoreWorldCalleeStore::new();
        canon_store
            .register_record(make_test_sw_record(
                &slot_commit_parsed,
                &slot_commit_stack,
                1,
                Vec::new(),
            ))
            .expect("register canon Layer-1");
        let batch_apply_v1_src = format!(
            r#"
@pre writable_const 0 64
@pre readable_const 1 16
fn kv_batch_apply(buf.u8 %slot, buf.u8 %wire) -> i64 {{
  %c0 = const 0
  %c1 = const 1
  %c8 = const 8
  %val = buf.load_be.u64 %wire, %c0
  %delta = buf.load_be.u64 %wire, %c8
  %v1 = call_sw @kv_slot_commit#{}(%slot, %c1, %val, %delta)
  %v2 = call_sw @kv_slot_commit#{}(%slot, %c1, %v1, %delta)
  ret %v2
}}
"#,
            slot_commit_stack.raw_linked_text_blake3, slot_commit_stack.raw_linked_text_blake3
        );
        let batch_apply_canon =
            compile_store_world_ssa_with_sw_store(&batch_apply_v1_src, None, Some(&canon_store))
                .expect("compile canon kv_batch_apply");
        let batch_apply_v1_parsed = noble_ssa::nssa_store_world_ir::parse_store_world_ssa_with_sw_store(
            &batch_apply_v1_src,
            &reg,
            Some(&canon_store),
        )
        .expect("parse canon kv_batch_apply");
        canon_store
            .register_record(make_test_sw_record(
                &batch_apply_v1_parsed,
                &batch_apply_canon,
                2,
                vec![slot_commit_stack.raw_linked_text_blake3.clone()],
            ))
            .expect("register canon Layer-2");
        let batch_outer_v1_src = format!(
            r#"
@pre writable_const 0 64
@pre readable_const 1 16
fn kv_batch_outer(buf.u8 %slot, buf.u8 %wire) -> i64 {{
  %c1 = const 1
  %v = call_sw @kv_batch_apply#{}(%slot, %wire)
  %out = i64.add %v, %c1
  ret %out
}}
"#,
            batch_apply_canon.raw_linked_text_blake3
        );
        let batch_outer_canon =
            compile_store_world_ssa_with_sw_store(&batch_outer_v1_src, None, Some(&canon_store))
                .expect("compile canon kv_batch_outer");

        // Depth-3 regalloc -> regalloc -> regalloc AND depth-3 mixed (regalloc -> stack -> stack)
        let l2_reg_input = RegallocCalleeInput::from_regalloc_linked(
            0,
            batch_apply_imp_hex.as_str(),
            2,
            &batch_apply_reg_on_reg,
        );
        let l2_stack_input = RegallocCalleeInput::from_stack_store_world(
            0,
            batch_apply_imp_hex.as_str(),
            2,
            &batch_apply_canon,
        );
        let batch_outer_all_reg =
            compile_store_world_regalloc_linked(&batch_outer_parsed, &[l2_reg_input])
                .expect("compile depth-3 all-regalloc kv_batch_outer");
        let batch_outer_mixed =
            compile_store_world_regalloc_linked(&batch_outer_parsed, &[l2_stack_input])
                .expect("compile depth-3 mixed kv_batch_outer");

        assert!(batch_outer_all_reg.pre_call_rsp_16_aligned);
        assert!(batch_outer_mixed.pre_call_rsp_16_aligned);
        assert!(batch_outer_all_reg.linked_text_len < batch_outer_canon.linked_text_len);
        let extracted_outer = noble_pcc::pcc_elf::extract_elf_symbol_text_with_max_bytes(
            &batch_outer_all_reg.elf_bytes,
            "kv_batch_outer",
            noble_pcc::pcc_elf::MAX_PCC_LINKED_TEXT_BYTES,
        )
        .expect("extract depth-3 all-regalloc ELF");
        assert_eq!(extracted_outer.bytes, batch_outer_all_reg.linked_text_bytes);

        // Shared-child diamond + branch + loop backedge + dst/arg aliasing (`%acc = call_sw(..., %acc, ...)`)
        let diamond_template = |callee_sel: &str| {
            format!(
                r#"
@pre writable_const 0 64
@pre readable_const 1 16
@pre arg_bounds 2 0 1
@pre arg_bounds 3 0 8
fn kv_diamond_caller(buf.u8 %slot, buf.u8 %wire, %mode: i64, %iters: i64) -> i64 {{
  %c0 = const 0
  %c1 = const 1
  %c8 = const 8
  %val = buf.load_be.u64 %wire, %c0
  %delta = buf.load_be.u64 %wire, %c8
  let mut %acc = const 0
  if %mode {{
    %acc = call_sw @kv_slot_commit#{callee_sel}(%slot, %c1, %val, %delta)
  }} else {{
    %acc = call_sw @kv_slot_commit#{callee_sel}(%slot, %c0, %val, %delta)
  }}
  for %i in 0..%iters {{
    %step = i64.add %delta, %i
    %acc = call_sw @kv_slot_commit#{callee_sel}(%slot, %c1, %acc, %step)
  }}
  %final = call_sw @kv_slot_commit#{callee_sel}(%slot, %c1, %acc, %delta)
  ret %final
}}
"#
            )
        };
        let diamond_v2_src = diamond_template(slot_commit_imp_hex.as_str());
        let diamond_parsed =
            parse_store_world_ssa_with_exact_imports(&diamond_v2_src, &reg, &catalog)
                .expect("parse kv_diamond_caller v2");
        let diamond_regalloc =
            compile_store_world_regalloc_linked(&diamond_parsed, &[l1_reg_input])
                .expect("compile regalloc kv_diamond_caller");
        let diamond_v1_src = diamond_template(&slot_commit_stack.raw_linked_text_blake3);
        let diamond_canon =
            compile_store_world_ssa_with_sw_store(&diamond_v1_src, None, Some(&canon_store))
                .expect("compile canon kv_diamond_caller");

        assert_eq!(diamond_regalloc.call_site_count, 4);
        assert_eq!(diamond_regalloc.callees.len(), 1);
        assert!(diamond_regalloc.pre_call_rsp_16_aligned);
        assert!(diamond_regalloc.linked_text_len < diamond_canon.linked_text_len);
        // Every call site inside the diamond (branch + loop + post-loop) targets the SAME shared child!
        let shared_vaddr = diamond_regalloc.callees[0].target_vaddr;
        for cs in &diamond_regalloc.call_sites {
            assert_eq!(cs.target_vaddr, shared_vaddr);
            for entry in &cs.live_across_homes {
                if let RegallocSlotLocation::Reg { ref reg } = entry.location {
                    assert!(
                        matches!(reg.as_str(), "rbx" | "r12" | "r13" | "r14" | "r15"),
                        "diamond live-across slot {} illegally in caller-saved `{reg}`",
                        entry.slot
                    );
                }
            }
        }

        // Optional binary/metadata export for `milestone-nx-w2-regalloc-calls.mjs` live Zen 5 parity!
        if let Some(out_dir) =
            std::env::var_os("NOBLE_NX_W2_REGALLOC_LINKED_OUT_DIR").map(std::path::PathBuf::from)
        {
            std::fs::create_dir_all(&out_dir).expect("create export dir");
            std::fs::write(
                out_dir.join("kv_batch_outer_canon.bin"),
                &batch_outer_canon.linked_text_bytes,
            )
            .expect("write kv_batch_outer_canon.bin");
            std::fs::write(
                out_dir.join("kv_batch_outer_regalloc.bin"),
                &batch_outer_all_reg.linked_text_bytes,
            )
            .expect("write kv_batch_outer_regalloc.bin");
            std::fs::write(
                out_dir.join("kv_batch_outer_mixed.bin"),
                &batch_outer_mixed.linked_text_bytes,
            )
            .expect("write kv_batch_outer_mixed.bin");
            std::fs::write(
                out_dir.join("kv_diamond_canon.bin"),
                &diamond_canon.linked_text_bytes,
            )
            .expect("write kv_diamond_canon.bin");
            std::fs::write(
                out_dir.join("kv_diamond_regalloc.bin"),
                &diamond_regalloc.linked_text_bytes,
            )
            .expect("write kv_diamond_regalloc.bin");
            let meta = serde_json::json!({
                "kv_batch_outer_canon_bytes": batch_outer_canon.linked_text_len,
                "kv_batch_outer_regalloc_bytes": batch_outer_all_reg.linked_text_len,
                "kv_batch_outer_regalloc_caller_bytes": batch_outer_all_reg.caller_len,
                "kv_batch_outer_regalloc_stack_bound": batch_outer_all_reg.static_stack_bound_bytes,
                "kv_batch_outer_mixed_bytes": batch_outer_mixed.linked_text_len,
                "kv_batch_outer_mixed_stack_bound": batch_outer_mixed.static_stack_bound_bytes,
                "kv_batch_apply_regalloc_bytes": batch_apply_reg_on_reg.linked_text_len,
                "kv_batch_apply_regalloc_caller_bytes": batch_apply_reg_on_reg.caller_len,
                "kv_batch_apply_regalloc_stack_bound": batch_apply_reg_on_reg.static_stack_bound_bytes,
                "kv_slot_commit_canon_bytes": slot_commit_stack.caller_len,
                "kv_slot_commit_regalloc_bytes": slot_commit_regalloc.text_len,
                "kv_diamond_canon_bytes": diamond_canon.linked_text_len,
                "kv_diamond_regalloc_bytes": diamond_regalloc.linked_text_len,
                "kv_diamond_regalloc_caller_bytes": diamond_regalloc.caller_len,
                "kv_diamond_regalloc_stack_bound": diamond_regalloc.static_stack_bound_bytes,
                "kv_diamond_call_sites": diamond_regalloc.call_site_count,
                "kv_diamond_spilled_slots": diamond_regalloc.spilled_slots,
            });
            std::fs::write(
                out_dir.join("manifest.json"),
                serde_json::to_string_pretty(&meta).expect("serialize manifest"),
            )
            .expect("write manifest.json");
        }
    }

    #[test]
    fn regalloc_linked_rejects_missing_callee_bad_alignment_and_unsupported_effect() {
        use noble_ssa::nssa_store_world_ir::parse_store_world_ssa_with_exact_imports;
        use noble_ssa::os_roles::{ExactImportCatalog, ParamContractKind};

        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let slot_commit_src = include_str!("../../../kernels/nssa2/kv_slot_commit.nssa");
        let slot_commit_parsed =
            parse_store_world_ssa(slot_commit_src, &reg).expect("parse kv_slot_commit");
        let slot_commit_regalloc =
            compile_store_world_regalloc(&slot_commit_parsed).expect("regalloc kv_slot_commit");

        let mut catalog = ExactImportCatalog::new();
        let imp_id = catalog
            .register(
                "kv_slot_commit",
                &slot_commit_parsed,
                test_portable_contract(
                    &slot_commit_parsed,
                    vec![
                        ParamContractKind::WritableBuffer { byte_len: 64 },
                        ParamContractKind::Scalar,
                        ParamContractKind::Scalar,
                        ParamContractKind::Scalar,
                    ],
                ),
                test_empty_effects(),
            )
            .expect("register kv_slot_commit");
        let imp_hex = imp_id.to_blake3_hex();

        let caller_src = format!(
            r#"
@pre writable_const 0 64
@pre readable_const 1 16
fn small_caller(buf.u8 %slot, buf.u8 %wire) -> i64 {{
  %c0 = const 0
  %c1 = const 1
  %c8 = const 8
  %val = buf.load_be.u64 %wire, %c0
  %delta = buf.load_be.u64 %wire, %c8
  %v = call_sw @kv_slot_commit#{imp_hex}(%slot, %c1, %val, %delta)
  ret %v
}}
"#
        );
        let caller_parsed =
            parse_store_world_ssa_with_exact_imports(&caller_src, &reg, &catalog)
                .expect("parse small_caller");

        // 1. Missing callee must fail closed with E_REGALLOC_UNKNOWN_CALLEE
        let err_missing = compile_store_world_regalloc_linked(&caller_parsed, &[])
            .expect_err("missing callee must be rejected");
        assert_eq!(err_missing.code, "E_REGALLOC_UNKNOWN_CALLEE");

        // 2. Hash mismatch must fail closed with E_REGALLOC_CALLEE_HASH_MISMATCH
        let mut wrong_hash =
            RegallocCalleeInput::from_regalloc_leaf(0, "11".repeat(32), 4, &slot_commit_regalloc);
        let err_hash = compile_store_world_regalloc_linked(
            &caller_parsed,
            std::slice::from_ref(&wrong_hash),
        )
        .expect_err("callee hash mismatch must be rejected");
        assert_eq!(err_hash.code, "E_REGALLOC_CALLEE_HASH_MISMATCH");

        // 3. Arity mismatch must fail closed with E_REGALLOC_ARITY_MISMATCH
        wrong_hash.callee_hash = imp_hex.as_str().to_string();
        wrong_hash.arity = 2;
        let err_arity = compile_store_world_regalloc_linked(&caller_parsed, &[wrong_hash])
            .expect_err("callee arity mismatch must be rejected");
        assert_eq!(err_arity.code, "E_REGALLOC_ARITY_MISMATCH");

        // 4. Bad pre-call RSP alignment must fail closed with E_REGALLOC_STACK_ALIGNMENT
        assert_eq!(
            verify_pre_call_rsp_alignment(0, 0, true)
                .expect_err("0 saved + 0 frame misaligned for call")
                .code,
            "E_REGALLOC_STACK_ALIGNMENT"
        );
        assert_eq!(
            verify_pre_call_rsp_alignment(1, 16, true)
                .expect_err("1 saved + rbp + 16 = 32 misaligned for call")
                .code,
            "E_REGALLOC_STACK_ALIGNMENT"
        );
        assert_eq!(
            verify_pre_call_rsp_alignment(1, 24, true).expect("1 saved + rbp + 24 = 40 aligned"),
            40
        );

        // 5. Unsupported volatile MMIO effect must fail closed with E_REGALLOC_UNSUPPORTED_EFFECT
        let volatile_src = r#"
@pre writable_const 0 64
fn bad_volatile(buf.u8 %mmio) -> i64 {
  %c0 = const 0
  %v = buf.load.volatile.u64 %mmio, %c0
  buf.store.volatile.u64 %mmio, %c0, %v
  ret %v
}
"#;
        let volatile_parsed = parse_store_world_ssa(volatile_src, &reg).expect("parse volatile");
        let err_vol = compile_store_world_regalloc_linked(&volatile_parsed, &[])
            .expect_err("volatile MMIO effect must be rejected fail-closed");
        assert_eq!(err_vol.code, "E_REGALLOC_UNSUPPORTED_EFFECT");

        // 6. Stack overflow must fail closed with E_REGALLOC_STACK_OVERFLOW
        let mut huge_stack = RegallocCalleeInput::from_regalloc_leaf(
            0,
            imp_hex.as_str(),
            4,
            &slot_commit_regalloc,
        );
        huge_stack.static_stack_bytes = MAX_SW_STATIC_STACK_BYTES;
        let err_stk = compile_store_world_regalloc_linked(&caller_parsed, &[huge_stack])
            .expect_err("stack bound exceeding MAX_SW_STATIC_STACK_BYTES must fail closed");
        assert_eq!(err_stk.code, "E_REGALLOC_STACK_OVERFLOW");
    }

    #[derive(Default, Debug)]
    struct CanonicalDecodeStats {
        inst_count: usize,
        spill_disp8_le120: usize,
        spill_neg128: usize,
        spill_disp32: usize,
        sub_rsp_imm8: usize,
        sub_rsp_imm32: usize,
        add_rsp_imm8: usize,
        add_rsp_imm32: usize,
        call_rel32: usize,
        jmp_e9: usize,
        jcc_0f84: usize,
        jcc_0f83: usize,
        call_targets: Vec<(usize, usize)>,
    }

    /// Strict independent x86-64 decoder implementing the EXACT canonical linked instruction grammar
    /// of `X86_64RegAllocLinkedSem.lean` (`decodeLinkedPrefix` + canonical ALU/spill/frame subset).
    /// Fails closed on ANY non-canonical instruction (such as `movImm32S`, `FusedCond` jcc,
    /// `cmpStackImm`, redundant `disp32` for `<= 128`, or misaligned spills).
    fn decode_canonical_linked_caller_stream(
        caller_bytes: &[u8],
    ) -> Result<CanonicalDecodeStats, String> {
        let mut pc = 0usize;
        let mut stats = CanonicalDecodeStats::default();
        while pc < caller_bytes.len() {
            let rem = &caller_bytes[pc..];
            let b0 = rem[0];
            let step = if (0x50..=0x5f).contains(&b0) {
                // push/pop low GPR
                1
            } else if b0 == 0xc3 {
                // ret
                1
            } else if b0 == 0xe8 {
                if rem.len() < 5 {
                    return Err(format!("pc={pc}: truncated call rel32"));
                }
                let rel = i32::from_le_bytes([rem[1], rem[2], rem[3], rem[4]]);
                let tgt = (pc as i64) + 5 + (rel as i64);
                if tgt < 0 {
                    return Err(format!("pc={pc}: negative call target {tgt}"));
                }
                stats.call_rel32 += 1;
                stats.call_targets.push((pc, tgt as usize));
                5
            } else if b0 == 0xe9 {
                if rem.len() < 5 {
                    return Err(format!("pc={pc}: truncated jmp rel32"));
                }
                stats.jmp_e9 += 1;
                5
            } else if (0xb8..=0xbf).contains(&b0) {
                // movImm32Z low GPR
                if rem.len() < 5 {
                    return Err(format!("pc={pc}: truncated movImm32Z"));
                }
                5
            } else if b0 == 0x31 {
                // xorSelf32 low GPR
                if rem.len() < 2 || (rem[1] >> 6) != 3 {
                    return Err(format!("pc={pc}: invalid 0x31 xorSelf32"));
                }
                2
            } else if b0 == 0x0f {
                if rem.len() < 2 {
                    return Err(format!("pc={pc}: truncated 0x0f opcode"));
                }
                match rem[1] {
                    0x84 => {
                        if rem.len() < 6 {
                            return Err(format!("pc={pc}: truncated je rel32"));
                        }
                        stats.jcc_0f84 += 1;
                        6
                    }
                    0x83 => {
                        if rem.len() < 6 {
                            return Err(format!("pc={pc}: truncated jae rel32"));
                        }
                        stats.jcc_0f83 += 1;
                        6
                    }
                    0x92 | 0x94 | 0x95 | 0x96 | 0x9c | 0x9e => {
                        if rem.len() < 3 || rem[2] != 0xc0 {
                            return Err(format!("pc={pc}: invalid setcc al"));
                        }
                        3
                    }
                    0xb6 => {
                        if rem.len() < 3 || (rem[2] & 0xc7) != 0xc0 {
                            return Err(format!("pc={pc}: invalid movzxAl"));
                        }
                        3
                    }
                    0xc8..=0xcf => {
                        // bswap32Reg low GPR
                        2
                    }
                    other => {
                        return Err(format!(
                            "pc={pc}: forbidden/non-canonical 0x0f 0x{other:02x} (FusedCond or unknown)"
                        ));
                    }
                }
            } else if b0 == 0x66 {
                if rem.len() >= 4 && rem[1] == 0xc1 && (rem[2] & 0xf8) == 0xc0 && rem[3] == 0x08 {
                    // bswap16Reg low GPR
                    4
                } else if rem.len() >= 5
                    && rem[1] == 0x41
                    && rem[2] == 0xc1
                    && (rem[3] & 0xf8) == 0xc0
                    && rem[4] == 0x08
                {
                    // bswap16Reg ext GPR
                    5
                } else if rem.len() >= 5
                    && (0x40..=0x47).contains(&rem[1])
                    && rem[2] == 0x89
                    && (rem[3] & 0xc7) == 0x04
                {
                    // storeMemSub .u16 [base + idx]
                    5
                } else {
                    return Err(format!("pc={pc}: invalid 0x66 prefixed instruction"));
                }
            } else if (0x40..=0x47).contains(&b0) {
                if rem.len() < 2 {
                    return Err(format!("pc={pc}: truncated REX.W=0 instruction"));
                }
                if b0 == 0x41 && (0x50..=0x5f).contains(&rem[1]) {
                    // push/pop ext GPR
                    2
                } else if b0 == 0x41 && (0xb8..=0xbf).contains(&rem[1]) {
                    if rem.len() < 6 {
                        return Err(format!("pc={pc}: truncated ext movImm32Z"));
                    }
                    6
                } else if b0 == 0x45 && rem[1] == 0x31 {
                    if rem.len() < 3 || (rem[2] >> 6) != 3 {
                        return Err(format!("pc={pc}: invalid ext xorSelf32"));
                    }
                    3
                } else if b0 == 0x41 && rem.len() >= 3 && rem[1] == 0x0f && (0xc8..=0xcf).contains(&rem[2]) {
                    // bswap32Reg ext GPR
                    3
                } else if rem[1] == 0x0f && rem.len() >= 5 && (rem[2] == 0xb6 || rem[2] == 0xb7) {
                    // loadMemSub .u8/.u16
                    if (rem[3] & 0xc7) != 0x04 {
                        return Err(format!("pc={pc}: invalid loadMemSub u8/u16 modrm"));
                    }
                    5
                } else if (rem[1] == 0x8b || rem[1] == 0x88 || rem[1] == 0x89) && rem.len() >= 4 {
                    // loadMemSub .u32 / storeMemSub .u8/.u32
                    if (rem[2] & 0xc7) != 0x04 {
                        return Err(format!("pc={pc}: invalid load/storeMemSub modrm"));
                    }
                    4
                } else {
                    return Err(format!(
                        "pc={pc}: unrecognized REX.W=0 0x{b0:02x} 0x{:02x}",
                        rem[1]
                    ));
                }
            } else if (0x48..=0x4f).contains(&b0) {
                if rem.len() < 2 {
                    return Err(format!("pc={pc}: truncated REX.W=1 instruction"));
                }
                let op = rem[1];
                match op {
                    0xb8..=0xbf => {
                        if rem.len() < 10 {
                            return Err(format!("pc={pc}: truncated movImm64"));
                        }
                        10
                    }
                    0x01 | 0x09 | 0x21 | 0x29 | 0x31 | 0x39 | 0x85 => {
                        if rem.len() < 3 || (rem[2] >> 6) != 3 {
                            return Err(format!("pc={pc}: invalid ALU/CMP/TEST RR"));
                        }
                        3
                    }
                    0xd3 | 0xff => {
                        if rem.len() < 3 || (rem[2] >> 6) != 3 {
                            return Err(format!("pc={pc}: invalid shiftCl/incReg"));
                        }
                        3
                    }
                    0x83 => {
                        if rem.len() < 4 {
                            return Err(format!("pc={pc}: truncated aluRI8"));
                        }
                        if b0 == 0x48 && rem[2] == 0xec {
                            if rem[3] > 127 || rem[3] == 0 || !rem[3].is_multiple_of(8) {
                                return Err(format!("pc={pc}: invalid sub rsp, imm8 0x{:02x}", rem[3]));
                            }
                            stats.sub_rsp_imm8 += 1;
                        } else if b0 == 0x48 && rem[2] == 0xc4 {
                            if rem[3] > 127 || rem[3] == 0 || !rem[3].is_multiple_of(8) {
                                return Err(format!("pc={pc}: invalid add rsp, imm8 0x{:02x}", rem[3]));
                            }
                            stats.add_rsp_imm8 += 1;
                        } else {
                            return Err(format!("pc={pc}: non-canonical REX.W 0x83 modrm=0x{:02x}", rem[2]));
                        }
                        4
                    }
                    0x81 => {
                        if rem.len() < 7 {
                            return Err(format!("pc={pc}: truncated aluRI32"));
                        }
                        let imm32 = u32::from_le_bytes([rem[3], rem[4], rem[5], rem[6]]);
                        if b0 == 0x48 && rem[2] == 0xec {
                            if !(128..=32768).contains(&imm32) || !imm32.is_multiple_of(8) {
                                return Err(format!("pc={pc}: invalid sub rsp, imm32 {imm32}"));
                            }
                            stats.sub_rsp_imm32 += 1;
                        } else if b0 == 0x48 && rem[2] == 0xc4 {
                            if !(128..=32768).contains(&imm32) || !imm32.is_multiple_of(8) {
                                return Err(format!("pc={pc}: invalid add rsp, imm32 {imm32}"));
                            }
                            stats.add_rsp_imm32 += 1;
                        } else {
                            return Err(format!("pc={pc}: non-canonical REX.W 0x81 modrm=0x{:02x}", rem[2]));
                        }
                        7
                    }
                    0x0f => {
                        if rem.len() < 3 {
                            return Err(format!("pc={pc}: truncated REX.W 0x0f"));
                        }
                        if rem[2] == 0xaf && rem.len() >= 4 && (rem[3] >> 6) == 3 {
                            // imulRR
                            4
                        } else if (0xc8..=0xcf).contains(&rem[2]) {
                            // bswap64Reg
                            3
                        } else {
                            return Err(format!("pc={pc}: unknown REX.W 0x0f 0x{:02x}", rem[2]));
                        }
                    }
                    0x89 | 0x8b => {
                        if rem.len() < 3 {
                            return Err(format!("pc={pc}: truncated 0x{op:02x}"));
                        }
                        let modrm = rem[2];
                        let mod_bits = modrm >> 6;
                        let rm = modrm & 7;
                        if op == 0x89 && mod_bits == 3 {
                            // movRR
                            3
                        } else if mod_bits == 1 && rm == 5 && (b0 == 0x48 || b0 == 0x4c) {
                            if rem.len() < 4 {
                                return Err(format!("pc={pc}: truncated disp8 spill"));
                            }
                            let disp_byte = rem[3];
                            if disp_byte == 0x80 {
                                stats.spill_neg128 += 1;
                            } else if disp_byte >= 129 {
                                let off = 0u8.wrapping_sub(disp_byte);
                                if !(8..=120).contains(&off) || !off.is_multiple_of(8) {
                                    return Err(format!("pc={pc}: invalid disp8 spill off={off}"));
                                }
                                stats.spill_disp8_le120 += 1;
                            } else {
                                return Err(format!("pc={pc}: positive/zero disp8 0x{disp_byte:02x}"));
                            }
                            4
                        } else if mod_bits == 2 && rm == 5 && (b0 == 0x48 || b0 == 0x4c) {
                            if rem.len() < 7 {
                                return Err(format!("pc={pc}: truncated disp32 spill"));
                            }
                            let raw = u32::from_le_bytes([rem[3], rem[4], rem[5], rem[6]]);
                            let mag = 0u32.wrapping_sub(raw);
                            if !(136..=32768).contains(&mag) || !mag.is_multiple_of(8) {
                                return Err(format!(
                                    "pc={pc}: invalid disp32 spill mag={mag} (raw=0x{raw:08x})"
                                ));
                            }
                            stats.spill_disp32 += 1;
                            7
                        } else if mod_bits == 0 && rm == 4 {
                            // loadMemIdx / storeMemIdx [rax + rcx]
                            if rem.len() < 4 {
                                return Err(format!("pc={pc}: truncated SIB mem64"));
                            }
                            4
                        } else {
                            return Err(format!(
                                "pc={pc}: invalid REX.W 0x{op:02x} modrm=0x{modrm:02x}"
                            ));
                        }
                    }
                    other => {
                        return Err(format!(
                            "pc={pc}: forbidden/non-canonical REX.W 0x{b0:02x} 0x{other:02x}"
                        ));
                    }
                }
            } else {
                return Err(format!("pc={pc}: unrecognized leading byte 0x{b0:02x}"));
            };
            pc += step;
            stats.inst_count += 1;
        }
        Ok(stats)
    }

    #[test]
    fn regalloc_signed_fits_disp8_boundary_and_wide_spill_encoding() {
        // Signed x86-64 disp8 covers [-128, 127], so `[rbp - off]` fits disp8 for off=8..=128
        // (with off=128 encoding as 0x80), and off=136 is the first aligned wide disp32 spill!
        assert!(spill_off_fits_disp8(8));
        assert!(spill_off_fits_disp8(120));
        assert!(spill_off_fits_disp8(128));
        assert!(!spill_off_fits_disp8(129));
        assert!(!spill_off_fits_disp8(136));
        assert!(!spill_off_fits_disp8(32768));
        assert!(!spill_off_fits_disp8(u32::MAX));

        // Verify slot_loc_to_entry and slot_loc_to_linked_entry at off=120, 128, 136
        assert_eq!(
            slot_loc_to_entry(7, SlotLoc::Stack(128)).location,
            RegallocSlotLocation::Spill {
                disp8: 128,
                fits_disp8: true
            }
        );
        assert_eq!(
            slot_loc_to_entry(8, SlotLoc::Stack(136)).location,
            RegallocSlotLocation::Spill {
                disp8: 136,
                fits_disp8: false
            }
        );
        assert_eq!(
            slot_loc_to_linked_entry(7, SlotLoc::Stack(128))
                .expect("linked 128")
                .location,
            RegallocLinkedSlotLocation::Spill {
                disp: 128,
                fits_disp8: true
            }
        );
        assert_eq!(
            slot_loc_to_linked_entry(8, SlotLoc::Stack(136))
                .expect("linked 136")
                .location,
            RegallocLinkedSlotLocation::Spill {
                disp: 136,
                fits_disp8: false
            }
        );

        // Exact x86-64 byte encodings matching X86_64RegAllocLinkedSem witnesses bit-for-bit:
        let encode_one = |f: fn(&mut AsmProgram) -> Result<(), CallError>| -> Result<Vec<u8>, CallError> {
            let mut asm = AsmProgram::new();
            f(&mut asm)?;
            asm.encode_leaf(BranchRelaxPolicy::FixedRel32)
                .map(|enc| enc.bytes)
                .map_err(map_encode_error)
        };
        assert_eq!(
            encode_one(|a| emit_load_stack_canonical(a, Gpr::Rax, 120)).expect("load 120"),
            vec![0x48, 0x8b, 0x45, 0x88]
        );
        assert_eq!(
            encode_one(|a| emit_store_stack_canonical(a, 120, Gpr::R12)).expect("store 120"),
            vec![0x4c, 0x89, 0x65, 0x88]
        );

        assert_eq!(
            encode_one(|a| emit_load_stack_canonical(a, Gpr::Rax, 128)).expect("load 128"),
            vec![0x48, 0x8b, 0x45, 0x80]
        );
        assert_eq!(
            encode_one(|a| emit_store_stack_canonical(a, 128, Gpr::R12)).expect("store 128"),
            vec![0x4c, 0x89, 0x65, 0x80]
        );

        assert_eq!(
            encode_one(|a| emit_load_stack_canonical(a, Gpr::Rax, 136)).expect("load 136"),
            vec![0x48, 0x8b, 0x85, 0x78, 0xff, 0xff, 0xff]
        );
        assert_eq!(
            encode_one(|a| emit_store_stack_canonical(a, 136, Gpr::R12)).expect("store 136"),
            vec![0x4c, 0x89, 0xa5, 0x78, 0xff, 0xff, 0xff]
        );

        // Frame sub/add rsp boundaries: 120 -> imm8 (4B), 128 & 136 -> imm32 (7B)
        assert_eq!(
            encode_one(|a| emit_sub_rsp_canonical(a, 120)).expect("sub 120"),
            vec![0x48, 0x83, 0xec, 0x78]
        );
        assert_eq!(
            encode_one(|a| emit_add_rsp_canonical(a, 120)).expect("add 120"),
            vec![0x48, 0x83, 0xc4, 0x78]
        );
        assert_eq!(
            encode_one(|a| emit_sub_rsp_canonical(a, 128)).expect("sub 128"),
            vec![0x48, 0x81, 0xec, 0x80, 0x00, 0x00, 0x00]
        );
        assert_eq!(
            encode_one(|a| emit_add_rsp_canonical(a, 128)).expect("add 128"),
            vec![0x48, 0x81, 0xc4, 0x80, 0x00, 0x00, 0x00]
        );
        assert_eq!(
            encode_one(|a| emit_sub_rsp_canonical(a, 136)).expect("sub 136"),
            vec![0x48, 0x81, 0xec, 0x88, 0x00, 0x00, 0x00]
        );
        assert_eq!(
            encode_one(|a| emit_add_rsp_canonical(a, 136)).expect("add 136"),
            vec![0x48, 0x81, 0xc4, 0x88, 0x00, 0x00, 0x00]
        );

        // Fail-closed bad offsets/frames
        let mut bad_asm = AsmProgram::new();
        assert!(emit_load_stack_canonical(&mut bad_asm, Gpr::Rax, 0).is_err());
        assert!(emit_load_stack_canonical(&mut bad_asm, Gpr::Rax, 132).is_err());
        assert!(emit_load_stack_canonical(&mut bad_asm, Gpr::Rax, 32776).is_err());
        assert!(emit_sub_rsp_canonical(&mut bad_asm, 132).is_err());
        assert!(emit_sub_rsp_canonical(&mut bad_asm, 32776).is_err());
    }

    #[test]
    fn regalloc_canonical_linked_wide_spill_boundary_fixture_and_export() {
        use crate::store_world_emit::compile_store_world_ssa_with_link_inputs;
        use noble_ssa::nssa_store_world_ir::{CodeBodySubrange, UntrustedSwLinkSpec};

        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let slot_commit_src = include_str!("../../../kernels/nssa2/kv_slot_commit.nssa");
        let slot_commit_parsed =
            parse_store_world_ssa(slot_commit_src, &reg).expect("parse kv_slot_commit");
        let slot_commit_stack =
            compile_store_world_ssa_to_linked_elf(slot_commit_src, None).expect("compile callee");

        let mut link_table = SwLinkInputTable::new();
        let callee_hash = slot_commit_stack.raw_linked_text_blake3.clone();
        let link_in = SwLinkCalleeInput::from_untrusted_compiled(UntrustedSwLinkSpec {
            parsed_prog: &slot_commit_parsed,
            text_bytes: slot_commit_stack.linked_text_bytes.clone(),
            body_subranges: vec![CodeBodySubrange {
                start_offset: 0,
                end_offset: slot_commit_stack.linked_text_len as u64,
            }],
            callee_target_offsets: Vec::new(),
            import_id_hex: None,
        })
        .expect("build SwLinkCalleeInput");
        link_table.register(link_in).expect("register callee");

        // Construct a linked caller with 23 simultaneous live-across-call values so that:
        // - all 5 callee-saved GPRs (rbx, r12..r15) fill up,
        // - >= 18 simultaneous live spill slots allocate at off = 8, 16, ..., 120, 128, 136, 144,
        // - frame_bytes >= 152 (wide `sub/add rsp, imm32`),
        // - BOTH off = 128 (4-byte 0x80) AND off = 136 (7-byte disp32) execute store + reload
        //   across `call_sw @kv_slot_commit`!
        let mut src = String::from(
            "@pre writable_const 0 64\n\
             @pre readable_const 1 256\n\
             fn wide_spill_boundary_caller(buf.u8 %slot, buf.u8 %wire, %seed: i64, %flag: i64) -> i64 {\n\
               %c1 = const 1\n",
        );
        for i in 0..22usize {
            let off = i * 8;
            src.push_str(&format!("  %o{i} = const {off}\n"));
            src.push_str(&format!("  %w{i} = buf.load.u64 %wire, %o{i}\n"));
            src.push_str(&format!("  %v{i} = i64.xor %w{i}, %seed\n"));
        }
        src.push_str(&format!(
            "  %rc = call_sw @kv_slot_commit#{callee_hash}(%slot, %c1, %v0, %v1)\n"
        ));
        src.push_str("  let mut %acc = copy %rc\n");
        src.push_str("  if %flag {\n");
        src.push_str("    %acc = i64.add %acc, %seed\n");
        src.push_str("  }\n");
        for i in 0..22usize {
            let op = if i % 2 == 0 { "add" } else { "xor" };
            src.push_str(&format!("  %acc = i64.{op} %acc, %v{i}\n"));
        }
        src.push_str("  %c0 = const 0\n");
        src.push_str("  buf.store.u64 %slot, %c0, %acc\n");
        src.push_str("  ret %acc\n}\n");

        let canonical = compile_store_world_regalloc_ssa_with_link_table(
            &src,
            None,
            &link_table,
            RegallocCalleeAbiKind::StackStoreWorld,
            RegallocEmitMode::CanonicalLinkedPcc,
        )
        .expect("compile wide_spill_boundary_caller in CanonicalLinkedPcc");
        let baseline = compile_store_world_ssa_with_link_inputs(&src, None, &link_table)
            .expect("compile baseline wide_spill_boundary_caller");

        assert_eq!(canonical.emit_mode, RegallocEmitMode::CanonicalLinkedPcc);
        assert_eq!(
            Some(canonical.ssa_blake3.as_str()),
            baseline.ssa_blake3.as_deref()
        );
        assert_eq!(canonical.fused_cond_slots, 0);
        assert_eq!(canonical.dead_slots, 0);
        assert!(canonical.pre_call_rsp_16_aligned);
        assert!(
            canonical.frame_bytes >= 136,
            "expected frame_bytes >= 136, got {}",
            canonical.frame_bytes
        );
        assert!(
            canonical.max_spill_off >= 136,
            "expected max_spill_off >= 136, got {}",
            canonical.max_spill_off
        );
        assert!(canonical.wide_spills_triggered);

        let linked_map = canonical
            .linked_alloc_map
            .as_ref()
            .expect("CanonicalLinkedPcc must produce noble-regalloc-linked-map/v1");
        assert_eq!(linked_map.schema, REGALLOC_LINKED_MAP_SCHEMA);
        assert!(linked_map.slot_locations.iter().any(|e| {
            e.location
                == RegallocLinkedSlotLocation::Spill {
                    disp: 128,
                    fits_disp8: true,
                }
        }));
        assert!(linked_map.slot_locations.iter().any(|e| {
            e.location
                == RegallocLinkedSlotLocation::Spill {
                    disp: 136,
                    fits_disp8: false,
                }
        }));
        assert_eq!(linked_map.callee_placements.len(), 1);
        assert_eq!(
            linked_map.callee_placements[0].selector_kind,
            RegallocCalleeSelectorKind::RawTextBlake3
        );
        let map_json = serde_json::to_string_pretty(linked_map).expect("serialize linked map");
        for forbidden in ["theorem", "import ", "independent_kernel_verified", "sorry"] {
            assert!(
                !map_json.contains(forbidden),
                "noble-regalloc-linked-map/v1 must NEVER contain `{forbidden}`"
            );
        }

        let decoded = decode_canonical_linked_caller_stream(&canonical.caller_bytes)
            .expect("wide_spill_boundary_caller must decode 100% under canonical linked grammar");
        assert!(
            decoded.spill_neg128 >= 2,
            "expected store + reload at off=128 (0x80), got {}",
            decoded.spill_neg128
        );
        assert!(
            decoded.spill_disp32 >= 2,
            "expected store + reload at off=136 (disp32), got {}",
            decoded.spill_disp32
        );
        assert_eq!(decoded.sub_rsp_imm32, 1, "expected wide sub rsp, imm32");
        assert_eq!(decoded.add_rsp_imm32, 1, "expected wide add rsp, imm32");
        assert_eq!(decoded.call_rel32, 1);
        assert_eq!(decoded.jmp_e9, 1, "IfNz with empty else MUST emit explicit E9");
        assert_eq!(
            decoded.call_targets[0].1,
            canonical.callees[0].target_offset
        );

        eprintln!(
            "[WIDE-SPILL-BOUNDARY] caller={}B (base {}B) linked={}B frame={}B max_spill_off={} \
             neg128_ops={} disp32_ops={} sub32={} add32={} insts={}",
            canonical.caller_len,
            baseline.caller_len,
            canonical.linked_text_len,
            canonical.frame_bytes,
            canonical.max_spill_off,
            decoded.spill_neg128,
            decoded.spill_disp32,
            decoded.sub_rsp_imm32,
            decoded.add_rsp_imm32,
            decoded.inst_count
        );

        if let Ok(out_dir) = std::env::var("NOBLE_S1_SILICON_OUT_DIR") {
            let dir = std::path::PathBuf::from(out_dir);
            std::fs::create_dir_all(&dir).expect("mkdir NOBLE_S1_SILICON_OUT_DIR");
            std::fs::write(dir.join("wide_spill_canonical.bin"), &canonical.linked_text_bytes)
                .expect("write wide_spill_canonical.bin");
            std::fs::write(dir.join("wide_spill_baseline.bin"), &baseline.linked_text_bytes)
                .expect("write wide_spill_baseline.bin");
            std::fs::write(dir.join("wide_spill_alloc_map.json"), &map_json)
                .expect("write wide_spill_alloc_map.json");
            std::fs::write(dir.join("wide_spill_caller.nssa"), &src)
                .expect("write wide_spill_caller.nssa");
            std::fs::write(
                dir.join("wide_spill_callee.bin"),
                &slot_commit_stack.linked_text_bytes,
            )
            .expect("write wide_spill_callee.bin");
        }
    }

    #[test]
    fn regalloc_canonical_linked_os_step_root_composed_report_and_export() {
        use crate::store_world_emit::compile_store_world_ssa_with_link_inputs;
        use noble_ssa::nssa_store_world_ir::{CodeBodySubrange, UntrustedSwLinkSpec};

        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let child_sources: &[(&str, &str)] = &[
            (
                "os_cap_arena",
                include_str!("../../../kernels/os/os_cap_arena.nssa"),
            ),
            (
                "os_gpu_compositor_auth",
                include_str!("../../../kernels/os/os_gpu_compositor_auth.nssa"),
            ),
            (
                "os_nvme_queue",
                include_str!("../../../kernels/os/os_nvme_queue.nssa"),
            ),
        ];

        let mut link_inputs = Vec::new();
        let mut link_table = SwLinkInputTable::new();
        for &(_label, src) in child_sources {
            let parsed = parse_store_world_ssa(src, &reg).expect("parse OS child callee");
            let art = compile_store_world_ssa_to_linked_elf(src, None).expect("compile OS child");
            let link_in = SwLinkCalleeInput::from_untrusted_compiled(UntrustedSwLinkSpec {
                parsed_prog: &parsed,
                text_bytes: art.linked_text_bytes,
                body_subranges: vec![CodeBodySubrange {
                    start_offset: 0,
                    end_offset: art.linked_text_len as u64,
                }],
                callee_target_offsets: Vec::new(),
                import_id_hex: None,
            })
            .expect("build SwLinkCalleeInput for OS child");
            link_inputs.push(link_in.clone());
            link_table.register(link_in).expect("register OS child");
        }

        // Verify JSON round-trip via `load_sw_link_input_table_from_path`.
        let tmp_table = std::env::temp_dir().join(format!(
            "noble-s1-os-root-link-table-{}.json",
            std::process::id()
        ));
        let table_json = serde_json::to_string_pretty(&serde_json::json!({
            "callees": link_inputs
        }))
        .expect("serialize SwLinkInputTable");
        std::fs::write(&tmp_table, &table_json).expect("write tmp link table");
        let reloaded_table =
            load_sw_link_input_table_from_path(&tmp_table).expect("reload SwLinkInputTable");
        let _ = std::fs::remove_file(&tmp_table);
        assert_eq!(reloaded_table.all().len(), 3);

        let root_src = include_str!("../../../kernels/os/os_step_root_composed.nssa");
        let baseline = compile_store_world_ssa_with_link_inputs(root_src, None, &reloaded_table)
            .expect("compile baseline os_step_root_composed");
        let canonical = compile_store_world_regalloc_ssa_with_link_table(
            root_src,
            None,
            &reloaded_table,
            RegallocCalleeAbiKind::StackStoreWorld,
            RegallocEmitMode::CanonicalLinkedPcc,
        )
        .expect("compile os_step_root_composed in CanonicalLinkedPcc");
        let optimized = compile_store_world_regalloc_ssa_with_link_table(
            root_src,
            None,
            &reloaded_table,
            RegallocCalleeAbiKind::StackStoreWorld,
            RegallocEmitMode::OptimizedLeaf,
        )
        .expect("compile os_step_root_composed in OptimizedLeaf");

        assert_eq!(canonical.fn_name, "os_step_root_exec");
        assert_eq!(
            Some(canonical.ssa_blake3.as_str()),
            baseline.ssa_blake3.as_deref()
        );
        assert_eq!(canonical.emit_mode, RegallocEmitMode::CanonicalLinkedPcc);
        assert_eq!(canonical.fused_cond_slots, 0);
        assert_eq!(canonical.dead_slots, 0);
        assert!(canonical.pre_call_rsp_16_aligned);
        assert_eq!(canonical.callees.len(), 3);
        assert_eq!(canonical.call_site_count, baseline.call_site_count);

        // Verify ALL 3 callees are invoked across call sites.
        let called_names: BTreeSet<&str> = canonical
            .call_sites
            .iter()
            .map(|cs| cs.callee_name.as_str())
            .collect();
        assert!(called_names.contains("os_cap_arena_exec"));
        assert!(called_names.contains("os_gpu_compositor_auth_exec"));
        assert!(called_names.contains("os_nvme_queue_exec"));

        // Verify 100% canonical linked x86-64 decoding on caller bytes!
        let decoded = decode_canonical_linked_caller_stream(&canonical.caller_bytes)
            .expect("os_step_root_composed must decode 100% under canonical linked grammar");
        assert_eq!(decoded.call_rel32, canonical.call_site_count);
        assert_eq!(
            decoded.jcc_0f84, decoded.jmp_e9,
            "every IfNz in CanonicalLinkedPcc must pair 0x0f 0x84 with explicit 0xe9"
        );
        let placed_offsets: BTreeSet<usize> =
            canonical.callees.iter().map(|c| c.target_offset).collect();
        for &(call_pc, tgt) in &decoded.call_targets {
            assert!(
                placed_offsets.contains(&tgt),
                "call at pc={call_pc} target {tgt} not in placed_offsets {placed_offsets:?}"
            );
        }
        if canonical.wide_spills_triggered {
            assert!(decoded.spill_disp32 > 0);
        } else {
            assert_eq!(decoded.spill_disp32, 0);
        }

        // Verify data-only noble-regalloc-linked-map/v1 JSON.
        let linked_map = canonical
            .linked_alloc_map
            .as_ref()
            .expect("CanonicalLinkedPcc must emit noble-regalloc-linked-map/v1");
        assert_eq!(linked_map.schema, REGALLOC_LINKED_MAP_SCHEMA);
        assert_eq!(linked_map.callee_placements.len(), 3);
        let map_json = serde_json::to_string_pretty(linked_map).expect("serialize root map");
        for forbidden in ["theorem", "import ", "independent_kernel_verified", "sorry"] {
            assert!(
                !map_json.contains(forbidden),
                "root noble-regalloc-linked-map/v1 must NEVER contain `{forbidden}`"
            );
        }

        eprintln!(
            "[OS-STEP-ROOT-COMPOSED] canonical_caller={}B (opt={}B, base={}B) | \
             canonical_linked={}B (opt={}B, base={}B) | \
             frame={}B (base={}B) max_spill_off={} wide_spills={} | \
             slots={} regs={} spills={} spill_frame_slots={} consts={} saved={:?} \
             call_sites={} stack_bound={}B | decoded: insts={} disp8_le120={} neg128={} disp32={} e9={}",
            canonical.caller_len,
            optimized.caller_len,
            baseline.caller_len,
            canonical.linked_text_len,
            optimized.linked_text_len,
            baseline.linked_text_len,
            canonical.frame_bytes,
            baseline.frame_bytes,
            canonical.max_spill_off,
            canonical.wide_spills_triggered,
            canonical.num_slots,
            canonical.reg_allocated_slots,
            canonical.spilled_slots,
            canonical.spill_frame_slots,
            canonical.const_folded_slots,
            canonical.saved_callee_regs,
            canonical.call_site_count,
            canonical.static_stack_bound_bytes,
            decoded.inst_count,
            decoded.spill_disp8_le120,
            decoded.spill_neg128,
            decoded.spill_disp32,
            decoded.jmp_e9,
        );

        if let Ok(out_dir) = std::env::var("NOBLE_S1_SILICON_OUT_DIR") {
            let dir = std::path::PathBuf::from(out_dir);
            std::fs::create_dir_all(&dir).expect("mkdir NOBLE_S1_SILICON_OUT_DIR");
            std::fs::write(dir.join("os_root_canonical.bin"), &canonical.linked_text_bytes)
                .expect("write os_root_canonical.bin");
            std::fs::write(dir.join("os_root_baseline.bin"), &baseline.linked_text_bytes)
                .expect("write os_root_baseline.bin");
            std::fs::write(dir.join("os_root_alloc_map.json"), &map_json)
                .expect("write os_root_alloc_map.json");
            std::fs::write(dir.join("os_root_link_table.json"), &table_json)
                .expect("write os_root_link_table.json");
        }
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    #[test]
    fn regalloc_canonical_linked_guarded_silicon_differential_parity() {
        use crate::store_world_emit::compile_store_world_ssa_with_link_inputs;
        use noble_ssa::nssa_store_world_ir::{CodeBodySubrange, UntrustedSwLinkSpec};
        use std::process::Command;

        // 1. Compile BOTH `wide_spill_boundary_caller` (off=128 disp8 + off=136 disp32 across
        //    `call_sw @kv_slot_commit`) AND `os_step_root_composed` (3 certified OS callees) in
        //    both `CanonicalLinkedPcc` AND baseline stack-slot modes.
        let reg = CalleeRegistry::with_builtin_proved_kernels();

        // Fixture A: `wide_spill_boundary_caller`
        let slot_commit_src = include_str!("../../../kernels/nssa2/kv_slot_commit.nssa");
        let slot_commit_parsed =
            parse_store_world_ssa(slot_commit_src, &reg).expect("parse kv_slot_commit");
        let slot_commit_stack =
            compile_store_world_ssa_to_linked_elf(slot_commit_src, None).expect("compile callee");
        let mut ws_table = SwLinkInputTable::new();
        let ws_callee_hash = slot_commit_stack.raw_linked_text_blake3.clone();
        ws_table
            .register(
                SwLinkCalleeInput::from_untrusted_compiled(UntrustedSwLinkSpec {
                    parsed_prog: &slot_commit_parsed,
                    text_bytes: slot_commit_stack.linked_text_bytes.clone(),
                    body_subranges: vec![CodeBodySubrange {
                        start_offset: 0,
                        end_offset: slot_commit_stack.linked_text_len as u64,
                    }],
                    callee_target_offsets: Vec::new(),
                    import_id_hex: None,
                })
                .expect("build kv_slot_commit link input"),
            )
            .expect("register kv_slot_commit");

        let mut ws_src = String::from(
            "@pre writable_const 0 64\n\
             @pre readable_const 1 256\n\
             fn wide_spill_boundary_caller(buf.u8 %slot, buf.u8 %wire, %seed: i64, %flag: i64) -> i64 {\n\
               %c1 = const 1\n",
        );
        for i in 0..22usize {
            let off = i * 8;
            ws_src.push_str(&format!("  %o{i} = const {off}\n"));
            ws_src.push_str(&format!("  %w{i} = buf.load.u64 %wire, %o{i}\n"));
            ws_src.push_str(&format!("  %v{i} = i64.xor %w{i}, %seed\n"));
        }
        ws_src.push_str(&format!(
            "  %rc = call_sw @kv_slot_commit#{ws_callee_hash}(%slot, %c1, %v0, %v1)\n"
        ));
        ws_src.push_str("  let mut %acc = copy %rc\n");
        ws_src.push_str("  if %flag {\n");
        ws_src.push_str("    %acc = i64.add %acc, %seed\n");
        ws_src.push_str("  }\n");
        for i in 0..22usize {
            let op = if i % 2 == 0 { "add" } else { "xor" };
            ws_src.push_str(&format!("  %acc = i64.{op} %acc, %v{i}\n"));
        }
        ws_src.push_str("  %c0 = const 0\n");
        ws_src.push_str("  buf.store.u64 %slot, %c0, %acc\n");
        ws_src.push_str("  ret %acc\n}\n");

        let ws_canon = compile_store_world_regalloc_ssa_with_link_table(
            &ws_src,
            None,
            &ws_table,
            RegallocCalleeAbiKind::StackStoreWorld,
            RegallocEmitMode::CanonicalLinkedPcc,
        )
        .expect("compile wide_spill_boundary_caller canonical");
        let ws_base = compile_store_world_ssa_with_link_inputs(&ws_src, None, &ws_table)
            .expect("compile wide_spill_boundary_caller baseline");
        assert!(ws_canon.wide_spills_triggered && ws_canon.max_spill_off >= 136);

        // Fixture B: `os_step_root_composed`
        let child_sources: &[(&str, &str)] = &[
            (
                "os_cap_arena",
                include_str!("../../../kernels/os/os_cap_arena.nssa"),
            ),
            (
                "os_gpu_compositor_auth",
                include_str!("../../../kernels/os/os_gpu_compositor_auth.nssa"),
            ),
            (
                "os_nvme_queue",
                include_str!("../../../kernels/os/os_nvme_queue.nssa"),
            ),
        ];
        let mut os_table = SwLinkInputTable::new();
        for &(_label, src) in child_sources {
            let parsed = parse_store_world_ssa(src, &reg).expect("parse OS child");
            let art = compile_store_world_ssa_to_linked_elf(src, None).expect("compile OS child");
            os_table
                .register(
                    SwLinkCalleeInput::from_untrusted_compiled(UntrustedSwLinkSpec {
                        parsed_prog: &parsed,
                        text_bytes: art.linked_text_bytes,
                        body_subranges: vec![CodeBodySubrange {
                            start_offset: 0,
                            end_offset: art.linked_text_len as u64,
                        }],
                        callee_target_offsets: Vec::new(),
                        import_id_hex: None,
                    })
                    .expect("build OS child link input"),
                )
                .expect("register OS child");
        }
        let root_src = include_str!("../../../kernels/os/os_step_root_composed.nssa");
        let os_canon = compile_store_world_regalloc_ssa_with_link_table(
            root_src,
            None,
            &os_table,
            RegallocCalleeAbiKind::StackStoreWorld,
            RegallocEmitMode::CanonicalLinkedPcc,
        )
        .expect("compile os_step_root_composed canonical");
        let os_base = compile_store_world_ssa_with_link_inputs(root_src, None, &os_table)
            .expect("compile os_step_root_composed baseline");

        // 2. Materialize binaries + standalone C11 / x86-64 asm guarded silicon harness into a
        //    private temp directory (preserving `#![forbid(unsafe_code)]` in Rust!).
        let tmp_dir = std::env::temp_dir().join(format!(
            "noble-regalloc-guarded-silicon-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&tmp_dir);
        std::fs::create_dir_all(&tmp_dir).expect("mkdir guarded silicon temp dir");

        let ws_canon_bin = tmp_dir.join("wide_spill_canonical.bin");
        let ws_base_bin = tmp_dir.join("wide_spill_baseline.bin");
        let os_canon_bin = tmp_dir.join("os_root_canonical.bin");
        let os_base_bin = tmp_dir.join("os_root_baseline.bin");
        std::fs::write(&ws_canon_bin, &ws_canon.linked_text_bytes).expect("write ws_canon");
        std::fs::write(&ws_base_bin, &ws_base.linked_text_bytes).expect("write ws_base");
        std::fs::write(&os_canon_bin, &os_canon.linked_text_bytes).expect("write os_canon");
        std::fs::write(&os_base_bin, &os_base.linked_text_bytes).expect("write os_base");

        let tramp_s = tmp_dir.join("trampoline.S");
        let harness_c = tmp_dir.join("harness.c");
        let harness_bin = tmp_dir.join("guarded_silicon_harness");

        // System V AMD64 trampoline:
        //   uint64_t call_abi_checked(void *fn, uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3, uint64_t *clobber_mask);
        // - Enforces 16-byte pre-call RSP alignment (callee enters with RSP % 16 == 8)
        // - Poisons 4096 B of stack below RSP with 0xA5A5A5A5DEADBEEF before every call
        // - Loads known sentinels into rbx, rbp, r12, r13, r14, r15 and verifies exact preservation
        //   plus exact RSP restoration on return!
        let tramp_src = r#"
.text
.globl call_abi_checked
.type call_abi_checked, @function
call_abi_checked:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    pushq %r14
    pushq %r15
    subq $24, %rsp
    movq %rdi, 0(%rsp)
    movq %rsp, 8(%rsp)
    movq %r9, 16(%rsp)

    movq %rsi, %rdi
    movq %rdx, %rsi
    movq %rcx, %rdx
    movq %r8,  %rcx

    movabsq $0xA5A5A5A5DEADBEEF, %rax
    leaq -4096(%rsp), %r11
    movq $512, %rbx
.Lpoison_loop:
    movq %rax, (%r11)
    addq $8, %r11
    decq %rbx
    jnz .Lpoison_loop

    movabsq $0x1111222233334444, %rbx
    movabsq $0x2222333344445555, %rbp
    movabsq $0x3333444455556666, %r12
    movabsq $0x4444555566667777, %r13
    movabsq $0x5555666677778888, %r14
    movabsq $0x6666777788889999, %r15

    movq 0(%rsp), %r10
    call *%r10

    xorq %rcx, %rcx
    movabsq $0x1111222233334444, %rdx
    cmpq %rdx, %rbx
    je .Lok_rbx
    orq $1, %rcx
.Lok_rbx:
    movabsq $0x2222333344445555, %rdx
    cmpq %rdx, %rbp
    je .Lok_rbp
    orq $2, %rcx
.Lok_rbp:
    movabsq $0x3333444455556666, %rdx
    cmpq %rdx, %r12
    je .Lok_r12
    orq $4, %rcx
.Lok_r12:
    movabsq $0x4444555566667777, %rdx
    cmpq %rdx, %r13
    je .Lok_r13
    orq $8, %rcx
.Lok_r13:
    movabsq $0x5555666677778888, %rdx
    cmpq %rdx, %r14
    je .Lok_r14
    orq $16, %rcx
.Lok_r14:
    movabsq $0x6666777788889999, %rdx
    cmpq %rdx, %r15
    je .Lok_r15
    orq $32, %rcx
.Lok_r15:
    cmpq 8(%rsp), %rsp
    je .Lok_rsp
    orq $64, %rcx
.Lok_rsp:
    movq 16(%rsp), %r9
    movq %rcx, (%r9)

    addq $24, %rsp
    popq %r15
    popq %r14
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    ret
.size call_abi_checked, .-call_abi_checked
.section .note.GNU-stack,"",@progbits
"#;

        let harness_src = r#"
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

extern uint64_t call_abi_checked(
    void *fn,
    uint64_t a0,
    uint64_t a1,
    uint64_t a2,
    uint64_t a3,
    uint64_t *clobber_mask
);

typedef struct {
    uint8_t *base;
    uint8_t *data;
    size_t data_size;
    size_t total_size;
} GuardedMem;

static GuardedMem alloc_guarded_rw(size_t data_pages_bytes) {
    const size_t page = 4096;
    size_t total = page + data_pages_bytes + page;
    void *raw = mmap(NULL, total, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (raw == MAP_FAILED) {
        perror("mmap guarded rw");
        exit(2);
    }
    uint8_t *b = (uint8_t *)raw;
    if (mprotect(b, page, PROT_NONE) != 0) {
        perror("mprotect lo");
        exit(2);
    }
    if (mprotect(b + page + data_pages_bytes, page, PROT_NONE) != 0) {
        perror("mprotect hi");
        exit(2);
    }
    GuardedMem g;
    g.base = b;
    g.data = b + page;
    g.data_size = data_pages_bytes;
    g.total_size = total;
    return g;
}

static GuardedMem load_guarded_rx(const char *path) {
    FILE *f = fopen(path, "rb");
    if (!f) {
        perror(path);
        exit(2);
    }
    if (fseek(f, 0, SEEK_END) != 0) {
        perror("fseek");
        exit(2);
    }
    long sz = ftell(f);
    if (sz <= 0) {
        fprintf(stderr, "empty binary: %s\n", path);
        exit(2);
    }
    rewind(f);
    size_t n = (size_t)sz;
    size_t data_pages = ((n + 4095) / 4096) * 4096;
    GuardedMem g = alloc_guarded_rw(data_pages);
    memset(g.data, 0xCC, data_pages);
    if (fread(g.data, 1, n, f) != n) {
        perror("fread");
        exit(2);
    }
    fclose(f);
    if (mprotect(g.data, data_pages, PROT_READ | PROT_EXEC) != 0) {
        perror("mprotect RX");
        exit(2);
    }
    return g;
}

static uint64_t xorshift64(uint64_t *st) {
    uint64_t x = *st;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *st = x;
    return x;
}

static void fill_prng(uint8_t *dst, size_t n, uint64_t *st) {
    for (size_t i = 0; i < n; i += 8) {
        uint64_t v = xorshift64(st);
        size_t rem = n - i;
        memcpy(dst + i, &v, rem < 8 ? rem : 8);
    }
}

static void write_u64_le(uint8_t *buf, size_t off, uint64_t v) {
    memcpy(buf + off, &v, 8);
}

static uint64_t read_u64_le(const uint8_t *buf, size_t off) {
    uint64_t v = 0;
    memcpy(&v, buf + off, 8);
    return v;
}

int main(int argc, char **argv) {
    if (argc != 5) {
        fprintf(stderr, "usage: %s <ws_canon> <ws_base> <os_canon> <os_base>\n", argv[0]);
        return 2;
    }

    GuardedMem ws_canon_rx = load_guarded_rx(argv[1]);
    GuardedMem ws_base_rx  = load_guarded_rx(argv[2]);
    GuardedMem os_canon_rx = load_guarded_rx(argv[3]);
    GuardedMem os_base_rx  = load_guarded_rx(argv[4]);

    /* Suite 1: 3,000 live PROT_NONE guarded calls on `wide_spill_boundary_caller`
     * (alternating lo-guard and hi-guard flush for BOTH 64 B slot and 256 B wire). */
    GuardedMem slot_c_mem = alloc_guarded_rw(4096);
    GuardedMem slot_b_mem = alloc_guarded_rw(4096);
    GuardedMem wire_c_mem = alloc_guarded_rw(4096);
    GuardedMem wire_b_mem = alloc_guarded_rw(4096);

    uint64_t rng = 0x9E3779B97F4A7C15ULL;
    uint64_t mismatches = 0;
    uint64_t clobbers = 0;
    const uint64_t WS_CALLS = 3000;

    for (uint64_t i = 0; i < WS_CALLS; i++) {
        uint8_t *slot_c = (i & 1) ? (slot_c_mem.data + 4096 - 64)  : slot_c_mem.data;
        uint8_t *slot_b = (i & 1) ? (slot_b_mem.data + 4096 - 64)  : slot_b_mem.data;
        uint8_t *wire_c = (i & 1) ? (wire_c_mem.data + 4096 - 256) : wire_c_mem.data;
        uint8_t *wire_b = (i & 1) ? (wire_b_mem.data + 4096 - 256) : wire_b_mem.data;

        uint8_t init_slot[64];
        uint8_t init_wire[256];
        fill_prng(init_slot, sizeof(init_slot), &rng);
        fill_prng(init_wire, sizeof(init_wire), &rng);
        memcpy(slot_c, init_slot, 64);
        memcpy(slot_b, init_slot, 64);
        memcpy(wire_c, init_wire, 256);
        memcpy(wire_b, init_wire, 256);

        uint64_t seed = xorshift64(&rng);
        uint64_t flag = (i % 3 == 0) ? 0ULL : ((i % 3 == 1) ? 1ULL : (xorshift64(&rng) | 1ULL));

        uint64_t clob_c = 0, clob_b = 0;
        uint64_t rc = call_abi_checked(
            ws_canon_rx.data, (uint64_t)(uintptr_t)slot_c, (uint64_t)(uintptr_t)wire_c, seed, flag, &clob_c
        );
        uint64_t rb = call_abi_checked(
            ws_base_rx.data,  (uint64_t)(uintptr_t)slot_b, (uint64_t)(uintptr_t)wire_b, seed, flag, &clob_b
        );
        if (clob_c != 0 || clob_b != 0) {
            fprintf(stderr, "wide_spill call %llu clobber canon=0x%llx base=0x%llx\n",
                    (unsigned long long)i, (unsigned long long)clob_c, (unsigned long long)clob_b);
            clobbers++;
        }
        if (rc != rb || memcmp(slot_c, slot_b, 64) != 0) {
            fprintf(stderr, "wide_spill call %llu mismatch rc=0x%llx rb=0x%llx\n",
                    (unsigned long long)i, (unsigned long long)rc, (unsigned long long)rb);
            mismatches++;
        }
    }

    /* Suite 2: 3,000 live PROT_NONE guarded calls on `os_step_root_composed`
     * (16,384 B world flush against BOTH lo and hi PROT_NONE simultaneously;
     *  128 B io mailbox alternating lo-guard and hi-guard PROT_NONE flush). */
    GuardedMem world_c_mem = alloc_guarded_rw(16384);
    GuardedMem world_b_mem = alloc_guarded_rw(16384);
    GuardedMem io_c_mem    = alloc_guarded_rw(4096);
    GuardedMem io_b_mem    = alloc_guarded_rw(4096);

    const uint64_t OS_EPOCHS = 300;
    const uint64_t EVENTS_PER_EPOCH = 10;
    uint64_t os_calls = 0;

    for (uint64_t ep = 0; ep < OS_EPOCHS; ep++) {
        memset(world_c_mem.data, 0, 16384);
        memset(world_b_mem.data, 0, 16384);

        for (uint64_t step = 0; step < EVENTS_PER_EPOCH; step++) {
            uint64_t hi = (os_calls & 1);
            uint8_t *io_c = hi ? (io_c_mem.data + 4096 - 128) : io_c_mem.data;
            uint8_t *io_b = hi ? (io_b_mem.data + 4096 - 128) : io_b_mem.data;
            memset(io_c, 0, 128);
            memset(io_b, 0, 128);

            uint64_t ev = 0;
            uint64_t arg = 0;
            uint64_t gpu_slot  = read_u64_le(world_c_mem.data, 2240 + 40);
            uint64_t gpu_epoch = read_u64_le(world_c_mem.data, 2240 + 48);
            uint64_t nvme_slot = read_u64_le(world_c_mem.data, 2240 + 56);

            if (step == 0) {
                /* BOOT_INIT */
                ev = 0;
                arg = 1024 + (ep & 0x3FF);
            } else if (step == 1) {
                /* QUERY_STATUS */
                ev = 4;
                arg = 0;
            } else if (step == 2) {
                /* Valid GPU_AUTH_DRAW (sub_op=1 FILL) */
                ev = 2;
                write_u64_le(io_c, 0, gpu_slot);
                write_u64_le(io_c, 8, gpu_epoch);
                write_u64_le(io_c, 24, 1);
                write_u64_le(io_c, 32, (xorshift64(&rng) & 7));
                write_u64_le(io_c, 40, (xorshift64(&rng) & 7));
                write_u64_le(io_c, 48, 2);
                write_u64_le(io_c, 56, 2);
                write_u64_le(io_c, 64, 0x00AABBCCULL ^ ep);
            } else if (step == 3) {
                /* Unauthorized GPU_AUTH_DRAW (stale epoch) */
                ev = 2;
                write_u64_le(io_c, 0, gpu_slot);
                write_u64_le(io_c, 8, gpu_epoch + 99);
                write_u64_le(io_c, 24, 1);
            } else if (step == 4 || step == 5) {
                /* NVME_QUEUE_OP (sub_op=1 submit / sub_op=2 complete) */
                ev = 3;
                uint64_t nvme_epoch = gpu_epoch;
                write_u64_le(io_c, 0, nvme_slot);
                write_u64_le(io_c, 8, nvme_epoch);
                write_u64_le(io_c, 24, (step == 4) ? 1 : 2);
                write_u64_le(io_c, 32, ep & 63);
                write_u64_le(io_c, 40, 1);
                write_u64_le(io_c, 48, (step == 4) ? 1 : 0);
            } else if (step == 6) {
                /* CAP_OP (sub_op=1 MINT) */
                ev = 1;
                arg = (ep & 3) + 1;
                write_u64_le(io_c, 16, 0x1F);
                write_u64_le(io_c, 24, 1);
                write_u64_le(io_c, 32, 1);
            } else if (step == 7) {
                /* CAP_OP (sub_op=4 REVOKE gpu_slot) */
                ev = 1;
                write_u64_le(io_c, 0, gpu_slot);
                write_u64_le(io_c, 8, gpu_epoch);
                write_u64_le(io_c, 24, 4);
            } else if (step == 8) {
                /* Post-revoke GPU_AUTH_DRAW (MUST deny identically!) */
                ev = 2;
                write_u64_le(io_c, 0, gpu_slot);
                write_u64_le(io_c, 8, gpu_epoch);
                write_u64_le(io_c, 24, 1);
            } else {
                /* Invalid event code */
                ev = 99;
                arg = xorshift64(&rng);
            }
            memcpy(io_b, io_c, 128);

            uint64_t clob_c = 0, clob_b = 0;
            uint64_t rc = call_abi_checked(
                os_canon_rx.data, (uint64_t)(uintptr_t)world_c_mem.data, (uint64_t)(uintptr_t)io_c, ev, arg, &clob_c
            );
            uint64_t rb = call_abi_checked(
                os_base_rx.data,  (uint64_t)(uintptr_t)world_b_mem.data, (uint64_t)(uintptr_t)io_b, ev, arg, &clob_b
            );
            os_calls++;
            if (clob_c != 0 || clob_b != 0) {
                fprintf(stderr, "os_root call %llu clobber canon=0x%llx base=0x%llx\n",
                        (unsigned long long)os_calls, (unsigned long long)clob_c, (unsigned long long)clob_b);
                clobbers++;
            }
            if (rc != rb
                || memcmp(world_c_mem.data, world_b_mem.data, 16384) != 0
                || memcmp(io_c, io_b, 128) != 0) {
                fprintf(stderr, "os_root ep=%llu step=%llu mismatch rc=0x%llx rb=0x%llx\n",
                        (unsigned long long)ep, (unsigned long long)step,
                        (unsigned long long)rc, (unsigned long long)rb);
                mismatches++;
            }
        }
    }

    printf("GUARDED_SILICON_PARITY_PASS wide_spill_calls=%llu os_root_calls=%llu total_calls=%llu mismatches=%llu clobbers=%llu\n",
           (unsigned long long)WS_CALLS,
           (unsigned long long)os_calls,
           (unsigned long long)(WS_CALLS + os_calls),
           (unsigned long long)mismatches,
           (unsigned long long)clobbers);
    return (mismatches == 0 && clobbers == 0) ? 0 : 1;
}
"#;

        std::fs::write(&tramp_s, tramp_src).expect("write trampoline.S");
        std::fs::write(&harness_c, harness_src).expect("write harness.c");

        let cc = std::env::var("CC")
            .ok()
            .filter(|s| !s.trim().is_empty())
            .or_else(|| {
                let nix_clang =
                    "/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang";
                if std::path::Path::new(nix_clang).is_file() {
                    Some(nix_clang.to_string())
                } else {
                    Some("cc".to_string())
                }
            })
            .expect("resolve host C compiler");

        let compile = Command::new(&cc)
            .args(["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"])
            .arg(&harness_c)
            .arg(&tramp_s)
            .arg("-o")
            .arg(&harness_bin)
            .output()
            .expect("compile guarded silicon differential parity harness");
        assert!(
            compile.status.success(),
            "failed compiling guarded silicon harness with `{cc}`:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&compile.stdout),
            String::from_utf8_lossy(&compile.stderr)
        );

        let run = Command::new(&harness_bin)
            .arg(&ws_canon_bin)
            .arg(&ws_base_bin)
            .arg(&os_canon_bin)
            .arg(&os_base_bin)
            .output()
            .expect("execute guarded silicon differential parity harness");
        let stdout = String::from_utf8_lossy(&run.stdout);
        let stderr = String::from_utf8_lossy(&run.stderr);
        let _ = std::fs::remove_dir_all(&tmp_dir);

        assert!(
            run.status.success(),
            "guarded silicon parity harness failed (exit {:?}):\nstdout:\n{stdout}\nstderr:\n{stderr}",
            run.status.code()
        );
        assert!(
            stdout.contains(
                "GUARDED_SILICON_PARITY_PASS wide_spill_calls=3000 os_root_calls=3000 total_calls=6000 mismatches=0 clobbers=0"
            ),
            "unexpected guarded silicon output:\nstdout:\n{stdout}\nstderr:\n{stderr}"
        );
        eprintln!("[GUARDED-SILICON] {}", stdout.trim());
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    #[test]
    fn r5_composed_nvme_auth_guarded_silicon_6000_parity() {
        let nvme_v2_path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../kernels/os/os_nvme_queue_v2.nssa");
        let nvme_v2_src = std::fs::read_to_string(&nvme_v2_path)
            .expect("read shipping kernels/os/os_nvme_queue_v2.nssa");

        let report = run_r5_composed_nvme_guarded_silicon_parity(&nvme_v2_src, 6_000)
            .expect("6,000-call PROT_NONE + 4 KiB stack-poisoned Zen 5 silicon parity MUST pass");
        assert_eq!(report.total_calls, 6_000);
        assert_eq!(report.epochs, 300);
        assert_eq!(report.mismatches, 0);
        assert_eq!(report.clobbers, 0);
        assert_eq!(report.canonical_linked_bytes_len, 13_891);
        eprintln!("[COMPOSED-NVME-SILICON] {}", report.stdout_summary);
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    #[test]
    fn r5_composed_nvme_auth_guarded_silicon_6000_parity_ai_b() {
        let nvme_b_path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../kernels/os/os_nvme_queue_v2_ai_b.nssa");
        let nvme_b_src = std::fs::read_to_string(&nvme_b_path)
            .expect("read blind cross-family kernels/os/os_nvme_queue_v2_ai_b.nssa");

        let report = run_r5_composed_nvme_guarded_silicon_parity(&nvme_b_src, 6_000).expect(
            "6,000-call PROT_NONE + 4 KiB stack-poisoned Zen 5 silicon parity for AI Impl B MUST pass",
        );
        assert_eq!(report.total_calls, 6_000);
        assert_eq!(report.epochs, 300);
        assert_eq!(report.mismatches, 0);
        assert_eq!(report.clobbers, 0);
        assert_eq!(report.canonical_linked_bytes_len, 14_312);
        assert_ne!(report.canonical_linked_bytes_len, 13_891);
        eprintln!("[COMPOSED-NVME-SILICON-AI-B] {}", report.stdout_summary);
    }

    #[test]
    fn r2_p1_21_regalloc_loop_backedge_liveness_covers_loop_carried_and_cond_writes() {
        // Loop body:
        //   slot 5 (temp) = load(buf0, iter)
        //   store(buf0, iter, slot 5)
        //   if slot 5 != 0 { slot 6 = iter }     -- conditional write, writes[6] == 1, live-out!
        //   slot 7 = slot 7 + iter               -- loop-carried read-before-write, writes[7] == 1!
        // After loop: slot 8 = slot 6 + slot 7, ret slot 8.
        let loop_body = StoreWorldStmt::Pair(
            Box::new(StoreWorldStmt::Load {
                rc: MemRegionClass::Ram,
                width: LoadWidth::U8,
                dst: 5,
                base: 0,
                idx: 4,
            }),
            Box::new(StoreWorldStmt::Pair(
                Box::new(StoreWorldStmt::Store {
                    rc: MemRegionClass::Ram,
                    width: StoreWidth::U8,
                    base: 0,
                    idx: 4,
                    val: 5,
                }),
                Box::new(StoreWorldStmt::Pair(
                    Box::new(StoreWorldStmt::IfNz {
                        cond: 5,
                        then_body: Box::new(StoreWorldStmt::Copy { dst: 6, src: 4 }),
                        else_body: Box::new(StoreWorldStmt::Nop),
                    }),
                    Box::new(StoreWorldStmt::BinOp {
                        op: ScalarBinOp::Add,
                        dst: 7,
                        lhs: 7,
                        rhs: 4,
                    }),
                )),
            )),
        );
        let full_body = StoreWorldStmt::Pair(
            Box::new(StoreWorldStmt::ForLoop {
                count_slot: 1,
                iter_slot: 4,
                body: Box::new(loop_body),
            }),
            Box::new(StoreWorldStmt::BinOp {
                op: ScalarBinOp::Add,
                dst: 8,
                lhs: 6,
                rhs: 7,
            }),
        );

        let mut analysis = SlotAnalysis::new(9, 2);
        analysis.walk(&full_body, 0, false);
        let exit_pos = analysis.pos;
        analysis.note_read(8, 1, exit_pos);
        analysis.finalize_loop_liveness(8);

        let ls = analysis.loop_records[0].loop_start;
        let le = analysis.loop_records[0].loop_end;

        // cond_out slot 6 MUST have first_pos <= loop_start AND last_pos >= loop_end.
        assert!(
            analysis.first_pos[6] <= ls && analysis.last_pos[6] >= le,
            "cond_out slot 6 must span [{ls}, {le}], got ({}, {})",
            analysis.first_pos[6],
            analysis.last_pos[6]
        );
        // loop-carried acc slot 7 (writes == 1) MUST span [loop_start, loop_end].
        assert!(
            analysis.first_pos[7] <= ls && analysis.last_pos[7] >= le,
            "loop-carried acc slot 7 must span [{ls}, {le}], got ({}, {})",
            analysis.first_pos[7],
            analysis.last_pos[7]
        );
        // Both MUST overlap temp slot 5 so regalloc never assigns them the same register!
        assert!(intervals_overlap(
            (analysis.first_pos[5], analysis.last_pos[5]),
            (analysis.first_pos[6], analysis.last_pos[6])
        ));
        assert!(intervals_overlap(
            (analysis.first_pos[5], analysis.last_pos[5]),
            (analysis.first_pos[7], analysis.last_pos[7])
        ));
    }

    #[test]
    fn link_table_linked_regalloc_emits_valid_locations_v2_and_honors_fn_name_override() {
        use noble_ssa::nssa_store_world_ir::{CodeBodySubrange, UntrustedSwLinkSpec};
        let slot_commit_src = include_str!("../../../kernels/nssa2/kv_slot_commit.nssa");
        let slot_commit_art = compile_store_world_regalloc_ssa_with_store(
            slot_commit_src,
            None,
            None,
            RegallocEmitMode::CanonicalLinkedPcc,
        )
        .expect("compile kv_slot_commit");
        let parsed_slot = parse_store_world_ssa(
            slot_commit_src,
            &CalleeRegistry::with_builtin_proved_kernels(),
        )
        .expect("parse kv_slot_commit");
        let sw_input = SwLinkCalleeInput::from_untrusted_compiled(UntrustedSwLinkSpec {
            parsed_prog: &parsed_slot,
            text_bytes: slot_commit_art.caller_bytes.clone(),
            body_subranges: vec![CodeBodySubrange {
                start_offset: 0,
                end_offset: slot_commit_art.caller_bytes.len() as u64,
            }],
            callee_target_offsets: Vec::new(),
            import_id_hex: None,
        })
        .expect("build SwLinkCalleeInput for kv_slot_commit");
        let raw_hash = sw_input.raw_text_blake3.as_str().to_string();
        let mut table = SwLinkInputTable::new();
        table.register(sw_input).expect("register kv_slot_commit");

        let looped_caller = format!(
            "@pre writable_const 0 64\n\
             @pre readable_const 1 16\n\
             fn kv_batch_looped(buf.u8 %slot, buf.u8 %wire, %iters: i64) -> i64 {{\n\
               %c0 = const 0\n\
               %c1 = const 1\n\
               %c8 = const 8\n\
               let mut %acc = 0\n\
               %delta = buf.load_be.u64 %wire, %c8\n\
               for %i in 0..%iters {{\n\
                 %acc = call_sw @kv_slot_commit#{raw_hash}(%slot, %c1, %acc, %delta)\n\
               }}\n\
               ret %acc\n\
             }}\n"
        );
        let art = compile_store_world_regalloc_ssa_with_link_table(
            &looped_caller,
            None,
            &table,
            RegallocCalleeAbiKind::RegallocStoreWorld,
            RegallocEmitMode::CanonicalLinkedPcc,
        )
        .expect("compile looped call_sw caller via link table");
        let locs = art
            .locations
            .as_ref()
            .expect("link-table linked regalloc MUST emit locations/v2 report");
        assert_eq!(locs.schema, LOCATIONS_SCHEMA);
        assert_eq!(locs.fn_name, "kv_batch_looped");
        assert_eq!(locs.raw_text_blake3, art.raw_caller_blake3);
        assert_eq!(locs.text_bytes, art.caller_bytes.len());
        assert_eq!(locs.slots.len(), art.num_slots);
        assert_eq!(locs.loops.len(), 1);
        assert_eq!(locs.loops[0].ordinal, 0);
        assert!(locs.loops[0].head_offset < locs.loops[0].exit_offset);

        // Verify fn_name_override keeps locations.fn_name synchronized with art.fn_name
        let renamed = compile_store_world_regalloc_ssa_with_store(
            slot_commit_src,
            Some("kv_slot_commit_custom_sym"),
            None,
            RegallocEmitMode::CanonicalLinkedPcc,
        )
        .expect("compile kv_slot_commit with fn_name_override");
        assert_eq!(renamed.fn_name, "kv_slot_commit_custom_sym");
        assert_eq!(
            renamed.locations.as_ref().expect("locations present").fn_name,
            "kv_slot_commit_custom_sym"
        );
    }

    #[test]
    fn sysv_six_arg_parallel_move_cycle_and_chain_resolution() {
        // Test pure swap cycle: slot 4 (R8) -> R9 and slot 5 (R9) -> R8, plus chain Rdi -> R8
        // cannot collide with dst R8 because destinations are pairwise distinct.
        let mut asm = AsmProgram::new();
        let locs = [
            SlotLoc::Reg(Gpr::R10),
            SlotLoc::Reg(Gpr::R11),
            SlotLoc::Reg(Gpr::Rbx),
            SlotLoc::Reg(Gpr::R12),
            SlotLoc::Reg(Gpr::R9),
            SlotLoc::Reg(Gpr::R8),
        ];
        emit_entry_arg_moves_sysv6(&mut asm, &locs, false)
            .expect("parallel move with R8<->R9 cycle must succeed");
        let encoded = asm
            .encode_leaf(BranchRelaxPolicy::FixedRel32)
            .expect("encode parallel entry moves");
        assert!(!encoded.bytes.is_empty());

        // Test compiling a 6-arg leaf kernel where args 0..3 land in R8/R9/R10/R11 and args 4..5
        // land in callee-saved registers.
        let src6 = r#"
fn mix6(%a0: i64, %a1: i64, %a2: i64, %a3: i64, %a4: i64, %a5: i64) -> i64 {
  %x0 = i64.xor %a0, %a4
  %x1 = i64.xor %a1, %a5
  %x2 = i64.add %x0, %x1
  %x3 = i64.add %a2, %a3
  %out = i64.add %x2, %x3
  ret %out
}
"#;
        let art = compile_store_world_ssa_regalloc(src6, None)
            .expect("compile 6-arg leaf kernel with regalloc");
        assert!(!art.text_bytes.is_empty());
        assert_eq!(art.fn_name, "mix6");
    }
}
