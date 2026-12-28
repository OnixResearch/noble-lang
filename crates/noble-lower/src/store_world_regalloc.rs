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
use noble_ssa::nssa_call_ir::{Blake3Hex, CallError, CalleeRegistry, LoadWidth, ScalarBinOp};
use noble_ssa::nssa_store_world_ir::{
    parse_store_world_ssa, parse_store_world_ssa_with_sw_store, MemRegionClass, StoreWidth,
    StoreWorldCalleeStore, StoreWorldSsaProgram, StoreWorldStmt, SwLinkCalleeInput,
    SwLinkInputTable, UnifiedStoreWorldCallee, MAX_SW_STATIC_STACK_BYTES,
};
use noble_ssa::pcc_ssa::hash_pcc_text_bytes;

use crate::nssa_call_emit::{package_linked_pic_elf64_so, ExportedTextSymbol};
use crate::shared_ra::kits::x86_64::PeepholeInst;
use crate::store_world_emit::{
    align_up_16, check_store_world_ssa_len_and_deps, ensure_sw as ensure_regalloc,
    parse_store_world_link_program, CompiledStoreWorldArtifact, SwLinkParamLimit,
};
use crate::store_world_locations::{
    live_before, location_report, no_fold, ConstFold, EmittedLoop, ImageFacts, LocationReport,
    LoopHeadReport, SlotLocation, SlotLocationEntry, LOCATIONS_SCHEMA,
};
use crate::x86_typed::{
    assemble_linked_text, AluOp, AsmProgram, BranchRelaxPolicy, CallSiteId, CondCode, DispKind,
    Gpr, LabelId, MemWidth, RegAllocInst, ShiftOp, SpillDisp, SubWidth, TypedAsmProgram,
    TypedX86Inst, X86EncodeError,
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
const SYSV_ARG_REGS: [Gpr; 6] = [Gpr::Rdi, Gpr::Rsi, Gpr::Rdx, Gpr::Rcx, Gpr::R8, Gpr::R9];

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

trait CompiledCalleeArtifact {
    fn fn_name_owned(&self) -> String;
    fn ssa_blake3_owned(&self) -> String;
    fn raw_linked_text_blake3_owned(&self) -> String;
    fn linked_text_blake3_owned(&self) -> String;
    fn static_stack_bound_bytes_val(&self) -> usize;
    fn linked_text_bytes_owned(&self) -> Vec<u8>;
}

impl CompiledCalleeArtifact for RegallocLinkedArtifact {
    fn fn_name_owned(&self) -> String {
        self.fn_name.clone()
    }
    fn ssa_blake3_owned(&self) -> String {
        self.ssa_blake3.clone()
    }
    fn raw_linked_text_blake3_owned(&self) -> String {
        self.raw_linked_text_blake3.clone()
    }
    fn linked_text_blake3_owned(&self) -> String {
        self.linked_text_blake3.clone()
    }
    fn static_stack_bound_bytes_val(&self) -> usize {
        self.static_stack_bound_bytes
    }
    fn linked_text_bytes_owned(&self) -> Vec<u8> {
        self.linked_text_bytes.clone()
    }
}

impl CompiledCalleeArtifact for CompiledStoreWorldArtifact {
    fn fn_name_owned(&self) -> String {
        self.fn_name.clone()
    }
    fn ssa_blake3_owned(&self) -> String {
        self.ssa_blake3.clone().unwrap_or_default()
    }
    fn raw_linked_text_blake3_owned(&self) -> String {
        self.raw_linked_text_blake3.clone()
    }
    fn linked_text_blake3_owned(&self) -> String {
        self.linked_text_blake3.clone()
    }
    fn static_stack_bound_bytes_val(&self) -> usize {
        self.static_stack_bound_bytes
    }
    fn linked_text_bytes_owned(&self) -> Vec<u8> {
        self.linked_text_bytes.clone()
    }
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

    fn from_compiled_parts(
        callee_idx: usize,
        callee_hash: impl Into<String>,
        arity: usize,
        abi_kind: RegallocCalleeAbiKind,
        name: String,
        ssa_blake3: String,
        raw_text_blake3: String,
        text_blake3: String,
        static_stack_bytes: usize,
        text_bytes: Vec<u8>,
    ) -> Self {
        let callee_hash = callee_hash.into();
        let selector_kind = if callee_hash == raw_text_blake3 {
            RegallocCalleeSelectorKind::RawTextBlake3
        } else {
            RegallocCalleeSelectorKind::SwImportId
        };
        Self {
            callee_idx,
            name,
            selector_kind,
            abi_kind,
            callee_hash,
            ssa_blake3,
            raw_text_blake3,
            text_blake3,
            arity,
            static_stack_bytes,
            text_bytes,
        }
    }

    /// Construct an untrusted link input from a linked register-allocated artifact.
    pub fn from_regalloc_linked(
        callee_idx: usize,
        callee_hash: impl Into<String>,
        arity: usize,
        art: &RegallocLinkedArtifact,
    ) -> Self {
        Self::from_artifact(
            callee_idx,
            callee_hash,
            arity,
            RegallocCalleeAbiKind::RegallocStoreWorld,
            art,
        )
    }

    /// Construct an untrusted link input from a canonical stack-ABI `StoreWorld` artifact.
    pub fn from_stack_store_world(
        callee_idx: usize,
        callee_hash: impl Into<String>,
        arity: usize,
        art: &CompiledStoreWorldArtifact,
    ) -> Self {
        Self::from_artifact(
            callee_idx,
            callee_hash,
            arity,
            RegallocCalleeAbiKind::StackStoreWorld,
            art,
        )
    }

    fn from_artifact<A: CompiledCalleeArtifact>(
        callee_idx: usize,
        callee_hash: impl Into<String>,
        arity: usize,
        abi_kind: RegallocCalleeAbiKind,
        art: &A,
    ) -> Self {
        Self::from_compiled_parts(
            callee_idx,
            callee_hash,
            arity,
            abi_kind,
            art.fn_name_owned(),
            art.ssa_blake3_owned(),
            art.raw_linked_text_blake3_owned(),
            art.linked_text_blake3_owned(),
            art.static_stack_bound_bytes_val(),
            art.linked_text_bytes_owned(),
        )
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
            Some(h) => (
                RegallocCalleeSelectorKind::SwImportId,
                h.as_str().to_string(),
            ),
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
    let saved_u32 = u32::try_from(saved_callee_regs_len).unwrap_or(u32::MAX);
    if noble_verified_cores::lower_core::check_codegen_frame_and_isa_align(
        0,
        u64::MAX,
        frame_bytes as u64,
        8,
    )
    .is_err()
        || noble_verified_cores::lower_core::check_regalloc_and_superopt_budget(
            saved_u32,
            u32::MAX,
            saved_u32,
            saved_u32,
            frame_bytes.is_multiple_of(8),
        )
        .is_err()
    {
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
            CallError::new("E_REGALLOC_STACK_OVERFLOW", "frame stack size overflow")
        })?
    } else {
        0
    };
    let caller_stack_bytes = saved_bytes
        .checked_add(frame_stack_bytes)
        .ok_or_else(|| CallError::new("E_REGALLOC_STACK_OVERFLOW", "caller stack size overflow"))?;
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

pub(crate) fn size_reduction_pct(baseline: usize, actual: usize) -> f64 {
    if baseline > 0 {
        ((baseline as f64 - actual as f64) * 100.0) / (baseline as f64)
    } else {
        0.0
    }
}

/// Construct the clean CLI JSON summary comparing register-allocated codegen against baseline.
pub fn build_regalloc_cli_output(
    artifact: &RegallocStoreWorldArtifact,
    baseline_text_len: usize,
    baseline_frame_bytes: usize,
    outputs: RegallocCliOutputs,
) -> RegallocCliOutput {
    let size_reduction_pct = size_reduction_pct(baseline_text_len, artifact.text_len);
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
    let caller_size_reduction_pct = size_reduction_pct(baseline_caller_len, artifact.caller_len);
    let linked_size_reduction_pct =
        size_reduction_pct(baseline_linked_text_len, artifact.linked_text_len);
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

pub(crate) fn is_cmp_op(op: ScalarBinOp) -> bool {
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

pub(crate) fn flatten_pairs<'a>(stmt: &'a StoreWorldStmt, out: &mut Vec<&'a StoreWorldStmt>) {
    match stmt {
        StoreWorldStmt::Pair(a, b) => {
            flatten_pairs(a, out);
            flatten_pairs(b, out);
        }
        StoreWorldStmt::Nop => {}
        other => out.push(other),
    }
}

pub(crate) fn visit_if_bodies<'a>(
    then_body: &'a StoreWorldStmt,
    else_body: &'a StoreWorldStmt,
    mut f: impl FnMut(&'a StoreWorldStmt),
) {
    f(then_body);
    f(else_body);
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
pub(crate) fn compute_uevar_mustdef(
    stmt: &StoreWorldStmt,
) -> (BTreeSet<usize>, BTreeSet<usize>, bool) {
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
        StoreWorldStmt::BinOp {
            dst,
            lhs: a,
            rhs: b,
            ..
        }
        | StoreWorldStmt::Load {
            dst,
            base: a,
            idx: b,
            ..
        }
        | StoreWorldStmt::LoadBE {
            dst,
            base: a,
            idx: b,
            ..
        } => {
            ue.insert(*a);
            ue.insert(*b);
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
            let (mut ue_a, mut md_a, brk_a) = compute_uevar_mustdef(a);
            let (ue_b, md_b, brk_b) = compute_uevar_mustdef(b);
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
            let (ue_t, md_t, brk_t) = compute_uevar_mustdef(then_body);
            let (ue_e, md_e, brk_e) = compute_uevar_mustdef(else_body);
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
            let (ue_b, _md_b, _brk_b) = compute_uevar_mustdef(body);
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

    fn note_step(&mut self, reads: &[usize], write: Option<usize>, weight: u64, in_cf: bool) {
        let p = self.pos;
        self.pos += 1;
        for &r in reads {
            self.note_read(r, weight, p);
        }
        if let Some(w) = write {
            self.note_write(w, weight, in_cf, p);
        }
    }

    fn walk(&mut self, stmt: &StoreWorldStmt, loop_depth: u32, in_cf: bool) {
        let weight = 1u64 << (loop_depth.min(4) * 3);
        match stmt {
            StoreWorldStmt::Nop => {}
            StoreWorldStmt::SetConst { dst, .. } => self.note_step(&[], Some(*dst), weight, in_cf),
            StoreWorldStmt::Copy { dst, src } => self.note_step(&[*src], Some(*dst), weight, in_cf),
            StoreWorldStmt::BinOp {
                dst,
                lhs: a,
                rhs: b,
                ..
            }
            | StoreWorldStmt::Load {
                dst,
                base: a,
                idx: b,
                ..
            }
            | StoreWorldStmt::LoadBE {
                dst,
                base: a,
                idx: b,
                ..
            } => self.note_step(&[*a, *b], Some(*dst), weight, in_cf),
            StoreWorldStmt::Store { base, idx, val, .. }
            | StoreWorldStmt::StoreBE { base, idx, val, .. } => {
                self.note_step(&[*base, *idx, *val], None, weight, in_cf)
            }
            StoreWorldStmt::Call { dst, args, .. } | StoreWorldStmt::CallSW { dst, args, .. } => {
                self.note_step(args, Some(*dst), weight, in_cf)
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
                let (upward_exposed, _, _) = compute_uevar_mustdef(body);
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

pub(crate) fn visit_stmt_read_slots(
    stmt: &StoreWorldStmt,
    include_for_iter: bool,
    on_slot: &mut impl FnMut(usize),
) {
    match stmt {
        StoreWorldStmt::Nop | StoreWorldStmt::SetConst { .. } => {}
        StoreWorldStmt::Copy { src, .. } => on_slot(*src),
        StoreWorldStmt::BinOp { lhs, rhs, .. } => {
            on_slot(*lhs);
            on_slot(*rhs);
        }
        StoreWorldStmt::Load { base, idx, .. } | StoreWorldStmt::LoadBE { base, idx, .. } => {
            on_slot(*base);
            on_slot(*idx);
        }
        StoreWorldStmt::Store { base, idx, val, .. }
        | StoreWorldStmt::StoreBE { base, idx, val, .. } => {
            on_slot(*base);
            on_slot(*idx);
            on_slot(*val);
        }
        StoreWorldStmt::Call { args, .. } | StoreWorldStmt::CallSW { args, .. } => {
            for &a in args {
                on_slot(a);
            }
        }
        StoreWorldStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => {
            on_slot(*cond);
            visit_stmt_read_slots(then_body, include_for_iter, on_slot);
            visit_stmt_read_slots(else_body, include_for_iter, on_slot);
        }
        StoreWorldStmt::ForLoop {
            count_slot,
            iter_slot,
            body,
        } => {
            on_slot(*count_slot);
            if include_for_iter {
                on_slot(*iter_slot);
            }
            visit_stmt_read_slots(body, include_for_iter, on_slot);
        }
        StoreWorldStmt::BreakIf { cond_slot } => on_slot(*cond_slot),
        StoreWorldStmt::Pair(a, b) => {
            visit_stmt_read_slots(a, include_for_iter, on_slot);
            visit_stmt_read_slots(b, include_for_iter, on_slot);
        }
    }
}

fn mark_reads_in_stmt(stmt: &StoreWorldStmt, seen_read: &mut [bool]) {
    visit_stmt_read_slots(stmt, true, &mut |s| {
        if s < seen_read.len() {
            seen_read[s] = true;
        }
    });
}

fn collect_top_level_consts(
    stmt: &StoreWorldStmt,
    analysis: &SlotAnalysis,
    min_non_arg_slot: usize,
    seen_read: &mut [bool],
    consts: &mut [Option<u64>],
) {
    let mut seq = Vec::new();
    flatten_pairs(stmt, &mut seq);
    for s_stmt in seq {
        match s_stmt {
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
}

fn can_fuse_cmp_slot(
    op: ScalarBinOp,
    dst: usize,
    cond_slot: usize,
    min_non_arg_slot: usize,
    ret_slot: usize,
    fused_len: usize,
    analysis: &SlotAnalysis,
) -> bool {
    is_cmp_op(op)
        && dst == cond_slot
        && dst >= min_non_arg_slot
        && dst != ret_slot
        && dst < fused_len
        && analysis.writes[dst] == 1
        && analysis.reads[dst] == 1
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
            if let StoreWorldStmt::BinOp { op, dst, .. } = seq[i] {
                let target = match seq[i + 1] {
                    StoreWorldStmt::IfNz {
                        cond,
                        then_body,
                        else_body,
                    } => Some((*cond, Some((then_body.as_ref(), else_body.as_ref())))),
                    StoreWorldStmt::BreakIf { cond_slot } => Some((*cond_slot, None)),
                    _ => None,
                };
                if let Some((cond_slot, bodies)) = target {
                    if can_fuse_cmp_slot(
                        *op,
                        *dst,
                        cond_slot,
                        min_non_arg_slot,
                        ret_slot,
                        fused.len(),
                        analysis,
                    ) {
                        fused[*dst] = true;
                        if let Some((tb, eb)) = bodies {
                            collect_fused_conds(tb, analysis, min_non_arg_slot, ret_slot, fused);
                            collect_fused_conds(eb, analysis, min_non_arg_slot, ret_slot, fused);
                        }
                        i += 2;
                        continue;
                    }
                }
            }
        }
        match seq[i] {
            StoreWorldStmt::IfNz {
                then_body,
                else_body,
                ..
            } => visit_if_bodies(then_body, else_body, |b| {
                collect_fused_conds(b, analysis, min_non_arg_slot, ret_slot, fused);
            }),
            StoreWorldStmt::ForLoop { body, .. } => {
                collect_fused_conds(body, analysis, min_non_arg_slot, ret_slot, fused);
            }
            _ => {}
        }
        i += 1;
    }
}

pub(crate) fn intervals_overlap(a: (usize, usize), b: (usize, usize)) -> bool {
    a.0 <= b.1 && b.0 <= a.1
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum CommonSlotLoc {
    Reg(Gpr),
    Stack(u32),
    Const(u64),
    Folded,
    Dead,
}

impl CommonSlotLoc {
    pub(crate) fn const_value(self) -> Option<u64> {
        match self {
            CommonSlotLoc::Const(value) => Some(value),
            CommonSlotLoc::Reg(_)
            | CommonSlotLoc::Stack(_)
            | CommonSlotLoc::Folded
            | CommonSlotLoc::Dead => None,
        }
    }

    pub(crate) fn report_location(self) -> SlotLocation {
        match self {
            CommonSlotLoc::Reg(r) => SlotLocation::Reg {
                reg: r.name().to_string(),
            },
            CommonSlotLoc::Stack(off) => SlotLocation::Stack { rbp_offset: off },
            CommonSlotLoc::Const(value) => SlotLocation::Const { value },
            CommonSlotLoc::Folded => SlotLocation::Folded,
            CommonSlotLoc::Dead => SlotLocation::Dead,
        }
    }
}

fn try_assign_interval(
    intervals: &mut Vec<(usize, (usize, usize))>,
    slot: usize,
    interval: (usize, usize),
    analysis: &SlotAnalysis,
    emit_mode: RegallocEmitMode,
    is_call_preserved: bool,
) -> bool {
    if intervals.iter().all(|&(other_slot, other_iv)| {
        !slots_conflict_for_location(
            slot,
            interval,
            other_slot,
            other_iv,
            analysis,
            emit_mode,
            is_call_preserved,
        )
    }) {
        intervals.push((slot, interval));
        true
    } else {
        false
    }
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
    fn to_common(self) -> CommonSlotLoc {
        match self {
            SlotLoc::Reg(r) => CommonSlotLoc::Reg(r),
            SlotLoc::Stack(off) => CommonSlotLoc::Stack(off),
            SlotLoc::Const(v) => CommonSlotLoc::Const(v),
            SlotLoc::FusedCond => CommonSlotLoc::Folded,
            SlotLoc::Dead => CommonSlotLoc::Dead,
        }
    }

    fn const_value(self) -> Option<u64> {
        self.to_common().const_value()
    }

    fn report_location(self) -> SlotLocation {
        self.to_common().report_location()
    }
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
        StoreWorldStmt::Pair(a, b) => sw_slot_not_written(slot, a) && sw_slot_not_written(slot, b),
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

fn canonical_evict_same_loc(
    slot_locs: &[SlotLoc],
    dst: usize,
    valid: &BTreeSet<usize>,
) -> BTreeSet<usize> {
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

fn canonical_filter_call_preserved(
    slot_locs: &[SlotLoc],
    valid: &BTreeSet<usize>,
) -> BTreeSet<usize> {
    valid
        .iter()
        .copied()
        .filter(|&s| {
            slot_locs
                .get(s)
                .is_some_and(|&loc| slot_loc_is_call_preserved(loc))
        })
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
                format!(
                    "CanonicalLinkedPcc valid-slot flow check failed: slot {s} not valid at read"
                ),
            ))
        }
    };
    let require_writable = |dst: usize| -> Result<(), CallError> {
        match slot_locs.get(dst).copied() {
            Some(SlotLoc::Reg(_)) | Some(SlotLoc::Stack(_)) => Ok(()),
            other => Err(CallError::new(
                "E_REGALLOC_CANONICAL_FLOW",
                format!(
                    "CanonicalLinkedPcc destination slot {dst} has non-writable home {other:?}"
                ),
            )),
        }
    };
    match stmt {
        StoreWorldStmt::Nop => Ok(valid.clone()),
        StoreWorldStmt::SetConst { dst, imm } => match slot_locs.get(*dst).copied() {
            Some(SlotLoc::Const(c)) => {
                ensure_regalloc(c == *imm, "E_REGALLOC_CANONICAL_FLOW", || {
                    format!("CanonicalLinkedPcc constant slot {dst} mismatch ({c} != {imm})")
                })?;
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
            require_canonical_ram(*rc, "loads")?;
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
            require_canonical_ram(*rc, "stores")?;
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
            check_for_loop_slots(
                *count_slot,
                *iter_slot,
                body,
                "E_REGALLOC_CANONICAL_FLOW",
                "CanonicalLinkedPcc ",
            )?;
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
            let valid_body_out = canonical_check_stmt_valid_flow(
                slot_locs,
                body,
                &inner_loop_inv,
                Some(&inner_loop_inv),
            )?;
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
                    format!(
                        "CanonicalLinkedPcc prologue arg {arg_idx} has non-writable home {other:?}"
                    ),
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
        } => require_ram_region(*rc, || {
            format!(
                "regalloc backend refuses unsupported memory region class `{rc:?}` (only Ram is supported)"
            )
        }),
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
            collect_call_liveness(
                a,
                base_ord,
                &mid,
                loop_exit_live,
                per_call,
                loop_call_preserved,
            )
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
    ensure_regalloc(num_slots >= 4, "E_REGALLOC_INVALID_SLOTS", || {
        format!("num_slots ({num_slots}) must be >= 4")
    })?;
    ensure_regalloc(
        prog.arity <= SYSV_ARG_REGS.len() && prog.arity <= num_slots,
        "E_REGALLOC_ARITY_MISMATCH",
        || format!("arity ({}) invalid for num_slots ({num_slots})", prog.arity),
    )?;
    ensure_regalloc(ret_slot < num_slots, "E_REGALLOC_INVALID_RET", || {
        format!("ret_slot ({ret_slot}) >= num_slots ({num_slots})")
    })?;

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
        let must_preserve_across_call = live_across_any_call.is_some_and(|set| set.contains(&slot));
        let interval = (analysis.first_pos[slot], analysis.last_pos[slot]);
        let mut assigned_reg = None;
        for (reg_idx, intervals) in reg_intervals.iter_mut().enumerate() {
            let candidate_reg = ALLOCATABLE_REGS[reg_idx];
            if must_preserve_across_call && !candidate_reg.is_callee_saved() {
                continue;
            }
            let is_cp = candidate_reg.is_callee_saved();
            if try_assign_interval(intervals, slot, interval, &analysis, emit_mode, is_cp) {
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
                if try_assign_interval(intervals, slot, interval, &analysis, emit_mode, true) {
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
                CallError::new(
                    "E_REGALLOC_FRAME_OVERFLOW",
                    "spill stack offset exceeds u32",
                )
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
            ensure_regalloc(
                slot_loc_is_call_preserved(loc),
                "E_REGALLOC_LIVE_CALLER_SAVED",
                || {
                    format!(
                        "slot {slot} is live across a call site but assigned non-preserved location {loc:?}"
                    )
                },
            )?;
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
    let raw_frame = spill_frame_slots
        .checked_mul(8)
        .ok_or_else(|| CallError::new("E_REGALLOC_FRAME_OVERFLOW", "frame size overflow"))?;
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

pub(crate) fn fits_i32(v: u64) -> Option<i32> {
    let signed = i64::from_ne_bytes(v.to_ne_bytes());
    let imm = i32::try_from(signed).ok()?;
    if u64::from_ne_bytes(i64::from(imm).to_ne_bytes()) == v {
        Some(imm)
    } else {
        None
    }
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

fn emit_adjust_rsp(asm: &mut AsmProgram, op: AluOp, bytes: usize) -> Result<(), CallError> {
    if bytes == 0 {
        return Ok(());
    }
    if let Ok(imm8) = i8::try_from(bytes) {
        asm.push(RegAllocInst::AluRI8 {
            op,
            dst: Gpr::Rsp,
            imm8,
        });
    } else {
        let imm32 = i32::try_from(bytes)
            .map_err(|_| CallError::new("E_REGALLOC_FRAME_OVERFLOW", "frame_bytes exceeds i32"))?;
        asm.push(RegAllocInst::AluRI32 {
            op,
            dst: Gpr::Rsp,
            imm32,
        });
    }
    Ok(())
}

/// `mov dst, src` (64-bit; emits 0 instructions if `dst == src`).
pub(crate) fn emit_mov_rr(asm: &mut AsmProgram, dst: Gpr, src: Gpr) {
    if dst == src {
        return;
    }
    asm.push(RegAllocInst::MovRR { dst, src });
}

/// Compact 64-bit immediate materialization into `dst`.
pub(crate) fn emit_mov_imm(asm: &mut AsmProgram, dst: Gpr, imm: u64) {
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

fn check_canonical_spill_offset(off: u32, op_kind: &str) -> Result<(), CallError> {
    ensure_regalloc(
        off >= 8 && (off as usize) <= MAX_CANONICAL_LINKED_FRAME_BYTES && off.is_multiple_of(8),
        "E_REGALLOC_FRAME_OVERFLOW",
        || {
            format!(
                "canonical spill {op_kind} offset {off} must be 8-byte aligned in 8..={MAX_CANONICAL_LINKED_FRAME_BYTES}"
            )
        },
    )
}

/// Canonical spill load matching `X86_64RegAllocLinkedSem.loadSpillInst` bit-for-bit:
/// - `8..=120`: 4-byte `[rbp - disp8]` (`0x88..=0xf8`)
/// - `128`: 4-byte `[rbp - 128]` (`0x80`)
/// - `136..=32768`: 7-byte `[rbp - disp32]` (`mod=10, rm=5`, exact 32-bit two's-complement negation).
fn emit_load_stack_canonical(asm: &mut AsmProgram, dst: Gpr, off: u32) -> Result<(), CallError> {
    check_canonical_spill_offset(off, "load")?;
    let inst = RegAllocInst::load_spill_for_offset(dst, off).map_err(map_encode_error)?;
    asm.push(inst);
    Ok(())
}

/// Canonical spill store matching `X86_64RegAllocLinkedSem.storeSpillInst` bit-for-bit.
fn emit_store_stack_canonical(asm: &mut AsmProgram, off: u32, src: Gpr) -> Result<(), CallError> {
    check_canonical_spill_offset(off, "store")?;
    let inst = RegAllocInst::store_spill_for_offset(off, src).map_err(map_encode_error)?;
    asm.push(inst);
    Ok(())
}

fn require_ram_region(
    rc: MemRegionClass,
    detail: impl FnOnce() -> String,
) -> Result<(), CallError> {
    if rc != MemRegionClass::Ram {
        return Err(CallError::new("E_REGALLOC_UNSUPPORTED_EFFECT", detail()));
    }
    Ok(())
}

fn require_canonical_ram(rc: MemRegionClass, op_kind: &str) -> Result<(), CallError> {
    require_ram_region(rc, || {
        format!("CanonicalLinkedPcc only supports Ram {op_kind}")
    })
}

pub(crate) fn check_for_loop_slots(
    count_slot: usize,
    iter_slot: usize,
    body: &StoreWorldStmt,
    code: &'static str,
    prefix: &str,
) -> Result<(), CallError> {
    if iter_slot == count_slot
        || !sw_slot_not_written(count_slot, body)
        || !sw_slot_not_written(iter_slot, body)
    {
        return Err(CallError::new(
            code,
            format!(
                "{prefix}forLoop requires distinct unwritten count ({count_slot}) and iter ({iter_slot})"
            ),
        ));
    }
    Ok(())
}

pub(crate) fn emit_branch_bodies_with<C, I: TypedX86Inst>(
    ctx: &mut C,
    asm_mut: fn(&mut C) -> &mut TypedAsmProgram<I>,
    then_empty: bool,
    else_empty: bool,
    jcc_if_false: CondCode,
    jcc_if_true: CondCode,
    emit_then: impl FnOnce(&mut C) -> Result<(), CallError>,
    emit_else: impl FnOnce(&mut C) -> Result<(), CallError>,
) -> Result<(), CallError> {
    if else_empty {
        let end_label = asm_mut(ctx).new_label();
        asm_mut(ctx).jcc(jcc_if_false, end_label);
        emit_then(ctx)?;
        asm_mut(ctx).bind_label(end_label);
    } else if then_empty {
        let end_label = asm_mut(ctx).new_label();
        asm_mut(ctx).jcc(jcc_if_true, end_label);
        emit_else(ctx)?;
        asm_mut(ctx).bind_label(end_label);
    } else {
        let else_label = asm_mut(ctx).new_label();
        let end_label = asm_mut(ctx).new_label();
        asm_mut(ctx).jcc(jcc_if_false, else_label);
        emit_then(ctx)?;
        asm_mut(ctx).jmp(end_label);
        asm_mut(ctx).bind_label(else_label);
        emit_else(ctx)?;
        asm_mut(ctx).bind_label(end_label);
    }
    Ok(())
}

fn emit_adjust_rsp_canonical(
    asm: &mut AsmProgram,
    op: AluOp,
    bytes: usize,
) -> Result<(), CallError> {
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
            op,
            dst: Gpr::Rsp,
            imm8: bytes as i8,
        });
    } else {
        asm.push(RegAllocInst::AluRI32 {
            op,
            dst: Gpr::Rsp,
            imm32: bytes as i32,
        });
    }
    Ok(())
}

fn canonical_slot_loc_err(action: &str, loc: SlotLoc) -> CallError {
    CallError::new(
        "E_REGALLOC_CANONICAL_SLOT_LOC",
        format!("CanonicalLinkedPcc cannot {action} {loc:?}"),
    )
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
        SlotLoc::Dead | SlotLoc::FusedCond => {
            Err(canonical_slot_loc_err("load non-canonical location", loc))
        }
    }
}

fn emit_store_loc_canonical(asm: &mut AsmProgram, src: Gpr, loc: SlotLoc) -> Result<(), CallError> {
    match loc {
        SlotLoc::Reg(r) => {
            emit_mov_rr(asm, r, src);
            Ok(())
        }
        SlotLoc::Stack(off) => emit_store_stack_canonical(asm, off, src),
        SlotLoc::Const(_) | SlotLoc::Dead | SlotLoc::FusedCond => Err(canonical_slot_loc_err(
            "store to non-writable location",
            loc,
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

fn emit_bswap_mem_width(asm: &mut AsmProgram, width: MemWidth, reg: Gpr) {
    match width {
        MemWidth::U8 => {}
        MemWidth::U16 => asm.push(RegAllocInst::Bswap16Reg(reg)),
        MemWidth::U32 => asm.push(RegAllocInst::Bswap32Reg(reg)),
        MemWidth::U64 => asm.push(RegAllocInst::Bswap64Reg(reg)),
    }
}

fn emit_bswap_load_canonical(asm: &mut AsmProgram, width: LoadWidth) {
    emit_bswap_mem_width(asm, load_width_to_mem(width), Gpr::Rax);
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

fn emit_bswap_store(asm: &mut AsmProgram, width: StoreWidth, reg: Gpr) {
    emit_bswap_mem_width(asm, store_width_to_mem(width), reg);
}

/// ALU register-to-register (`op dst, src`).
fn emit_alu_rr(asm: &mut AsmProgram, op: AluOp, dst: Gpr, src: Gpr) {
    asm.push(RegAllocInst::AluRR { op, dst, src });
}

/// ALU register-immediate (`op dst, imm8/imm32`).
pub(crate) fn emit_alu_ri(asm: &mut AsmProgram, op: AluOp, dst: Gpr, imm: i32) {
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
pub(crate) fn emit_cmp_ri(asm: &mut AsmProgram, lhs: Gpr, imm: i32) {
    if let Ok(imm8) = i8::try_from(imm) {
        asm.push(RegAllocInst::CmpRI8 { lhs, imm8 });
    } else {
        asm.push(RegAllocInst::CmpRI32 { lhs, imm32: imm });
    }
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

/// `cmp qword ptr [rbp - disp], imm32_sext` (`imm8` compact form when in `i8`).
pub(crate) fn emit_cmp_spill_disp_imm(asm: &mut AsmProgram, disp: SpillDisp, imm: i32) {
    if let Ok(imm8) = i8::try_from(imm) {
        asm.push(RegAllocInst::CmpSpillImm8 { disp, imm8 });
    } else {
        asm.push(RegAllocInst::CmpSpillImm32 { disp, imm32: imm });
    }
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
    emit_cmp_spill_disp_imm(asm, disp, imm);
    Ok(())
}

/// `setcc al; movzx dst32, al` (zero-extends 0/1 into 64-bit `dst`).
fn emit_setcc_to_reg(asm: &mut AsmProgram, cc: CondCode, dst: Gpr) {
    asm.push(RegAllocInst::SetccAl(cc));
    asm.push(RegAllocInst::MovzxAl { dst });
}

/// In-place big-endian byte swap on `reg` for `width`.
fn emit_bswap_load(asm: &mut AsmProgram, width: LoadWidth, reg: Gpr) {
    emit_bswap_mem_width(asm, load_width_to_mem(width), reg);
}

pub(crate) fn load_width_to_mem(width: LoadWidth) -> MemWidth {
    match width {
        LoadWidth::U8 => MemWidth::U8,
        LoadWidth::U16 => MemWidth::U16,
        LoadWidth::U32 => MemWidth::U32,
        LoadWidth::U64 => MemWidth::U64,
    }
}

pub(crate) fn store_width_to_mem(width: StoreWidth) -> MemWidth {
    match width {
        StoreWidth::U8 => MemWidth::U8,
        StoreWidth::U16 => MemWidth::U16,
        StoreWidth::U32 => MemWidth::U32,
        StoreWidth::U64 => MemWidth::U64,
    }
}

pub(crate) fn alu_op_and_commutative(op: ScalarBinOp) -> (AluOp, bool) {
    match op {
        ScalarBinOp::Add => (AluOp::Add, true),
        ScalarBinOp::Bor => (AluOp::Bor, true),
        ScalarBinOp::Band => (AluOp::Band, true),
        ScalarBinOp::Sub => (AluOp::Sub, false),
        ScalarBinOp::Bxor => (AluOp::Bxor, true),
        _ => unreachable!("handled in emit_binop"),
    }
}

pub(crate) fn slot_loc_checked<T: Copy>(
    locs: &[T],
    slot: usize,
    err_code: &'static str,
) -> Result<T, CallError> {
    locs.get(slot).copied().ok_or_else(|| {
        CallError::new(
            err_code,
            format!("slot {slot} out of bounds (num_slots={})", locs.len()),
        )
    })
}

pub(crate) fn require_leaf_store_world(
    prog: &StoreWorldSsaProgram,
    code: &'static str,
    fn_label: &str,
) -> Result<(), CallError> {
    if prog.body().call_count() > 0 {
        return Err(CallError::new(
            code,
            format!(
                "function `{}` has {} call sites; {fn_label} supports leaf programs only",
                prog.fn_name(),
                prog.body().call_count()
            ),
        ));
    }
    Ok(())
}

pub(crate) trait IntoCommonSlotLoc: Copy {
    fn into_common(self) -> CommonSlotLoc;
}

impl IntoCommonSlotLoc for SlotLoc {
    fn into_common(self) -> CommonSlotLoc {
        self.to_common()
    }
}

pub(crate) fn parse_and_compile_store_world_ssa<A>(
    ssa_src: &str,
    fn_name_override: Option<&str>,
    compile: impl FnOnce(&StoreWorldSsaProgram) -> Result<A, CallError>,
    rebind_fields: impl FnOnce(
        &mut A,
    ) -> (
        &mut String,
        &mut String,
        &mut String,
        &[u8],
        &mut Vec<u8>,
        &mut String,
    ),
) -> Result<A, CallError> {
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let parsed = parse_store_world_ssa(ssa_src, &reg)?;
    let mut art = compile(&parsed)?;
    if let Some(custom) = fn_name_override.map(str::trim).filter(|s| !s.is_empty()) {
        let (fn_name, meta_name, loc_name, text_bytes, elf_bytes, elf_blake3) =
            rebind_fields(&mut art);
        if custom != fn_name.as_str() {
            *fn_name = custom.to_string();
            *meta_name = custom.to_string();
            *loc_name = custom.to_string();
            *elf_bytes = package_linked_pic_elf64_so(custom, text_bytes, &[])?;
            *elf_blake3 = blake3::hash(elf_bytes).to_hex().to_string();
        }
    }
    Ok(art)
}

pub(crate) fn emit_frame_prologue<I: crate::x86_typed::TypedX86Inst>(
    asm: &mut TypedAsmProgram<I>,
    saved_callee_regs: &[Gpr],
    frame_bytes: usize,
    emit_push_op: impl Fn(&mut TypedAsmProgram<I>, Gpr),
    emit_mov_rr_op: impl Fn(&mut TypedAsmProgram<I>, Gpr, Gpr),
    emit_sub_rsp_op: impl FnOnce(&mut TypedAsmProgram<I>, usize) -> Result<(), CallError>,
) -> Result<(), CallError> {
    for &reg in saved_callee_regs {
        emit_push_op(asm, reg);
    }
    if frame_bytes > 0 {
        emit_push_op(asm, Gpr::Rbp);
        emit_mov_rr_op(asm, Gpr::Rbp, Gpr::Rsp);
        emit_sub_rsp_op(asm, frame_bytes)?;
    }
    Ok(())
}

pub(crate) trait CommonSlotEmitter {
    type Inst: PeepholeInst;
    type Slot: IntoCommonSlotLoc;
    fn asm_mut(&mut self) -> &mut TypedAsmProgram<Self::Inst>;
    fn slot_locs(&self) -> &[Self::Slot];
    fn err_codes(&self) -> (&'static str, &'static str, &'static str);
    fn on_mov32_zext(&mut self) {}
}

fn emit_base_inst<E: CommonSlotEmitter>(e: &mut E, inst: RegAllocInst) {
    e.asm_mut().push(E::Inst::from_base_regalloc(inst));
}

fn emit_mov_rr_common<E: CommonSlotEmitter>(e: &mut E, dst: Gpr, src: Gpr) {
    if dst != src {
        emit_base_inst(e, RegAllocInst::MovRR { dst, src });
    }
}

fn emit_mov_imm_common<E: CommonSlotEmitter>(e: &mut E, dst: Gpr, imm: u64) {
    if imm == 0 {
        emit_base_inst(e, RegAllocInst::XorSelf32 { dst });
        e.on_mov32_zext();
    } else if let Ok(imm32) = u32::try_from(imm) {
        emit_base_inst(e, RegAllocInst::MovImm32Z { dst, imm: imm32 });
        e.on_mov32_zext();
    } else if let Some(s32) = fits_i32(imm) {
        emit_base_inst(e, RegAllocInst::MovImm32S { dst, imm: s32 });
    } else {
        emit_base_inst(e, RegAllocInst::MovImm64 { dst, imm });
    }
}

fn emit_load_stack_common<E: CommonSlotEmitter>(
    e: &mut E,
    dst: Gpr,
    off: u32,
) -> Result<(), CallError> {
    let (_, _, frame_code) = e.err_codes();
    if off == 0 {
        return Err(CallError::new(frame_code, "spill offset must be >= 8"));
    }
    let inst = RegAllocInst::load_spill_for_offset(dst, off)
        .map_err(|err| CallError::new(frame_code, err.to_string()))?;
    emit_base_inst(e, inst);
    Ok(())
}

fn emit_store_stack_common<E: CommonSlotEmitter>(
    e: &mut E,
    off: u32,
    src: Gpr,
) -> Result<(), CallError> {
    let (_, _, frame_code) = e.err_codes();
    if off == 0 {
        return Err(CallError::new(frame_code, "spill offset must be >= 8"));
    }
    let inst = RegAllocInst::store_spill_for_offset(off, src)
        .map_err(|err| CallError::new(frame_code, err.to_string()))?;
    emit_base_inst(e, inst);
    Ok(())
}

fn common_loc_of<E: CommonSlotEmitter>(e: &E, slot: usize) -> Result<CommonSlotLoc, CallError> {
    let (oob_code, _, _) = e.err_codes();
    slot_loc_checked(e.slot_locs(), slot, oob_code).map(IntoCommonSlotLoc::into_common)
}

pub(crate) fn materialize_in_reg_common<E: CommonSlotEmitter>(
    e: &mut E,
    slot: usize,
    scratch: Gpr,
) -> Result<Gpr, CallError> {
    match common_loc_of(e, slot)? {
        CommonSlotLoc::Reg(r) => Ok(r),
        CommonSlotLoc::Stack(off) => {
            emit_load_stack_common(e, scratch, off)?;
            Ok(scratch)
        }
        CommonSlotLoc::Const(imm) => {
            emit_mov_imm_common(e, scratch, imm);
            Ok(scratch)
        }
        CommonSlotLoc::Dead | CommonSlotLoc::Folded => {
            let (_, dead_code, _) = e.err_codes();
            Err(CallError::new(
                dead_code,
                format!("internal error: direct read of non-materialized slot {slot}"),
            ))
        }
    }
}

pub(crate) fn emit_load_slot_into_common<E: CommonSlotEmitter>(
    e: &mut E,
    slot: usize,
    dst: Gpr,
) -> Result<(), CallError> {
    match common_loc_of(e, slot)? {
        CommonSlotLoc::Reg(r) => emit_mov_rr_common(e, dst, r),
        CommonSlotLoc::Stack(off) => emit_load_stack_common(e, dst, off)?,
        CommonSlotLoc::Const(imm) => emit_mov_imm_common(e, dst, imm),
        CommonSlotLoc::Dead | CommonSlotLoc::Folded => {
            let (_, dead_code, _) = e.err_codes();
            return Err(CallError::new(
                dead_code,
                format!("internal error: load of non-materialized slot {slot}"),
            ));
        }
    }
    Ok(())
}

pub(crate) fn emit_store_reg_to_slot_common<E: CommonSlotEmitter>(
    e: &mut E,
    dst_slot: usize,
    src: Gpr,
) -> Result<(), CallError> {
    match common_loc_of(e, dst_slot)? {
        CommonSlotLoc::Reg(r) => emit_mov_rr_common(e, r, src),
        CommonSlotLoc::Stack(off) => emit_store_stack_common(e, off, src)?,
        CommonSlotLoc::Dead | CommonSlotLoc::Const(_) | CommonSlotLoc::Folded => {}
    }
    Ok(())
}

pub(crate) fn resolve_const_or_stack_index_common<E: CommonSlotEmitter>(
    e: &mut E,
    base_reg: Gpr,
    idx_slot: usize,
    on_disp_folded: impl FnOnce(&mut E),
) -> Result<(Gpr, Option<Gpr>, i32), CallError> {
    match common_loc_of(e, idx_slot)? {
        CommonSlotLoc::Const(c) => {
            if let Some(disp) = fits_i32(c) {
                on_disp_folded(e);
                Ok((base_reg, None, disp))
            } else {
                emit_mov_imm_common(e, Gpr::Rcx, c);
                Ok((base_reg, Some(Gpr::Rcx), 0))
            }
        }
        CommonSlotLoc::Reg(ir) => Ok((base_reg, Some(ir), 0)),
        CommonSlotLoc::Stack(off) => {
            emit_load_stack_common(e, Gpr::Rcx, off)?;
            Ok((base_reg, Some(Gpr::Rcx), 0))
        }
        CommonSlotLoc::Dead | CommonSlotLoc::Folded => {
            let (_, dead_code, _) = e.err_codes();
            Err(CallError::new(
                dead_code,
                format!("internal error: read of non-materialized index slot {idx_slot}"),
            ))
        }
    }
}

pub(crate) fn emit_alu_reg_dst_common<E: CommonSlotEmitter>(
    e: &mut E,
    dr: Gpr,
    lhs: usize,
    rhs: usize,
    lhs_loc: CommonSlotLoc,
    rhs_loc: CommonSlotLoc,
    commutative: bool,
    emit_ri: impl FnOnce(&mut E, Gpr, i32),
    emit_rr: impl Fn(&mut E, Gpr, Gpr),
) -> Result<bool, CallError> {
    let imm_pair = match rhs_loc {
        CommonSlotLoc::Const(c) => fits_i32(c).map(|imm| (lhs, imm)),
        _ => None,
    }
    .or_else(|| match lhs_loc {
        CommonSlotLoc::Const(c) if commutative => fits_i32(c).map(|imm| (rhs, imm)),
        _ => None,
    });
    if let Some((src_slot, imm)) = imm_pair {
        emit_load_slot_into_common(e, src_slot, dr)?;
        emit_ri(e, dr, imm);
        return Ok(true);
    }
    if let CommonSlotLoc::Reg(rr) = rhs_loc {
        if dr != rr {
            emit_load_slot_into_common(e, lhs, dr)?;
            emit_rr(e, dr, rr);
            return Ok(true);
        } else if commutative {
            let lr = materialize_in_reg_common(e, lhs, Gpr::Rax)?;
            emit_rr(e, dr, lr);
            return Ok(true);
        }
    }
    if lhs_loc == CommonSlotLoc::Reg(dr) {
        let rr = materialize_in_reg_common(e, rhs, Gpr::Rcx)?;
        emit_rr(e, dr, rr);
        return Ok(true);
    }
    Ok(false)
}

pub(crate) fn emit_mul_common<E: CommonSlotEmitter>(
    e: &mut E,
    dst: usize,
    dst_loc: CommonSlotLoc,
    lhs: usize,
    rhs: usize,
    lhs_loc: CommonSlotLoc,
    rhs_loc: CommonSlotLoc,
) -> Result<(), CallError> {
    if let CommonSlotLoc::Reg(dr) = dst_loc {
        if rhs_loc != CommonSlotLoc::Reg(dr) {
            emit_load_slot_into_common(e, lhs, dr)?;
            let rr = materialize_in_reg_common(e, rhs, Gpr::Rcx)?;
            emit_base_inst(e, RegAllocInst::ImulRR { dst: dr, src: rr });
        } else if lhs_loc != CommonSlotLoc::Reg(dr) {
            let lr = materialize_in_reg_common(e, lhs, Gpr::Rax)?;
            emit_base_inst(e, RegAllocInst::ImulRR { dst: dr, src: lr });
        } else {
            emit_base_inst(e, RegAllocInst::ImulRR { dst: dr, src: dr });
        }
        return Ok(());
    }
    emit_load_slot_into_common(e, lhs, Gpr::Rax)?;
    let rr = materialize_in_reg_common(e, rhs, Gpr::Rcx)?;
    emit_base_inst(
        e,
        RegAllocInst::ImulRR {
            dst: Gpr::Rax,
            src: rr,
        },
    );
    emit_store_reg_to_slot_common(e, dst, Gpr::Rax)
}

pub(crate) fn emit_shift_cl_common<E: CommonSlotEmitter>(
    e: &mut E,
    is_shr: bool,
    lhs: usize,
    rhs: usize,
    target: Gpr,
) -> Result<(), CallError> {
    let op = if is_shr { ShiftOp::Shr } else { ShiftOp::Shl };
    emit_load_slot_into_common(e, rhs, Gpr::Rcx)?;
    emit_load_slot_into_common(e, lhs, target)?;
    emit_base_inst(e, RegAllocInst::ShiftCl { op, dst: target });
    Ok(())
}

pub(crate) fn emit_setcc_into_common<E: CommonSlotEmitter>(
    e: &mut E,
    cc: CondCode,
    dst_loc: CommonSlotLoc,
) -> Result<(), CallError> {
    let emit_set = |e: &mut E, dst: Gpr| {
        emit_base_inst(e, RegAllocInst::SetccAl(cc));
        emit_base_inst(e, RegAllocInst::MovzxAl { dst });
    };
    match dst_loc {
        CommonSlotLoc::Reg(dr) => emit_set(e, dr),
        CommonSlotLoc::Stack(off) => {
            emit_set(e, Gpr::Rax);
            emit_store_stack_common(e, off, Gpr::Rax)?;
        }
        CommonSlotLoc::Dead | CommonSlotLoc::Const(_) | CommonSlotLoc::Folded => {}
    }
    Ok(())
}

pub(crate) fn emit_set_const_common<E: CommonSlotEmitter>(
    e: &mut E,
    dst: usize,
    imm: u64,
) -> Result<(), CallError> {
    match common_loc_of(e, dst)? {
        CommonSlotLoc::Const(_) | CommonSlotLoc::Dead | CommonSlotLoc::Folded => Ok(()),
        CommonSlotLoc::Reg(dr) => {
            emit_mov_imm_common(e, dr, imm);
            Ok(())
        }
        CommonSlotLoc::Stack(off) => {
            emit_mov_imm_common(e, Gpr::Rax, imm);
            emit_store_stack_common(e, off, Gpr::Rax)
        }
    }
}

pub(crate) fn emit_copy_common<E: CommonSlotEmitter>(
    e: &mut E,
    dst: usize,
    src: usize,
) -> Result<(), CallError> {
    if dst == src {
        return Ok(());
    }
    match common_loc_of(e, dst)? {
        CommonSlotLoc::Dead | CommonSlotLoc::Const(_) | CommonSlotLoc::Folded => Ok(()),
        CommonSlotLoc::Reg(dr) => emit_load_slot_into_common(e, src, dr),
        CommonSlotLoc::Stack(off) => match common_loc_of(e, src)? {
            CommonSlotLoc::Reg(sr) => emit_store_stack_common(e, off, sr),
            _ => {
                emit_load_slot_into_common(e, src, Gpr::Rax)?;
                emit_store_stack_common(e, off, Gpr::Rax)
            }
        },
    }
}

pub(crate) fn emit_store_common<E: CommonSlotEmitter>(
    e: &mut E,
    width: StoreWidth,
    val: usize,
    big_endian: bool,
    addr: (Gpr, Option<Gpr>, i32),
    emit_mem: impl FnOnce(&mut E, StoreWidth, Gpr, Gpr, Option<Gpr>, i32),
) -> Result<(), CallError> {
    let (base_reg, idx_reg, disp) = addr;
    let val_reg = if big_endian {
        emit_load_slot_into_common(e, val, Gpr::Rax)?;
        match width {
            StoreWidth::U8 => {}
            StoreWidth::U16 => emit_base_inst(e, RegAllocInst::Bswap16Reg(Gpr::Rax)),
            StoreWidth::U32 => emit_base_inst(e, RegAllocInst::Bswap32Reg(Gpr::Rax)),
            StoreWidth::U64 => emit_base_inst(e, RegAllocInst::Bswap64Reg(Gpr::Rax)),
        }
        Gpr::Rax
    } else {
        materialize_in_reg_common(e, val, Gpr::Rax)?
    };
    emit_mem(e, width, val_reg, base_reg, idx_reg, disp);
    Ok(())
}

pub(crate) fn emit_test_cond_common<E: CommonSlotEmitter>(
    e: &mut E,
    cond: usize,
) -> Result<(), CallError> {
    match common_loc_of(e, cond)? {
        CommonSlotLoc::Reg(cr) => emit_base_inst(e, RegAllocInst::TestSelf(cr)),
        CommonSlotLoc::Stack(off) => {
            emit_load_stack_common(e, Gpr::Rax, off)?;
            emit_base_inst(e, RegAllocInst::TestSelf(Gpr::Rax));
        }
        CommonSlotLoc::Const(_) | CommonSlotLoc::Dead | CommonSlotLoc::Folded => unreachable!(),
    }
    Ok(())
}

pub(crate) fn emit_zero_iter_common<E: CommonSlotEmitter>(
    e: &mut E,
    iter_slot: usize,
    err_code: &'static str,
) -> Result<(), CallError> {
    match common_loc_of(e, iter_slot)? {
        CommonSlotLoc::Reg(ir) => {
            emit_mov_imm_common(e, ir, 0);
            Ok(())
        }
        CommonSlotLoc::Stack(off) => {
            emit_mov_imm_common(e, Gpr::Rax, 0);
            emit_store_stack_common(e, off, Gpr::Rax)
        }
        CommonSlotLoc::Const(_) | CommonSlotLoc::Dead | CommonSlotLoc::Folded => {
            Err(CallError::new(
                err_code,
                format!("forLoop iter_slot ({iter_slot}) is not writable"),
            ))
        }
    }
}

pub(crate) fn emit_inc_iter_common<E: CommonSlotEmitter>(
    e: &mut E,
    iter_loc: CommonSlotLoc,
) -> Result<(), CallError> {
    match iter_loc {
        CommonSlotLoc::Reg(ir) => {
            emit_base_inst(e, RegAllocInst::IncReg(ir));
            Ok(())
        }
        CommonSlotLoc::Stack(off) => {
            emit_load_stack_common(e, Gpr::Rax, off)?;
            emit_base_inst(e, RegAllocInst::IncReg(Gpr::Rax));
            emit_store_stack_common(e, off, Gpr::Rax)
        }
        CommonSlotLoc::Const(_) | CommonSlotLoc::Dead | CommonSlotLoc::Folded => unreachable!(),
    }
}

fn mem_sub_width(width: MemWidth) -> Option<SubWidth> {
    match width {
        MemWidth::U8 => Some(SubWidth::U8),
        MemWidth::U16 => Some(SubWidth::U16),
        MemWidth::U32 => Some(SubWidth::U32),
        MemWidth::U64 => None,
    }
}

/// Emit indexed RAM load `mov/movzx dst, [base + idx]` for any `MemWidth`.
pub(crate) fn emit_mem_load_indexed(
    asm: &mut AsmProgram,
    width: MemWidth,
    dst: Gpr,
    base: Gpr,
    idx: Gpr,
) {
    if let Some(sub_width) = mem_sub_width(width) {
        asm.push(RegAllocInst::LoadMemIdxSubCompact {
            width: sub_width,
            dst,
            base,
            idx,
        });
    } else {
        asm.push(RegAllocInst::LoadMemIdx { dst, base, idx });
    }
}

/// Emit indexed RAM store `mov [base + idx], src` for any `MemWidth`.
pub(crate) fn emit_mem_store_indexed(
    asm: &mut AsmProgram,
    width: MemWidth,
    src: Gpr,
    base: Gpr,
    idx: Gpr,
) {
    if let Some(sub_width) = mem_sub_width(width) {
        asm.push(RegAllocInst::StoreMemIdxSubCompact {
            width: sub_width,
            base,
            idx,
            src,
        });
    } else {
        asm.push(RegAllocInst::StoreMemIdx { base, idx, src });
    }
}

fn emit_mem_load(
    asm: &mut AsmProgram,
    width: LoadWidth,
    dst: Gpr,
    base: Gpr,
    index: Option<Gpr>,
    disp: i32,
    big_endian: bool,
) {
    let mem_w = load_width_to_mem(width);
    if let Some(idx) = index {
        debug_assert_eq!(disp, 0, "indexed loads always use disp == 0");
        emit_mem_load_indexed(asm, mem_w, dst, base, idx);
    } else {
        asm.push(RegAllocInst::LoadMemDisp {
            width: mem_w,
            dst,
            base,
            disp: DispKind::shortest_for_base(base, disp),
        });
    }
    if big_endian {
        emit_bswap_load(asm, width, dst);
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
    let mem_w = store_width_to_mem(width);
    if let Some(idx) = index {
        debug_assert_eq!(disp, 0, "indexed stores always use disp == 0");
        emit_mem_store_indexed(asm, mem_w, src, base, idx);
    } else {
        asm.push(RegAllocInst::StoreMemDisp {
            width: mem_w,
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

fn is_non_materialized_dst(loc: SlotLoc) -> bool {
    matches!(loc, SlotLoc::Dead | SlotLoc::Const(_) | SlotLoc::FusedCond)
}

fn emit_alu_ri_if_effectful(
    asm: &mut AsmProgram,
    op: ScalarBinOp,
    alu_op: AluOp,
    dst: Gpr,
    imm: i32,
) {
    if imm != 0 || op == ScalarBinOp::Band {
        emit_alu_ri(asm, alu_op, dst, imm);
    }
}

impl<'a> CommonSlotEmitter for RegallocEmitter<'a> {
    type Inst = RegAllocInst;
    type Slot = SlotLoc;
    fn asm_mut(&mut self) -> &mut TypedAsmProgram<RegAllocInst> {
        &mut self.asm
    }
    fn slot_locs(&self) -> &[SlotLoc] {
        self.locs
    }
    fn err_codes(&self) -> (&'static str, &'static str, &'static str) {
        (
            "E_REGALLOC_SLOT_OOB",
            "E_REGALLOC_DEAD_READ",
            "E_REGALLOC_FRAME_OVERFLOW",
        )
    }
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
        slot_loc_checked(self.locs, slot, "E_REGALLOC_SLOT_OOB")
    }

    fn materialize_in_reg(&mut self, slot: usize, scratch: Gpr) -> Result<Gpr, CallError> {
        materialize_in_reg_common(self, slot, scratch)
    }

    fn load_slot_into(&mut self, slot: usize, dst: Gpr) -> Result<(), CallError> {
        emit_load_slot_into_common(self, slot, dst)
    }

    fn store_reg_to_slot(&mut self, dst_slot: usize, src: Gpr) -> Result<(), CallError> {
        emit_store_reg_to_slot_common(self, dst_slot, src)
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
        resolve_const_or_stack_index_common(self, base_reg, idx_slot, |_| {})
    }

    fn is_effectively_nop(&self, stmt: &StoreWorldStmt) -> bool {
        match stmt {
            StoreWorldStmt::Nop => true,
            StoreWorldStmt::SetConst { dst, .. } => {
                matches!(self.locs.get(*dst), Some(SlotLoc::Const(_) | SlotLoc::Dead))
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
            StoreWorldStmt::Pair(a, b) => self.is_effectively_nop(a) && self.is_effectively_nop(b),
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
        if is_non_materialized_dst(dst_loc) {
            return Ok(());
        }

        let (alu_op, commutative) = alu_op_and_commutative(op);

        let lhs_loc = self.loc(lhs)?;
        let rhs_loc = self.loc(rhs)?;

        if let SlotLoc::Reg(dr) = dst_loc {
            if emit_alu_reg_dst_common(
                self,
                dr,
                lhs,
                rhs,
                lhs_loc.to_common(),
                rhs_loc.to_common(),
                commutative,
                |e, d, imm| emit_alu_ri_if_effectful(&mut e.asm, op, alu_op, d, imm),
                |e, d, s| emit_alu_rr(&mut e.asm, alu_op, d, s),
            )? {
                return Ok(());
            }
        }

        self.load_slot_into(lhs, Gpr::Rax)?;
        if let Some(imm) = match rhs_loc {
            SlotLoc::Const(c) => fits_i32(c),
            _ => None,
        } {
            emit_alu_ri_if_effectful(&mut self.asm, op, alu_op, Gpr::Rax, imm);
        } else {
            let rr = self.materialize_in_reg(rhs, Gpr::Rcx)?;
            emit_alu_rr(&mut self.asm, alu_op, Gpr::Rax, rr);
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
        if is_non_materialized_dst(dst_loc) {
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
                emit_mul_common(
                    self,
                    dst,
                    dst_loc.to_common(),
                    lhs,
                    rhs,
                    lhs_loc.to_common(),
                    rhs_loc.to_common(),
                )
            }

            ScalarBinOp::Shl | ScalarBinOp::Shr => {
                let is_shr = op == ScalarBinOp::Shr;
                let shift_op = if is_shr { ShiftOp::Shr } else { ShiftOp::Shl };
                let rhs_loc = self.loc(rhs)?;
                let target = match dst_loc {
                    SlotLoc::Reg(dr) => dr,
                    _ => Gpr::Rax,
                };
                if let SlotLoc::Const(c) = rhs_loc {
                    self.load_slot_into(lhs, target)?;
                    emit_shift_imm(&mut self.asm, shift_op, target, (c & 63) as u8);
                } else {
                    emit_shift_cl_common(self, is_shr, lhs, rhs, target)?;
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
                emit_setcc_into_common(self, cc, dst_loc.to_common())
            }
        }
    }

    fn advance_skipped_calls(&mut self, skipped: usize) {
        if let Some(ref mut linked) = self.linked {
            linked.next_call_ord += skipped;
        }
    }

    fn emit_conditional_pair(
        &mut self,
        ccs: (CondCode, CondCode),
        then_body: &StoreWorldStmt,
        else_body: &StoreWorldStmt,
    ) -> Result<(), CallError> {
        let (then_empty, else_empty) = (
            self.is_effectively_nop(then_body),
            self.is_effectively_nop(else_body),
        );
        emit_branch_bodies_with(
            self,
            |s| &mut s.asm,
            then_empty,
            else_empty,
            ccs.0,
            ccs.1,
            |s| s.emit_stmt(then_body),
            |s| s.emit_stmt(else_body),
        )
    }

    fn emit_mem_load_op(
        &mut self,
        rc: MemRegionClass,
        width: LoadWidth,
        dst: usize,
        base: usize,
        idx: usize,
        big_endian: bool,
    ) -> Result<(), CallError> {
        let dst_loc = self.loc(dst)?;
        if rc == MemRegionClass::Ram && matches!(dst_loc, SlotLoc::Dead) {
            return Ok(());
        }
        let target = if let SlotLoc::Reg(dr) = dst_loc {
            dr
        } else {
            Gpr::Rax
        };
        let (base_reg, idx_reg, disp) = self.resolve_base_index(base, idx)?;
        emit_mem_load(
            &mut self.asm,
            width,
            target,
            base_reg,
            idx_reg,
            disp,
            big_endian,
        );
        self.store_reg_to_slot(dst, target)
    }

    fn emit_linked_call(
        &mut self,
        dst: usize,
        callee_idx: usize,
        callee_hash: &str,
        args: &[usize],
        canonical: bool,
    ) -> Result<(), CallError> {
        let non_leaf_msg = if canonical {
            "CanonicalLinkedPcc call requires linked state"
        } else {
            "compile_store_world_regalloc supports leaf StoreWorld programs only"
        };
        let (call_ord, callee_arity, callee_expected_hash, callee_name, live_across_slots) =
            self.resolve_linked_call_site(callee_idx, non_leaf_msg)?;

        ensure_regalloc(
            callee_expected_hash == callee_hash,
            "E_REGALLOC_CALLEE_HASH_MISMATCH",
            || {
                format!(
                    "call site #{call_ord} hash `{callee_hash}` != placed callee `{callee_name}` hash `{callee_expected_hash}`"
                )
            },
        )?;
        ensure_regalloc(
            args.len() == callee_arity && args.len() <= ARG_REGS.len(),
            "E_REGALLOC_ARITY_MISMATCH",
            || {
                format!(
                    "call to `{callee_name}` passes {} args, callee expects {callee_arity}",
                    args.len()
                )
            },
        )?;

        let dst_loc = self.loc(dst)?;
        let dst_ok = if canonical {
            matches!(dst_loc, SlotLoc::Reg(_) | SlotLoc::Stack(_))
        } else {
            !matches!(dst_loc, SlotLoc::Const(_) | SlotLoc::FusedCond)
        };
        ensure_regalloc(dst_ok, "E_REGALLOC_INVALID_CALL_DST", || {
            format!("call destination slot {dst} assigned non-writable {dst_loc:?}")
        })?;

        let mut live_across_homes = Vec::with_capacity(live_across_slots.len());
        for &live_slot in &live_across_slots {
            let loc = self.loc(live_slot)?;
            ensure_regalloc(
                slot_loc_is_call_preserved(loc),
                "E_REGALLOC_LIVE_CALLER_SAVED",
                || {
                    format!(
                        "call site #{call_ord}: live-across slot {live_slot} assigned caller-clobbered {loc:?}"
                    )
                },
            )?;
            live_across_homes.push(slot_loc_to_entry(live_slot, loc));
        }

        let mut arg_homes = Vec::with_capacity(args.len());
        for (arg_i, &arg_slot) in args.iter().enumerate() {
            let arg_loc = self.loc(arg_slot)?;
            arg_homes.push(slot_loc_to_entry(arg_slot, arg_loc));
            if canonical {
                emit_load_loc_canonical(&mut self.asm, ARG_REGS[arg_i], arg_loc)?;
            } else {
                self.load_slot_into(arg_slot, ARG_REGS[arg_i])?;
            }
        }

        let call_id = self.asm.call_site();
        if canonical {
            emit_store_loc_canonical(&mut self.asm, Gpr::Rax, dst_loc)?;
        } else {
            self.store_reg_to_slot(dst, Gpr::Rax)?;
        }

        let dst_home = slot_loc_to_entry(dst, dst_loc);
        if let Some(ref mut linked) = self.linked {
            linked.pending_calls.push(PendingCallPatch {
                call_id,
                callee_idx,
                arg_homes,
                dst_home,
                live_across_homes,
            });
        }
        Ok(())
    }

    fn emit_canonical_test_cond(
        &mut self,
        cond_slot: usize,
        op_label: &str,
    ) -> Result<(), CallError> {
        let loc_c = self.loc(cond_slot)?;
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
                        "CanonicalLinkedPcc {op_label} cond {cond_slot} has non-canonical {loc_c:?}"
                    ),
                ));
            }
        }
        Ok(())
    }

    fn emit_for_loop_inc(&mut self, iter_loc: SlotLoc, canonical: bool) -> Result<(), CallError> {
        if canonical {
            match iter_loc {
                SlotLoc::Reg(ir) => emit_inc_r(&mut self.asm, ir),
                SlotLoc::Stack(off) => {
                    emit_load_stack_canonical(&mut self.asm, Gpr::Rax, off)?;
                    emit_inc_r(&mut self.asm, Gpr::Rax);
                    emit_store_stack_canonical(&mut self.asm, off, Gpr::Rax)?;
                }
                SlotLoc::Const(_) | SlotLoc::Dead | SlotLoc::FusedCond => unreachable!(),
            }
            Ok(())
        } else {
            emit_inc_iter_common(self, iter_loc.to_common())
        }
    }

    fn resolve_linked_call_site(
        &mut self,
        callee_idx: usize,
        non_leaf_msg: &'static str,
    ) -> Result<(usize, usize, String, String, BTreeSet<usize>), CallError> {
        let Some(ref mut linked) = self.linked else {
            return Err(CallError::new("E_REGALLOC_NON_LEAF", non_leaf_msg));
        };
        let ord = linked.next_call_ord;
        linked.next_call_ord += 1;
        let entry = linked.callees.get(callee_idx).ok_or_else(|| {
            CallError::new(
                "E_REGALLOC_UNKNOWN_CALLEE",
                format!("callee index {callee_idx} missing from regalloc linked callee table"),
            )
        })?;
        let live_set = linked
            .liveness
            .per_call_live_across
            .get(&ord)
            .cloned()
            .unwrap_or_default();
        Ok((
            ord,
            entry.arity,
            entry.callee_hash.clone(),
            entry.name.clone(),
            live_set,
        ))
    }

    fn emit_canonical_ram_addr(
        &mut self,
        rc: MemRegionClass,
        kind: &str,
        base: usize,
        idx: usize,
    ) -> Result<(), CallError> {
        require_canonical_ram(rc, kind)?;
        let loc_b = self.loc(base)?;
        let loc_i = self.loc(idx)?;
        emit_load_loc_canonical(&mut self.asm, Gpr::Rax, loc_b)?;
        emit_load_loc_canonical(&mut self.asm, Gpr::Rcx, loc_i)
    }

    fn emit_canonical_load(
        &mut self,
        rc: MemRegionClass,
        width: LoadWidth,
        dst: usize,
        base: usize,
        idx: usize,
        big_endian: bool,
    ) -> Result<(), CallError> {
        self.emit_canonical_ram_addr(rc, "loads", base, idx)?;
        let loc_d = self.loc(dst)?;
        emit_load_mem_core_canonical(&mut self.asm, width);
        if big_endian {
            emit_bswap_load_canonical(&mut self.asm, width);
        }
        emit_store_loc_canonical(&mut self.asm, Gpr::Rax, loc_d)
    }

    fn emit_canonical_store(
        &mut self,
        rc: MemRegionClass,
        width: StoreWidth,
        base: usize,
        idx: usize,
        val: usize,
        big_endian: bool,
    ) -> Result<(), CallError> {
        self.emit_canonical_ram_addr(rc, "stores", base, idx)?;
        let loc_v = self.loc(val)?;
        emit_load_loc_canonical(&mut self.asm, Gpr::Rdx, loc_v)?;
        if big_endian {
            emit_bswap_store(&mut self.asm, width, Gpr::Rdx);
        }
        emit_store_mem_core_canonical(&mut self.asm, width);
        Ok(())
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
                    if is_cmp_op(*op) && *dst == *cond && self.loc(*dst)? == SlotLoc::FusedCond {
                        if !(self.is_effectively_nop(then_body)
                            && self.is_effectively_nop(else_body))
                        {
                            self.emit_cmp_slots(*lhs, *rhs)?;
                            self.emit_conditional_pair(
                                (cmp_jcc_cond(*op, false), cmp_jcc_cond(*op, true)),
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
                    if is_cmp_op(*op) && *dst == *cond_slot && self.loc(*dst)? == SlotLoc::FusedCond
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

            StoreWorldStmt::SetConst { dst, imm } => emit_set_const_common(self, *dst, *imm),

            StoreWorldStmt::Copy { dst, src } => emit_copy_common(self, *dst, *src),

            StoreWorldStmt::BinOp { op, dst, lhs, rhs } => self.emit_binop(*op, *dst, *lhs, *rhs),

            StoreWorldStmt::Load {
                rc,
                width,
                dst,
                base,
                idx,
            } => self.emit_mem_load_op(*rc, *width, *dst, *base, *idx, false),

            StoreWorldStmt::LoadBE {
                rc,
                width,
                dst,
                base,
                idx,
            } => self.emit_mem_load_op(*rc, *width, *dst, *base, *idx, true),

            StoreWorldStmt::Store {
                rc: _,
                width,
                base,
                idx,
                val,
            }
            | StoreWorldStmt::StoreBE {
                rc: _,
                width,
                base,
                idx,
                val,
            } => {
                let addr = self.resolve_base_index(*base, *idx)?;
                let be = matches!(stmt, StoreWorldStmt::StoreBE { .. });
                emit_store_common(self, *width, *val, be, addr, |e, w, v, b, i, d| {
                    emit_mem_store(&mut e.asm, w, v, b, i, d);
                })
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
            } => self.emit_linked_call(*dst, *callee_idx, callee_hash.as_str(), args, false),

            StoreWorldStmt::IfNz {
                cond,
                then_body,
                else_body,
            } => {
                if let SlotLoc::Const(v) = self.loc(*cond)? {
                    return if v != 0 {
                        self.emit_stmt(then_body)?;
                        self.advance_skipped_calls(else_body.call_count());
                        Ok(())
                    } else {
                        self.advance_skipped_calls(then_body.call_count());
                        self.emit_stmt(else_body)
                    };
                }
                if self.is_effectively_nop(then_body) && self.is_effectively_nop(else_body) {
                    self.advance_skipped_calls(then_body.call_count() + else_body.call_count());
                    return Ok(());
                }
                emit_test_cond_common(self, *cond)?;
                // `je` when zero (false), `jne` when nonzero (true).
                self.emit_conditional_pair((CondCode::Eq, CondCode::Ne), then_body, else_body)
            }

            StoreWorldStmt::ForLoop {
                count_slot,
                iter_slot,
                body,
            } => {
                check_for_loop_slots(*count_slot, *iter_slot, body, "E_REGALLOC_LOOP_ALIAS", "")?;

                let iter_loc = self.loc(*iter_slot)?;
                emit_zero_iter_common(self, *iter_slot, "E_REGALLOC_INVALID_ITER")?;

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

                self.emit_for_loop_inc(iter_loc, false)?;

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
            } => self.emit_canonical_load(*rc, *width, *dst, *base, *idx, false),
            StoreWorldStmt::LoadBE {
                rc,
                width,
                dst,
                base,
                idx,
            } => self.emit_canonical_load(*rc, *width, *dst, *base, *idx, true),
            StoreWorldStmt::Store {
                rc,
                width,
                base,
                idx,
                val,
            } => self.emit_canonical_store(*rc, *width, *base, *idx, *val, false),
            StoreWorldStmt::StoreBE {
                rc,
                width,
                base,
                idx,
                val,
            } => self.emit_canonical_store(*rc, *width, *base, *idx, *val, true),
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
            } => self.emit_linked_call(*dst, *callee_idx, callee_hash.as_str(), args, true),
            StoreWorldStmt::IfNz {
                cond,
                then_body,
                else_body,
            } => {
                self.emit_canonical_test_cond(*cond, "ifNz")?;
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
                check_for_loop_slots(
                    *count_slot,
                    *iter_slot,
                    body,
                    "E_REGALLOC_LOOP_ALIAS",
                    "CanonicalLinkedPcc ",
                )?;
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
                            format!(
                                "CanonicalLinkedPcc forLoop iter_slot {iter_slot} is {other:?}"
                            ),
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
                self.emit_for_loop_inc(iter_loc, true)?;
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
                self.emit_canonical_test_cond(*cond_slot, "break_if")?;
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

fn emit_optimized_entry_arg_moves(
    asm: &mut AsmProgram,
    slot_locs: &[SlotLoc],
    arity: usize,
) -> Result<(), CallError> {
    if arity <= ARG_REGS.len() {
        for (slot_idx, &arg_reg) in ARG_REGS.iter().enumerate() {
            match slot_locs[slot_idx] {
                SlotLoc::Reg(dr) => emit_mov_rr(asm, dr, arg_reg),
                SlotLoc::Stack(off) => emit_store_stack(asm, off, arg_reg)?,
                SlotLoc::Dead | SlotLoc::Const(_) | SlotLoc::FusedCond => {}
            }
        }
        Ok(())
    } else {
        emit_entry_arg_moves_sysv6(asm, &slot_locs[..arity], false)
    }
}

fn emit_epilogue_teardown(
    asm: &mut AsmProgram,
    frame_bytes: usize,
    saved_callee_regs: &[Gpr],
    canonical: bool,
) -> Result<(), CallError> {
    if frame_bytes > 0 {
        if canonical {
            emit_adjust_rsp_canonical(asm, AluOp::Add, frame_bytes)?;
        } else {
            emit_adjust_rsp(asm, AluOp::Add, frame_bytes)?;
        }
        emit_pop(asm, Gpr::Rbp);
    }
    for &reg in saved_callee_regs.iter().rev() {
        emit_pop(asm, reg);
    }
    asm.push(RegAllocInst::Ret);
    Ok(())
}

fn resolve_emitted_loops(
    encoded: &crate::x86_typed::EncodedProgram,
    pending_loops: Vec<PendingLoopLabels>,
) -> Result<Vec<EmittedLoop>, CallError> {
    pending_loops
        .into_iter()
        .map(|l| {
            Ok(EmittedLoop {
                ordinal: l.ordinal,
                head_offset: encoded
                    .label_offset(l.head_label)
                    .map_err(map_encode_error)?,
                exit_offset: encoded
                    .label_offset(l.exit_label)
                    .map_err(map_encode_error)?,
                iter_slot: l.iter_slot,
                count_slot: l.count_slot,
            })
        })
        .collect()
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
    require_leaf_store_world(prog, "E_REGALLOC_NON_LEAF", "compile_store_world_regalloc")?;

    let plan = plan_allocation(prog)?;
    let mut emitter = RegallocEmitter::new(&plan.slot_locs);

    // System V AMD64 Prologue: save ONLY callee-saved registers that were allocated,
    // plus `rbp` frame pointer when `frame_bytes > 0` (matches `X86_64RegAllocSem.validatePrologue`).
    emit_frame_prologue(
        &mut emitter.asm,
        &plan.saved_callee_regs,
        plan.frame_bytes,
        emit_push,
        emit_mov_rr,
        |asm, bytes| emit_adjust_rsp(asm, AluOp::Sub, bytes),
    )?;

    // Move live entry arguments (`rdi, rsi, rdx, rcx`, plus `r8, r9` for 5..=6-arg kernels)
    // into their allocated slots.
    emit_optimized_entry_arg_moves(&mut emitter.asm, &plan.slot_locs, prog.arity())?;

    // Body.
    emitter.emit_stmt(prog.body())?;
    let epilogue_label = emitter.asm.new_label();
    emitter.asm.bind_label(epilogue_label);
    let pending_loops = std::mem::take(&mut emitter.loop_labels);

    // Epilogue: materialize return value into `rax`, release frame, restore callee-saved regs, `ret`
    // (matches `X86_64RegAllocSem.validateEpilogue`).
    emitter.load_slot_into(prog.ret_slot(), Gpr::Rax)?;
    emit_epilogue_teardown(
        &mut emitter.asm,
        plan.frame_bytes,
        &plan.saved_callee_regs,
        false,
    )?;

    let encoded = emitter
        .asm
        .encode_leaf(BranchRelaxPolicy::FixedRel32)
        .map_err(map_encode_error)?;
    let epilogue_offset = encoded
        .label_offset(epilogue_label)
        .map_err(map_encode_error)?;
    let loops = resolve_emitted_loops(&encoded, pending_loops)?;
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
        plan.slot_locs
            .iter()
            .map(|&loc| loc.report_location())
            .collect(),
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
    parse_and_compile_store_world_ssa(
        ssa_src,
        fn_name_override,
        compile_store_world_regalloc,
        |art| {
            (
                &mut art.fn_name,
                &mut art.alloc_map.fn_name,
                &mut art.locations.fn_name,
                &art.text_bytes,
                &mut art.elf_bytes,
                &mut art.elf_blake3,
            )
        },
    )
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
        ensure_regalloc(
            *callee_idx == idx,
            "E_REGALLOC_INVALID_CALLEE_TABLE",
            || format!("non-contiguous callee_idx {callee_idx} at position {idx}"),
        )?;
        ensure_regalloc(
            !name.trim().is_empty(),
            "E_REGALLOC_INVALID_CALLEE_TABLE",
            || format!("callee[{idx}] has empty name"),
        )?;
        ensure_regalloc(
            *arity <= ARG_REGS.len(),
            "E_REGALLOC_ARITY_MISMATCH",
            || format!("callee `{name}` arity {arity} exceeds System V 4-arg limit"),
        )?;
        ensure_regalloc(!text_bytes.is_empty(), "E_REGALLOC_UNKNOWN_CALLEE", || {
            format!("callee `{name}` has empty machine code")
        })?;
        ensure_regalloc(
            *static_stack_bytes <= MAX_SW_STATIC_STACK_BYTES,
            "E_REGALLOC_STACK_OVERFLOW",
            || {
                format!(
                    "callee `{name}` static_stack_bytes ({static_stack_bytes}) exceeds limit {MAX_SW_STATIC_STACK_BYTES}"
                )
            },
        )?;
        let _ = Blake3Hex::parse(callee_hash).map_err(|_| {
            CallError::new(
                "E_REGALLOC_CALLEE_HASH_MISMATCH",
                format!("callee `{name}` callee_hash `{callee_hash}` is not valid 64-hex BLAKE3"),
            )
        })?;
        let actual_raw = blake3::hash(text_bytes).to_hex().to_string();
        ensure_regalloc(
            actual_raw == *raw_text_blake3,
            "E_REGALLOC_CALLEE_HASH_MISMATCH",
            || {
                format!(
                    "callee `{name}` raw_text_blake3 mismatch (recorded={raw_text_blake3}, actual={actual_raw})"
                )
            },
        )?;
        ensure_regalloc(
            *selector_kind != RegallocCalleeSelectorKind::RawTextBlake3
                || callee_hash == raw_text_blake3,
            "E_REGALLOC_CALLEE_HASH_MISMATCH",
            || {
                format!(
                    "callee `{name}` selector_kind=raw_text_blake3 but callee_hash `{callee_hash}` != raw_text_blake3 `{raw_text_blake3}`"
                )
            },
        )?;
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
            then_body: a,
            else_body: b,
        }
        | StoreWorldStmt::Pair(a, b) => {
            let ma = max_child_call_stack_checked(a, callees)?;
            let mb = max_child_call_stack_checked(b, callees)?;
            Ok(ma.max(mb))
        }
        StoreWorldStmt::ForLoop {
            count_slot: _,
            iter_slot: _,
            body,
        } => max_child_call_stack_checked(body, callees),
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
        StoreWorldStmt::ForLoop { body, .. } => {
            prog_ref_emitted_loops(body, fold).saturating_add(1)
        }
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
        StoreWorldStmt::Pair(a, b) => {
            prog_ref_emitted_loops(a, fold).saturating_add(prog_ref_emitted_loops(b, fold))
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
        StoreWorldStmt::ForLoop {
            iter_slot, body, ..
        } => {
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
    heads: &mut BTreeMap<
        usize,
        (
            usize,
            usize,
            BTreeSet<usize>,
            BTreeSet<usize>,
            BTreeSet<usize>,
        ),
    >,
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
                (
                    *iter_slot,
                    *count_slot,
                    head.clone(),
                    live_after.clone(),
                    written,
                ),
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

    emit_frame_prologue(
        &mut emitter.asm,
        &plan.saved_callee_regs,
        plan.frame_bytes,
        emit_push,
        emit_mov_rr,
        |asm, bytes| match emit_mode {
            RegallocEmitMode::OptimizedLeaf => emit_adjust_rsp(asm, AluOp::Sub, bytes),
            RegallocEmitMode::CanonicalLinkedPcc => {
                emit_adjust_rsp_canonical(asm, AluOp::Sub, bytes)
            }
        },
    )?;

    // Move live entry arguments into their allocated slots.
    match emit_mode {
        RegallocEmitMode::OptimizedLeaf => {
            emit_optimized_entry_arg_moves(&mut emitter.asm, &plan.slot_locs, prog.arity)?;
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
            emit_epilogue_teardown(
                &mut emitter.asm,
                plan.frame_bytes,
                &plan.saved_callee_regs,
                false,
            )?;
        }
        RegallocEmitMode::CanonicalLinkedPcc => {
            emit_load_loc_canonical(&mut emitter.asm, Gpr::Rax, plan.slot_locs[prog.ret_slot])?;
            emit_epilogue_teardown(
                &mut emitter.asm,
                plan.frame_bytes,
                &plan.saved_callee_regs,
                true,
            )?;
        }
    }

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
        let end_off = target_offset
            .checked_add(c.text_bytes.len())
            .ok_or_else(|| {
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
    let emitted_loops = resolve_emitted_loops(&encoded, pending_loops)?;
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
            (Some(sp), RegallocEmitMode::OptimizedLeaf) => {
                location_report(sp, image, report_slots, &emitted_loops, &|slot| {
                    plan.slot_locs.get(slot).and_then(|&loc| loc.const_value())
                })?
            }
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
                format!(
                    "builtin callee `{}` not found in registry",
                    c.canonical_name
                ),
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
                        format!(
                            "builtin callee `{}` not found in registry",
                            c.canonical_name
                        ),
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
                format!(
                    "failed reading callee link table {}: {e}",
                    file_path.display()
                ),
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
    check_store_world_ssa_len_and_deps(ssa_src, link_table)?;
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let parsed = parse_store_world_link_program(ssa_src, &reg, link_table, SwLinkParamLimit::Max6)?;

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
                        format!(
                            "slot {idx} invalid spill disp={disp} (frame={})",
                            map.frame_bytes
                        ),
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
                        format!(
                            "slot {idx} invalid folded const {value} (writes={})",
                            analysis.writes[idx]
                        ),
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
    optimize_x86_stream(&insts, DEFAULT_REWRITE_STEP_BUDGET, secret_regs_for_ct)
        .map_err(|e| CallError::new(e.code(), e.to_string()))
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
    let mut art = compile_store_world_regalloc_linked_with_store_and_mode(
        &parsed, &reg, sw_store, emit_mode,
    )?;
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
