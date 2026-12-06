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

use serde::{Deserialize, Serialize};

use noble_ssa::nssa_call_ir::{Blake3Hex, CallError, CalleeRegistry, LoadWidth, ScalarBinOp};
use noble_ssa::nssa_store_world_ir::{
    parse_store_world_ssa, MemRegionClass, StoreWidth, StoreWorldCalleeStore, StoreWorldSsaProgram,
    StoreWorldStmt, SwLinkCalleeInput, SwLinkInputTable, UnifiedStoreWorldCallee,
    MAX_SW_STATIC_STACK_BYTES,
};
use noble_ssa::pcc_ssa::hash_pcc_text_bytes;

use crate::nssa_call_emit::{package_linked_pic_elf64_so, ExportedTextSymbol};
use crate::store_world_emit::CompiledStoreWorldArtifact;

/// Hardware x86-64 64-bit general-purpose registers (System V AMD64 encoding).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
#[repr(u8)]
enum Gpr {
    Rax = 0,
    Rcx = 1,
    Rdx = 2,
    Rbx = 3,
    Rsp = 4,
    Rbp = 5,
    Rsi = 6,
    Rdi = 7,
    R8 = 8,
    R9 = 9,
    R10 = 10,
    R11 = 11,
    R12 = 12,
    R13 = 13,
    R14 = 14,
    R15 = 15,
}

impl Gpr {
    const fn enc(self) -> u8 {
        self as u8
    }

    const fn low3(self) -> u8 {
        (self as u8) & 7
    }

    const fn is_ext(self) -> bool {
        (self as u8) >= 8
    }

    const fn is_callee_saved(self) -> bool {
        matches!(
            self,
            Self::Rbx | Self::R12 | Self::R13 | Self::R14 | Self::R15
        )
    }

    const fn name(self) -> &'static str {
        match self {
            Self::Rax => "rax",
            Self::Rcx => "rcx",
            Self::Rdx => "rdx",
            Self::Rbx => "rbx",
            Self::Rsp => "rsp",
            Self::Rbp => "rbp",
            Self::Rsi => "rsi",
            Self::Rdi => "rdi",
            Self::R8 => "r8",
            Self::R9 => "r9",
            Self::R10 => "r10",
            Self::R11 => "r11",
            Self::R12 => "r12",
            Self::R13 => "r13",
            Self::R14 => "r14",
            Self::R15 => "r15",
        }
    }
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
        Self {
            callee_idx,
            name: art.fn_name.clone(),
            abi_kind: RegallocCalleeAbiKind::RegallocStoreWorld,
            callee_hash: callee_hash.into(),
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
        Self {
            callee_idx,
            name: art.fn_name.clone(),
            abi_kind: RegallocCalleeAbiKind::RegallocStoreWorld,
            callee_hash: callee_hash.into(),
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
        Self {
            callee_idx,
            name: art.fn_name.clone(),
            abi_kind: RegallocCalleeAbiKind::StackStoreWorld,
            callee_hash: callee_hash.into(),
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
        let callee_hash = import_id_hex
            .as_ref()
            .map(|h| h.as_str().to_string())
            .unwrap_or_else(|| raw_text_blake3.as_str().to_string());
        Self {
            callee_idx,
            name: canonical_name.clone(),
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
    pub callees: Vec<RegallocPlacedCallee>,
    pub call_sites: Vec<RegallocLinkedCallSite>,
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

struct SlotAnalysis {
    reads: Vec<usize>,
    writes: Vec<usize>,
    weighted_uses: Vec<u64>,
    written_in_cf: Vec<bool>,
    first_pos: Vec<usize>,
    last_pos: Vec<usize>,
    pos: usize,
}

impl SlotAnalysis {
    fn new(num_slots: usize) -> Self {
        let mut writes = vec![0usize; num_slots];
        let mut first_pos = vec![usize::MAX; num_slots];
        let mut last_pos = vec![0usize; num_slots];
        for s in 0..4.min(num_slots) {
            writes[s] = 1;
            first_pos[s] = 0;
            last_pos[s] = 0;
        }
        Self {
            reads: vec![0; num_slots],
            writes,
            weighted_uses: vec![0; num_slots],
            written_in_cf: vec![false; num_slots],
            first_pos,
            last_pos,
            pos: 1,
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
            self.touch_pos(slot, p);
        }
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
                self.touch_pos(*count_slot, loop_end);
                self.touch_pos(*iter_slot, loop_end);

                // Soundness across loop back-edge: any slot live-in (defined before loop_start)
                // or mutated inside the loop that is referenced inside the loop must remain live
                // across the entire `[loop_start, loop_end]` span.
                for s in 0..self.first_pos.len() {
                    let touched_in_loop =
                        self.reads[s] > pre_reads[s] || self.writes[s] > pre_writes[s];
                    if touched_in_loop && (self.first_pos[s] < loop_start || self.writes[s] > 1) {
                        self.touch_pos(s, loop_start);
                        self.touch_pos(s, loop_end);
                    }
                }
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
        StoreWorldStmt::Pair(a, b) => {
            mark_reads_in_stmt(a, seen_read);
            mark_reads_in_stmt(b, seen_read);
        }
    }
}

fn collect_top_level_consts(
    stmt: &StoreWorldStmt,
    analysis: &SlotAnalysis,
    seen_read: &mut [bool],
    consts: &mut [Option<u64>],
) {
    match stmt {
        StoreWorldStmt::Pair(a, b) => {
            collect_top_level_consts(a, analysis, seen_read, consts);
            collect_top_level_consts(b, analysis, seen_read, consts);
        }
        StoreWorldStmt::SetConst { dst, imm } => {
            let s = *dst;
            if s >= 4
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
                    && *dst >= 4
                    && *dst != ret_slot
                    && *dst < fused.len()
                    && analysis.writes[*dst] == 1
                    && analysis.reads[*dst] == 1
                {
                    fused[*dst] = true;
                    collect_fused_conds(then_body, analysis, ret_slot, fused);
                    collect_fused_conds(else_body, analysis, ret_slot, fused);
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
                collect_fused_conds(then_body, analysis, ret_slot, fused);
                collect_fused_conds(else_body, analysis, ret_slot, fused);
            }
            StoreWorldStmt::ForLoop { body, .. } => {
                collect_fused_conds(body, analysis, ret_slot, fused);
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
            fits_disp8: i8::try_from(off).is_ok(),
        },
        SlotLoc::Const(value) => RegallocSlotLocation::Const { value },
        SlotLoc::FusedCond => RegallocSlotLocation::FusedCond,
        SlotLoc::Dead => RegallocSlotLocation::Dead,
    };
    RegallocSlotEntry { slot, location }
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

fn live_before_stmt_only(stmt: &StoreWorldStmt, live_after: &BTreeSet<usize>) -> BTreeSet<usize> {
    match stmt {
        StoreWorldStmt::Nop => live_after.clone(),
        StoreWorldStmt::SetConst { dst, imm: _ } => {
            let mut out = live_after.clone();
            out.remove(dst);
            out
        }
        StoreWorldStmt::Copy { dst, src } => {
            let mut out = live_after.clone();
            out.remove(dst);
            out.insert(*src);
            out
        }
        StoreWorldStmt::BinOp {
            op: _,
            dst,
            lhs,
            rhs,
        } => {
            let mut out = live_after.clone();
            out.remove(dst);
            out.insert(*lhs);
            out.insert(*rhs);
            out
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
            let mut out = live_after.clone();
            out.remove(dst);
            out.insert(*base);
            out.insert(*idx);
            out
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
            let mut out = live_after.clone();
            out.insert(*base);
            out.insert(*idx);
            out.insert(*val);
            out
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
            let mut out = live_after.clone();
            out.remove(dst);
            for &a in args {
                out.insert(a);
            }
            out
        }
        StoreWorldStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => {
            let mut out = live_before_stmt_only(then_body, live_after);
            out.extend(live_before_stmt_only(else_body, live_after));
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
                let body_in = live_before_stmt_only(body, &loop_head);
                let mut next = loop_head.clone();
                next.extend(body_in);
                if next == loop_head {
                    break;
                }
                loop_head = next;
            }
            // Before loop entry, `iter_slot` is initialized to 0 while `count_slot` is read.
            loop_head.remove(iter_slot);
            loop_head.insert(*count_slot);
            loop_head
        }
        StoreWorldStmt::Pair(a, b) => {
            let mid = live_before_stmt_only(b, live_after);
            live_before_stmt_only(a, &mid)
        }
    }
}

fn collect_call_liveness(
    stmt: &StoreWorldStmt,
    base_ord: usize,
    live_after: &BTreeSet<usize>,
    per_call: &mut BTreeMap<usize, BTreeSet<usize>>,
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
            let mut out = collect_call_liveness(then_body, base_ord, live_after, per_call);
            out.extend(collect_call_liveness(
                else_body,
                base_ord + then_calls,
                live_after,
                per_call,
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
                let body_in = live_before_stmt_only(body, &loop_head);
                let mut next = loop_head.clone();
                next.extend(body_in);
                if next == loop_head {
                    break;
                }
                loop_head = next;
            }
            let _ = collect_call_liveness(body, base_ord, &loop_head, per_call);
            loop_head.remove(iter_slot);
            loop_head.insert(*count_slot);
            loop_head
        }
        StoreWorldStmt::Pair(a, b) => {
            let a_calls = a.call_count();
            let mid = collect_call_liveness(b, base_ord + a_calls, live_after, per_call);
            collect_call_liveness(a, base_ord, &mid, per_call)
        }
        other => live_before_stmt_only(other, live_after),
    }
}

fn compute_call_liveness(stmt: &StoreWorldStmt, ret_slot: usize) -> CallLivenessReport {
    let mut exit_live = BTreeSet::new();
    exit_live.insert(ret_slot);
    let mut per_call_live_across = BTreeMap::new();
    let _ = collect_call_liveness(stmt, 0, &exit_live, &mut per_call_live_across);
    let mut live_across_any_call = BTreeSet::new();
    for set in per_call_live_across.values() {
        live_across_any_call.extend(set.iter().copied());
    }
    CallLivenessReport {
        live_across_any_call,
        per_call_live_across,
    }
}

fn plan_allocation(prog: &StoreWorldSsaProgram) -> Result<AllocationPlan, CallError> {
    plan_allocation_inner(prog, None)
}

fn plan_allocation_inner(
    prog: &StoreWorldSsaProgram,
    call_liveness: Option<&CallLivenessReport>,
) -> Result<AllocationPlan, CallError> {
    let num_slots = prog.num_slots();
    let ret_slot = prog.ret_slot();
    if num_slots < 4 {
        return Err(CallError::new(
            "E_REGALLOC_INVALID_SLOTS",
            format!("num_slots ({num_slots}) must be >= 4"),
        ));
    }
    if ret_slot >= num_slots {
        return Err(CallError::new(
            "E_REGALLOC_INVALID_RET",
            format!("ret_slot ({ret_slot}) >= num_slots ({num_slots})"),
        ));
    }

    let mut analysis = SlotAnalysis::new(num_slots);
    analysis.walk(prog.body(), 0, false);
    let exit_pos = analysis.pos;
    analysis.note_read(ret_slot, 1, exit_pos);

    let mut seen_read = vec![false; num_slots];
    let mut consts = vec![None; num_slots];
    collect_top_level_consts(prog.body(), &analysis, &mut seen_read, &mut consts);

    let mut fused_conds = vec![false; num_slots];
    collect_fused_conds(prog.body(), &analysis, ret_slot, &mut fused_conds);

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
        } else if analysis.reads[s] > 0 || s == ret_slot {
            live_candidates.push((analysis.weighted_uses[s], s));
        } else {
            slot_locs[s] = SlotLoc::Dead;
            dead_slots += 1;
        }
    }

    // Color hottest live intervals first; break ties deterministically by ascending slot index.
    live_candidates.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));

    let mut reg_intervals: [Vec<(usize, usize)>; ALLOCATABLE_REGS.len()] =
        std::array::from_fn(|_| Vec::new());
    let mut spill_intervals: Vec<Vec<(usize, usize)>> = Vec::new();
    let mut reg_allocated_slots = 0usize;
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
            if intervals.iter().all(|&iv| !intervals_overlap(iv, interval)) {
                intervals.push(interval);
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
                if intervals.iter().all(|&iv| !intervals_overlap(iv, interval)) {
                    intervals.push(interval);
                    assigned_spill = Some(sp_idx);
                    break;
                }
            }
            let sp_idx = match assigned_spill {
                Some(idx) => idx,
                None => {
                    spill_intervals.push(vec![interval]);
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
            let preserved = match loc {
                SlotLoc::Reg(r) => r.is_callee_saved(),
                SlotLoc::Stack(_) | SlotLoc::Const(_) => true,
                SlotLoc::FusedCond | SlotLoc::Dead => false,
            };
            if !preserved {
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

    let has_calls = call_liveness.is_some() && prog.body().call_count() > 0;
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
    let _ = verify_pre_call_rsp_alignment(saved_callee_regs.len(), frame_bytes, has_calls)?;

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
// Low-Level x86-64 Instruction Encoders (System V AMD64 PIC)
// ============================================================================

fn fits_i32(v: u64) -> Option<i32> {
    i32::try_from(v as i64).ok()
}

fn emit_rex(out: &mut Vec<u8>, w: bool, r: bool, x: bool, b: bool, force: bool) {
    let bits = (u8::from(w) << 3) | (u8::from(r) << 2) | (u8::from(x) << 1) | u8::from(b);
    if force || bits != 0 {
        out.push(0x40 | bits);
    }
}

fn emit_push(out: &mut Vec<u8>, reg: Gpr) {
    if reg.is_ext() {
        out.push(0x41);
    }
    out.push(0x50 | reg.low3());
}

fn emit_pop(out: &mut Vec<u8>, reg: Gpr) {
    if reg.is_ext() {
        out.push(0x41);
    }
    out.push(0x58 | reg.low3());
}

fn emit_sub_rsp(out: &mut Vec<u8>, bytes: usize) -> Result<(), CallError> {
    if bytes == 0 {
        return Ok(());
    }
    if let Ok(imm8) = i8::try_from(bytes) {
        out.extend_from_slice(&[0x48, 0x83, 0xec, imm8 as u8]);
    } else {
        let imm32 = i32::try_from(bytes).map_err(|_| {
            CallError::new("E_REGALLOC_FRAME_OVERFLOW", "frame_bytes exceeds i32")
        })?;
        out.extend_from_slice(&[0x48, 0x81, 0xec]);
        out.extend_from_slice(&imm32.to_le_bytes());
    }
    Ok(())
}

fn emit_add_rsp(out: &mut Vec<u8>, bytes: usize) -> Result<(), CallError> {
    if bytes == 0 {
        return Ok(());
    }
    if let Ok(imm8) = i8::try_from(bytes) {
        out.extend_from_slice(&[0x48, 0x83, 0xc4, imm8 as u8]);
    } else {
        let imm32 = i32::try_from(bytes).map_err(|_| {
            CallError::new("E_REGALLOC_FRAME_OVERFLOW", "frame_bytes exceeds i32")
        })?;
        out.extend_from_slice(&[0x48, 0x81, 0xc4]);
        out.extend_from_slice(&imm32.to_le_bytes());
    }
    Ok(())
}

/// `mov dst, src` (64-bit; emits 0 bytes if `dst == src`).
fn emit_mov_rr(out: &mut Vec<u8>, dst: Gpr, src: Gpr) {
    if dst == src {
        return;
    }
    emit_rex(out, true, src.is_ext(), false, dst.is_ext(), false);
    out.push(0x89);
    out.push(0xc0 | (src.low3() << 3) | dst.low3());
}

/// Compact 64-bit immediate materialization into `dst`.
fn emit_mov_imm(out: &mut Vec<u8>, dst: Gpr, imm: u64) {
    if imm == 0 {
        // `xor dst32, dst32` (2-3 bytes; zero-extends to 64-bit).
        emit_rex(out, false, dst.is_ext(), false, dst.is_ext(), false);
        out.push(0x31);
        out.push(0xc0 | (dst.low3() << 3) | dst.low3());
    } else if let Ok(imm32) = u32::try_from(imm) {
        // `mov dst32, imm32` (5-6 bytes; zero-extends to 64-bit).
        emit_rex(out, false, false, false, dst.is_ext(), false);
        out.push(0xb8 | dst.low3());
        out.extend_from_slice(&imm32.to_le_bytes());
    } else if let Some(simm32) = fits_i32(imm) {
        // `mov dst64, imm32_sext` (7 bytes).
        emit_rex(out, true, false, false, dst.is_ext(), false);
        out.push(0xc7);
        out.push(0xc0 | dst.low3());
        out.extend_from_slice(&simm32.to_le_bytes());
    } else {
        // `movabs dst64, imm64` (10 bytes).
        emit_rex(out, true, false, false, dst.is_ext(), false);
        out.push(0xb8 | dst.low3());
        out.extend_from_slice(&imm.to_le_bytes());
    }
}

/// Unified ModRM + SIB + displacement emitter for `[base + disp]` or `[base + index + disp]`.
fn emit_mem_modrm_sib_disp(
    out: &mut Vec<u8>,
    reg_field_low3: u8,
    base: Gpr,
    index: Option<Gpr>,
    disp: i32,
) {
    let base_low3 = base.low3();
    let needs_disp0_as_disp8 = disp == 0 && base_low3 == 5; // r13 requires mod=01 disp8=0
    let (mod_bits, disp_len) = if disp == 0 && !needs_disp0_as_disp8 {
        (0u8, 0usize)
    } else if i8::try_from(disp).is_ok() {
        (1u8, 1usize)
    } else {
        (2u8, 4usize)
    };

    if let Some(idx) = index {
        debug_assert_ne!(idx, Gpr::Rsp, "rsp cannot be a SIB index register");
        out.push((mod_bits << 6) | ((reg_field_low3 & 7) << 3) | 4);
        out.push((idx.low3() << 3) | base_low3);
    } else if base_low3 == 4 {
        // rsp / r12 requires a SIB byte with index=4 (none).
        out.push((mod_bits << 6) | ((reg_field_low3 & 7) << 3) | 4);
        out.push(0x20 | base_low3);
    } else {
        out.push((mod_bits << 6) | ((reg_field_low3 & 7) << 3) | base_low3);
    }

    match disp_len {
        0 => {}
        1 => out.push((disp as i8) as u8),
        4 => out.extend_from_slice(&disp.to_le_bytes()),
        _ => unreachable!(),
    }
}

/// `mov dst, [rbp - disp8]` (or `[rbp - disp32]` when `disp > 127`), matching `X86_64RegAllocSem.loadSpill`.
fn emit_load_stack(out: &mut Vec<u8>, dst: Gpr, off: u32) -> Result<(), CallError> {
    if off == 0 {
        return Err(CallError::new(
            "E_REGALLOC_FRAME_OVERFLOW",
            "spill offset must be >= 8",
        ));
    }
    let disp = i32::try_from(off)
        .ok()
        .and_then(i32::checked_neg)
        .ok_or_else(|| CallError::new("E_REGALLOC_FRAME_OVERFLOW", "stack offset exceeds i32"))?;
    emit_rex(out, true, dst.is_ext(), false, false, false);
    out.push(0x8b);
    emit_mem_modrm_sib_disp(out, dst.low3(), Gpr::Rbp, None, disp);
    Ok(())
}

/// `mov [rbp - disp8], src` (or `[rbp - disp32]` when `disp > 127`), matching `X86_64RegAllocSem.storeSpill`.
fn emit_store_stack(out: &mut Vec<u8>, off: u32, src: Gpr) -> Result<(), CallError> {
    if off == 0 {
        return Err(CallError::new(
            "E_REGALLOC_FRAME_OVERFLOW",
            "spill offset must be >= 8",
        ));
    }
    let disp = i32::try_from(off)
        .ok()
        .and_then(i32::checked_neg)
        .ok_or_else(|| CallError::new("E_REGALLOC_FRAME_OVERFLOW", "stack offset exceeds i32"))?;
    emit_rex(out, true, src.is_ext(), false, false, false);
    out.push(0x89);
    emit_mem_modrm_sib_disp(out, src.low3(), Gpr::Rbp, None, disp);
    Ok(())
}

/// ALU register-to-register (`op dst, src`: `Add=0x01, Or=0x09, And=0x21, Sub=0x29, Xor=0x31, Cmp=0x39`).
fn emit_alu_rr(out: &mut Vec<u8>, opcode: u8, dst: Gpr, src: Gpr) {
    emit_rex(out, true, src.is_ext(), false, dst.is_ext(), false);
    out.push(opcode);
    out.push(0xc0 | (src.low3() << 3) | dst.low3());
}

/// ALU register-immediate (`subop`: `Add=0, Or=1, And=4, Sub=5, Xor=6, Cmp=7`).
fn emit_alu_ri(out: &mut Vec<u8>, subop: u8, dst: Gpr, imm: i32) {
    emit_rex(out, true, false, false, dst.is_ext(), false);
    if let Ok(imm8) = i8::try_from(imm) {
        out.push(0x83);
        out.push(0xc0 | ((subop & 7) << 3) | dst.low3());
        out.push(imm8 as u8);
    } else {
        out.push(0x81);
        out.push(0xc0 | ((subop & 7) << 3) | dst.low3());
        out.extend_from_slice(&imm.to_le_bytes());
    }
}

/// `imul dst, src` (64-bit).
fn emit_imul_rr(out: &mut Vec<u8>, dst: Gpr, src: Gpr) {
    emit_rex(out, true, dst.is_ext(), false, src.is_ext(), false);
    out.extend_from_slice(&[0x0f, 0xaf]);
    out.push(0xc0 | (dst.low3() << 3) | src.low3());
}

/// `shl/shr dst, cl` (64-bit).
fn emit_shift_cl(out: &mut Vec<u8>, is_shr: bool, dst: Gpr) {
    emit_rex(out, true, false, false, dst.is_ext(), false);
    out.push(0xd3);
    out.push((if is_shr { 0xe8 } else { 0xe0 }) | dst.low3());
}

/// `shl/shr dst, imm8` (64-bit; `shamt` masked to 6 bits matching x86-64 `cl` semantics).
fn emit_shift_imm(out: &mut Vec<u8>, is_shr: bool, dst: Gpr, shamt: u8) {
    let sh = shamt & 63;
    if sh == 0 {
        return;
    }
    emit_rex(out, true, false, false, dst.is_ext(), false);
    let modrm = (if is_shr { 0xe8 } else { 0xe0 }) | dst.low3();
    if sh == 1 {
        out.push(0xd1);
        out.push(modrm);
    } else {
        out.push(0xc1);
        out.push(modrm);
        out.push(sh);
    }
}

/// `test reg, reg` (64-bit).
fn emit_test_rr(out: &mut Vec<u8>, reg: Gpr) {
    emit_rex(out, true, reg.is_ext(), false, reg.is_ext(), false);
    out.push(0x85);
    out.push(0xc0 | (reg.low3() << 3) | reg.low3());
}

/// `inc reg` (64-bit).
fn emit_inc_r(out: &mut Vec<u8>, reg: Gpr) {
    emit_rex(out, true, false, false, reg.is_ext(), false);
    out.push(0xff);
    out.push(0xc0 | reg.low3());
}

/// `cmp qword ptr [rbp - off], imm32_sext` (`imm8` compact form when in `i8`).
fn emit_cmp_stack_imm(out: &mut Vec<u8>, off: u32, imm: i32) -> Result<(), CallError> {
    if off == 0 {
        return Err(CallError::new(
            "E_REGALLOC_FRAME_OVERFLOW",
            "spill offset must be >= 8",
        ));
    }
    let disp = i32::try_from(off)
        .ok()
        .and_then(i32::checked_neg)
        .ok_or_else(|| CallError::new("E_REGALLOC_FRAME_OVERFLOW", "stack offset exceeds i32"))?;
    emit_rex(out, true, false, false, false, false);
    if let Ok(imm8) = i8::try_from(imm) {
        out.push(0x83);
        emit_mem_modrm_sib_disp(out, 7, Gpr::Rbp, None, disp);
        out.push(imm8 as u8);
    } else {
        out.push(0x81);
        emit_mem_modrm_sib_disp(out, 7, Gpr::Rbp, None, disp);
        out.extend_from_slice(&imm.to_le_bytes());
    }
    Ok(())
}

/// `setcc al; movzx dst32, al` (zero-extends 0/1 into 64-bit `dst`).
fn emit_setcc_to_reg(out: &mut Vec<u8>, setcc_op2: u8, dst: Gpr) {
    out.extend_from_slice(&[0x0f, setcc_op2, 0xc0]);
    emit_rex(out, false, dst.is_ext(), false, false, false);
    out.extend_from_slice(&[0x0f, 0xb6, 0xc0 | (dst.low3() << 3)]);
}

/// In-place big-endian byte swap on `reg` for `width`.
fn emit_bswap_load(out: &mut Vec<u8>, width: LoadWidth, reg: Gpr) {
    match width {
        LoadWidth::U8 => {}
        LoadWidth::U16 => {
            out.push(0x66);
            emit_rex(out, false, false, false, reg.is_ext(), false);
            out.push(0xc1);
            out.push(0xc0 | reg.low3());
            out.push(0x08);
        }
        LoadWidth::U32 => {
            emit_rex(out, false, false, false, reg.is_ext(), false);
            out.push(0x0f);
            out.push(0xc8 | reg.low3());
        }
        LoadWidth::U64 => {
            emit_rex(out, true, false, false, reg.is_ext(), false);
            out.push(0x0f);
            out.push(0xc8 | reg.low3());
        }
    }
}

fn emit_bswap_store_rax(out: &mut Vec<u8>, width: StoreWidth) {
    match width {
        StoreWidth::U8 => {}
        StoreWidth::U16 => out.extend_from_slice(&[0x66, 0xc1, 0xc0, 0x08]),
        StoreWidth::U32 => out.extend_from_slice(&[0x0f, 0xc8]),
        StoreWidth::U64 => out.extend_from_slice(&[0x48, 0x0f, 0xc8]),
    }
}

fn emit_mem_load(
    out: &mut Vec<u8>,
    width: LoadWidth,
    dst: Gpr,
    base: Gpr,
    index: Option<Gpr>,
    disp: i32,
) {
    let x = index.is_some_and(Gpr::is_ext);
    match width {
        LoadWidth::U8 => {
            emit_rex(out, false, dst.is_ext(), x, base.is_ext(), false);
            out.extend_from_slice(&[0x0f, 0xb6]);
            emit_mem_modrm_sib_disp(out, dst.low3(), base, index, disp);
        }
        LoadWidth::U16 => {
            emit_rex(out, false, dst.is_ext(), x, base.is_ext(), false);
            out.extend_from_slice(&[0x0f, 0xb7]);
            emit_mem_modrm_sib_disp(out, dst.low3(), base, index, disp);
        }
        LoadWidth::U32 => {
            emit_rex(out, false, dst.is_ext(), x, base.is_ext(), false);
            out.push(0x8b);
            emit_mem_modrm_sib_disp(out, dst.low3(), base, index, disp);
        }
        LoadWidth::U64 => {
            emit_rex(out, true, dst.is_ext(), x, base.is_ext(), false);
            out.push(0x8b);
            emit_mem_modrm_sib_disp(out, dst.low3(), base, index, disp);
        }
    }
}

fn emit_mem_store(
    out: &mut Vec<u8>,
    width: StoreWidth,
    src: Gpr,
    base: Gpr,
    index: Option<Gpr>,
    disp: i32,
) {
    let x = index.is_some_and(Gpr::is_ext);
    match width {
        StoreWidth::U8 => {
            let force_rex = src.enc() >= 4;
            emit_rex(out, false, src.is_ext(), x, base.is_ext(), force_rex);
            out.push(0x88);
            emit_mem_modrm_sib_disp(out, src.low3(), base, index, disp);
        }
        StoreWidth::U16 => {
            out.push(0x66);
            emit_rex(out, false, src.is_ext(), x, base.is_ext(), false);
            out.push(0x89);
            emit_mem_modrm_sib_disp(out, src.low3(), base, index, disp);
        }
        StoreWidth::U32 => {
            emit_rex(out, false, src.is_ext(), x, base.is_ext(), false);
            out.push(0x89);
            emit_mem_modrm_sib_disp(out, src.low3(), base, index, disp);
        }
        StoreWidth::U64 => {
            emit_rex(out, true, src.is_ext(), x, base.is_ext(), false);
            out.push(0x89);
            emit_mem_modrm_sib_disp(out, src.low3(), base, index, disp);
        }
    }
}

fn patch_rel32(out: &mut [u8], disp_offset: usize, target: usize) -> Result<(), CallError> {
    let next_pc = disp_offset + 4;
    let rel = (target as i64) - (next_pc as i64);
    let disp = i32::try_from(rel).map_err(|_| {
        CallError::new(
            "E_REGALLOC_REL32_RANGE",
            format!("branch displacement {rel} exceeds i32"),
        )
    })?;
    out[disp_offset..disp_offset + 4].copy_from_slice(&disp.to_le_bytes());
    Ok(())
}

/// Second opcode byte of `0F 8x rel32` for jumping when `op` is FALSE vs TRUE.
fn cmp_jcc_op2(op: ScalarBinOp, jump_if_true: bool) -> u8 {
    match (op, jump_if_true) {
        (ScalarBinOp::Eq, true) => 0x84,   // je
        (ScalarBinOp::Eq, false) => 0x85,  // jne
        (ScalarBinOp::Ne, true) => 0x85,   // jne
        (ScalarBinOp::Ne, false) => 0x84,  // je
        (ScalarBinOp::Ult, true) => 0x82,  // jb
        (ScalarBinOp::Ult, false) => 0x83, // jae
        (ScalarBinOp::Ule, true) => 0x86,  // jbe
        (ScalarBinOp::Ule, false) => 0x87, // ja
        (ScalarBinOp::Slt, true) => 0x8c,  // jl
        (ScalarBinOp::Slt, false) => 0x8d, // jge
        (ScalarBinOp::Sle, true) => 0x8e,  // jle
        (ScalarBinOp::Sle, false) => 0x8f, // jg
        _ => unreachable!("cmp_jcc_op2 called on non-comparison op"),
    }
}

// ============================================================================
// Pass 2: Register-Allocated `StoreWorldStmt` Code Emission
// ============================================================================

struct PendingCallPatch {
    call_offset: usize,
    callee_idx: usize,
    arg_homes: Vec<RegallocSlotEntry>,
    dst_home: RegallocSlotEntry,
    live_across_homes: Vec<RegallocSlotEntry>,
}

struct LinkedEmitState<'a> {
    callees: &'a [RegallocCalleeInput],
    liveness: &'a CallLivenessReport,
    next_call_ord: usize,
    pending_calls: Vec<PendingCallPatch>,
}

struct RegallocEmitter<'a> {
    locs: &'a [SlotLoc],
    out: Vec<u8>,
    linked: Option<LinkedEmitState<'a>>,
}

impl<'a> RegallocEmitter<'a> {
    fn new(locs: &'a [SlotLoc]) -> Self {
        Self {
            locs,
            out: Vec::with_capacity(512),
            linked: None,
        }
    }

    fn new_linked(
        locs: &'a [SlotLoc],
        callees: &'a [RegallocCalleeInput],
        liveness: &'a CallLivenessReport,
    ) -> Self {
        Self {
            locs,
            out: Vec::with_capacity(512),
            linked: Some(LinkedEmitState {
                callees,
                liveness,
                next_call_ord: 0,
                pending_calls: Vec::new(),
            }),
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
                emit_load_stack(&mut self.out, scratch, off)?;
                Ok(scratch)
            }
            SlotLoc::Const(imm) => {
                emit_mov_imm(&mut self.out, scratch, imm);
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
            SlotLoc::Reg(r) => emit_mov_rr(&mut self.out, dst, r),
            SlotLoc::Stack(off) => emit_load_stack(&mut self.out, dst, off)?,
            SlotLoc::Const(imm) => emit_mov_imm(&mut self.out, dst, imm),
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
            SlotLoc::Reg(r) => emit_mov_rr(&mut self.out, r, src),
            SlotLoc::Stack(off) => emit_store_stack(&mut self.out, off, src)?,
            SlotLoc::Dead | SlotLoc::Const(_) | SlotLoc::FusedCond => {}
        }
        Ok(())
    }

    fn emit_cmp_slots(&mut self, lhs: usize, rhs: usize) -> Result<(), CallError> {
        match (self.loc(lhs)?, self.loc(rhs)?) {
            (SlotLoc::Stack(off), SlotLoc::Const(c)) if fits_i32(c).is_some() => {
                emit_cmp_stack_imm(&mut self.out, off, fits_i32(c).unwrap_or(0))
            }
            _ => {
                let lr = self.materialize_in_reg(lhs, Gpr::Rax)?;
                match self.loc(rhs)? {
                    SlotLoc::Const(c) if fits_i32(c).is_some() => {
                        emit_alu_ri(&mut self.out, 7, lr, fits_i32(c).unwrap_or(0));
                    }
                    _ => {
                        let rr = self.materialize_in_reg(rhs, Gpr::Rcx)?;
                        emit_alu_rr(&mut self.out, 0x39, lr, rr);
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
                    emit_mov_imm(&mut self.out, Gpr::Rcx, c);
                    Ok((base_reg, Some(Gpr::Rcx), 0))
                }
            }
            SlotLoc::Reg(ir) => Ok((base_reg, Some(ir), 0)),
            SlotLoc::Stack(off) => {
                emit_load_stack(&mut self.out, Gpr::Rcx, off)?;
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

        let (rr_op, ri_subop, commutative) = match op {
            ScalarBinOp::Add => (0x01u8, 0u8, true),
            ScalarBinOp::Bor => (0x09u8, 1u8, true),
            ScalarBinOp::Band => (0x21u8, 4u8, true),
            ScalarBinOp::Sub => (0x29u8, 5u8, false),
            ScalarBinOp::Bxor => (0x31u8, 6u8, true),
            _ => unreachable!("handled in emit_binop"),
        };

        let lhs_loc = self.loc(lhs)?;
        let rhs_loc = self.loc(rhs)?;

        if let SlotLoc::Reg(dr) = dst_loc {
            if let SlotLoc::Const(c) = rhs_loc {
                if let Some(imm) = fits_i32(c) {
                    self.load_slot_into(lhs, dr)?;
                    if imm != 0 || op == ScalarBinOp::Band {
                        emit_alu_ri(&mut self.out, ri_subop, dr, imm);
                    }
                    return Ok(());
                }
            }
            if commutative {
                if let SlotLoc::Const(c) = lhs_loc {
                    if let Some(imm) = fits_i32(c) {
                        self.load_slot_into(rhs, dr)?;
                        if imm != 0 || op == ScalarBinOp::Band {
                            emit_alu_ri(&mut self.out, ri_subop, dr, imm);
                        }
                        return Ok(());
                    }
                }
            }
            if let SlotLoc::Reg(rr) = rhs_loc {
                if dr != rr {
                    self.load_slot_into(lhs, dr)?;
                    emit_alu_rr(&mut self.out, rr_op, dr, rr);
                    return Ok(());
                } else if commutative {
                    let lr = self.materialize_in_reg(lhs, Gpr::Rax)?;
                    emit_alu_rr(&mut self.out, rr_op, dr, lr);
                    return Ok(());
                }
            }
            if lhs_loc == SlotLoc::Reg(dr) {
                let rr = self.materialize_in_reg(rhs, Gpr::Rcx)?;
                emit_alu_rr(&mut self.out, rr_op, dr, rr);
                return Ok(());
            }
        }

        self.load_slot_into(lhs, Gpr::Rax)?;
        match rhs_loc {
            SlotLoc::Const(c) if fits_i32(c).is_some() => {
                let imm = fits_i32(c).unwrap_or(0);
                if imm != 0 || op == ScalarBinOp::Band {
                    emit_alu_ri(&mut self.out, ri_subop, Gpr::Rax, imm);
                }
            }
            _ => {
                let rr = self.materialize_in_reg(rhs, Gpr::Rcx)?;
                emit_alu_rr(&mut self.out, rr_op, Gpr::Rax, rr);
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
                        emit_imul_rr(&mut self.out, dr, rr);
                        return Ok(());
                    } else if lhs_loc != SlotLoc::Reg(dr) {
                        let lr = self.materialize_in_reg(lhs, Gpr::Rax)?;
                        emit_imul_rr(&mut self.out, dr, lr);
                        return Ok(());
                    } else {
                        emit_imul_rr(&mut self.out, dr, dr);
                        return Ok(());
                    }
                }
                self.load_slot_into(lhs, Gpr::Rax)?;
                let rr = self.materialize_in_reg(rhs, Gpr::Rcx)?;
                emit_imul_rr(&mut self.out, Gpr::Rax, rr);
                self.store_reg_to_slot(dst, Gpr::Rax)
            }

            ScalarBinOp::Shl | ScalarBinOp::Shr => {
                let is_shr = op == ScalarBinOp::Shr;
                let rhs_loc = self.loc(rhs)?;
                let target = match dst_loc {
                    SlotLoc::Reg(dr) => dr,
                    _ => Gpr::Rax,
                };
                if let SlotLoc::Const(c) = rhs_loc {
                    self.load_slot_into(lhs, target)?;
                    emit_shift_imm(&mut self.out, is_shr, target, (c & 63) as u8);
                } else {
                    self.load_slot_into(rhs, Gpr::Rcx)?;
                    self.load_slot_into(lhs, target)?;
                    emit_shift_cl(&mut self.out, is_shr, target);
                }
                self.store_reg_to_slot(dst, target)
            }

            ScalarBinOp::Eq
            | ScalarBinOp::Ne
            | ScalarBinOp::Ult
            | ScalarBinOp::Ule
            | ScalarBinOp::Slt
            | ScalarBinOp::Sle => {
                let setcc_op2 = match op {
                    ScalarBinOp::Eq => 0x94u8,
                    ScalarBinOp::Ne => 0x95u8,
                    ScalarBinOp::Ult => 0x92u8,
                    ScalarBinOp::Ule => 0x96u8,
                    ScalarBinOp::Slt => 0x9cu8,
                    ScalarBinOp::Sle => 0x9eu8,
                    _ => unreachable!(),
                };
                self.emit_cmp_slots(lhs, rhs)?;
                match dst_loc {
                    SlotLoc::Reg(dr) => emit_setcc_to_reg(&mut self.out, setcc_op2, dr),
                    SlotLoc::Stack(off) => {
                        emit_setcc_to_reg(&mut self.out, setcc_op2, Gpr::Rax);
                        emit_store_stack(&mut self.out, off, Gpr::Rax)?;
                    }
                    SlotLoc::Dead | SlotLoc::Const(_) | SlotLoc::FusedCond => {}
                }
                Ok(())
            }
        }
    }

    fn emit_branch_bodies(
        &mut self,
        jcc_if_false: u8,
        jcc_if_true: u8,
        then_body: &StoreWorldStmt,
        else_body: &StoreWorldStmt,
    ) -> Result<(), CallError> {
        let then_empty = self.is_effectively_nop(then_body);
        let else_empty = self.is_effectively_nop(else_body);
        if else_empty {
            self.out
                .extend_from_slice(&[0x0f, jcc_if_false, 0, 0, 0, 0]);
            let disp_off = self.out.len() - 4;
            self.emit_stmt(then_body)?;
            let end_pc = self.out.len();
            patch_rel32(&mut self.out, disp_off, end_pc)
        } else if then_empty {
            self.out.extend_from_slice(&[0x0f, jcc_if_true, 0, 0, 0, 0]);
            let disp_off = self.out.len() - 4;
            self.emit_stmt(else_body)?;
            let end_pc = self.out.len();
            patch_rel32(&mut self.out, disp_off, end_pc)
        } else {
            self.out
                .extend_from_slice(&[0x0f, jcc_if_false, 0, 0, 0, 0]);
            let false_disp_off = self.out.len() - 4;
            self.emit_stmt(then_body)?;
            self.out.extend_from_slice(&[0xe9, 0, 0, 0, 0]);
            let jmp_disp_off = self.out.len() - 4;
            let else_pc = self.out.len();
            patch_rel32(&mut self.out, false_disp_off, else_pc)?;
            self.emit_stmt(else_body)?;
            let end_pc = self.out.len();
            patch_rel32(&mut self.out, jmp_disp_off, end_pc)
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
                                cmp_jcc_op2(*op, false),
                                cmp_jcc_op2(*op, true),
                                then_body,
                                else_body,
                            )?;
                        }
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
                    emit_mov_imm(&mut self.out, dr, *imm);
                    Ok(())
                }
                SlotLoc::Stack(off) => {
                    emit_mov_imm(&mut self.out, Gpr::Rax, *imm);
                    emit_store_stack(&mut self.out, off, Gpr::Rax)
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
                        SlotLoc::Reg(sr) => emit_store_stack(&mut self.out, off, sr),
                        _ => {
                            self.load_slot_into(*src, Gpr::Rax)?;
                            emit_store_stack(&mut self.out, off, Gpr::Rax)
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
                emit_mem_load(&mut self.out, *width, target, base_reg, idx_reg, disp);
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
                emit_mem_load(&mut self.out, *width, target, base_reg, idx_reg, disp);
                emit_bswap_load(&mut self.out, *width, target);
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
                emit_mem_store(&mut self.out, *width, val_reg, base_reg, idx_reg, disp);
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
                emit_bswap_store_rax(&mut self.out, *width);
                emit_mem_store(&mut self.out, *width, Gpr::Rax, base_reg, idx_reg, disp);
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

                // Step 2: Emit direct `0xE8 rel32` placeholder (patched once caller length is final).
                let call_offset = self.out.len();
                self.out.extend_from_slice(&[0xe8, 0, 0, 0, 0]);

                // Step 3: Store returned `rax` into destination home AFTER the call returns
                // (safe even when `dst` aliases an argument slot!).
                self.store_reg_to_slot(*dst, Gpr::Rax)?;

                let dst_home = slot_loc_to_entry(*dst, dst_loc);
                if let Some(ref mut linked) = self.linked {
                    linked.pending_calls.push(PendingCallPatch {
                        call_offset,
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
                    SlotLoc::Reg(cr) => emit_test_rr(&mut self.out, cr),
                    SlotLoc::Stack(off) => {
                        emit_load_stack(&mut self.out, Gpr::Rax, off)?;
                        emit_test_rr(&mut self.out, Gpr::Rax);
                    }
                    SlotLoc::Const(_) | SlotLoc::Dead | SlotLoc::FusedCond => unreachable!(),
                }
                // `je` (0x84) when zero (false), `jne` (0x85) when nonzero (true).
                self.emit_branch_bodies(0x84, 0x85, then_body, else_body)
            }

            StoreWorldStmt::ForLoop {
                count_slot,
                iter_slot,
                body,
            } => {
                if iter_slot == count_slot {
                    return Err(CallError::new(
                        "E_REGALLOC_LOOP_ALIAS",
                        format!("forLoop iter_slot ({iter_slot}) must not equal count_slot"),
                    ));
                }

                let iter_loc = self.loc(*iter_slot)?;
                match iter_loc {
                    SlotLoc::Reg(ir) => emit_mov_imm(&mut self.out, ir, 0),
                    SlotLoc::Stack(off) => {
                        emit_mov_imm(&mut self.out, Gpr::Rax, 0);
                        emit_store_stack(&mut self.out, off, Gpr::Rax)?;
                    }
                    SlotLoc::Const(_) | SlotLoc::Dead | SlotLoc::FusedCond => {
                        return Err(CallError::new(
                            "E_REGALLOC_INVALID_ITER",
                            format!("forLoop iter_slot ({iter_slot}) is not writable"),
                        ));
                    }
                }

                let loop_head = self.out.len();
                self.emit_cmp_slots(*iter_slot, *count_slot)?;

                // `jae loop_exit`
                self.out.extend_from_slice(&[0x0f, 0x83, 0, 0, 0, 0]);
                let exit_disp_off = self.out.len() - 4;

                self.emit_stmt(body)?;

                match iter_loc {
                    SlotLoc::Reg(ir) => emit_inc_r(&mut self.out, ir),
                    SlotLoc::Stack(off) => {
                        emit_load_stack(&mut self.out, Gpr::Rax, off)?;
                        emit_inc_r(&mut self.out, Gpr::Rax);
                        emit_store_stack(&mut self.out, off, Gpr::Rax)?;
                    }
                    SlotLoc::Const(_) | SlotLoc::Dead | SlotLoc::FusedCond => unreachable!(),
                }

                self.out.extend_from_slice(&[0xe9, 0, 0, 0, 0]);
                let back_disp_off = self.out.len() - 4;
                patch_rel32(&mut self.out, back_disp_off, loop_head)?;

                let exit_pc = self.out.len();
                patch_rel32(&mut self.out, exit_disp_off, exit_pc)
            }
        }
    }
}

// ============================================================================
// Public Entry Points
// ============================================================================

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
        emit_push(&mut emitter.out, reg);
    }
    if plan.frame_bytes > 0 {
        emit_push(&mut emitter.out, Gpr::Rbp);
        emit_mov_rr(&mut emitter.out, Gpr::Rbp, Gpr::Rsp);
        emit_sub_rsp(&mut emitter.out, plan.frame_bytes)?;
    }

    // Move live entry arguments `rdi, rsi, rdx, rcx` into their allocated slots.
    for (slot_idx, &arg_reg) in ARG_REGS.iter().enumerate() {
        match plan.slot_locs[slot_idx] {
            SlotLoc::Reg(dr) => emit_mov_rr(&mut emitter.out, dr, arg_reg),
            SlotLoc::Stack(off) => emit_store_stack(&mut emitter.out, off, arg_reg)?,
            SlotLoc::Dead | SlotLoc::Const(_) | SlotLoc::FusedCond => {}
        }
    }

    // Body.
    emitter.emit_stmt(prog.body())?;

    // Epilogue: materialize return value into `rax`, release frame, restore callee-saved regs, `ret`
    // (matches `X86_64RegAllocSem.validateEpilogue`).
    emitter.load_slot_into(prog.ret_slot(), Gpr::Rax)?;
    if plan.frame_bytes > 0 {
        emit_add_rsp(&mut emitter.out, plan.frame_bytes)?;
        emit_pop(&mut emitter.out, Gpr::Rbp);
    }
    for &reg in plan.saved_callee_regs.iter().rev() {
        emit_pop(&mut emitter.out, reg);
    }
    emitter.out.push(0xc3); // ret

    let text_bytes = emitter.out;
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
        .map(|(slot, &loc)| {
            let location = match loc {
                SlotLoc::Reg(r) => RegallocSlotLocation::Reg {
                    reg: r.name().to_string(),
                },
                SlotLoc::Stack(off) => RegallocSlotLocation::Spill {
                    disp8: off,
                    fits_disp8: i8::try_from(off).is_ok(),
                },
                SlotLoc::Const(value) => RegallocSlotLocation::Const { value },
                SlotLoc::FusedCond => RegallocSlotLocation::FusedCond,
                SlotLoc::Dead => RegallocSlotLocation::Dead,
            };
            RegallocSlotEntry { slot, location }
        })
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
        } => Ok(0),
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
/// stack-ABI, regalloc-ABI, and builtin leaf callees) using conservative call-preserving
/// register allocation, 16-byte pre-call `rsp` alignment, direct `0xE8 rel32` calls, and
/// exact checked peak-stack accounting into a standalone `-nostdlib` PIC ELF64 `.so`.
///
/// Strictly **UNTRUSTED**: emits ZERO Lean source code, ZERO tactics, and ZERO proof claims.
pub fn compile_store_world_regalloc_linked(
    prog: &StoreWorldSsaProgram,
    callees: &[RegallocCalleeInput],
) -> Result<RegallocLinkedArtifact, CallError> {
    check_supported_linked_effects(prog.body())?;
    validate_regalloc_callee_inputs(callees)?;

    let liveness = compute_call_liveness(prog.body(), prog.ret_slot());
    let plan = plan_allocation_inner(prog, Some(&liveness))?;
    let has_calls = prog.body().call_count() > 0;
    let caller_stack_bytes =
        verify_pre_call_rsp_alignment(plan.saved_callee_regs.len(), plan.frame_bytes, has_calls)?;
    let max_child_call_stack_bytes = max_child_call_stack_checked(prog.body(), callees)?;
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
        emit_push(&mut emitter.out, reg);
    }
    if plan.frame_bytes > 0 {
        emit_push(&mut emitter.out, Gpr::Rbp);
        emit_mov_rr(&mut emitter.out, Gpr::Rbp, Gpr::Rsp);
        emit_sub_rsp(&mut emitter.out, plan.frame_bytes)?;
    }

    // Move live entry arguments `rdi, rsi, rdx, rcx` into their allocated slots.
    for (slot_idx, &arg_reg) in ARG_REGS.iter().enumerate() {
        match plan.slot_locs[slot_idx] {
            SlotLoc::Reg(dr) => emit_mov_rr(&mut emitter.out, dr, arg_reg),
            SlotLoc::Stack(off) => emit_store_stack(&mut emitter.out, off, arg_reg)?,
            SlotLoc::Dead | SlotLoc::Const(_) | SlotLoc::FusedCond => {}
        }
    }

    // Body (emitting `0xE8` placeholders for all direct calls).
    emitter.emit_stmt(prog.body())?;

    // Epilogue: materialize return value into `rax`, release frame, restore callee-saved regs, `ret`.
    emitter.load_slot_into(prog.ret_slot(), Gpr::Rax)?;
    if plan.frame_bytes > 0 {
        emit_add_rsp(&mut emitter.out, plan.frame_bytes)?;
        emit_pop(&mut emitter.out, Gpr::Rbp);
    }
    for &reg in plan.saved_callee_regs.iter().rev() {
        emit_pop(&mut emitter.out, reg);
    }
    emitter.out.push(0xc3); // ret

    let pending_calls = emitter
        .linked
        .take()
        .map(|s| s.pending_calls)
        .unwrap_or_default();
    let mut caller_bytes = emitter.out;
    let caller_len = caller_bytes.len();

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

    // Patch every direct `0xE8 rel32` call site against its exact placed callee entry.
    let mut call_sites = Vec::with_capacity(pending_calls.len());
    for pending in pending_calls {
        let PendingCallPatch {
            call_offset,
            callee_idx,
            arg_homes,
            dst_home,
            live_across_homes,
        } = pending;
        let placed = placed_callees.get(callee_idx).ok_or_else(|| {
            CallError::new(
                "E_REGALLOC_UNKNOWN_CALLEE",
                format!("callee_idx {callee_idx} missing during call patching"),
            )
        })?;
        let next_pc = call_offset.checked_add(5).ok_or_else(|| {
            CallError::new("E_REGALLOC_REL32_RANGE", "call site PC overflow")
        })?;
        let rel = (placed.target_offset as i64) - (next_pc as i64);
        let disp32 = i32::try_from(rel).map_err(|_| {
            CallError::new(
                "E_REGALLOC_REL32_RANGE",
                format!("call displacement {rel} exceeds i32"),
            )
        })?;
        patch_rel32(&mut caller_bytes, call_offset + 1, placed.target_offset)?;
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

    // Assemble contiguous linked `.text` image with `0xCC` INT3 trap padding between functions.
    let mut linked_text_bytes = Vec::with_capacity(cursor);
    linked_text_bytes.extend_from_slice(&caller_bytes);
    for (placed, inp) in placed_callees.iter().zip(callees.iter()) {
        linked_text_bytes.resize(placed.target_offset, 0xCC);
        linked_text_bytes.extend_from_slice(&inp.text_bytes);
    }

    let extra_syms: Vec<ExportedTextSymbol> = placed_callees
        .iter()
        .map(|p| ExportedTextSymbol {
            name: p.name.clone(),
            offset_in_text: p.target_offset,
            size: p.byte_len,
        })
        .collect();
    let elf_bytes = package_linked_pic_elf64_so(prog.fn_name(), &linked_text_bytes, &extra_syms)?;

    let caller_blake3 = hash_pcc_text_bytes(&caller_bytes);
    let raw_caller_blake3 = blake3::hash(&caller_bytes).to_hex().to_string();
    let linked_text_blake3 = hash_pcc_text_bytes(&linked_text_bytes);
    let raw_linked_text_blake3 = blake3::hash(&linked_text_bytes).to_hex().to_string();
    let elf_blake3 = blake3::hash(&elf_bytes).to_hex().to_string();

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

    Ok(RegallocLinkedArtifact {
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
        caller_stack_bytes,
        max_child_call_stack_bytes,
        static_stack_bound_bytes,
        pre_call_rsp_16_aligned: !has_calls || caller_stack_bytes % 16 == 8,
        caller_len,
        linked_text_len: linked_text_bytes.len(),
        caller_blake3,
        raw_caller_blake3,
        linked_text_blake3,
        raw_linked_text_blake3,
        elf_blake3,
        stmt_count: prog.body().stmt_count(),
        call_site_count: call_sites.len(),
        alloc_map,
        callees: placed_callees,
        call_sites,
        caller_bytes,
        linked_text_bytes,
        elf_bytes,
    })
}

/// Resolve callees from untrusted [`SwLinkInputTable`] + builtin [`CalleeRegistry`] and compile
/// with [`compile_store_world_regalloc_linked`] (zero fabricated proof records).
pub fn compile_store_world_regalloc_linked_with_tables(
    prog: &StoreWorldSsaProgram,
    reg: &CalleeRegistry,
    sw_links: Option<&SwLinkInputTable>,
    default_sw_abi: RegallocCalleeAbiKind,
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
    compile_store_world_regalloc_linked(prog, &entries)
}

/// Resolve callees from a certified [`StoreWorldCalleeStore`] (downgrading strictly to untrusted
/// link material) + builtin [`CalleeRegistry`] and compile with [`compile_store_world_regalloc_linked`].
pub fn compile_store_world_regalloc_linked_with_store(
    prog: &StoreWorldSsaProgram,
    reg: &CalleeRegistry,
    sw_store: Option<&StoreWorldCalleeStore>,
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
    compile_store_world_regalloc_linked(prog, &entries)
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
            independent_kernel_verified: true,
            trust_model: "lean4.35+nanoda-8MB+leanchecker-paranoid".to_string(),
            export_blake3: Some(
                blake3::hash(format!("test-sw-export:{}", parsed.fn_name()).as_bytes())
                    .to_hex()
                    .to_string(),
            ),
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
}
