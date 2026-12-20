#![forbid(unsafe_code)]
//! Untrusted Superoptimizing x86-64 + AVX2 256-Bit SIMD Backend for Leaf `StoreWorld` SSA (`noble-lower`).
//!
//! **Strict TCB Boundary (`AGENTS.md §3`):**
//! - This module is 100% **UNTRUSTED** and emits **ZERO** Lean source code, **ZERO** proof
//!   tactics, **ZERO** theorem statements, and **ZERO** `independent_kernel_verified` flags.
//! - Every emitted compact immediate-operand, `[base + disp]`, `lea`, `imul r, r, imm`,
//!   `mov r32, r32`, `shl/shr r, 1`, and AVX2 VEX (`0xC5`/`0xC4` `vmovdqu`/`vpaddd`/`vpxor`/
//!   `vzeroupper`) instruction matches the formal semantics in
//!   `verification/gpu-lower/proofs/X86_64RegAllocSuperoptSem.lean` bit-for-bit.
//! - Emits a strictly data-only [`SuperoptWitness`] recording applied rewrites and AVX2 vector
//!   sites alongside the standalone PIC ELF64 `.so` and raw `.text` bytes.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use serde::{Deserialize, Serialize};

use noble_ssa::nssa_call_ir::{CallError, CalleeRegistry, LoadWidth, ScalarBinOp};
use noble_ssa::nssa_store_world_ir::{
    parse_store_world_ssa, MemRegionClass, StoreWidth, StoreWorldSsaProgram, StoreWorldStmt,
};
use noble_ssa::pcc_ssa::hash_pcc_text_bytes;

use crate::nssa_call_emit::package_linked_pic_elf64_so;
use crate::store_world_locations::{
    location_report, EmittedLoop, ImageFacts, LocationReport, SlotLocation,
};
use crate::store_world_regalloc::compile_store_world_regalloc;
use crate::x86_typed::{
    AluOp, BranchRelaxPolicy, CondCode, DispKind, Gpr, LabelId, MemWidth, RegAllocInst, ShiftOp,
    SpillDisp, SuperoptTypedInst, TypedAsmItem, TypedAsmProgram, X86ExtEncodeError, Ymm,
};

/// Data-only schema identifier for untrusted superoptimizer witnesses.
pub const SUPEROPT_WITNESS_SCHEMA: &str = "noble-store-world-superopt-witness/v1";

static PARITY_RUN_SEQ: AtomicU64 = AtomicU64::new(0);

/// Expanded 11-register leaf allocatable pool:
/// caller-saved `rdi, rsi, r8..r11` first (zero save/restore cost; arg0/arg1 stay in place!),
/// then callee-saved `rbx, r12..r15`. Scratch regs are `rax, rcx, rdx`.
const SUPEROPT_POOL: [Gpr; 11] = [
    Gpr::Rdi,
    Gpr::Rsi,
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

const ENTRY_ARG_REGS: [Gpr; 6] = [
    Gpr::Rdi,
    Gpr::Rsi,
    Gpr::Rdx,
    Gpr::Rcx,
    Gpr::R8,
    Gpr::R9,
];

/// AVX2 SIMD vectorization pattern recognized by the superoptimizer.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum SuperoptSimdKind {
    Xor32Bytes,
    Add32x8Lanes,
    Copy32Bytes,
    Add32x8WithCondMirror,
}

/// Data-only witness entry for a vectorized AVX2 SIMD site (zero Lean/proof fields).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SuperoptSimdSite {
    pub kind: SuperoptSimdKind,
    pub byte_offset: usize,
    pub byte_len: usize,
    pub vector_chunks: usize,
    pub scalar_iters_replaced: usize,
    pub runtime_alias_guarded: bool,
}

/// Counts of superoptimization rewrites applied during lowering.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct SuperoptPassStats {
    pub imm_alu_folded: usize,
    pub imm_cmp_folded: usize,
    pub imm_shift_folded: usize,
    pub imm_mul_folded: usize,
    pub mov32_zext_folded: usize,
    pub rol64_fusions: usize,
    pub rol32_fusions: usize,
    pub alu32_wrap_folded: usize,
    pub disp_mem_folded: usize,
    pub addr_index_folded: usize,
    pub lea_folded: usize,
    pub short_branch_relaxed: usize,
    pub avx2_xor32_loops: usize,
    pub avx2_add32_8x_loops: usize,
    pub avx2_copy32_loops: usize,
    pub avx2_instructions_emitted: usize,
    #[serde(default)]
    pub imm64_hoisted: usize,
    #[serde(default)]
    pub break_cmp_fused: usize,
    #[serde(default)]
    pub parallel_copy_blocks: usize,
    #[serde(default)]
    pub peephole_spills_elided: usize,
    #[serde(default)]
    pub peephole_moves_elided: usize,
    #[serde(default)]
    pub peephole_flags_elided: usize,
}

/// Optional output paths written by `noble-lower compile-store-world-superopt`.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct SuperoptCliOutputs {
    pub elf_path: Option<String>,
    pub bin_path: Option<String>,
    pub witness_path: Option<String>,
    pub locations_path: Option<String>,
}

/// Strictly data-only CLI JSON summary emitted by `noble-lower compile-store-world-superopt`.
/// Contains ZERO Lean code, ZERO proof terms, and ZERO verification status claims.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct SuperoptCliOutput {
    pub schema: String,
    pub status: String,
    pub trust_role: String,
    pub fn_name: String,
    pub ssa_blake3: String,
    pub text_bytes: usize,
    pub baseline_text_bytes: usize,
    pub regalloc_text_bytes: usize,
    pub size_reduction_vs_baseline_pct: f64,
    pub size_reduction_vs_regalloc_pct: f64,
    pub frame_bytes: usize,
    pub baseline_frame_bytes: usize,
    pub static_stack_bound_bytes: usize,
    pub saved_callee_regs: Vec<String>,
    pub text_blake3: String,
    pub raw_text_blake3: String,
    pub elf_blake3: String,
    pub isa_required: String,
    pub witness: SuperoptWitness,
    pub outputs: SuperoptCliOutputs,
}

/// Construct the deterministic data-only JSON receipt for `noble-lower compile-store-world-superopt`.
pub fn build_superopt_cli_output(
    artifact: &SuperoptStoreWorldArtifact,
    baseline_text_bytes: usize,
    baseline_frame_bytes: usize,
    outputs: SuperoptCliOutputs,
) -> SuperoptCliOutput {
    let size_reduction_vs_baseline_pct = if baseline_text_bytes > 0 {
        ((baseline_text_bytes as f64 - artifact.text_len as f64) * 100.0)
            / (baseline_text_bytes as f64)
    } else {
        0.0
    };
    SuperoptCliOutput {
        schema: "noble-lower-compile-store-world-superopt/v1".to_string(),
        status: "ok".to_string(),
        trust_role: "untrusted_compiler_zero_lean_emission".to_string(),
        fn_name: artifact.fn_name.clone(),
        ssa_blake3: artifact.ssa_blake3.clone(),
        text_bytes: artifact.text_len,
        baseline_text_bytes,
        regalloc_text_bytes: artifact.baseline_regalloc_text_len,
        size_reduction_vs_baseline_pct,
        size_reduction_vs_regalloc_pct: artifact.size_reduction_pct,
        frame_bytes: artifact.frame_bytes,
        baseline_frame_bytes,
        static_stack_bound_bytes: artifact.static_stack_bound_bytes,
        saved_callee_regs: artifact.saved_callee_regs.clone(),
        text_blake3: artifact.text_blake3.clone(),
        raw_text_blake3: artifact.raw_text_blake3.clone(),
        elf_blake3: artifact.elf_blake3.clone(),
        isa_required: artifact.witness.isa_required.clone(),
        witness: artifact.witness.clone(),
        outputs,
    }
}

/// Strictly data-only witness emitted by `compile_store_world_superopt`.
/// Contains ZERO Lean code, ZERO proof terms, and ZERO verification status flags.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SuperoptWitness {
    pub schema: String,
    pub trust_role: String,
    pub fn_name: String,
    pub ssa_blake3: String,
    pub text_blake3: String,
    pub raw_text_blake3: String,
    pub isa_required: String,
    pub stats: SuperoptPassStats,
    pub simd_sites: Vec<SuperoptSimdSite>,
}

/// Compiled superoptimized leaf `StoreWorld` artifact.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct SuperoptStoreWorldArtifact {
    pub fn_name: String,
    pub ssa_blake3: String,
    pub text_len: usize,
    pub baseline_regalloc_text_len: usize,
    pub size_reduction_bytes: isize,
    pub size_reduction_pct: f64,
    pub frame_bytes: usize,
    pub static_stack_bound_bytes: usize,
    pub saved_callee_regs: Vec<String>,
    pub text_blake3: String,
    pub raw_text_blake3: String,
    pub elf_blake3: String,
    pub witness: SuperoptWitness,
    /// Value-location report for the image (written by `--out-locations`).
    #[serde(skip)]
    pub locations: LocationReport,
    #[serde(skip)]
    pub text_bytes: Vec<u8>,
    #[serde(skip)]
    pub elf_bytes: Vec<u8>,
}

/// Per-kernel result from live AMD Zen 5 `PROT_NONE` + poisoned-stack silicon parity & latency benchmark.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct SuperoptKernelParityResult {
    pub kernel_name: String,
    pub calls_executed: u64,
    pub mismatches: u64,
    pub clobbers: u64,
    pub baseline_text_len: usize,
    pub superopt_text_len: usize,
    pub size_reduction_pct: f64,
    pub baseline_ns_per_call: f64,
    pub superopt_ns_per_call: f64,
    pub speedup_ratio: f64,
    pub avx2_instructions: usize,
}

/// Aggregate result of the live AMD Zen 5 `PROT_NONE` guarded parity suite.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct SuperoptSiliconParityReport {
    pub total_calls: u64,
    pub total_mismatches: u64,
    pub total_clobbers: u64,
    pub kernels: Vec<SuperoptKernelParityResult>,
}

// ============================================================================
// Internal IR & Analysis: Constants, Pointer Offsets, Foldable Addr-Idx, SIMD
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SlotLoc {
    Const(u64),
    FusedCond,
    FusedTemp,
    FoldedAddr { base_idx_slot: usize, disp: i32 },
    Reg(Gpr),
    Stack(u32),
    Dead,
}

impl SlotLoc {
    /// The constant this slot was folded to, if any.
    fn const_value(self) -> Option<u64> {
        match self {
            SlotLoc::Const(value) => Some(value),
            SlotLoc::FusedCond
            | SlotLoc::FusedTemp
            | SlotLoc::FoldedAddr { .. }
            | SlotLoc::Reg(_)
            | SlotLoc::Stack(_)
            | SlotLoc::Dead => None,
        }
    }

    fn report_location(self) -> SlotLocation {
        match self {
            SlotLoc::Reg(r) => SlotLocation::Reg {
                reg: r.name().to_string(),
            },
            SlotLoc::Stack(off) => SlotLocation::Stack { rbp_offset: off },
            SlotLoc::Const(value) => SlotLocation::Const { value },
            SlotLoc::FusedCond | SlotLoc::FusedTemp | SlotLoc::FoldedAddr { .. } => {
                SlotLocation::Folded
            }
            SlotLoc::Dead => SlotLocation::Dead,
        }
    }
}

/// A scalar loop's symbolic labels, resolved to byte offsets after layout.
struct LoopLabels {
    ordinal: usize,
    head: LabelId,
    exit: LabelId,
    iter_slot: usize,
    count_slot: usize,
}

/// Peephole-fused multi-statement pattern recognized in a flattened `StoreWorldStmt` sequence.
#[derive(Clone, Debug, PartialEq, Eq)]
enum FusedPeephole {
    /// 64-bit constant rotate left (`rol r64, k`, or `ror r64, 1` when `k == 63`).
    Rol64Imm {
        src_x: usize,
        shamt: u8,
        dst: usize,
        consumed: usize,
    },
    /// 64-bit variable rotate left (`rol r64, cl`) where `rsub = sub 64, rot` precedes in the same block.
    Rol64Var {
        src_x: usize,
        rot_slot: usize,
        dst: usize,
        consumed: usize,
    },
    /// 32-bit constant rotate left (`rol r32, k`, or `ror r32, 1` when `k == 31`),
    /// zero-extending to 64 bits (soundly gated by `known_u32_slots.contains(&src_x)`).
    Rol32Imm {
        src_x: usize,
        shamt: u8,
        dst: usize,
        consumed: usize,
    },
    /// Fused `xor` + 32-bit constant rotate left (`rol32(lhs ^ rhs, k)`), zero-extending to 64 bits
    /// (soundly gated by `known_u32` on both `lhs` and `rhs`). Eliminates intermediate xor temp spill.
    XorRol32Imm {
        lhs: usize,
        rhs: usize,
        shamt: u8,
        dst: usize,
        consumed: usize,
    },
    /// 32-bit wrapping addition `(lhs + rhs) & 0xffffffff` -> 2–3 byte `add dst32, src32/imm`.
    Add32Wrap {
        lhs: usize,
        rhs: usize,
        dst: usize,
        consumed: usize,
    },
    /// 32-bit 3-operand wrapping addition `((a + b) + c) & 0xffffffff` -> two 32-bit adds,
    /// eliminating the intermediate sum temporary slot.
    Add32Wrap3 {
        a: usize,
        b: usize,
        c: usize,
        dst: usize,
        consumed: usize,
    },
    /// 32-bit wrapping subtraction `(lhs - rhs) & 0xffffffff` -> 2–3 byte `sub dst32, src32/imm`.
    Sub32Wrap {
        lhs: usize,
        rhs: usize,
        dst: usize,
        consumed: usize,
    },
    /// 32-bit wrapping multiply-by-u32-const `(src_x * imm32) & 0xffffffff` -> `imul dst32, src32, imm32`.
    Mul32ImmWrap {
        src_x: usize,
        imm32: i32,
        dst: usize,
        consumed: usize,
    },
    /// 3-operand `lea dst, [a + b + disp]` fusing `t = add a, b; dst = add t, disp`.
    AddAddImmLea {
        a: usize,
        b: usize,
        disp: i32,
        dst: usize,
        consumed: usize,
    },
    /// Strength reduction `(x << 1) + x -> imul dst, x, 3`.
    Shl1AddSelf {
        src_x: usize,
        dst: usize,
        consumed: usize,
    },
    /// In-place parallel copy / permutation (`tmp_i = copy src_i; ...; dst_i = copy tmp_i`)
    /// lowered via cycle decomposition with zero temporary stack slots.
    ParallelCopyPerm {
        moves: Vec<(usize, usize)>,
        consumed: usize,
    },
}

impl FusedPeephole {
    fn consumed(&self) -> usize {
        match self {
            Self::Rol64Imm { consumed, .. }
            | Self::Rol64Var { consumed, .. }
            | Self::Rol32Imm { consumed, .. }
            | Self::XorRol32Imm { consumed, .. }
            | Self::Add32Wrap { consumed, .. }
            | Self::Add32Wrap3 { consumed, .. }
            | Self::Sub32Wrap { consumed, .. }
            | Self::Mul32ImmWrap { consumed, .. }
            | Self::AddAddImmLea { consumed, .. }
            | Self::Shl1AddSelf { consumed, .. }
            | Self::ParallelCopyPerm { consumed, .. } => *consumed,
        }
    }
}

/// Temporary slot consumption `(slot, writes_consumed, reads_consumed)` for a peephole match.
#[derive(Clone, Debug)]
struct PeepholeMatch {
    kind: FusedPeephole,
    dead_temps: Vec<(usize, usize, usize)>,
}

impl PeepholeMatch {
    fn with_temps(kind: FusedPeephole, temps: &[usize]) -> Self {
        Self {
            kind,
            dead_temps: temps.iter().map(|&t| (t, 1, 1)).collect(),
        }
    }

    fn with_temp_usage(kind: FusedPeephole, temps: Vec<(usize, usize, usize)>) -> Self {
        Self {
            kind,
            dead_temps: temps,
        }
    }

    fn temp_usages(&self) -> &[(usize, usize, usize)] {
        &self.dead_temps
    }
}

/// Derived base+const pointer provenance (`slot == root_slot + const_off`) for static alias proofs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct PtrOrigin {
    root: usize,
    offset: i64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SimdLoopPlan {
    /// `for i in 0..(32 * chunks)`: `dst[i] = src1[i] ^ src2[i]` (u8).
    Xor32 {
        dst_slot: usize,
        src1_slot: usize,
        src2_slot: usize,
        iter_slot: usize,
        chunks: usize,
    },
    /// `for i in 0..(8 * chunks)`: `dst[4*i] = (src1[4*i] + src2[4*i]) & 0xffffffff` (u32).
    Add32x8 {
        dst_slot: usize,
        src1_slot: usize,
        src2_slot: usize,
        iter_slot: usize,
        chunks: usize,
        mirror_cond_slot: Option<usize>,
        mirror_dst_slot: Option<usize>,
    },
    /// `for i in 0..(8 * chunks)`: `dst[dst_disp + 4*i] = src[4*i]` (u32).
    Copy32 {
        dst_slot: usize,
        dst_disp: i32,
        src_slot: usize,
        iter_slot: usize,
        chunks: usize,
    },
}

fn fits_i32(v: u64) -> Option<i32> {
    let s = v as i64;
    i32::try_from(s).ok()
}

fn fits_i8(v: i32) -> Option<i8> {
    i8::try_from(v).ok()
}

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

fn collect_written_slots(stmt: &StoreWorldStmt, out: &mut BTreeMap<usize, usize>) {
    match stmt {
        StoreWorldStmt::Nop
        | StoreWorldStmt::Store { .. }
        | StoreWorldStmt::StoreBE { .. }
        | StoreWorldStmt::BreakIf { cond_slot: _ } => {}
        StoreWorldStmt::SetConst { dst, .. }
        | StoreWorldStmt::Copy { dst, .. }
        | StoreWorldStmt::BinOp { dst, .. }
        | StoreWorldStmt::Load { dst, .. }
        | StoreWorldStmt::LoadBE { dst, .. }
        | StoreWorldStmt::Call { dst, .. }
        | StoreWorldStmt::CallSW { dst, .. } => {
            *out.entry(*dst).or_insert(0) += 1;
        }
        StoreWorldStmt::IfNz {
            then_body,
            else_body,
            ..
        } => {
            collect_written_slots(then_body, out);
            collect_written_slots(else_body, out);
        }
        StoreWorldStmt::ForLoop {
            iter_slot, body, ..
        } => {
            *out.entry(*iter_slot).or_insert(0) += 2;
            collect_written_slots(body, out);
        }
        StoreWorldStmt::Pair(a, b) => {
            collect_written_slots(a, out);
            collect_written_slots(b, out);
        }
    }
}

fn collect_scoped_single_def_consts(
    stmt: &StoreWorldStmt,
    writes: &BTreeMap<usize, usize>,
    total_reads: &BTreeMap<usize, usize>,
    arity: usize,
    out: &mut BTreeMap<usize, u64>,
) {
    struct Ctx<'a> {
        writes: &'a BTreeMap<usize, usize>,
        total_reads: &'a BTreeMap<usize, usize>,
        arity: usize,
        seen_read: BTreeSet<usize>,
        out: &'a mut BTreeMap<usize, u64>,
    }

    fn walk(
        stmt: &StoreWorldStmt,
        ctx: &mut Ctx<'_>,
        in_branch: bool,
        scope_reads: Option<&BTreeMap<usize, usize>>,
    ) {
        match stmt {
            StoreWorldStmt::Pair(a, b) => {
                walk(a, ctx, in_branch, scope_reads);
                walk(b, ctx, in_branch, scope_reads);
            }
            StoreWorldStmt::SetConst { dst, imm } => {
                if *dst >= ctx.arity
                    && ctx.writes.get(dst).copied().unwrap_or(0) == 1
                    && !ctx.seen_read.contains(dst)
                {
                    let all_reads_in_scope = if !in_branch {
                        true
                    } else if let Some(sr) = scope_reads {
                        sr.get(dst).copied().unwrap_or(0)
                            == ctx.total_reads.get(dst).copied().unwrap_or(0)
                    } else {
                        false
                    };
                    if all_reads_in_scope {
                        ctx.out.insert(*dst, *imm);
                    }
                }
            }
            StoreWorldStmt::IfNz {
                cond,
                then_body,
                else_body,
            } => {
                ctx.seen_read.insert(*cond);
                let mut then_reads = BTreeMap::new();
                count_slot_reads(then_body, &mut then_reads);
                walk(then_body, ctx, true, Some(&then_reads));
                let mut else_reads = BTreeMap::new();
                count_slot_reads(else_body, &mut else_reads);
                walk(else_body, ctx, true, Some(&else_reads));
            }
            StoreWorldStmt::ForLoop {
                count_slot, body, ..
            } => {
                ctx.seen_read.insert(*count_slot);
                let mut body_reads = BTreeMap::new();
                count_slot_reads(body, &mut body_reads);
                walk(body, ctx, true, Some(&body_reads));
            }
            StoreWorldStmt::Copy { src, .. } => {
                ctx.seen_read.insert(*src);
            }
            StoreWorldStmt::BinOp { lhs, rhs, .. } => {
                ctx.seen_read.insert(*lhs);
                ctx.seen_read.insert(*rhs);
            }
            StoreWorldStmt::Load { base, idx, .. } | StoreWorldStmt::LoadBE { base, idx, .. } => {
                ctx.seen_read.insert(*base);
                ctx.seen_read.insert(*idx);
            }
            StoreWorldStmt::Store { base, idx, val, .. }
            | StoreWorldStmt::StoreBE { base, idx, val, .. } => {
                ctx.seen_read.insert(*base);
                ctx.seen_read.insert(*idx);
                ctx.seen_read.insert(*val);
            }
            StoreWorldStmt::Call { args, .. } | StoreWorldStmt::CallSW { args, .. } => {
                for &a in args {
                    ctx.seen_read.insert(a);
                }
            }
            StoreWorldStmt::BreakIf { cond_slot } => {
                ctx.seen_read.insert(*cond_slot);
            }
            StoreWorldStmt::Nop => {}
        }
    }

    let mut ctx = Ctx {
        writes,
        total_reads,
        arity,
        seen_read: BTreeSet::new(),
        out,
    };
    walk(stmt, &mut ctx, false, None);
}

fn collect_top_level_ptr_origins(
    stmt: &StoreWorldStmt,
    writes: &BTreeMap<usize, usize>,
    consts: &BTreeMap<usize, u64>,
    arity: usize,
    out: &mut BTreeMap<usize, PtrOrigin>,
) {
    for a in 0..arity {
        if writes.get(&a).copied().unwrap_or(0) == 0 {
            out.entry(a).or_insert(PtrOrigin { root: a, offset: 0 });
        }
    }
    match stmt {
        StoreWorldStmt::Pair(a, b) => {
            collect_top_level_ptr_origins(a, writes, consts, arity, out);
            collect_top_level_ptr_origins(b, writes, consts, arity, out);
        }
        StoreWorldStmt::BinOp {
            op: ScalarBinOp::Add,
            dst,
            lhs,
            rhs,
        } if *dst >= arity && writes.get(dst).copied().unwrap_or(0) == 1 => {
            if let (Some(base), Some(&c)) = (out.get(lhs).copied(), consts.get(rhs)) {
                if let Some(off) = base.offset.checked_add(c as i64) {
                    out.insert(
                        *dst,
                        PtrOrigin {
                            root: base.root,
                            offset: off,
                        },
                    );
                }
            } else if let (Some(base), Some(&c)) = (out.get(rhs).copied(), consts.get(lhs)) {
                if let Some(off) = base.offset.checked_add(c as i64) {
                    out.insert(
                        *dst,
                        PtrOrigin {
                            root: base.root,
                            offset: off,
                        },
                    );
                }
            }
        }
        _ => {}
    }
}

/// Static proof that writing `[dst, dst + span)` has zero forward RAW overlap with `[src, src + span)`.
fn provably_no_forward_overlap(
    dst_slot: usize,
    dst_disp: i64,
    src_slot: usize,
    span: i64,
    origins: &BTreeMap<usize, PtrOrigin>,
) -> bool {
    if span <= 0 {
        return false;
    }
    if dst_slot == src_slot && dst_disp == 0 {
        return true;
    }
    if let (Some(d), Some(s)) = (origins.get(&dst_slot), origins.get(&src_slot)) {
        if d.root == s.root {
            // Checked i64 arithmetic prevents both Rust overflow panics and 64-bit pointer
            // wraparound aliasing (fail closed on any overflow).
            let Some(dst_off) = d.offset.checked_add(dst_disp) else {
                return false;
            };
            let Some(diff) = dst_off.checked_sub(s.offset) else {
                return false;
            };
            // Forward RAW overlap occurs iff 1 <= diff < span.
            return diff <= 0 || diff >= span;
        }
    }
    false
}

/// Detect whether a `ForLoop` matches one of the formally verified AVX2 SIMD vector loop schemas.
fn detect_simd_loop(
    count_slot: usize,
    iter_slot: usize,
    body: &StoreWorldStmt,
    consts: &BTreeMap<usize, u64>,
    slot_reads: &BTreeMap<usize, usize>,
) -> Option<SimdLoopPlan> {
    let count = *consts.get(&count_slot)?;
    let mut seq = Vec::new();
    flatten_pairs(body, &mut seq);

    // Helper: check that a temporary slot is only read inside the loop (never escapes after loop)
    // by verifying its total read count equals expected_reads.
    let single_use = |s: usize, expected: usize| -> bool {
        slot_reads.get(&s).copied().unwrap_or(0) == expected
    };

    // Pattern 1: 32*K byte XOR loop:
    //   %a = load.u8 %s1, %i
    //   %b = load.u8 %s2, %i
    //   %x = xor %a, %b
    //   store.u8 %dst, %i, %x
    if count >= 32 && count % 32 == 0 && count <= 4096 && seq.len() == 4 {
        if let (
            StoreWorldStmt::Load {
                rc: MemRegionClass::Ram,
                width: LoadWidth::U8,
                dst: a,
                base: s1,
                idx: i1,
            },
            StoreWorldStmt::Load {
                rc: MemRegionClass::Ram,
                width: LoadWidth::U8,
                dst: b,
                base: s2,
                idx: i2,
            },
            StoreWorldStmt::BinOp {
                op: ScalarBinOp::Bxor,
                dst: x,
                lhs,
                rhs,
            },
            StoreWorldStmt::Store {
                rc: MemRegionClass::Ram,
                width: StoreWidth::U8,
                base: dst,
                idx: i3,
                val,
            },
        ) = (seq[0], seq[1], seq[2], seq[3])
        {
            let xor_uses_ab = (*lhs == *a && *rhs == *b) || (*lhs == *b && *rhs == *a);
            if *i1 == iter_slot
                && *i2 == iter_slot
                && *i3 == iter_slot
                && xor_uses_ab
                && *val == *x
                && *s1 != iter_slot
                && *s2 != iter_slot
                && *dst != iter_slot
                && *a != *b
                && *a != *s2
                && *a != *dst
                && *b != *dst
                && *x != *dst
                && single_use(*a, 1)
                && single_use(*b, 1)
                && single_use(*x, 1)
            {
                return Some(SimdLoopPlan::Xor32 {
                    dst_slot: *dst,
                    src1_slot: *s1,
                    src2_slot: *s2,
                    iter_slot,
                    chunks: (count / 32) as usize,
                });
            }
        }
    }

    // Helper for u32 offset computation at loop start:
    //   %o = shl %i, 2
    //   optional: %om = and %o, mask  (where mask >= (count - 1) * 4 and mask & 3 == 0 and (mask+4) power of 2)
    let match_u32_offset = |stmts: &[&StoreWorldStmt]| -> Option<(usize, usize)> {
        if stmts.is_empty() {
            return None;
        }
        let StoreWorldStmt::BinOp {
            op: ScalarBinOp::Shl,
            dst: raw_off,
            lhs,
            rhs,
        } = stmts[0]
        else {
            return None;
        };
        if *lhs != iter_slot || *raw_off == iter_slot || consts.get(rhs).copied() != Some(2) {
            return None;
        }
        if stmts.len() >= 2 {
            if let StoreWorldStmt::BinOp {
                op: ScalarBinOp::Band,
                dst: masked_off,
                lhs: m_lhs,
                rhs: m_rhs,
            } = stmts[1]
            {
                if *m_lhs == *raw_off && *masked_off != iter_slot {
                    if let Some(&mask) = consts.get(m_rhs) {
                        let span_bytes = count.saturating_mul(4);
                        if span_bytes > 0
                            && mask
                                .checked_add(4)
                                .is_some_and(|m4| m4.is_power_of_two() && m4 >= span_bytes)
                            && (mask & 3) == 0
                            && single_use(*raw_off, 1)
                        {
                            return Some((*masked_off, 2));
                        }
                    }
                }
            }
        }
        Some((*raw_off, 1))
    };

    // Pattern 2: 8*K x u32 lane-add loop (including ChaCha20 state finalization!):
    //   %off = (i << 2) [& mask]
    //   %a = load.u32 %s1, %off
    //   %b = load.u32 %s2, %off
    //   %sum = add %a, %b
    //   %out = and %sum, 0xffffffff
    //   store.u32 %dst, %off, %out
    //   [optional: if %cond { store.u32 %dst2, %off, %out }]
    if count >= 8 && count % 8 == 0 && count <= 1024 {
        if let Some((off_slot, off_consumed)) = match_u32_offset(&seq) {
            let tail = &seq[off_consumed..];
            if tail.len() == 5 || tail.len() == 6 {
                if let (
                    StoreWorldStmt::Load {
                        rc: MemRegionClass::Ram,
                        width: LoadWidth::U32,
                        dst: a,
                        base: s1,
                        idx: i1,
                    },
                    StoreWorldStmt::Load {
                        rc: MemRegionClass::Ram,
                        width: LoadWidth::U32,
                        dst: b,
                        base: s2,
                        idx: i2,
                    },
                    StoreWorldStmt::BinOp {
                        op: ScalarBinOp::Add,
                        dst: sum,
                        lhs,
                        rhs,
                    },
                    StoreWorldStmt::BinOp {
                        op: ScalarBinOp::Band,
                        dst: out_w,
                        lhs: m_lhs,
                        rhs: m_rhs,
                    },
                    StoreWorldStmt::Store {
                        rc: MemRegionClass::Ram,
                        width: StoreWidth::U32,
                        base: dst,
                        idx: i3,
                        val,
                    },
                ) = (tail[0], tail[1], tail[2], tail[3], tail[4])
                {
                    let add_uses_ab = (*lhs == *a && *rhs == *b) || (*lhs == *b && *rhs == *a);
                    let mask_is_u32 = (*m_lhs == *sum && consts.get(m_rhs).copied() == Some(0xffff_ffff))
                        || (*m_rhs == *sum && consts.get(m_lhs).copied() == Some(0xffff_ffff));
                    let mirror_info = if tail.len() == 6 {
                        if let StoreWorldStmt::IfNz {
                            cond,
                            then_body,
                            else_body,
                        } = tail[5]
                        {
                            let mut tseq = Vec::new();
                            let mut eseq = Vec::new();
                            flatten_pairs(then_body, &mut tseq);
                            flatten_pairs(else_body, &mut eseq);
                            if eseq.is_empty() && tseq.len() == 1 {
                                if let StoreWorldStmt::Store {
                                    rc: MemRegionClass::Ram,
                                    width: StoreWidth::U32,
                                    base: m_dst,
                                    idx: m_idx,
                                    val: m_val,
                                } = tseq[0]
                                {
                                    if *m_idx == off_slot && *m_val == *out_w {
                                        Some((Some(*cond), Some(*m_dst)))
                                    } else {
                                        None
                                    }
                                } else {
                                    None
                                }
                            } else {
                                None
                            }
                        } else {
                            None
                        }
                    } else {
                        Some((None, None))
                    };
                    if let Some((mirror_cond_slot, mirror_dst_slot)) = mirror_info {
                        let expected_off_reads = if mirror_cond_slot.is_some() { 4 } else { 3 };
                        let expected_out_reads = if mirror_cond_slot.is_some() { 2 } else { 1 };
                        let iter_excluded = *s1 != iter_slot
                            && *s2 != iter_slot
                            && *dst != iter_slot
                            && mirror_cond_slot != Some(iter_slot)
                            && mirror_dst_slot != Some(iter_slot);
                        let temps = [off_slot, *a, *b, *sum, *out_w];
                        let temps_disjoint = !temps.contains(&iter_slot)
                            && !temps.contains(s1)
                            && !temps.contains(s2)
                            && !temps.contains(dst)
                            && mirror_cond_slot.is_none_or(|c| !temps.contains(&c))
                            && mirror_dst_slot.is_none_or(|d| !temps.contains(&d));
                        if *i1 == off_slot
                            && *i2 == off_slot
                            && *i3 == off_slot
                            && add_uses_ab
                            && mask_is_u32
                            && *val == *out_w
                            && iter_excluded
                            && temps_disjoint
                            && single_use(off_slot, expected_off_reads)
                            && single_use(*a, 1)
                            && single_use(*b, 1)
                            && single_use(*sum, 1)
                            && single_use(*out_w, expected_out_reads)
                        {
                            return Some(SimdLoopPlan::Add32x8 {
                                dst_slot: *dst,
                                src1_slot: *s1,
                                src2_slot: *s2,
                                iter_slot,
                                chunks: (count / 8) as usize,
                                mirror_cond_slot,
                                mirror_dst_slot,
                            });
                        }
                    }
                }
            }

            // Pattern 3: 8*K x u32 copy loop (e.g., ChaCha20 key & state copy):
            //   %off = (i << 2) [& mask]
            //   %v = load.u32 %src, %off
            //   [optional: %dst_off = add %off, disp; %dst_m = and %dst_off, mask2]
            //   store.u32 %dst, %off_or_dst_m, %v
            if tail.len() == 2 {
                if let (
                    StoreWorldStmt::Load {
                        rc: MemRegionClass::Ram,
                        width: LoadWidth::U32,
                        dst: v,
                        base: src,
                        idx: i1,
                    },
                    StoreWorldStmt::Store {
                        rc: MemRegionClass::Ram,
                        width: StoreWidth::U32,
                        base: dst,
                        idx: i2,
                        val,
                    },
                ) = (tail[0], tail[1])
                {
                    if *i1 == off_slot
                        && *i2 == off_slot
                        && *val == *v
                        && *src != iter_slot
                        && *dst != iter_slot
                        && *v != iter_slot
                        && *src != off_slot
                        && *dst != off_slot
                        && *dst != *v
                        && single_use(off_slot, 2)
                        && single_use(*v, 1)
                    {
                        return Some(SimdLoopPlan::Copy32 {
                            dst_slot: *dst,
                            dst_disp: 0,
                            src_slot: *src,
                            iter_slot,
                            chunks: (count / 8) as usize,
                        });
                    }
                }
            } else if tail.len() == 4 {
                if let (
                    StoreWorldStmt::Load {
                        rc: MemRegionClass::Ram,
                        width: LoadWidth::U32,
                        dst: v,
                        base: src,
                        idx: i1,
                    },
                    StoreWorldStmt::BinOp {
                        op: ScalarBinOp::Add,
                        dst: d_off,
                        lhs: a_lhs,
                        rhs: a_rhs,
                    },
                    StoreWorldStmt::BinOp {
                        op: ScalarBinOp::Band,
                        dst: d_mask,
                        lhs: m_lhs,
                        rhs: m_rhs,
                    },
                    StoreWorldStmt::Store {
                        rc: MemRegionClass::Ram,
                        width: StoreWidth::U32,
                        base: dst,
                        idx: i2,
                        val,
                    },
                ) = (tail[0], tail[1], tail[2], tail[3])
                {
                    let disp_opt = if *a_lhs == off_slot {
                        consts.get(a_rhs).copied()
                    } else if *a_rhs == off_slot {
                        consts.get(a_lhs).copied()
                    } else {
                        None
                    };
                    let mask2_opt = if *m_lhs == *d_off {
                        consts.get(m_rhs).copied()
                    } else if *m_rhs == *d_off {
                        consts.get(m_lhs).copied()
                    } else {
                        None
                    };
                    if let (Some(disp_u64), Some(mask2)) = (disp_opt, mask2_opt) {
                        if let (Some(disp_i32), Some(end_byte)) = (
                            fits_i32(disp_u64),
                            count
                                .checked_mul(4)
                                .and_then(|span| disp_u64.checked_add(span)),
                        ) {
                            let temps = [off_slot, *v, *d_off, *d_mask];
                            if *i1 == off_slot
                                && *i2 == *d_mask
                                && *val == *v
                                && *src != iter_slot
                                && *dst != iter_slot
                                && !temps.contains(&iter_slot)
                                && !temps.contains(src)
                                && !temps.contains(dst)
                                && disp_i32 >= 0
                                && i32::try_from(end_byte).is_ok()
                                && (disp_u64 & 3) == 0
                                && mask2
                                    .checked_add(4)
                                    .is_some_and(|m4| m4.is_power_of_two() && m4 >= end_byte)
                                && (mask2 & 3) == 0
                                && single_use(off_slot, 2)
                                && single_use(*v, 1)
                                && single_use(*d_off, 1)
                                && single_use(*d_mask, 1)
                            {
                                return Some(SimdLoopPlan::Copy32 {
                                    dst_slot: *dst,
                                    dst_disp: disp_i32,
                                    src_slot: *src,
                                    iter_slot,
                                    chunks: (count / 8) as usize,
                                });
                            }
                        }
                    }
                }
            }
        }
    }

    None
}

// ============================================================================
// Pass 1: Live-Range Analysis, Address-Index Folding & 11-Reg Interval Coloring
// ============================================================================

fn count_slot_reads(stmt: &StoreWorldStmt, reads: &mut BTreeMap<usize, usize>) {
    let mut bump = |s: usize| *reads.entry(s).or_insert(0) += 1;
    match stmt {
        StoreWorldStmt::Nop | StoreWorldStmt::SetConst { .. } => {}
        StoreWorldStmt::Copy { src, .. } => bump(*src),
        StoreWorldStmt::BinOp { lhs, rhs, .. } => {
            bump(*lhs);
            bump(*rhs);
        }
        StoreWorldStmt::Load { base, idx, .. } | StoreWorldStmt::LoadBE { base, idx, .. } => {
            bump(*base);
            bump(*idx);
        }
        StoreWorldStmt::Store { base, idx, val, .. }
        | StoreWorldStmt::StoreBE { base, idx, val, .. } => {
            bump(*base);
            bump(*idx);
            bump(*val);
        }
        StoreWorldStmt::Call { args, .. } | StoreWorldStmt::CallSW { args, .. } => {
            for &a in args {
                bump(a);
            }
        }
        StoreWorldStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => {
            bump(*cond);
            count_slot_reads(then_body, reads);
            count_slot_reads(else_body, reads);
        }
        StoreWorldStmt::ForLoop {
            count_slot, body, ..
        } => {
            bump(*count_slot);
            count_slot_reads(body, reads);
        }
        StoreWorldStmt::BreakIf { cond_slot } => bump(*cond_slot),
        StoreWorldStmt::Pair(a, b) => {
            count_slot_reads(a, reads);
            count_slot_reads(b, reads);
        }
    }
}

fn find_fused_conds(
    stmt: &StoreWorldStmt,
    writes: &BTreeMap<usize, usize>,
    reads: &BTreeMap<usize, usize>,
    fused: &mut BTreeSet<usize>,
) {
    let single_def_use = |s: usize| {
        writes.get(&s).copied().unwrap_or(0) == 1 && reads.get(&s).copied().unwrap_or(0) == 1
    };
    let mut seq = Vec::new();
    flatten_pairs(stmt, &mut seq);
    let mut idx = 0usize;
    while idx < seq.len() {
        // 4-stmt fused short-circuit:
        //   d1 = cmp1(l1, r1); d2 = cmp2(l2, r2); comb = (or|and)(d1, d2); (break_if|ifnz)(comb)
        if idx + 3 < seq.len() {
            if let (
                StoreWorldStmt::BinOp {
                    op: op1,
                    dst: d1,
                    lhs: _,
                    rhs: _,
                },
                StoreWorldStmt::BinOp {
                    op: op2,
                    dst: d2,
                    lhs: l2,
                    rhs: r2,
                },
                StoreWorldStmt::BinOp {
                    op: comb_op,
                    dst: comb,
                    lhs: cl,
                    rhs: cr,
                },
                tail_stmt,
            ) = (seq[idx], seq[idx + 1], seq[idx + 2], seq[idx + 3])
            {
                let uses_d1_d2 = (*cl == *d1 && *cr == *d2) || (*cl == *d2 && *cr == *d1);
                let base_ok = is_cmp_op(*op1)
                    && is_cmp_op(*op2)
                    && uses_d1_d2
                    && *d1 != *d2
                    && *d1 != *comb
                    && *d2 != *comb
                    && *d1 != *l2
                    && *d1 != *r2
                    && single_def_use(*d1)
                    && single_def_use(*d2)
                    && single_def_use(*comb);
                if base_ok {
                    match (comb_op, tail_stmt) {
                        (ScalarBinOp::Bor, StoreWorldStmt::BreakIf { cond_slot })
                            if *cond_slot == *comb =>
                        {
                            fused.insert(*d1);
                            fused.insert(*d2);
                            fused.insert(*comb);
                            idx += 4;
                            continue;
                        }
                        (
                            ScalarBinOp::Band | ScalarBinOp::Bor,
                            StoreWorldStmt::IfNz {
                                cond,
                                then_body,
                                else_body,
                            },
                        ) if *cond == *comb => {
                            fused.insert(*d1);
                            fused.insert(*d2);
                            fused.insert(*comb);
                            find_fused_conds(then_body, writes, reads, fused);
                            find_fused_conds(else_body, writes, reads, fused);
                            idx += 4;
                            continue;
                        }
                        _ => {}
                    }
                }
            }
        }
        // 2-stmt fused compare + branch / break_if:
        if idx + 1 < seq.len() {
            match (seq[idx], seq[idx + 1]) {
                (
                    StoreWorldStmt::BinOp { op, dst, .. },
                    StoreWorldStmt::IfNz {
                        cond,
                        then_body,
                        else_body,
                    },
                ) if is_cmp_op(*op) && *dst == *cond && single_def_use(*dst) => {
                    fused.insert(*dst);
                    find_fused_conds(then_body, writes, reads, fused);
                    find_fused_conds(else_body, writes, reads, fused);
                    idx += 2;
                    continue;
                }
                (
                    StoreWorldStmt::BinOp { op, dst, .. },
                    StoreWorldStmt::BreakIf { cond_slot },
                ) if is_cmp_op(*op) && *dst == *cond_slot && single_def_use(*dst) => {
                    fused.insert(*dst);
                    idx += 2;
                    continue;
                }
                _ => {}
            }
        }
        match seq[idx] {
            StoreWorldStmt::IfNz {
                then_body,
                else_body,
                ..
            } => {
                find_fused_conds(then_body, writes, reads, fused);
                find_fused_conds(else_body, writes, reads, fused);
            }
            StoreWorldStmt::ForLoop { body, .. } => {
                find_fused_conds(body, writes, reads, fused);
            }
            _ => {}
        }
        idx += 1;
    }
}

fn collect_written_slot_set(stmt: &StoreWorldStmt, out: &mut BTreeSet<usize>) {
    match stmt {
        StoreWorldStmt::Pair(a, b) => {
            collect_written_slot_set(a, out);
            collect_written_slot_set(b, out);
        }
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
            then_body,
            else_body,
            ..
        } => {
            collect_written_slot_set(then_body, out);
            collect_written_slot_set(else_body, out);
        }
        StoreWorldStmt::ForLoop {
            iter_slot, body, ..
        } => {
            out.insert(*iter_slot);
            collect_written_slot_set(body, out);
        }
        StoreWorldStmt::Store { .. }
        | StoreWorldStmt::StoreBE { .. }
        | StoreWorldStmt::BreakIf { .. }
        | StoreWorldStmt::Nop => {}
    }
}

/// Detect single-assignment `%addr_idx = i64.add %base_idx, const` slots consumed solely as the
/// `idx` operand of RAM `Load`/`Store`/`LoadBE`/`StoreBE`, where EVERY use of `%addr_idx` is
/// dominated by its definition and `%base_idx` is provably never mutated between definition and
/// any use (invalidating on any write to `base_idx`, across `IfNz` branches, and across `ForLoop`
/// iterations).
fn find_foldable_addr_indices(
    stmt: &StoreWorldStmt,
    writes: &BTreeMap<usize, usize>,
    reads: &BTreeMap<usize, usize>,
    consts: &BTreeMap<usize, u64>,
    arity: usize,
    ret_slot: usize,
    out: &mut BTreeMap<usize, (usize, i32)>,
) {
    struct Ctx<'a> {
        writes: &'a BTreeMap<usize, usize>,
        reads: &'a BTreeMap<usize, usize>,
        consts: &'a BTreeMap<usize, u64>,
        arity: usize,
        ret_slot: usize,
        candidates: BTreeMap<usize, (usize, i32)>,
        non_mem_idx_uses: BTreeSet<usize>,
        mem_idx_uses: BTreeSet<usize>,
        poisoned: BTreeSet<usize>,
    }

    fn invalidate_slot(slot: usize, active: &mut BTreeMap<usize, (usize, i32)>) {
        active.remove(&slot);
        active.retain(|_, (base_idx, _)| *base_idx != slot);
    }

    fn walk(
        stmt: &StoreWorldStmt,
        active: &mut BTreeMap<usize, (usize, i32)>,
        ctx: &mut Ctx<'_>,
    ) {
        match stmt {
            StoreWorldStmt::Pair(a, b) => {
                walk(a, active, ctx);
                walk(b, active, ctx);
            }
            StoreWorldStmt::BinOp {
                op: ScalarBinOp::Add,
                dst,
                lhs,
                rhs,
            } => {
                ctx.non_mem_idx_uses.insert(*lhs);
                ctx.non_mem_idx_uses.insert(*rhs);
                invalidate_slot(*dst, active);
                if *dst >= ctx.arity
                    && *dst != ctx.ret_slot
                    && ctx.writes.get(dst).copied().unwrap_or(0) == 1
                    && ctx.reads.get(dst).copied().unwrap_or(0) >= 1
                {
                    let candidate = if let Some(&c) = ctx.consts.get(rhs) {
                        fits_i32(c).map(|d| (*lhs, d))
                    } else if let Some(&c) = ctx.consts.get(lhs) {
                        fits_i32(c).map(|d| (*rhs, d))
                    } else {
                        None
                    };
                    if let Some((base_idx, disp)) = candidate {
                        if base_idx != *dst
                            && !ctx.consts.contains_key(&base_idx)
                            && !ctx.poisoned.contains(dst)
                        {
                            ctx.candidates.insert(*dst, (base_idx, disp));
                            active.insert(*dst, (base_idx, disp));
                        }
                    }
                }
            }
            StoreWorldStmt::BinOp { dst, lhs, rhs, .. } => {
                ctx.non_mem_idx_uses.insert(*lhs);
                ctx.non_mem_idx_uses.insert(*rhs);
                invalidate_slot(*dst, active);
            }
            StoreWorldStmt::SetConst { dst, .. } => {
                invalidate_slot(*dst, active);
            }
            StoreWorldStmt::Copy { dst, src } => {
                ctx.non_mem_idx_uses.insert(*src);
                invalidate_slot(*dst, active);
            }
            StoreWorldStmt::Load {
                dst, base, idx, ..
            }
            | StoreWorldStmt::LoadBE {
                dst, base, idx, ..
            } => {
                ctx.non_mem_idx_uses.insert(*base);
                if active.contains_key(idx) {
                    ctx.mem_idx_uses.insert(*idx);
                } else {
                    ctx.poisoned.insert(*idx);
                }
                invalidate_slot(*dst, active);
            }
            StoreWorldStmt::Store {
                base, idx, val, ..
            }
            | StoreWorldStmt::StoreBE {
                base, idx, val, ..
            } => {
                ctx.non_mem_idx_uses.insert(*base);
                ctx.non_mem_idx_uses.insert(*val);
                if active.contains_key(idx) {
                    ctx.mem_idx_uses.insert(*idx);
                } else {
                    ctx.poisoned.insert(*idx);
                }
            }
            StoreWorldStmt::IfNz {
                cond,
                then_body,
                else_body,
            } => {
                ctx.non_mem_idx_uses.insert(*cond);
                let mut then_active = active.clone();
                let mut else_active = active.clone();
                walk(then_body, &mut then_active, ctx);
                walk(else_body, &mut else_active, ctx);
                // Only bindings still valid and identical on BOTH branches survive after `IfNz`.
                // Any `dst` defined only in one branch or whose `base_idx` was mutated in either
                // branch is dropped so downstream uses cannot fold unsoundly.
                *active = then_active
                    .into_iter()
                    .filter(|(k, v)| else_active.get(k) == Some(v))
                    .collect();
            }
            StoreWorldStmt::ForLoop {
                count_slot,
                iter_slot,
                body,
            } => {
                ctx.non_mem_idx_uses.insert(*count_slot);
                ctx.non_mem_idx_uses.insert(*iter_slot);
                let mut loop_written = BTreeSet::new();
                loop_written.insert(*iter_slot);
                collect_written_slot_set(body, &mut loop_written);
                // Any pre-loop binding written (or whose base_idx is written) anywhere inside the
                // loop is invalidated before entering the loop body across all iterations.
                for &s in &loop_written {
                    invalidate_slot(s, active);
                }
                let entry_active = active.clone();
                let mut body_active = entry_active.clone();
                walk(body, &mut body_active, ctx);
                // Because the loop may execute 0 times, bindings introduced inside `body` cannot
                // be assumed valid after the loop.
                *active = entry_active;
            }
            StoreWorldStmt::Call { dst, args, .. } | StoreWorldStmt::CallSW { dst, args, .. } => {
                for &a in args {
                    ctx.non_mem_idx_uses.insert(a);
                }
                invalidate_slot(*dst, active);
            }
            StoreWorldStmt::BreakIf { cond_slot } => {
                ctx.non_mem_idx_uses.insert(*cond_slot);
            }
            StoreWorldStmt::Nop => {}
        }
    }

    let mut ctx = Ctx {
        writes,
        reads,
        consts,
        arity,
        ret_slot,
        candidates: BTreeMap::new(),
        non_mem_idx_uses: BTreeSet::new(),
        mem_idx_uses: BTreeSet::new(),
        poisoned: BTreeSet::new(),
    };
    let mut active = BTreeMap::new();
    walk(stmt, &mut active, &mut ctx);

    for (dst, (base_idx, disp)) in ctx.candidates {
        if ctx.mem_idx_uses.contains(&dst)
            && !ctx.non_mem_idx_uses.contains(&dst)
            && !ctx.poisoned.contains(&dst)
        {
            out.insert(dst, (base_idx, disp));
        }
    }
}

/// Sound greatest-fixed-point analysis computing slots whose value is guaranteed `<= 0xFFFF_FFFF`
/// (upper 32 bits always zero) at every program point.
///
/// At function entry, all non-argument slots (`>= arity`) are initialized to `0 <= 0xFFFF_FFFF`.
/// Argument slots (`< arity`) and `ForLoop` iterator slots are conservatively excluded.
/// Any slot whose every write preserves `<= 0xFFFF_FFFF` (assuming operands in the candidate set
/// satisfy `<= 0xFFFF_FFFF`) remains in the set by induction on execution steps.
fn collect_known_u32_slots(
    stmt: &StoreWorldStmt,
    consts: &BTreeMap<usize, u64>,
    arity: usize,
    num_slots: usize,
) -> BTreeSet<usize> {
    fn collect_iter_slots(stmt: &StoreWorldStmt, iters: &mut BTreeSet<usize>) {
        match stmt {
            StoreWorldStmt::Pair(a, b) => {
                collect_iter_slots(a, iters);
                collect_iter_slots(b, iters);
            }
            StoreWorldStmt::IfNz {
                then_body,
                else_body,
                ..
            } => {
                collect_iter_slots(then_body, iters);
                collect_iter_slots(else_body, iters);
            }
            StoreWorldStmt::ForLoop {
                iter_slot, body, ..
            } => {
                iters.insert(*iter_slot);
                collect_iter_slots(body, iters);
            }
            _ => {}
        }
    }

    fn slot_is_u32(s: usize, known: &BTreeSet<usize>, consts: &BTreeMap<usize, u64>) -> bool {
        known.contains(&s) || consts.get(&s).is_some_and(|&v| v <= 0xffff_ffff)
    }

    fn prune_non_u32_writes(
        stmt: &StoreWorldStmt,
        consts: &BTreeMap<usize, u64>,
        known: &mut BTreeSet<usize>,
        changed: &mut bool,
    ) {
        match stmt {
            StoreWorldStmt::Nop
        | StoreWorldStmt::Store { .. }
        | StoreWorldStmt::StoreBE { .. }
        | StoreWorldStmt::BreakIf { cond_slot: _ } => {}
            StoreWorldStmt::Pair(a, b) => {
                prune_non_u32_writes(a, consts, known, changed);
                prune_non_u32_writes(b, consts, known, changed);
            }
            StoreWorldStmt::IfNz {
                then_body,
                else_body,
                ..
            } => {
                prune_non_u32_writes(then_body, consts, known, changed);
                prune_non_u32_writes(else_body, consts, known, changed);
            }
            StoreWorldStmt::ForLoop { body, .. } => {
                prune_non_u32_writes(body, consts, known, changed);
            }
            StoreWorldStmt::SetConst { dst, imm } => {
                if *imm > 0xffff_ffff && known.remove(dst) {
                    *changed = true;
                }
            }
            StoreWorldStmt::Copy { dst, src } => {
                if !slot_is_u32(*src, known, consts) && known.remove(dst) {
                    *changed = true;
                }
            }
            StoreWorldStmt::Load { width, dst, .. } | StoreWorldStmt::LoadBE { width, dst, .. } => {
                let ok = matches!(width, LoadWidth::U8 | LoadWidth::U16 | LoadWidth::U32);
                if !ok && known.remove(dst) {
                    *changed = true;
                }
            }
            StoreWorldStmt::BinOp { op, dst, lhs, rhs } => {
                let ok = match op {
                    ScalarBinOp::Band => {
                        slot_is_u32(*lhs, known, consts) || slot_is_u32(*rhs, known, consts)
                    }
                    ScalarBinOp::Bor | ScalarBinOp::Bxor => {
                        slot_is_u32(*lhs, known, consts) && slot_is_u32(*rhs, known, consts)
                    }
                    ScalarBinOp::Shr => {
                        slot_is_u32(*lhs, known, consts)
                            || consts
                                .get(rhs)
                                .is_some_and(|&sh| (sh & 63) >= 32)
                    }
                    ScalarBinOp::Eq
                    | ScalarBinOp::Ne
                    | ScalarBinOp::Ult
                    | ScalarBinOp::Ule
                    | ScalarBinOp::Slt
                    | ScalarBinOp::Sle => true,
                    ScalarBinOp::Add | ScalarBinOp::Sub | ScalarBinOp::Mul | ScalarBinOp::Shl => {
                        false
                    }
                };
                if !ok && known.remove(dst) {
                    *changed = true;
                }
            }
            StoreWorldStmt::Call { dst, .. } | StoreWorldStmt::CallSW { dst, .. } => {
                if known.remove(dst) {
                    *changed = true;
                }
            }
        }
    }

    let mut iters = BTreeSet::new();
    collect_iter_slots(stmt, &mut iters);

    let mut known = BTreeSet::new();
    for s in arity..num_slots {
        if !iters.contains(&s) {
            known.insert(s);
        }
    }

    loop {
        let mut changed = false;
        prune_non_u32_writes(stmt, consts, &mut known, &mut changed);
        if !changed {
            break;
        }
    }
    known
}

fn collect_loop_iter_slots(stmt: &StoreWorldStmt, iters: &mut BTreeSet<usize>) {
    match stmt {
        StoreWorldStmt::Pair(a, b) => {
            collect_loop_iter_slots(a, iters);
            collect_loop_iter_slots(b, iters);
        }
        StoreWorldStmt::IfNz {
            then_body,
            else_body,
            ..
        } => {
            collect_loop_iter_slots(then_body, iters);
            collect_loop_iter_slots(else_body, iters);
        }
        StoreWorldStmt::ForLoop {
            iter_slot, body, ..
        } => {
            iters.insert(*iter_slot);
            collect_loop_iter_slots(body, iters);
        }
        _ => {}
    }
}

/// Update local straight-line `rsub = 64 - rot` bindings for a statement in a flattened block.
/// Invalidates any binding whose `rot` or `rsub` is written by `stmt` (including nested bodies).
fn update_sub64_defs_for_stmt(
    stmt: &StoreWorldStmt,
    sub64_defs: &mut BTreeMap<usize, usize>,
    consts: &BTreeMap<usize, u64>,
    eligible_temps: &BTreeSet<usize>,
) {
    if !sub64_defs.is_empty() {
        let mut stmt_writes = BTreeMap::new();
        collect_written_slots(stmt, &mut stmt_writes);
        if !stmt_writes.is_empty() {
            sub64_defs.retain(|rsub, rot| {
                !stmt_writes.contains_key(rsub) && !stmt_writes.contains_key(rot)
            });
        }
    }
    if let StoreWorldStmt::BinOp {
        op: ScalarBinOp::Sub,
        dst,
        lhs,
        rhs,
    } = stmt
    {
        if consts.get(lhs).copied() == Some(64) && *rhs != *dst && eligible_temps.contains(dst) {
            sub64_defs.insert(*dst, *rhs);
        }
    }
}

fn match_u32_mask_operand(
    lhs: usize,
    rhs: usize,
    consts: &BTreeMap<usize, u64>,
) -> Option<usize> {
    if consts.get(&rhs).copied() == Some(0xffff_ffff) {
        Some(lhs)
    } else if consts.get(&lhs).copied() == Some(0xffff_ffff) {
        Some(rhs)
    } else {
        None
    }
}

struct PeepholeCtx<'a> {
    consts: &'a BTreeMap<usize, u64>,
    known_u32: &'a BTreeSet<usize>,
    eligible_temps: &'a BTreeSet<usize>,
}

/// Match any of the 3 canonical 32-bit masked constant rotate schemas starting at `seq[idx]`:
/// - R3a: `t1 = shl x, k; t1m = and t1, 0xffffffff; t2 = shr x, 32-k; dst = or/xor t1m, t2`
/// - R3b: `t2 = shr x, 32-k; t1 = shl x, k; t1m = and t1, 0xffffffff; dst = or/xor t1m, t2`
/// - R3c: `t1 = shl/shr x, s1; t2 = shr/shl x, s2; t3 = or/xor t1, t2; dst = and t3, 0xffffffff`
/// Returns `(src_x, shamt, dst, [temp0, temp1, temp2])`.
fn match_rol32_imm_4(
    seq: &[&StoreWorldStmt],
    idx: usize,
    ctx: &PeepholeCtx<'_>,
    assumed_u32_slot: Option<usize>,
) -> Option<(usize, u8, usize, [usize; 3])> {
    if idx + 3 >= seq.len() {
        return None;
    }
    let consts = ctx.consts;
    let temp_ok = |s: usize| ctx.eligible_temps.contains(&s);
    let is_u32 = |s: usize| {
        assumed_u32_slot == Some(s)
            || ctx.known_u32.contains(&s)
            || consts.get(&s).is_some_and(|&v| v <= 0xffff_ffff)
    };

    // Variant R3a
    if let (
        StoreWorldStmt::BinOp {
            op: ScalarBinOp::Shl,
            dst: t1,
            lhs: x1,
            rhs: k_slot,
        },
        StoreWorldStmt::BinOp {
            op: ScalarBinOp::Band,
            dst: t1m,
            lhs: m_lhs,
            rhs: m_rhs,
        },
        StoreWorldStmt::BinOp {
            op: ScalarBinOp::Shr,
            dst: t2,
            lhs: x2,
            rhs: rk_slot,
        },
        StoreWorldStmt::BinOp {
            op: comb_op,
            dst,
            lhs: c_lhs,
            rhs: c_rhs,
        },
    ) = (seq[idx], seq[idx + 1], seq[idx + 2], seq[idx + 3])
    {
        if matches!(comb_op, ScalarBinOp::Bor | ScalarBinOp::Bxor)
            && *x1 == *x2
            && is_u32(*x1)
            && match_u32_mask_operand(*m_lhs, *m_rhs, consts) == Some(*t1)
            && ((*c_lhs == *t1m && *c_rhs == *t2) || (*c_lhs == *t2 && *c_rhs == *t1m))
            && *t1 != *x1
            && *t1m != *x1
            && *t2 != *x1
            && *t1 != *t1m
            && *t1 != *t2
            && *t1m != *t2
            && *dst != *t1
            && *dst != *t1m
            && *dst != *t2
            && temp_ok(*t1)
            && temp_ok(*t1m)
            && temp_ok(*t2)
        {
            if let (Some(&k_raw), Some(&rk_raw)) = (consts.get(k_slot), consts.get(rk_slot)) {
                let k = k_raw & 63;
                let rk = rk_raw & 63;
                if (1..=31).contains(&k) && k + rk == 32 {
                    return Some((*x1, k as u8, *dst, [*t1, *t1m, *t2]));
                }
            }
        }
    }

    // Variant R3b
    if let (
        StoreWorldStmt::BinOp {
            op: ScalarBinOp::Shr,
            dst: t2,
            lhs: x2,
            rhs: rk_slot,
        },
        StoreWorldStmt::BinOp {
            op: ScalarBinOp::Shl,
            dst: t1,
            lhs: x1,
            rhs: k_slot,
        },
        StoreWorldStmt::BinOp {
            op: ScalarBinOp::Band,
            dst: t1m,
            lhs: m_lhs,
            rhs: m_rhs,
        },
        StoreWorldStmt::BinOp {
            op: comb_op,
            dst,
            lhs: c_lhs,
            rhs: c_rhs,
        },
    ) = (seq[idx], seq[idx + 1], seq[idx + 2], seq[idx + 3])
    {
        if matches!(comb_op, ScalarBinOp::Bor | ScalarBinOp::Bxor)
            && *x1 == *x2
            && is_u32(*x1)
            && match_u32_mask_operand(*m_lhs, *m_rhs, consts) == Some(*t1)
            && ((*c_lhs == *t1m && *c_rhs == *t2) || (*c_lhs == *t2 && *c_rhs == *t1m))
            && *t1 != *x1
            && *t1m != *x1
            && *t2 != *x1
            && *t1 != *t1m
            && *t1 != *t2
            && *t1m != *t2
            && *dst != *t1
            && *dst != *t1m
            && *dst != *t2
            && temp_ok(*t1)
            && temp_ok(*t1m)
            && temp_ok(*t2)
        {
            if let (Some(&k_raw), Some(&rk_raw)) = (consts.get(k_slot), consts.get(rk_slot)) {
                let k = k_raw & 63;
                let rk = rk_raw & 63;
                if (1..=31).contains(&k) && k + rk == 32 {
                    return Some((*x1, k as u8, *dst, [*t2, *t1, *t1m]));
                }
            }
        }
    }

    // Variant R3c
    if let (
        StoreWorldStmt::BinOp {
            op: op1,
            dst: t1,
            lhs: x1,
            rhs: s1_slot,
        },
        StoreWorldStmt::BinOp {
            op: op2,
            dst: t2,
            lhs: x2,
            rhs: s2_slot,
        },
        StoreWorldStmt::BinOp {
            op: comb_op,
            dst: t3,
            lhs: c_lhs,
            rhs: c_rhs,
        },
        StoreWorldStmt::BinOp {
            op: ScalarBinOp::Band,
            dst,
            lhs: m_lhs,
            rhs: m_rhs,
        },
    ) = (seq[idx], seq[idx + 1], seq[idx + 2], seq[idx + 3])
    {
        let shift_pair = match (*op1, *op2) {
            (ScalarBinOp::Shl, ScalarBinOp::Shr) => Some((*s1_slot, *s2_slot)),
            (ScalarBinOp::Shr, ScalarBinOp::Shl) => Some((*s2_slot, *s1_slot)),
            _ => None,
        };
        if let Some((k_slot, rk_slot)) = shift_pair {
            if matches!(comb_op, ScalarBinOp::Bor | ScalarBinOp::Bxor)
                && *x1 == *x2
                && is_u32(*x1)
                && ((*c_lhs == *t1 && *c_rhs == *t2) || (*c_lhs == *t2 && *c_rhs == *t1))
                && match_u32_mask_operand(*m_lhs, *m_rhs, consts) == Some(*t3)
                && *t1 != *x1
                && *t2 != *x1
                && *t3 != *x1
                && *t1 != *t2
                && *t1 != *t3
                && *t2 != *t3
                && *dst != *t1
                && *dst != *t2
                && *dst != *t3
                && temp_ok(*t1)
                && temp_ok(*t2)
                && temp_ok(*t3)
            {
                if let (Some(&k_raw), Some(&rk_raw)) =
                    (consts.get(&k_slot), consts.get(&rk_slot))
                {
                    let k = k_raw & 63;
                    let rk = rk_raw & 63;
                    if (1..=31).contains(&k) && k + rk == 32 {
                        return Some((*x1, k as u8, *dst, [*t1, *t2, *t3]));
                    }
                }
            }
        }
    }

    None
}

/// Shared deterministic peephole matcher used identically by planning, liveness, and codegen.
fn match_peephole_at(
    seq: &[&StoreWorldStmt],
    idx: usize,
    sub64_defs: &BTreeMap<usize, usize>,
    ctx: &PeepholeCtx<'_>,
) -> Option<PeepholeMatch> {
    let consts = ctx.consts;
    let known_u32 = ctx.known_u32;
    let temp_ok = |s: usize| ctx.eligible_temps.contains(&s);
    let is_u32 = |s: usize| {
        known_u32.contains(&s) || consts.get(&s).is_some_and(|&v| v <= 0xffff_ffff)
    };

    // 0. Parallel copy / permutation block (`tmp_i = copy src_i; ...; dst_i = copy tmp_i`).
    if let StoreWorldStmt::Copy {
        dst: first_dst,
        src: first_src,
    } = seq[idx]
    {
        if temp_ok(*first_dst) && *first_dst != *first_src {
            let mut first_map: BTreeMap<usize, usize> = BTreeMap::new();
            let mut first_srcs: BTreeSet<usize> = BTreeSet::new();
            let mut k = 0usize;
            while k < 32 && idx + k < seq.len() {
                if let StoreWorldStmt::Copy { dst, src } = seq[idx + k] {
                    if temp_ok(*dst)
                        && *dst != *src
                        && !first_map.contains_key(dst)
                        && !first_map.contains_key(src)
                        && !first_srcs.contains(dst)
                    {
                        first_map.insert(*dst, *src);
                        first_srcs.insert(*src);
                        k += 1;
                        continue;
                    }
                }
                break;
            }
            if k >= 1 && idx + 2 * k <= seq.len() {
                let mut used_tmps: BTreeSet<usize> = BTreeSet::new();
                let mut seen_dsts: BTreeSet<usize> = BTreeSet::new();
                let mut moves: Vec<(usize, usize)> = Vec::with_capacity(k);
                let mut ok = true;
                for j in 0..k {
                    if let StoreWorldStmt::Copy { dst, src } = seq[idx + k + j] {
                        if let Some(&orig_src) = first_map.get(src) {
                            if !first_map.contains_key(dst)
                                && used_tmps.insert(*src)
                                && seen_dsts.insert(*dst)
                            {
                                moves.push((*dst, orig_src));
                                continue;
                            }
                        }
                    }
                    ok = false;
                    break;
                }
                if ok && used_tmps.len() == k {
                    let temp_usages: Vec<(usize, usize, usize)> =
                        first_map.keys().map(|&t| (t, 1, 1)).collect();
                    return Some(PeepholeMatch::with_temp_usage(
                        FusedPeephole::ParallelCopyPerm {
                            moves,
                            consumed: 2 * k,
                        },
                        temp_usages,
                    ));
                }
            }
        }
    }

    // 1a. Fused `xor` + 32-bit masked constant rotate (`rol32(lhs ^ rhs, k)`, 5 stmts):
    if idx + 4 < seq.len() {
        if let StoreWorldStmt::BinOp {
            op: ScalarBinOp::Bxor,
            dst: xor_d,
            lhs,
            rhs,
        } = seq[idx]
        {
            if is_u32(*lhs)
                && is_u32(*rhs)
                && *xor_d != *lhs
                && *xor_d != *rhs
                && temp_ok(*xor_d)
            {
                if let Some((rot_x, shamt, dst, rtemps)) =
                    match_rol32_imm_4(seq, idx + 1, ctx, Some(*xor_d))
                {
                    if rot_x == *xor_d
                        && dst != *xor_d
                        && !rtemps.contains(xor_d)
                    {
                        return Some(PeepholeMatch::with_temp_usage(
                            FusedPeephole::XorRol32Imm {
                                lhs: *lhs,
                                rhs: *rhs,
                                shamt,
                                dst,
                                consumed: 5,
                            },
                            vec![
                                (*xor_d, 1, 2),
                                (rtemps[0], 1, 1),
                                (rtemps[1], 1, 1),
                                (rtemps[2], 1, 1),
                            ],
                        ));
                    }
                }
            }
        }
    }

    // 1b. 32-bit masked constant rotate (`rol r32, k` / `ror r32, 1`, 4 stmts):
    if let Some((src_x, shamt, dst, rtemps)) = match_rol32_imm_4(seq, idx, ctx, None) {
        return Some(PeepholeMatch::with_temps(
            FusedPeephole::Rol32Imm {
                src_x,
                shamt,
                dst,
                consumed: 4,
            },
            &rtemps,
        ));
    }

    // 2a. 3-operand 32-bit wrapping Add (`((a + b) + c) & 0xffffffff`, 3 stmts):
    if idx + 2 < seq.len() {
        if let (
            StoreWorldStmt::BinOp {
                op: ScalarBinOp::Add,
                dst: t1,
                lhs: a,
                rhs: b,
            },
            StoreWorldStmt::BinOp {
                op: ScalarBinOp::Add,
                dst: t2,
                lhs: l2,
                rhs: r2,
            },
            StoreWorldStmt::BinOp {
                op: ScalarBinOp::Band,
                dst,
                lhs: m_lhs,
                rhs: m_rhs,
            },
        ) = (seq[idx], seq[idx + 1], seq[idx + 2])
        {
            let third = if *l2 == *t1 && *r2 != *t1 {
                Some(*r2)
            } else if *r2 == *t1 && *l2 != *t1 {
                Some(*l2)
            } else {
                None
            };
            if let Some(c) = third {
                if match_u32_mask_operand(*m_lhs, *m_rhs, consts) == Some(*t2)
                    && *t1 != *t2
                    && *t1 != *dst
                    && *t2 != *dst
                    && temp_ok(*t1)
                    && temp_ok(*t2)
                {
                    return Some(PeepholeMatch::with_temps(
                        FusedPeephole::Add32Wrap3 {
                            a: *a,
                            b: *b,
                            c,
                            dst: *dst,
                            consumed: 3,
                        },
                        &[*t1, *t2],
                    ));
                }
            }
        }
    }

    // 2b. 64-bit constant rotate (`rol r64, k` / `ror r64, 1`) and variable rotate (`rol r64, cl`), 3 stmts:
    if idx + 2 < seq.len() {
        if let (
            StoreWorldStmt::BinOp {
                op: op1,
                dst: t1,
                lhs: x1,
                rhs: s1_slot,
            },
            StoreWorldStmt::BinOp {
                op: op2,
                dst: t2,
                lhs: x2,
                rhs: s2_slot,
            },
            StoreWorldStmt::BinOp {
                op: comb_op,
                dst,
                lhs: c_lhs,
                rhs: c_rhs,
            },
        ) = (seq[idx], seq[idx + 1], seq[idx + 2])
        {
            let shift_pair = match (*op1, *op2) {
                (ScalarBinOp::Shl, ScalarBinOp::Shr) => Some((*s1_slot, *s2_slot)),
                (ScalarBinOp::Shr, ScalarBinOp::Shl) => Some((*s2_slot, *s1_slot)),
                _ => None,
            };
            if let Some((shl_slot, shr_slot)) = shift_pair {
                if *x1 == *x2
                    && ((*c_lhs == *t1 && *c_rhs == *t2) || (*c_lhs == *t2 && *c_rhs == *t1))
                    && *t1 != *x1
                    && *t2 != *x1
                    && *t1 != *t2
                    && *dst != *t1
                    && *dst != *t2
                    && temp_ok(*t1)
                    && temp_ok(*t2)
                {
                    // R1: Constant 64-bit rotate (`k in 1..=63`, `k + rk == 64`; `or` or `xor`).
                    if matches!(comb_op, ScalarBinOp::Bor | ScalarBinOp::Bxor) {
                        if let (Some(&k_raw), Some(&rk_raw)) =
                            (consts.get(&shl_slot), consts.get(&shr_slot))
                        {
                            let k = k_raw & 63;
                            let rk = rk_raw & 63;
                            if (1..=63).contains(&k) && k + rk == 64 {
                                return Some(PeepholeMatch::with_temps(
                                    FusedPeephole::Rol64Imm {
                                        src_x: *x1,
                                        shamt: k as u8,
                                        dst: *dst,
                                        consumed: 3,
                                    },
                                    &[*t1, *t2],
                                ));
                            }
                        }
                    }

                    // R2: Variable 64-bit rotate (`rol r64, cl`):
                    // Strictly `Bor` only (for `rot % 64 == 0`, `x | x == x == rol(x, 0)`,
                    // whereas `x ^ x == 0 != x`!).
                    if *comb_op == ScalarBinOp::Bor
                        && *t1 != shl_slot
                        && *t1 != shr_slot
                        && *t2 != shl_slot
                        && *t2 != shr_slot
                    {
                        if let Some(&rot_slot) = sub64_defs.get(&shr_slot) {
                            if rot_slot == shl_slot && shr_slot != *dst {
                                return Some(PeepholeMatch::with_temps(
                                    FusedPeephole::Rol64Var {
                                        src_x: *x1,
                                        rot_slot,
                                        dst: *dst,
                                        consumed: 3,
                                    },
                                    &[*t1, *t2, shr_slot],
                                ));
                            }
                        }
                    }
                }
            }
        }
    }

    // 3. 2-stmt peepholes:
    //    - Add32Wrap (`(lhs + rhs) & 0xffffffff`)
    //    - Sub32Wrap (`(lhs - rhs) & 0xffffffff`)
    //    - Mul32ImmWrap (`(x * c) & 0xffffffff`)
    //    - AddAddImmLea (`(a + b) + disp32 -> lea [a + b + disp32]`)
    //    - Shl1AddSelf (`(x << 1) + x -> imul x, 3`)
    if idx + 1 < seq.len() {
        if let (
            StoreWorldStmt::BinOp {
                op: ScalarBinOp::Add,
                dst: t,
                lhs,
                rhs,
            },
            StoreWorldStmt::BinOp {
                op: ScalarBinOp::Band,
                dst,
                lhs: m_lhs,
                rhs: m_rhs,
            },
        ) = (seq[idx], seq[idx + 1])
        {
            if match_u32_mask_operand(*m_lhs, *m_rhs, consts) == Some(*t)
                && *dst != *t
                && temp_ok(*t)
            {
                return Some(PeepholeMatch::with_temps(
                    FusedPeephole::Add32Wrap {
                        lhs: *lhs,
                        rhs: *rhs,
                        dst: *dst,
                        consumed: 2,
                    },
                    &[*t],
                ));
            }
        }

        if let (
            StoreWorldStmt::BinOp {
                op: ScalarBinOp::Sub,
                dst: t,
                lhs,
                rhs,
            },
            StoreWorldStmt::BinOp {
                op: ScalarBinOp::Band,
                dst,
                lhs: m_lhs,
                rhs: m_rhs,
            },
        ) = (seq[idx], seq[idx + 1])
        {
            if match_u32_mask_operand(*m_lhs, *m_rhs, consts) == Some(*t)
                && *dst != *t
                && temp_ok(*t)
            {
                return Some(PeepholeMatch::with_temps(
                    FusedPeephole::Sub32Wrap {
                        lhs: *lhs,
                        rhs: *rhs,
                        dst: *dst,
                        consumed: 2,
                    },
                    &[*t],
                ));
            }
        }

        if let (
            StoreWorldStmt::BinOp {
                op: ScalarBinOp::Mul,
                dst: t,
                lhs,
                rhs,
            },
            StoreWorldStmt::BinOp {
                op: ScalarBinOp::Band,
                dst,
                lhs: m_lhs,
                rhs: m_rhs,
            },
        ) = (seq[idx], seq[idx + 1])
        {
            if match_u32_mask_operand(*m_lhs, *m_rhs, consts) == Some(*t)
                && *dst != *t
                && temp_ok(*t)
            {
                let mul_imm = if let Some(&c) = consts.get(rhs) {
                    if !consts.contains_key(lhs) {
                        Some((*lhs, (c as u32) as i32))
                    } else {
                        None
                    }
                } else if let Some(&c) = consts.get(lhs) {
                    if !consts.contains_key(rhs) {
                        Some((*rhs, (c as u32) as i32))
                    } else {
                        None
                    }
                } else {
                    None
                };
                if let Some((src_x, imm32)) = mul_imm {
                    return Some(PeepholeMatch::with_temps(
                        FusedPeephole::Mul32ImmWrap {
                            src_x,
                            imm32,
                            dst: *dst,
                            consumed: 2,
                        },
                        &[*t],
                    ));
                }
            }
        }

        if let (
            StoreWorldStmt::BinOp {
                op: ScalarBinOp::Add,
                dst: t,
                lhs: a,
                rhs: b,
            },
            StoreWorldStmt::BinOp {
                op: ScalarBinOp::Add,
                dst,
                lhs: l2,
                rhs: r2,
            },
        ) = (seq[idx], seq[idx + 1])
        {
            if *dst != *t
                && temp_ok(*t)
                && !consts.contains_key(a)
                && !consts.contains_key(b)
            {
                let disp_opt = if *l2 == *t {
                    consts.get(r2).copied().and_then(fits_i32)
                } else if *r2 == *t {
                    consts.get(l2).copied().and_then(fits_i32)
                } else {
                    None
                };
                if let Some(disp) = disp_opt {
                    return Some(PeepholeMatch::with_temps(
                        FusedPeephole::AddAddImmLea {
                            a: *a,
                            b: *b,
                            disp,
                            dst: *dst,
                            consumed: 2,
                        },
                        &[*t],
                    ));
                }
            }
        }

        if let (
            StoreWorldStmt::BinOp {
                op: ScalarBinOp::Shl,
                dst: t,
                lhs: x,
                rhs: sh_slot,
            },
            StoreWorldStmt::BinOp {
                op: ScalarBinOp::Add,
                dst,
                lhs: l2,
                rhs: r2,
            },
        ) = (seq[idx], seq[idx + 1])
        {
            if consts.get(sh_slot).copied() == Some(1)
                && *t != *x
                && *dst != *t
                && temp_ok(*t)
                && ((*l2 == *t && *r2 == *x) || (*l2 == *x && *r2 == *t))
            {
                return Some(PeepholeMatch::with_temps(
                    FusedPeephole::Shl1AddSelf {
                        src_x: *x,
                        dst: *dst,
                        consumed: 2,
                    },
                    &[*t],
                ));
            }
        }
    }

    None
}

fn count_fused_peephole_temps(
    stmt: &StoreWorldStmt,
    ctx: &PeepholeCtx<'_>,
    fused_counts: &mut BTreeMap<usize, (usize, usize)>,
) {
    let mut seq = Vec::new();
    flatten_pairs(stmt, &mut seq);
    let mut sub64_defs = BTreeMap::new();
    let mut i = 0usize;
    while i < seq.len() {
        if let Some(pm) = match_peephole_at(&seq, i, &sub64_defs, ctx) {
            for &(t, w_used, r_used) in pm.temp_usages() {
                let entry = fused_counts.entry(t).or_insert((0, 0));
                entry.0 += w_used;
                entry.1 += r_used;
                sub64_defs.remove(&t);
            }
            let consumed = pm.kind.consumed();
            for s in &seq[i..(i + consumed)] {
                update_sub64_defs_for_stmt(s, &mut sub64_defs, ctx.consts, ctx.eligible_temps);
            }
            i += consumed;
            continue;
        }
        update_sub64_defs_for_stmt(seq[i], &mut sub64_defs, ctx.consts, ctx.eligible_temps);
        match seq[i] {
            StoreWorldStmt::IfNz {
                then_body,
                else_body,
                ..
            } => {
                count_fused_peephole_temps(then_body, ctx, fused_counts);
                count_fused_peephole_temps(else_body, ctx, fused_counts);
            }
            StoreWorldStmt::ForLoop { body, .. } => {
                count_fused_peephole_temps(body, ctx, fused_counts);
            }
            _ => {}
        }
        i += 1;
    }
}

/// Greatest-fixed-point resolution of peephole temporary slots: a slot `t` is dead (`SlotLoc::FusedTemp`)
/// iff EVERY write and EVERY read of `t` across the entire function (including reused slot names across
/// separate branches/blocks, e.g. Keccak absorb & squeeze phases!) belongs 1-to-1 to matched peepholes.
fn resolve_fused_peephole_temps(
    body: &StoreWorldStmt,
    consts: &BTreeMap<usize, u64>,
    writes: &BTreeMap<usize, usize>,
    reads: &BTreeMap<usize, usize>,
    known_u32: &BTreeSet<usize>,
    arity: usize,
    num_slots: usize,
) -> BTreeSet<usize> {
    let mut iter_slots = BTreeSet::new();
    collect_loop_iter_slots(body, &mut iter_slots);

    let mut eligible = BTreeSet::new();
    for s in arity..num_slots {
        let w = writes.get(&s).copied().unwrap_or(0);
        let r = reads.get(&s).copied().unwrap_or(0);
        if w >= 1 && r >= w && !consts.contains_key(&s) && !iter_slots.contains(&s) {
            eligible.insert(s);
        }
    }

    loop {
        let pctx = PeepholeCtx {
            consts,
            known_u32,
            eligible_temps: &eligible,
        };
        let mut counts = BTreeMap::new();
        count_fused_peephole_temps(body, &pctx, &mut counts);
        let mut changed = false;
        for (&t, &(w_cnt, r_cnt)) in &counts {
            let w = writes.get(&t).copied().unwrap_or(0);
            let r = reads.get(&t).copied().unwrap_or(0);
            if (w_cnt != w || r_cnt != r) && eligible.remove(&t) {
                changed = true;
            }
        }
        if !changed {
            return counts.into_keys().collect();
        }
    }
}

struct LoopLivenessRecord {
    loop_start: usize,
    loop_end: usize,
    iter_slot: usize,
    count_slot: usize,
    touched: BTreeSet<usize>,
    upward_exposed: BTreeSet<usize>,
}

/// Computes `(uevar, must_def, may_break)` via exact structured dataflow over `StoreWorldStmt`.
fn compute_uevar_mustdef(stmt: &StoreWorldStmt) -> (BTreeSet<usize>, BTreeSet<usize>, bool) {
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
            (ue, md, false)
        }
    }
}

struct LiveStats {
    first: Vec<Option<usize>>,
    last: Vec<Option<usize>>,
    weight: Vec<u64>,
    pos: usize,
    active_loop_touched: Vec<BTreeSet<usize>>,
    loops: Vec<LoopLivenessRecord>,
}

struct LiveScanCtx<'a> {
    consts: &'a BTreeMap<usize, u64>,
    hoistable_imm64: &'a BTreeMap<usize, u64>,
    known_u32: &'a BTreeSet<usize>,
    fused_temps: &'a BTreeSet<usize>,
    origins: &'a BTreeMap<usize, PtrOrigin>,
    folded_addr: &'a BTreeMap<usize, (usize, i32)>,
    simd_loops: &'a BTreeMap<usize, SimdLoopPlan>,
}

impl LiveStats {
    fn new(num_slots: usize) -> Self {
        Self {
            first: vec![None; num_slots],
            last: vec![None; num_slots],
            weight: vec![0; num_slots],
            pos: 1,
            active_loop_touched: Vec::new(),
            loops: Vec::new(),
        }
    }

    fn touch(&mut self, slot: usize, pos: usize, w: u64) {
        if slot >= self.first.len() {
            return;
        }
        if self.first[slot].is_none() {
            self.first[slot] = Some(pos);
        }
        self.last[slot] = Some(self.last[slot].map_or(pos, |cur| cur.max(pos)));
        self.weight[slot] = self.weight[slot].saturating_add(w);
        for active in &mut self.active_loop_touched {
            active.insert(slot);
        }
    }

    /// Sound fixed-point back-edge liveness closure over all scanned `ForLoop`s using exact
    /// upward-exposed-use dataflow (`UEVar`). Lowers `first[s]` to `loop_start` AND raises
    /// `last[s]` to `loop_end` for every slot that is live-in, live-out, `ret_slot`, `iter_slot`,
    /// `count_slot`, or upward-exposed across the loop back-edge.
    fn finalize_loop_liveness(&mut self, ret_slot: usize) {
        loop {
            let mut changed = false;
            for rec in &self.loops {
                for &s in &rec.touched {
                    if let (Some(f), Some(l)) = (self.first[s], self.last[s]) {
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
                                self.first[s] = Some(new_f);
                                self.last[s] = Some(new_l);
                                changed = true;
                            }
                        }
                    }
                }
            }
            if !changed {
                break;
            }
        }
    }

    fn scan(
        &mut self,
        stmt: &StoreWorldStmt,
        depth: u32,
        ctx: &LiveScanCtx<'_>,
        loop_ord: &mut usize,
    ) {
        let mut seq = Vec::new();
        flatten_pairs(stmt, &mut seq);
        let w = 1u64 << (depth.min(6) * 3);
        let pctx = PeepholeCtx {
            consts: ctx.consts,
            known_u32: ctx.known_u32,
            eligible_temps: ctx.fused_temps,
        };
        let mut sub64_defs = BTreeMap::new();
        let mut i = 0usize;
        while i < seq.len() {
            if let Some(pm) = match_peephole_at(&seq, i, &sub64_defs, &pctx) {
                for &(t, _, _) in pm.temp_usages() {
                    sub64_defs.remove(&t);
                }
                let p = self.pos;
                self.pos += 1;
                let touch_non_const = |this: &mut Self, slot: usize| {
                    if !ctx.consts.contains_key(&slot) || ctx.hoistable_imm64.contains_key(&slot) {
                        this.touch(slot, p, w);
                    }
                };
                match &pm.kind {
                    FusedPeephole::Rol64Imm { src_x, dst, .. }
                    | FusedPeephole::Rol32Imm { src_x, dst, .. }
                    | FusedPeephole::Mul32ImmWrap { src_x, dst, .. }
                    | FusedPeephole::Shl1AddSelf { src_x, dst, .. } => {
                        touch_non_const(self, *src_x);
                        self.touch(*dst, p, w);
                    }
                    FusedPeephole::Rol64Var {
                        src_x,
                        rot_slot,
                        dst,
                        ..
                    } => {
                        touch_non_const(self, *src_x);
                        touch_non_const(self, *rot_slot);
                        self.touch(*dst, p, w);
                    }
                    FusedPeephole::XorRol32Imm { lhs, rhs, dst, .. }
                    | FusedPeephole::Add32Wrap { lhs, rhs, dst, .. }
                    | FusedPeephole::Sub32Wrap { lhs, rhs, dst, .. } => {
                        touch_non_const(self, *lhs);
                        touch_non_const(self, *rhs);
                        self.touch(*dst, p, w);
                    }
                    FusedPeephole::Add32Wrap3 { a, b, c, dst, .. } => {
                        touch_non_const(self, *a);
                        touch_non_const(self, *b);
                        touch_non_const(self, *c);
                        self.touch(*dst, p, w);
                    }
                    FusedPeephole::AddAddImmLea { a, b, dst, .. } => {
                        touch_non_const(self, *a);
                        touch_non_const(self, *b);
                        self.touch(*dst, p, w);
                    }
                    FusedPeephole::ParallelCopyPerm { moves, .. } => {
                        for &(dst, src) in moves {
                            touch_non_const(self, src);
                            self.touch(dst, p, w);
                        }
                    }
                }
                let consumed = pm.kind.consumed();
                for s in &seq[i..(i + consumed)] {
                    update_sub64_defs_for_stmt(s, &mut sub64_defs, ctx.consts, ctx.fused_temps);
                }
                i += consumed;
                continue;
            }
            update_sub64_defs_for_stmt(seq[i], &mut sub64_defs, ctx.consts, ctx.fused_temps);
            self.scan_single(seq[i], depth, ctx, loop_ord);
            i += 1;
        }
    }

    fn scan_single(
        &mut self,
        stmt: &StoreWorldStmt,
        depth: u32,
        ctx: &LiveScanCtx<'_>,
        loop_ord: &mut usize,
    ) {
        let w = 1u64 << (depth.min(6) * 3);
        let touch_use = |this: &mut Self, slot: usize, pos: usize| {
            if let Some(&(base_idx, _)) = ctx.folded_addr.get(&slot) {
                if !ctx.consts.contains_key(&base_idx) || ctx.hoistable_imm64.contains_key(&base_idx)
                {
                    this.touch(base_idx, pos, w);
                }
            } else if !ctx.consts.contains_key(&slot) || ctx.hoistable_imm64.contains_key(&slot) {
                this.touch(slot, pos, w);
            }
        };

        match stmt {
            StoreWorldStmt::BreakIf { cond_slot } => {
                let p = self.pos;
                self.pos += 1;
                touch_use(self, *cond_slot, p);
            }
            StoreWorldStmt::Nop => {}
            StoreWorldStmt::Pair(a, b) => {
                self.scan(a, depth, ctx, loop_ord);
                self.scan(b, depth, ctx, loop_ord);
            }
            StoreWorldStmt::SetConst { dst, .. } => {
                let p = self.pos;
                self.pos += 1;
                if !ctx.consts.contains_key(dst) || ctx.hoistable_imm64.contains_key(dst) {
                    self.touch(*dst, p, w);
                }
            }
            StoreWorldStmt::Copy { dst, src } => {
                let p = self.pos;
                self.pos += 1;
                touch_use(self, *src, p);
                self.touch(*dst, p, w);
            }
            StoreWorldStmt::BinOp { dst, lhs, rhs, .. } => {
                let p = self.pos;
                self.pos += 1;
                if ctx.folded_addr.contains_key(dst) || ctx.fused_temps.contains(dst) {
                    return;
                }
                touch_use(self, *lhs, p);
                touch_use(self, *rhs, p);
                self.touch(*dst, p, w);
            }
            StoreWorldStmt::Load { dst, base, idx, .. }
            | StoreWorldStmt::LoadBE { dst, base, idx, .. } => {
                let p = self.pos;
                self.pos += 1;
                touch_use(self, *base, p);
                touch_use(self, *idx, p);
                self.touch(*dst, p, w);
            }
            StoreWorldStmt::Store { base, idx, val, .. }
            | StoreWorldStmt::StoreBE { base, idx, val, .. } => {
                let p = self.pos;
                self.pos += 1;
                touch_use(self, *base, p);
                touch_use(self, *idx, p);
                touch_use(self, *val, p);
            }
            StoreWorldStmt::Call { dst, args, .. } | StoreWorldStmt::CallSW { dst, args, .. } => {
                let p = self.pos;
                self.pos += 1;
                for &a in args {
                    touch_use(self, a, p);
                }
                self.touch(*dst, p, w);
            }
            StoreWorldStmt::IfNz {
                cond,
                then_body,
                else_body,
            } => {
                let p = self.pos;
                self.pos += 1;
                touch_use(self, *cond, p);
                if let Some(&value) = ctx.consts.get(cond) {
                    let taken = if value != 0 { then_body } else { else_body };
                    self.scan(taken, depth, ctx, loop_ord);
                } else {
                    self.scan(then_body, depth, ctx, loop_ord);
                    self.scan(else_body, depth, ctx, loop_ord);
                }
            }
            StoreWorldStmt::ForLoop {
                count_slot,
                iter_slot,
                body,
            } => {
                let this_ord = *loop_ord;
                *loop_ord += 1;
                let loop_start = self.pos;
                self.pos += 1;
                if let Some(plan) = ctx.simd_loops.get(&this_ord) {
                    self.active_loop_touched.push(BTreeSet::new());
                    let static_safe = match *plan {
                        SimdLoopPlan::Xor32 {
                            dst_slot,
                            src1_slot,
                            src2_slot,
                            chunks,
                            ..
                        } => {
                            let span = (chunks as i64) * 32;
                            touch_use(self, dst_slot, loop_start);
                            touch_use(self, src1_slot, loop_start);
                            touch_use(self, src2_slot, loop_start);
                            provably_no_forward_overlap(dst_slot, 0, src1_slot, span, ctx.origins)
                                && provably_no_forward_overlap(
                                    dst_slot,
                                    0,
                                    src2_slot,
                                    span,
                                    ctx.origins,
                                )
                        }
                        SimdLoopPlan::Add32x8 {
                            dst_slot,
                            src1_slot,
                            src2_slot,
                            chunks,
                            mirror_cond_slot,
                            mirror_dst_slot,
                            ..
                        } => {
                            let span = (chunks as i64) * 32;
                            touch_use(self, dst_slot, loop_start);
                            touch_use(self, src1_slot, loop_start);
                            touch_use(self, src2_slot, loop_start);
                            if let Some(c) = mirror_cond_slot {
                                touch_use(self, c, loop_start);
                            }
                            if let Some(md) = mirror_dst_slot {
                                touch_use(self, md, loop_start);
                            }
                            let main_ok = provably_no_forward_overlap(
                                dst_slot,
                                0,
                                src1_slot,
                                span,
                                ctx.origins,
                            ) && provably_no_forward_overlap(
                                dst_slot,
                                0,
                                src2_slot,
                                span,
                                ctx.origins,
                            );
                            let mirror_ok = match mirror_dst_slot {
                                None => true,
                                Some(md) => {
                                    provably_no_forward_overlap(md, 0, src1_slot, span, ctx.origins)
                                        && provably_no_forward_overlap(
                                            md,
                                            0,
                                            src2_slot,
                                            span,
                                            ctx.origins,
                                        )
                                        && provably_no_forward_overlap(
                                            md,
                                            0,
                                            dst_slot,
                                            span,
                                            ctx.origins,
                                        )
                                }
                            };
                            main_ok && mirror_ok
                        }
                        SimdLoopPlan::Copy32 {
                            dst_slot,
                            dst_disp,
                            src_slot,
                            chunks,
                            ..
                        } => {
                            let span = (chunks as i64) * 32;
                            touch_use(self, dst_slot, loop_start);
                            touch_use(self, src_slot, loop_start);
                            provably_no_forward_overlap(
                                dst_slot,
                                i64::from(dst_disp),
                                src_slot,
                                span,
                                ctx.origins,
                            )
                        }
                    };
                    self.touch(*iter_slot, loop_start, w.saturating_mul(4));
                    touch_use(self, *count_slot, loop_start);
                    if !static_safe {
                        self.scan(body, depth + 1, ctx, loop_ord);
                    }
                    let loop_end = self.pos;
                    self.pos += 1;
                    let (upward_exposed, _, _) = compute_uevar_mustdef(body);
                    for slot in &upward_exposed {
                        self.touch(*slot, loop_start, w);
                    }
                    let touched = self.active_loop_touched.pop().unwrap_or_default();
                    self.loops.push(LoopLivenessRecord {
                        loop_start,
                        loop_end,
                        iter_slot: *iter_slot,
                        count_slot: *count_slot,
                        touched,
                        upward_exposed,
                    });
                } else {
                    self.active_loop_touched.push(BTreeSet::new());
                    self.touch(*iter_slot, loop_start, w.saturating_mul(4));
                    touch_use(self, *count_slot, loop_start);
                    self.scan(body, depth + 1, ctx, loop_ord);
                    let loop_end = self.pos;
                    self.pos += 1;
                    let touched = self.active_loop_touched.pop().unwrap_or_default();
                    let (upward_exposed, _, _) = compute_uevar_mustdef(body);
                    self.loops.push(LoopLivenessRecord {
                        loop_start,
                        loop_end,
                        iter_slot: *iter_slot,
                        count_slot: *count_slot,
                        touched,
                        upward_exposed,
                    });
                }
            }
        }
    }
}

fn collect_simd_loops(
    stmt: &StoreWorldStmt,
    consts: &BTreeMap<usize, u64>,
    reads: &BTreeMap<usize, usize>,
    loop_ord: &mut usize,
    out: &mut BTreeMap<usize, SimdLoopPlan>,
) {
    match stmt {
        StoreWorldStmt::Pair(a, b) => {
            collect_simd_loops(a, consts, reads, loop_ord, out);
            collect_simd_loops(b, consts, reads, loop_ord, out);
        }
        StoreWorldStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => {
            // Use the emitter's traversal order. A discarded SIMD loop must not
            // lend its ordinal to a later scalar loop (which may break early).
            if let Some(&value) = consts.get(cond) {
                let taken = if value != 0 { then_body } else { else_body };
                collect_simd_loops(taken, consts, reads, loop_ord, out);
            } else {
                collect_simd_loops(then_body, consts, reads, loop_ord, out);
                collect_simd_loops(else_body, consts, reads, loop_ord, out);
            }
        }
        StoreWorldStmt::ForLoop {
            count_slot,
            iter_slot,
            body,
        } => {
            let ord = *loop_ord;
            *loop_ord += 1;
            if let Some(plan) = detect_simd_loop(*count_slot, *iter_slot, body, consts, reads) {
                out.insert(ord, plan);
            }
            collect_simd_loops(body, consts, reads, loop_ord, out);
        }
        _ => {}
    }
}

fn intervals_overlap(a: (usize, usize), b: (usize, usize)) -> bool {
    a.0 <= b.1 && b.0 <= a.1
}

/// Collect top-level single-def 64-bit constants that cannot be encoded as x86-64 `imm32`
/// (nor `0xffff_ffff` which folds to 2-byte `mov32ZextRR`), and therefore emit a 10-byte
/// `movabs` at every use unless hoisted into a physical register.
fn collect_hoistable_imm64_consts(
    body: &StoreWorldStmt,
    consts: &BTreeMap<usize, u64>,
    reads: &BTreeMap<usize, usize>,
) -> BTreeMap<usize, u64> {
    fn collect_excluded(stmt: &StoreWorldStmt, excluded: &mut BTreeSet<usize>) {
        match stmt {
            StoreWorldStmt::Pair(a, b) => {
                collect_excluded(a, excluded);
                collect_excluded(b, excluded);
            }
            StoreWorldStmt::IfNz {
                cond,
                then_body,
                else_body,
            } => {
                excluded.insert(*cond);
                collect_excluded(then_body, excluded);
                collect_excluded(else_body, excluded);
            }
            StoreWorldStmt::ForLoop {
                count_slot, body, ..
            } => {
                excluded.insert(*count_slot);
                collect_excluded(body, excluded);
            }
            StoreWorldStmt::BreakIf { cond_slot } => {
                excluded.insert(*cond_slot);
            }
            StoreWorldStmt::BinOp {
                op: ScalarBinOp::Shl | ScalarBinOp::Shr,
                rhs,
                ..
            } => {
                excluded.insert(*rhs);
            }
            _ => {}
        }
    }

    let mut excluded = BTreeSet::new();
    collect_excluded(body, &mut excluded);

    let mut seq = Vec::new();
    flatten_pairs(body, &mut seq);

    let mut out = BTreeMap::new();
    for stmt in seq {
        if let StoreWorldStmt::SetConst { dst, imm } = stmt {
            if consts.get(dst).copied() == Some(*imm)
                && fits_i32(*imm).is_none()
                && *imm != 0xffff_ffff
                && !excluded.contains(dst)
                && reads.get(dst).copied().unwrap_or(0) >= 2
            {
                out.insert(*dst, *imm);
            }
        }
    }
    out
}

struct SuperoptPlan {
    slot_locs: Vec<SlotLoc>,
    saved_callee_regs: Vec<Gpr>,
    frame_bytes: usize,
    origins: BTreeMap<usize, PtrOrigin>,
    simd_loops: BTreeMap<usize, SimdLoopPlan>,
    consts: BTreeMap<usize, u64>,
    known_u32: BTreeSet<usize>,
    fused_temps: BTreeSet<usize>,
    imm64_hoisted: usize,
}

fn build_superopt_plan(prog: &StoreWorldSsaProgram) -> Result<SuperoptPlan, CallError> {
    let num_slots = prog.num_slots();
    let arity = prog.arity();
    let mut writes = BTreeMap::new();
    collect_written_slots(prog.body(), &mut writes);
    let mut reads = BTreeMap::new();
    count_slot_reads(prog.body(), &mut reads);
    *reads.entry(prog.ret_slot()).or_insert(0) += 1;

    let mut consts = BTreeMap::new();
    collect_scoped_single_def_consts(prog.body(), &writes, &reads, arity, &mut consts);

    let hoistable_imm64 = collect_hoistable_imm64_consts(prog.body(), &consts, &reads);

    let known_u32 = collect_known_u32_slots(prog.body(), &consts, arity, num_slots);

    let mut origins = BTreeMap::new();
    collect_top_level_ptr_origins(prog.body(), &writes, &consts, arity, &mut origins);

    let mut simd_loops = BTreeMap::new();
    let mut loop_ord = 0usize;
    collect_simd_loops(prog.body(), &consts, &reads, &mut loop_ord, &mut simd_loops);

    let mut fused_conds = BTreeSet::new();
    find_fused_conds(prog.body(), &writes, &reads, &mut fused_conds);

    let mut folded_addr = BTreeMap::new();
    find_foldable_addr_indices(
        prog.body(),
        &writes,
        &reads,
        &consts,
        arity,
        prog.ret_slot(),
        &mut folded_addr,
    );

    let fused_temps = resolve_fused_peephole_temps(
        prog.body(),
        &consts,
        &writes,
        &reads,
        &known_u32,
        arity,
        num_slots,
    );

    let mut live = LiveStats::new(num_slots);
    for a in 0..arity {
        if reads.get(&a).copied().unwrap_or(0) > 0 {
            live.touch(a, 0, 1);
        }
    }
    let mut scan_ord = 0usize;
    let scan_ctx = LiveScanCtx {
        consts: &consts,
        hoistable_imm64: &hoistable_imm64,
        known_u32: &known_u32,
        fused_temps: &fused_temps,
        origins: &origins,
        folded_addr: &folded_addr,
        simd_loops: &simd_loops,
    };
    live.scan(prog.body(), 0, &scan_ctx, &mut scan_ord);
    let end_pos = live.pos;
    if !consts.contains_key(&prog.ret_slot()) {
        live.touch(prog.ret_slot(), end_pos, 8);
    }
    live.finalize_loop_liveness(prog.ret_slot());

    let mut slot_locs = vec![SlotLoc::Dead; num_slots];
    for (&s, &v) in &consts {
        slot_locs[s] = SlotLoc::Const(v);
    }
    for &s in &fused_conds {
        if slot_locs[s] == SlotLoc::Dead {
            slot_locs[s] = SlotLoc::FusedCond;
        }
    }
    for &s in &fused_temps {
        if slot_locs[s] == SlotLoc::Dead {
            slot_locs[s] = SlotLoc::FusedTemp;
        }
    }
    for (&s, &(base_idx_slot, disp)) in &folded_addr {
        if slot_locs[s] == SlotLoc::Dead {
            slot_locs[s] = SlotLoc::FoldedAddr {
                base_idx_slot,
                disp,
            };
        }
    }

    // Collect live intervals for slots needing physical homes (plus hot hoistable 64-bit constants).
    let mut active_slots: Vec<(usize, (usize, usize), u64)> = Vec::new();
    for (s, loc) in slot_locs.iter().enumerate() {
        if hoistable_imm64.contains_key(&s) {
            if let (Some(f), Some(l)) = (live.first[s], live.last[s]) {
                if live.weight[s] >= 16 {
                    // A 10-byte `movabs` per loop use costs ~1.5x a normal spill load;
                    // hoist multi-use loop-hot 64-bit constants without displacing hotter loop state.
                    active_slots.push((s, (f, l), live.weight[s].saturating_mul(3) / 2));
                }
            }
            continue;
        }
        if *loc != SlotLoc::Dead {
            continue;
        }
        if let (Some(f), Some(l)) = (live.first[s], live.last[s]) {
            if reads.get(&s).copied().unwrap_or(0) > 0 || writes.get(&s).copied().unwrap_or(0) > 0 {
                active_slots.push((s, (f, l), live.weight[s]));
            }
        }
    }

    // Priority: hot loop-weighted slots first, then arg0/arg1 (to keep in rdi/rsi!), then shorter intervals.
    active_slots.sort_by(|a, b| {
        b.2.cmp(&a.2)
            .then_with(|| (a.1 .1 - a.1 .0).cmp(&(b.1 .1 - b.1 .0)))
            .then_with(|| a.0.cmp(&b.0))
    });

    let mut reg_intervals: Vec<Vec<(usize, usize)>> = vec![Vec::new(); SUPEROPT_POOL.len()];
    let mut spill_intervals: Vec<Vec<(usize, usize)>> = Vec::new();
    let mut imm64_hoisted = 0usize;

    // Allocate strictly by hot loop-weighted priority so cold entry args never displace hot
    // inner-loop limbs! Prefer `rdi` for arg0 and `rsi` for arg1 when free (zero prologue copy),
    // and try `r8..r11` before `rdi`/`rsi` for non-arg slots so arg0/arg1 stay in place whenever
    // register pressure permits.
    const NON_ARG_POOL_ORDER: [usize; 11] = [2, 3, 4, 5, 0, 1, 6, 7, 8, 9, 10];
    const ARG0_POOL_ORDER: [usize; 11] = [0, 2, 3, 4, 5, 1, 6, 7, 8, 9, 10];
    const ARG1_POOL_ORDER: [usize; 11] = [1, 2, 3, 4, 5, 0, 6, 7, 8, 9, 10];

    for &(slot, iv, _) in &active_slots {
        let is_hoist_const = hoistable_imm64.contains_key(&slot);
        let order = if slot == 0 && 0 < arity {
            &ARG0_POOL_ORDER
        } else if slot == 1 && 1 < arity {
            &ARG1_POOL_ORDER
        } else {
            &NON_ARG_POOL_ORDER
        };
        let mut placed = false;
        for &reg_idx in order {
            let reg = SUPEROPT_POOL[reg_idx];
            if !reg_intervals[reg_idx]
                .iter()
                .any(|&other| intervals_overlap(iv, other))
            {
                slot_locs[slot] = SlotLoc::Reg(reg);
                reg_intervals[reg_idx].push(iv);
                if is_hoist_const {
                    consts.remove(&slot);
                    imm64_hoisted += 1;
                }
                placed = true;
                break;
            }
        }
        if !placed && !is_hoist_const {
            let mut spill_color = None;
            for (c_idx, c_ivs) in spill_intervals.iter_mut().enumerate() {
                if !c_ivs.iter().any(|&other| intervals_overlap(iv, other)) {
                    c_ivs.push(iv);
                    spill_color = Some(c_idx);
                    break;
                }
            }
            let c_idx = match spill_color {
                Some(idx) => idx,
                None => {
                    spill_intervals.push(vec![iv]);
                    spill_intervals.len() - 1
                }
            };
            let off = u32::try_from((c_idx + 1).saturating_mul(8)).map_err(|_| {
                CallError::new("E_SUPEROPT_FRAME_OVERFLOW", "spill offset exceeds u32")
            })?;
            slot_locs[slot] = SlotLoc::Stack(off);
        }
    }

    let mut saved_set = BTreeSet::new();
    for &loc in &slot_locs {
        if let SlotLoc::Reg(r) = loc {
            if r.is_callee_saved() {
                saved_set.insert(r);
            }
        }
    }
    let saved_callee_regs: Vec<Gpr> = saved_set.into_iter().collect();
    let raw_frame = spill_intervals.len().saturating_mul(8);
    let frame_bytes = (raw_frame + 15) & !15;

    Ok(SuperoptPlan {
        slot_locs,
        saved_callee_regs,
        frame_bytes,
        origins,
        simd_loops,
        consts,
        known_u32,
        fused_temps,
        imm64_hoisted,
    })
}

// ============================================================================
// Pass 2: Typed x86-64 + AVX2 VEX Instruction Stream Builders
// ============================================================================

fn superopt_encode_err(err: X86ExtEncodeError) -> CallError {
    let code = match err {
        X86ExtEncodeError::Base(crate::x86_typed::X86EncodeError::InvalidSpillOffset { .. })
        | X86ExtEncodeError::Base(crate::x86_typed::X86EncodeError::InvalidSpillDisp8 { .. })
        | X86ExtEncodeError::Base(crate::x86_typed::X86EncodeError::InvalidSpillDisp32 { .. }) => {
            "E_SUPEROPT_FRAME_OVERFLOW"
        }
        X86ExtEncodeError::Base(crate::x86_typed::X86EncodeError::BranchOutOfRange {
            width: "rel8",
            ..
        }) => "E_SUPEROPT_REL8_RANGE",
        X86ExtEncodeError::Base(crate::x86_typed::X86EncodeError::BranchOutOfRange { .. }) => {
            "E_SUPEROPT_REL32_RANGE"
        }
        X86ExtEncodeError::Base(crate::x86_typed::X86EncodeError::UndefinedLabel { .. })
        | X86ExtEncodeError::Base(crate::x86_typed::X86EncodeError::DuplicateLabel { .. }) => {
            "E_SUPEROPT_LABEL"
        }
        _ => "E_SUPEROPT_ENCODE",
    };
    CallError::new(code, err.to_string())
}

fn load_width_to_mem_width(w: LoadWidth) -> MemWidth {
    match w {
        LoadWidth::U8 => MemWidth::U8,
        LoadWidth::U16 => MemWidth::U16,
        LoadWidth::U32 => MemWidth::U32,
        LoadWidth::U64 => MemWidth::U64,
    }
}

fn store_width_to_mem_width(w: StoreWidth) -> MemWidth {
    match w {
        StoreWidth::U8 => MemWidth::U8,
        StoreWidth::U16 => MemWidth::U16,
        StoreWidth::U32 => MemWidth::U32,
        StoreWidth::U64 => MemWidth::U64,
    }
}

fn emit_push(asm: &mut TypedAsmProgram<SuperoptTypedInst>, r: Gpr) {
    asm.push(SuperoptTypedInst::Base(RegAllocInst::PushReg(r)));
}

fn emit_pop(asm: &mut TypedAsmProgram<SuperoptTypedInst>, r: Gpr) {
    asm.push(SuperoptTypedInst::Base(RegAllocInst::PopReg(r)));
}

fn emit_mov_rr(asm: &mut TypedAsmProgram<SuperoptTypedInst>, dst: Gpr, src: Gpr) {
    if dst == src {
        return;
    }
    asm.push(SuperoptTypedInst::Base(RegAllocInst::MovRR { dst, src }));
}

/// 2–3 byte `mov dst32, src32` (exact `src & 0xFFFFFFFF`, matching `SuperoptInst.mov32ZextRR`).
fn emit_mov32_zext_rr(asm: &mut TypedAsmProgram<SuperoptTypedInst>, dst: Gpr, src: Gpr) {
    asm.push(SuperoptTypedInst::Mov32ZextRR { dst, src });
}

fn emit_mov_imm(
    asm: &mut TypedAsmProgram<SuperoptTypedInst>,
    dst: Gpr,
    imm: u64,
    stats: &mut SuperoptPassStats,
) {
    if imm == 0 {
        asm.push(SuperoptTypedInst::Base(RegAllocInst::XorSelf32 { dst }));
        stats.mov32_zext_folded += 1;
    } else if imm <= u32::MAX as u64 {
        asm.push(SuperoptTypedInst::Base(RegAllocInst::MovImm32Z {
            dst,
            imm: imm as u32,
        }));
        stats.mov32_zext_folded += 1;
    } else if let Some(s32) = fits_i32(imm) {
        asm.push(SuperoptTypedInst::Base(RegAllocInst::MovImm32S {
            dst,
            imm: s32,
        }));
    } else {
        asm.push(SuperoptTypedInst::Base(RegAllocInst::MovImm64 { dst, imm }));
    }
}

fn emit_sub_rsp(
    asm: &mut TypedAsmProgram<SuperoptTypedInst>,
    bytes: usize,
) -> Result<(), CallError> {
    if bytes == 0 {
        return Ok(());
    }
    let imm = i32::try_from(bytes)
        .map_err(|_| CallError::new("E_SUPEROPT_FRAME_OVERFLOW", "frame exceeds i32"))?;
    emit_alu_ri(asm, AluOp::Sub, Gpr::Rsp, imm);
    Ok(())
}

fn emit_add_rsp(
    asm: &mut TypedAsmProgram<SuperoptTypedInst>,
    bytes: usize,
) -> Result<(), CallError> {
    if bytes == 0 {
        return Ok(());
    }
    let imm = i32::try_from(bytes)
        .map_err(|_| CallError::new("E_SUPEROPT_FRAME_OVERFLOW", "frame exceeds i32"))?;
    emit_alu_ri(asm, AluOp::Add, Gpr::Rsp, imm);
    Ok(())
}

fn emit_alu_rr(asm: &mut TypedAsmProgram<SuperoptTypedInst>, op: AluOp, dst: Gpr, src: Gpr) {
    asm.push(SuperoptTypedInst::Base(RegAllocInst::AluRR { op, dst, src }));
}

fn emit_alu_ri(asm: &mut TypedAsmProgram<SuperoptTypedInst>, op: AluOp, dst: Gpr, imm: i32) {
    if let Some(imm8) = fits_i8(imm) {
        asm.push(SuperoptTypedInst::Base(RegAllocInst::AluRI8 {
            op,
            dst,
            imm8,
        }));
    } else {
        asm.push(SuperoptTypedInst::Base(RegAllocInst::AluRI32 {
            op,
            dst,
            imm32: imm,
        }));
    }
}

fn emit_cmp_rr(asm: &mut TypedAsmProgram<SuperoptTypedInst>, lhs: Gpr, rhs: Gpr) {
    asm.push(SuperoptTypedInst::Base(RegAllocInst::CmpRR { lhs, rhs }));
}

fn emit_cmp_ri(asm: &mut TypedAsmProgram<SuperoptTypedInst>, lhs: Gpr, imm: i32) {
    if let Some(imm8) = fits_i8(imm) {
        asm.push(SuperoptTypedInst::Base(RegAllocInst::CmpRI8 { lhs, imm8 }));
    } else {
        asm.push(SuperoptTypedInst::Base(RegAllocInst::CmpRI32 {
            lhs,
            imm32: imm,
        }));
    }
}

fn emit_imul_rr(asm: &mut TypedAsmProgram<SuperoptTypedInst>, dst: Gpr, src: Gpr) {
    asm.push(SuperoptTypedInst::Base(RegAllocInst::ImulRR { dst, src }));
}

/// 3-operand `imul dst, src, imm8/imm32` (`SuperoptInst.imulRRI8` / `imulRRI32`).
fn emit_imul_rri(asm: &mut TypedAsmProgram<SuperoptTypedInst>, dst: Gpr, src: Gpr, imm: i32) {
    if let Some(imm8) = fits_i8(imm) {
        asm.push(SuperoptTypedInst::ImulRRI8 { dst, src, imm8 });
    } else {
        asm.push(SuperoptTypedInst::ImulRRI32 {
            dst,
            src,
            imm32: imm,
        });
    }
}

fn emit_shift_cl(asm: &mut TypedAsmProgram<SuperoptTypedInst>, is_shr: bool, dst: Gpr) {
    let op = if is_shr { ShiftOp::Shr } else { ShiftOp::Shl };
    asm.push(SuperoptTypedInst::Base(RegAllocInst::ShiftCl { op, dst }));
}

/// Compact `shl/shr dst, imm8` (`REX.W D1` 3-byte form for 1, `REX.W C1` 4-byte form for 2..63).
fn emit_shift_imm(asm: &mut TypedAsmProgram<SuperoptTypedInst>, is_shr: bool, dst: Gpr, shamt: u8) {
    let sh = shamt & 63;
    if sh == 0 {
        return;
    }
    let op = if is_shr { ShiftOp::Shr } else { ShiftOp::Shl };
    if sh == 1 {
        asm.push(SuperoptTypedInst::Base(RegAllocInst::ShiftOne { op, dst }));
    } else {
        asm.push(SuperoptTypedInst::Base(RegAllocInst::ShiftImm8 {
            op,
            dst,
            shamt: sh,
        }));
    }
}

/// Hardware 64-bit rotate left (`rol dst64, imm8`; uses 3-byte `rol dst64, 1` for 1 and
/// 3-byte `ror dst64, 1` for 63).
fn emit_rol64_imm(asm: &mut TypedAsmProgram<SuperoptTypedInst>, dst: Gpr, shamt: u8) {
    let sh = shamt & 63;
    if sh == 0 {
        return;
    }
    if sh == 1 {
        asm.push(SuperoptTypedInst::Rol64One(dst));
    } else if sh == 63 {
        asm.push(SuperoptTypedInst::Ror64One(dst));
    } else {
        asm.push(SuperoptTypedInst::Rol64Imm8 { dst, shamt: sh });
    }
}

/// Hardware 64-bit variable rotate left (`rol dst64, cl`: `REX.W D3 /0`).
fn emit_rol64_cl(asm: &mut TypedAsmProgram<SuperoptTypedInst>, dst: Gpr) {
    asm.push(SuperoptTypedInst::Rol64Cl(dst));
}

/// Hardware 32-bit rotate left (`rol dst32, imm8`; uses 2–3 byte `rol dst32, 1` for 1 and
/// `ror dst32, 1` for 31). Requires `1 <= (shamt & 31) <= 31`, which ALWAYS writes the 32-bit
/// register and zero-extends bits `[32..63]` to 0 on x86-64.
fn emit_rol32_imm(asm: &mut TypedAsmProgram<SuperoptTypedInst>, dst: Gpr, shamt: u8) {
    let sh = shamt & 31;
    if sh == 0 {
        emit_mov32_zext_rr(asm, dst, dst);
        return;
    }
    if sh == 1 {
        asm.push(SuperoptTypedInst::Rol32One(dst));
    } else if sh == 31 {
        asm.push(SuperoptTypedInst::Ror32One(dst));
    } else {
        asm.push(SuperoptTypedInst::Rol32Imm8 { dst, shamt: sh });
    }
}

/// 2–3 byte 32-bit GPR ALU op (`add/sub/and/or/xor dst32, src32`), zero-extending bits `[32..63]` to 0.
fn emit_alu32_rr(asm: &mut TypedAsmProgram<SuperoptTypedInst>, op: AluOp, dst: Gpr, src: Gpr) {
    asm.push(SuperoptTypedInst::Alu32RR { op, dst, src });
}

/// 3–6 byte 32-bit GPR immediate ALU op (`add/sub/and/or/xor dst32, imm8/imm32`), zero-extending to 64 bits.
fn emit_alu32_ri(asm: &mut TypedAsmProgram<SuperoptTypedInst>, op: AluOp, dst: Gpr, imm: i32) {
    if let Some(imm8) = fits_i8(imm) {
        asm.push(SuperoptTypedInst::Alu32RI8 { op, dst, imm8 });
    } else {
        asm.push(SuperoptTypedInst::Alu32RI32 {
            op,
            dst,
            imm32: imm,
        });
    }
}

/// 3-operand 32-bit `imul dst32, src32, imm8/imm32` (exact `(src * imm32) & 0xFFFFFFFF`), zero-extending to 64 bits.
fn emit_imul32_rri(asm: &mut TypedAsmProgram<SuperoptTypedInst>, dst: Gpr, src: Gpr, imm: i32) {
    if let Some(imm8) = fits_i8(imm) {
        asm.push(SuperoptTypedInst::Imul32RRI8 { dst, src, imm8 });
    } else {
        asm.push(SuperoptTypedInst::Imul32RRI32 {
            dst,
            src,
            imm32: imm,
        });
    }
}

fn emit_test_rr(asm: &mut TypedAsmProgram<SuperoptTypedInst>, reg: Gpr) {
    asm.push(SuperoptTypedInst::Base(RegAllocInst::TestSelf(reg)));
}

fn emit_inc_r(asm: &mut TypedAsmProgram<SuperoptTypedInst>, reg: Gpr) {
    asm.push(SuperoptTypedInst::Base(RegAllocInst::IncReg(reg)));
}

fn emit_setcc_to_reg(asm: &mut TypedAsmProgram<SuperoptTypedInst>, cc: CondCode, dst: Gpr) {
    asm.push(SuperoptTypedInst::Base(RegAllocInst::SetccAl(cc)));
    asm.push(SuperoptTypedInst::Base(RegAllocInst::MovzxAl { dst }));
}

/// 3-operand `lea dst, [base + index + disp]` (`SuperoptInst.leaDisp` when `index = None`).
fn emit_lea(
    asm: &mut TypedAsmProgram<SuperoptTypedInst>,
    dst: Gpr,
    base: Gpr,
    index: Option<Gpr>,
    disp: i32,
) {
    let disp_kind = DispKind::shortest_for_base(base, disp);
    match index {
        None => asm.push(SuperoptTypedInst::LeaDisp {
            dst,
            base,
            disp: disp_kind,
        }),
        Some(idx) => asm.push(SuperoptTypedInst::LeaIdxDisp {
            dst,
            base,
            idx,
            disp: disp_kind,
        }),
    }
}

fn emit_load_stack(
    asm: &mut TypedAsmProgram<SuperoptTypedInst>,
    dst: Gpr,
    off: u32,
) -> Result<(), CallError> {
    let inst = RegAllocInst::load_spill_for_offset(dst, off)
        .map_err(|e| superopt_encode_err(X86ExtEncodeError::Base(e)))?;
    asm.push(SuperoptTypedInst::Base(inst));
    Ok(())
}

fn emit_store_stack(
    asm: &mut TypedAsmProgram<SuperoptTypedInst>,
    off: u32,
    src: Gpr,
) -> Result<(), CallError> {
    let inst = RegAllocInst::store_spill_for_offset(off, src)
        .map_err(|e| superopt_encode_err(X86ExtEncodeError::Base(e)))?;
    asm.push(SuperoptTypedInst::Base(inst));
    Ok(())
}

fn emit_cmp_stack_imm(
    asm: &mut TypedAsmProgram<SuperoptTypedInst>,
    off: u32,
    imm: i32,
) -> Result<(), CallError> {
    let disp = SpillDisp::from_offset(off)
        .map_err(|e| superopt_encode_err(X86ExtEncodeError::Base(e)))?;
    if let Some(imm8) = fits_i8(imm) {
        asm.push(SuperoptTypedInst::Base(RegAllocInst::CmpSpillImm8 {
            disp,
            imm8,
        }));
    } else {
        asm.push(SuperoptTypedInst::Base(RegAllocInst::CmpSpillImm32 {
            disp,
            imm32: imm,
        }));
    }
    Ok(())
}

fn emit_mem_load(
    asm: &mut TypedAsmProgram<SuperoptTypedInst>,
    width: LoadWidth,
    dst: Gpr,
    base: Gpr,
    index: Option<Gpr>,
    disp: i32,
) {
    let w = load_width_to_mem_width(width);
    let disp_kind = DispKind::shortest_for_base(base, disp);
    match index {
        None => asm.push(SuperoptTypedInst::Base(RegAllocInst::LoadMemDisp {
            width: w,
            dst,
            base,
            disp: disp_kind,
        })),
        Some(idx) => asm.push(SuperoptTypedInst::LoadMemIdxDisp {
            width: w,
            dst,
            base,
            idx,
            disp: disp_kind,
        }),
    }
}

fn emit_mem_store(
    asm: &mut TypedAsmProgram<SuperoptTypedInst>,
    width: StoreWidth,
    src: Gpr,
    base: Gpr,
    index: Option<Gpr>,
    disp: i32,
) {
    let w = store_width_to_mem_width(width);
    let disp_kind = DispKind::shortest_for_base(base, disp);
    match index {
        None => asm.push(SuperoptTypedInst::Base(RegAllocInst::StoreMemDisp {
            width: w,
            base,
            disp: disp_kind,
            src,
        })),
        Some(idx) => asm.push(SuperoptTypedInst::StoreMemIdxDisp {
            width: w,
            base,
            idx,
            disp: disp_kind,
            src,
        }),
    }
}

fn emit_bswap_load(asm: &mut TypedAsmProgram<SuperoptTypedInst>, width: LoadWidth, reg: Gpr) {
    match width {
        LoadWidth::U8 => {}
        LoadWidth::U16 => asm.push(SuperoptTypedInst::Base(RegAllocInst::Bswap16Reg(reg))),
        LoadWidth::U32 => asm.push(SuperoptTypedInst::Base(RegAllocInst::Bswap32Reg(reg))),
        LoadWidth::U64 => asm.push(SuperoptTypedInst::Base(RegAllocInst::Bswap64Reg(reg))),
    }
}

fn emit_bswap_store_rax(asm: &mut TypedAsmProgram<SuperoptTypedInst>, width: StoreWidth) {
    match width {
        StoreWidth::U8 => {}
        StoreWidth::U16 => asm.push(SuperoptTypedInst::Base(RegAllocInst::Bswap16Reg(Gpr::Rax))),
        StoreWidth::U32 => asm.push(SuperoptTypedInst::Base(RegAllocInst::Bswap32Reg(Gpr::Rax))),
        StoreWidth::U64 => asm.push(SuperoptTypedInst::Base(RegAllocInst::Bswap64Reg(Gpr::Rax))),
    }
}

// --- Typed AVX2 VEX-256 Instruction Stream Emitters ---
// Matches `X86_64RegAllocSuperoptSem.encodeVex256` / `encodeSuperoptInst` bit-for-bit!

fn emit_vmovdqu_load(
    asm: &mut TypedAsmProgram<SuperoptTypedInst>,
    dst: Ymm,
    base: Gpr,
    disp: i32,
    stats: &mut SuperoptPassStats,
) {
    asm.push(SuperoptTypedInst::VmovdquLoad {
        dst,
        base,
        disp: DispKind::shortest_for_base(base, disp),
    });
    stats.avx2_instructions_emitted += 1;
}

fn emit_vmovdqu_store(
    asm: &mut TypedAsmProgram<SuperoptTypedInst>,
    base: Gpr,
    disp: i32,
    src: Ymm,
    stats: &mut SuperoptPassStats,
) {
    asm.push(SuperoptTypedInst::VmovdquStore {
        base,
        disp: DispKind::shortest_for_base(base, disp),
        src,
    });
    stats.avx2_instructions_emitted += 1;
}

fn emit_vpxor(
    asm: &mut TypedAsmProgram<SuperoptTypedInst>,
    dst: Ymm,
    src1: Ymm,
    src2: Ymm,
    stats: &mut SuperoptPassStats,
) {
    asm.push(SuperoptTypedInst::Vpxor { dst, src1, src2 });
    stats.avx2_instructions_emitted += 1;
}

fn emit_vpaddd(
    asm: &mut TypedAsmProgram<SuperoptTypedInst>,
    dst: Ymm,
    src1: Ymm,
    src2: Ymm,
    stats: &mut SuperoptPassStats,
) {
    asm.push(SuperoptTypedInst::Vpaddd { dst, src1, src2 });
    stats.avx2_instructions_emitted += 1;
}

fn emit_vzeroupper(
    asm: &mut TypedAsmProgram<SuperoptTypedInst>,
    stats: &mut SuperoptPassStats,
) {
    asm.push(SuperoptTypedInst::Vzeroupper);
    stats.avx2_instructions_emitted += 1;
}

fn cmp_cc_swapped(op: ScalarBinOp, swapped: bool) -> CondCode {
    match (op, swapped) {
        (ScalarBinOp::Eq, _) => CondCode::Eq,
        (ScalarBinOp::Ne, _) => CondCode::Ne,
        (ScalarBinOp::Ult, false) => CondCode::Ult,
        (ScalarBinOp::Ult, true) => CondCode::Ugt, // rhs >_u lhs
        (ScalarBinOp::Ule, false) => CondCode::Ule,
        (ScalarBinOp::Ule, true) => CondCode::Uge, // rhs >=_u lhs
        (ScalarBinOp::Slt, false) => CondCode::Slt,
        (ScalarBinOp::Slt, true) => CondCode::Sgt, // rhs >_s lhs
        (ScalarBinOp::Sle, false) => CondCode::Sle,
        (ScalarBinOp::Sle, true) => CondCode::Sge, // rhs >=_s lhs
        _ => unreachable!(),
    }
}

fn invert_cc(cc: CondCode) -> CondCode {
    match cc {
        CondCode::Eq => CondCode::Ne,
        CondCode::Ne => CondCode::Eq,
        CondCode::Ult => CondCode::Uge,
        CondCode::Uge => CondCode::Ult,
        CondCode::Ule => CondCode::Ugt,
        CondCode::Ugt => CondCode::Ule,
        CondCode::Slt => CondCode::Sge,
        CondCode::Sge => CondCode::Slt,
        CondCode::Sle => CondCode::Sgt,
        CondCode::Sgt => CondCode::Sle,
    }
}

fn cmp_jcc_swapped(op: ScalarBinOp, swapped: bool, jump_if_true: bool) -> CondCode {
    let cc = cmp_cc_swapped(op, swapped);
    if jump_if_true { cc } else { invert_cc(cc) }
}

// ============================================================================
// Pass 3: Superoptimizing Statement Emitter
// ============================================================================

struct SuperoptEmitter<'a> {
    plan: &'a SuperoptPlan,
    asm: TypedAsmProgram<SuperoptTypedInst>,
    stats: SuperoptPassStats,
    simd_sites: Vec<SuperoptSimdSite>,
    simd_label_ranges: Vec<(LabelId, LabelId)>,
    loop_ord: usize,
    loop_exit: Option<LabelId>,
    /// Scalar loops emitted for `ForLoop` statements, for the location report.
    loops: Vec<LoopLabels>,
}

impl<'a> SuperoptEmitter<'a> {
    fn new(plan: &'a SuperoptPlan) -> Self {
        Self {
            plan,
            asm: TypedAsmProgram::new(),
            stats: SuperoptPassStats::default(),
            simd_sites: Vec::new(),
            simd_label_ranges: Vec::new(),
            loop_ord: 0,
            loop_exit: None,
            loops: Vec::new(),
        }
    }

    fn loc(&self, slot: usize) -> Result<SlotLoc, CallError> {
        self.plan.slot_locs.get(slot).copied().ok_or_else(|| {
            CallError::new(
                "E_SUPEROPT_SLOT_OOB",
                format!(
                    "slot {slot} out of bounds (num_slots={})",
                    self.plan.slot_locs.len()
                ),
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
                emit_mov_imm(&mut self.asm, scratch, imm, &mut self.stats);
                Ok(scratch)
            }
            SlotLoc::Dead | SlotLoc::FusedCond | SlotLoc::FusedTemp | SlotLoc::FoldedAddr { .. } => {
                Err(CallError::new(
                    "E_SUPEROPT_NON_MATERIALIZED",
                    format!("internal error: direct read of non-materialized slot {slot}"),
                ))
            }
        }
    }

    fn load_slot_into(&mut self, slot: usize, dst: Gpr) -> Result<(), CallError> {
        match self.loc(slot)? {
            SlotLoc::Reg(r) => emit_mov_rr(&mut self.asm, dst, r),
            SlotLoc::Stack(off) => emit_load_stack(&mut self.asm, dst, off)?,
            SlotLoc::Const(imm) => emit_mov_imm(&mut self.asm, dst, imm, &mut self.stats),
            SlotLoc::Dead | SlotLoc::FusedCond | SlotLoc::FusedTemp | SlotLoc::FoldedAddr { .. } => {
                return Err(CallError::new(
                    "E_SUPEROPT_NON_MATERIALIZED",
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
            SlotLoc::Dead
            | SlotLoc::Const(_)
            | SlotLoc::FusedCond
            | SlotLoc::FusedTemp
            | SlotLoc::FoldedAddr { .. } => {}
        }
        Ok(())
    }

    fn resolve_base_index(
        &mut self,
        base_slot: usize,
        idx_slot: usize,
    ) -> Result<(Gpr, Option<Gpr>, i32), CallError> {
        // Use `rdx` as base scratch (disjoint from `rax` value scratch & `rcx` index scratch
        // AND disjoint from the 11-reg allocatable pool!).
        let base_reg = self.materialize_in_reg(base_slot, Gpr::Rdx)?;
        match self.loc(idx_slot)? {
            SlotLoc::Const(c) => {
                if let Some(disp) = fits_i32(c) {
                    self.stats.disp_mem_folded += 1;
                    Ok((base_reg, None, disp))
                } else {
                    emit_mov_imm(&mut self.asm, Gpr::Rcx, c, &mut self.stats);
                    Ok((base_reg, Some(Gpr::Rcx), 0))
                }
            }
            SlotLoc::FoldedAddr {
                base_idx_slot,
                disp,
            } => {
                let ir = self.materialize_in_reg(base_idx_slot, Gpr::Rcx)?;
                self.stats.addr_index_folded += 1;
                self.stats.disp_mem_folded += 1;
                Ok((base_reg, Some(ir), disp))
            }
            SlotLoc::Reg(ir) => Ok((base_reg, Some(ir), 0)),
            SlotLoc::Stack(off) => {
                emit_load_stack(&mut self.asm, Gpr::Rcx, off)?;
                Ok((base_reg, Some(Gpr::Rcx), 0))
            }
            SlotLoc::Dead | SlotLoc::FusedCond | SlotLoc::FusedTemp => Err(CallError::new(
                "E_SUPEROPT_NON_MATERIALIZED",
                format!("internal error: read of non-materialized index slot {idx_slot}"),
            )),
        }
    }

    fn is_effectively_nop(&self, stmt: &StoreWorldStmt) -> bool {
        match stmt {
            StoreWorldStmt::Nop => true,
            StoreWorldStmt::SetConst { dst, .. } => matches!(
                self.plan.slot_locs.get(*dst),
                Some(SlotLoc::Const(_) | SlotLoc::Dead)
            ),
            StoreWorldStmt::Copy { dst, src } => {
                *dst == *src || matches!(self.plan.slot_locs.get(*dst), Some(SlotLoc::Dead))
            }
            StoreWorldStmt::BinOp { dst, .. } => matches!(
                self.plan.slot_locs.get(*dst),
                Some(SlotLoc::Dead | SlotLoc::FusedTemp | SlotLoc::FoldedAddr { .. })
            ),
            StoreWorldStmt::Pair(a, b) => {
                self.is_effectively_nop(a) && self.is_effectively_nop(b)
            }
            _ => false,
        }
    }

    /// Emit `cmp` for `(lhs, rhs)`, folding immediate constants on EITHER side.
    /// Returns `Ok(true)` iff operands were swapped (`cmp rhs, lhs`) so the caller must
    /// flip directional condition codes via [`cmp_cc_swapped`] / [`cmp_jcc_swapped`].
    fn emit_cmp_slots_maybe_swap(&mut self, lhs: usize, rhs: usize) -> Result<bool, CallError> {
        match (self.loc(lhs)?, self.loc(rhs)?) {
            (SlotLoc::Stack(off), SlotLoc::Const(c)) if fits_i32(c).is_some() => {
                self.stats.imm_cmp_folded += 1;
                emit_cmp_stack_imm(&mut self.asm, off, fits_i32(c).unwrap_or(0))?;
                Ok(false)
            }
            (SlotLoc::Reg(lr), SlotLoc::Const(c)) if fits_i32(c).is_some() => {
                self.stats.imm_cmp_folded += 1;
                emit_cmp_ri(&mut self.asm, lr, fits_i32(c).unwrap_or(0));
                Ok(false)
            }
            // Swapped-immediate folding: catches `i64.uge %x, const` (desugared as `Ule const, %x`)!
            (SlotLoc::Const(c), SlotLoc::Stack(off)) if fits_i32(c).is_some() => {
                self.stats.imm_cmp_folded += 1;
                emit_cmp_stack_imm(&mut self.asm, off, fits_i32(c).unwrap_or(0))?;
                Ok(true)
            }
            (SlotLoc::Const(c), SlotLoc::Reg(rr)) if fits_i32(c).is_some() => {
                self.stats.imm_cmp_folded += 1;
                emit_cmp_ri(&mut self.asm, rr, fits_i32(c).unwrap_or(0));
                Ok(true)
            }
            _ => {
                let lr = self.materialize_in_reg(lhs, Gpr::Rax)?;
                match self.loc(rhs)? {
                    SlotLoc::Const(c) if fits_i32(c).is_some() => {
                        self.stats.imm_cmp_folded += 1;
                        emit_cmp_ri(&mut self.asm, lr, fits_i32(c).unwrap_or(0));
                    }
                    _ => {
                        let rr = self.materialize_in_reg(rhs, Gpr::Rcx)?;
                        emit_cmp_rr(&mut self.asm, lr, rr);
                    }
                }
                Ok(false)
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
            let end_lbl = self.asm.new_label();
            self.asm.jcc(jcc_if_false, end_lbl);
            self.emit_stmt(then_body)?;
            self.asm.bind_label(end_lbl);
            Ok(())
        } else if then_empty {
            let end_lbl = self.asm.new_label();
            self.asm.jcc(jcc_if_true, end_lbl);
            self.emit_stmt(else_body)?;
            self.asm.bind_label(end_lbl);
            Ok(())
        } else {
            let else_lbl = self.asm.new_label();
            let end_lbl = self.asm.new_label();
            self.asm.jcc(jcc_if_false, else_lbl);
            self.emit_stmt(then_body)?;
            self.asm.jmp(end_lbl);
            self.asm.bind_label(else_lbl);
            self.emit_stmt(else_body)?;
            self.asm.bind_label(end_lbl);
            Ok(())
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
        if matches!(
            dst_loc,
            SlotLoc::Dead
                | SlotLoc::Const(_)
                | SlotLoc::FusedCond
                | SlotLoc::FusedTemp
                | SlotLoc::FoldedAddr { .. }
        ) {
            return Ok(());
        }

        let lhs_loc = self.loc(lhs)?;
        let rhs_loc = self.loc(rhs)?;

        // Superopt A.11: `x & 0xFFFFFFFF` -> 2–3 byte `mov dst32, src32` (or 0 bytes if already known u32 in place)!
        if op == ScalarBinOp::Band {
            let other = if rhs_loc == SlotLoc::Const(0xffff_ffff) {
                Some(lhs)
            } else if lhs_loc == SlotLoc::Const(0xffff_ffff) {
                Some(rhs)
            } else {
                None
            };
            if let Some(src_slot) = other {
                if self.plan.known_u32.contains(&src_slot) && dst_loc == self.loc(src_slot)? {
                    self.stats.mov32_zext_folded += 1;
                    return Ok(());
                }
                let target = match dst_loc {
                    SlotLoc::Reg(dr) => dr,
                    _ => Gpr::Rax,
                };
                let sr = self.materialize_in_reg(src_slot, Gpr::Rax)?;
                emit_mov32_zext_rr(&mut self.asm, target, sr);
                self.stats.mov32_zext_folded += 1;
                return self.store_reg_to_slot(dst, target);
            }
        }

        // Superopt A.9: 3-operand `lea dst, [base + disp]` / `lea dst, [lhs + rhs]`!
        if op == ScalarBinOp::Add {
            if let SlotLoc::Reg(dr) = dst_loc {
                if let (SlotLoc::Reg(lr), SlotLoc::Const(c)) = (lhs_loc, rhs_loc) {
                    if dr != lr {
                        if let Some(disp) = fits_i32(c) {
                            emit_lea(&mut self.asm, dr, lr, None, disp);
                            self.stats.lea_folded += 1;
                            self.stats.imm_alu_folded += 1;
                            return Ok(());
                        }
                    }
                }
                if let (SlotLoc::Const(c), SlotLoc::Reg(rr)) = (lhs_loc, rhs_loc) {
                    if dr != rr {
                        if let Some(disp) = fits_i32(c) {
                            emit_lea(&mut self.asm, dr, rr, None, disp);
                            self.stats.lea_folded += 1;
                            self.stats.imm_alu_folded += 1;
                            return Ok(());
                        }
                    }
                }
                if let (SlotLoc::Reg(lr), SlotLoc::Reg(rr)) = (lhs_loc, rhs_loc) {
                    if dr != lr && dr != rr {
                        emit_lea(&mut self.asm, dr, lr, Some(rr), 0);
                        self.stats.lea_folded += 1;
                        return Ok(());
                    }
                }
            }
        }

        let (alu_op, commutative) = match op {
            ScalarBinOp::Add => (AluOp::Add, true),
            ScalarBinOp::Bor => (AluOp::Bor, true),
            ScalarBinOp::Band => (AluOp::Band, true),
            ScalarBinOp::Sub => (AluOp::Sub, false),
            ScalarBinOp::Bxor => (AluOp::Bxor, true),
            _ => unreachable!(),
        };
        let both_u32_bitwise = matches!(
            op,
            ScalarBinOp::Band | ScalarBinOp::Bor | ScalarBinOp::Bxor
        ) && (self.plan.known_u32.contains(&lhs)
            || matches!(lhs_loc, SlotLoc::Const(v) if v <= 0xffff_ffff))
            && (self.plan.known_u32.contains(&rhs)
                || matches!(rhs_loc, SlotLoc::Const(v) if v <= 0xffff_ffff));
        let emit_rr = |asm: &mut TypedAsmProgram<SuperoptTypedInst>, d: Gpr, s: Gpr| {
            if both_u32_bitwise {
                emit_alu32_rr(asm, alu_op, d, s);
            } else {
                emit_alu_rr(asm, alu_op, d, s);
            }
        };

        if let SlotLoc::Reg(dr) = dst_loc {
            if let SlotLoc::Const(c) = rhs_loc {
                if let Some(imm) = fits_i32(c) {
                    self.load_slot_into(lhs, dr)?;
                    if imm != 0 || op == ScalarBinOp::Band {
                        emit_alu_ri(&mut self.asm, alu_op, dr, imm);
                        self.stats.imm_alu_folded += 1;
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
                            self.stats.imm_alu_folded += 1;
                        }
                        return Ok(());
                    }
                }
            }
            if let SlotLoc::Reg(rr) = rhs_loc {
                if dr != rr {
                    self.load_slot_into(lhs, dr)?;
                    emit_rr(&mut self.asm, dr, rr);
                    return Ok(());
                } else if commutative {
                    let lr = self.materialize_in_reg(lhs, Gpr::Rax)?;
                    emit_rr(&mut self.asm, dr, lr);
                    return Ok(());
                }
            }
            if lhs_loc == SlotLoc::Reg(dr) {
                let rr = self.materialize_in_reg(rhs, Gpr::Rcx)?;
                emit_rr(&mut self.asm, dr, rr);
                return Ok(());
            }
        }

        if commutative {
            if let SlotLoc::Const(c) = lhs_loc {
                if let Some(imm) = fits_i32(c) {
                    self.load_slot_into(rhs, Gpr::Rax)?;
                    if imm != 0 || op == ScalarBinOp::Band {
                        emit_alu_ri(&mut self.asm, alu_op, Gpr::Rax, imm);
                        self.stats.imm_alu_folded += 1;
                    }
                    return self.store_reg_to_slot(dst, Gpr::Rax);
                }
            }
        }

        self.load_slot_into(lhs, Gpr::Rax)?;
        match rhs_loc {
            SlotLoc::Const(c) if fits_i32(c).is_some() => {
                let imm = fits_i32(c).unwrap_or(0);
                if imm != 0 || op == ScalarBinOp::Band {
                    emit_alu_ri(&mut self.asm, alu_op, Gpr::Rax, imm);
                    self.stats.imm_alu_folded += 1;
                }
            }
            _ => {
                let rr = self.materialize_in_reg(rhs, Gpr::Rcx)?;
                emit_rr(&mut self.asm, Gpr::Rax, rr);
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
        if matches!(
            dst_loc,
            SlotLoc::Dead
                | SlotLoc::Const(_)
                | SlotLoc::FusedCond
                | SlotLoc::FusedTemp
                | SlotLoc::FoldedAddr { .. }
        ) {
            return Ok(());
        }
        match op {
            ScalarBinOp::Add
            | ScalarBinOp::Sub
            | ScalarBinOp::Band
            | ScalarBinOp::Bor
            | ScalarBinOp::Bxor => self.emit_alu_binop(op, dst, lhs, rhs),

            // Superopt A.10: 3-operand `imul dst, src, imm8/imm32`!
            ScalarBinOp::Mul => {
                let lhs_loc = self.loc(lhs)?;
                let rhs_loc = self.loc(rhs)?;
                let target = match dst_loc {
                    SlotLoc::Reg(dr) => dr,
                    _ => Gpr::Rax,
                };
                if let SlotLoc::Const(c) = rhs_loc {
                    if let Some(imm) = fits_i32(c) {
                        let sr = self.materialize_in_reg(lhs, Gpr::Rax)?;
                        emit_imul_rri(&mut self.asm, target, sr, imm);
                        self.stats.imm_mul_folded += 1;
                        return self.store_reg_to_slot(dst, target);
                    }
                }
                if let SlotLoc::Const(c) = lhs_loc {
                    if let Some(imm) = fits_i32(c) {
                        let sr = self.materialize_in_reg(rhs, Gpr::Rax)?;
                        emit_imul_rri(&mut self.asm, target, sr, imm);
                        self.stats.imm_mul_folded += 1;
                        return self.store_reg_to_slot(dst, target);
                    }
                }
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
                let is_shr = op == ScalarBinOp::Shr;
                let rhs_loc = self.loc(rhs)?;
                let target = match dst_loc {
                    SlotLoc::Reg(dr) => dr,
                    _ => Gpr::Rax,
                };
                if let SlotLoc::Const(c) = rhs_loc {
                    let sh = (c & 63) as u8;
                    if !is_shr && sh == 1 {
                        if let (SlotLoc::Reg(dr), SlotLoc::Reg(lr)) = (dst_loc, self.loc(lhs)?) {
                            if dr != lr {
                                emit_lea(&mut self.asm, dr, lr, Some(lr), 0);
                                self.stats.lea_folded += 1;
                                self.stats.imm_shift_folded += 1;
                                return Ok(());
                            }
                        }
                    }
                    self.load_slot_into(lhs, target)?;
                    emit_shift_imm(&mut self.asm, is_shr, target, sh);
                    self.stats.imm_shift_folded += 1;
                } else {
                    self.load_slot_into(rhs, Gpr::Rcx)?;
                    self.load_slot_into(lhs, target)?;
                    emit_shift_cl(&mut self.asm, is_shr, target);
                }
                self.store_reg_to_slot(dst, target)
            }

            ScalarBinOp::Eq
            | ScalarBinOp::Ne
            | ScalarBinOp::Ult
            | ScalarBinOp::Ule
            | ScalarBinOp::Slt
            | ScalarBinOp::Sle => {
                let swapped = self.emit_cmp_slots_maybe_swap(lhs, rhs)?;
                let cc = cmp_cc_swapped(op, swapped);
                match dst_loc {
                    SlotLoc::Reg(dr) => emit_setcc_to_reg(&mut self.asm, cc, dr),
                    SlotLoc::Stack(off) => {
                        emit_setcc_to_reg(&mut self.asm, cc, Gpr::Rax);
                        emit_store_stack(&mut self.asm, off, Gpr::Rax)?;
                    }
                    SlotLoc::Dead
                    | SlotLoc::Const(_)
                    | SlotLoc::FusedCond
                    | SlotLoc::FusedTemp
                    | SlotLoc::FoldedAddr { .. } => {}
                }
                Ok(())
            }
        }
    }

    /// Emit runtime non-forward-overlap check: branches to `fallback_lbl` iff
    /// `1 <= (dst + dst_disp) - src < 32` (unsigned: `(dst + dst_disp - src - 1) <_u 31`).
    fn emit_forward_overlap_guard(
        &mut self,
        dst_reg: Gpr,
        dst_disp: i32,
        src_reg: Gpr,
        fallback_lbl: LabelId,
    ) {
        if dst_disp == 0 {
            emit_mov_rr(&mut self.asm, Gpr::Rax, dst_reg);
        } else {
            emit_lea(&mut self.asm, Gpr::Rax, dst_reg, None, dst_disp);
        }
        emit_alu_rr(&mut self.asm, AluOp::Sub, Gpr::Rax, src_reg); // sub rax, src_reg
        emit_alu_ri(&mut self.asm, AluOp::Sub, Gpr::Rax, 1); // sub rax, 1
        emit_cmp_ri(&mut self.asm, Gpr::Rax, 31); // cmp rax, 31
        self.asm.jcc(CondCode::Ult, fallback_lbl); // jb fallback_lbl
    }

    /// Emit a scalar `ForLoop` (used for non-SIMD loops and runtime alias fallbacks);
    /// returns its head and exit labels.
    fn emit_scalar_for_loop(
        &mut self,
        count_slot: usize,
        iter_slot: usize,
        body: &StoreWorldStmt,
    ) -> Result<(LabelId, LabelId), CallError> {
        let iter_loc = self.loc(iter_slot)?;
        match iter_loc {
            SlotLoc::Reg(ir) => emit_mov_imm(&mut self.asm, ir, 0, &mut self.stats),
            SlotLoc::Stack(off) => {
                emit_mov_imm(&mut self.asm, Gpr::Rax, 0, &mut self.stats);
                emit_store_stack(&mut self.asm, off, Gpr::Rax)?;
            }
            _ => {
                return Err(CallError::new(
                    "E_SUPEROPT_INVALID_ITER",
                    format!("forLoop iter_slot ({iter_slot}) is not writable"),
                ));
            }
        }
        let head_lbl = self.asm.new_label();
        let exit_lbl = self.asm.new_label();
        self.asm.bind_label(head_lbl);
        let swapped = self.emit_cmp_slots_maybe_swap(iter_slot, count_slot)?;
        self.asm.jcc(
            cmp_jcc_swapped(ScalarBinOp::Ult, swapped, false),
            exit_lbl,
        ); // exit if !(iter < count)
        // A break skips the increment, and exits only the innermost loop.
        let outer = self.loop_exit.replace(exit_lbl);
        let result = self.emit_stmt(body);
        self.loop_exit = outer;
        result?;
        match iter_loc {
            SlotLoc::Reg(ir) => emit_inc_r(&mut self.asm, ir),
            SlotLoc::Stack(off) => {
                emit_load_stack(&mut self.asm, Gpr::Rax, off)?;
                emit_inc_r(&mut self.asm, Gpr::Rax);
                emit_store_stack(&mut self.asm, off, Gpr::Rax)?;
            }
            _ => unreachable!(),
        }
        self.asm.jmp(head_lbl);
        self.asm.bind_label(exit_lbl);
        Ok((head_lbl, exit_lbl))
    }

    fn emit_simd_for_loop(
        &mut self,
        plan: SimdLoopPlan,
        count_slot: usize,
        iter_slot: usize,
        body: &StoreWorldStmt,
    ) -> Result<(), CallError> {
        match plan {
            SimdLoopPlan::Xor32 {
                dst_slot,
                src1_slot,
                src2_slot,
                iter_slot: it,
                chunks,
            } => {
                let no_ov1 = provably_no_forward_overlap(
                    dst_slot,
                    0,
                    src1_slot,
                    (chunks as i64) * 32,
                    &self.plan.origins,
                );
                let no_ov2 = provably_no_forward_overlap(
                    dst_slot,
                    0,
                    src2_slot,
                    (chunks as i64) * 32,
                    &self.plan.origins,
                );
                let need_guard = !no_ov1 || !no_ov2;
                let fallback_lbl = self.asm.new_label();
                let done_lbl = self.asm.new_label();

                let simd_start_lbl = self.asm.new_label();
                let simd_end_lbl = self.asm.new_label();
                self.simd_sites.push(SuperoptSimdSite {
                    kind: SuperoptSimdKind::Xor32Bytes,
                    byte_offset: 0,
                    byte_len: 0,
                    vector_chunks: chunks,
                    scalar_iters_replaced: chunks * 32,
                    runtime_alias_guarded: need_guard,
                });
                self.simd_label_ranges.push((simd_start_lbl, simd_end_lbl));
                self.asm.bind_label(simd_start_lbl);

                let dst_r = self.materialize_in_reg(dst_slot, Gpr::Rdx)?;
                let s1_r = self.materialize_in_reg(src1_slot, Gpr::Rcx)?;
                // If s2 needs scratch, guard/load carefully.
                if need_guard {
                    if !no_ov1 {
                        self.emit_forward_overlap_guard(dst_r, 0, s1_r, fallback_lbl);
                    }
                    if !no_ov2 {
                        let s2_check = if let SlotLoc::Reg(r) = self.loc(src2_slot)? {
                            r
                        } else {
                            self.load_slot_into(src2_slot, Gpr::Rax)?;
                            Gpr::Rax
                        };
                        if s2_check == Gpr::Rax {
                            // Need to compare dst_r - rax without clobbering rax first:
                            // `sub rax, dst_r; neg rax` -> dst_r - s2
                            emit_alu_rr(&mut self.asm, AluOp::Sub, Gpr::Rax, dst_r);
                            self.asm.push(SuperoptTypedInst::Neg64(Gpr::Rax));
                            emit_alu_ri(&mut self.asm, AluOp::Sub, Gpr::Rax, 1);
                            emit_cmp_ri(&mut self.asm, Gpr::Rax, 31);
                            self.asm.jcc(CondCode::Ult, fallback_lbl);
                        } else {
                            self.emit_forward_overlap_guard(dst_r, 0, s2_check, fallback_lbl);
                        }
                    }
                }

                let s2_r = self.materialize_in_reg(src2_slot, Gpr::Rax)?;
                for c in 0..chunks {
                    let disp = (c * 32) as i32;
                    emit_vmovdqu_load(&mut self.asm, Ymm::Ymm0, s1_r, disp, &mut self.stats);
                    emit_vmovdqu_load(&mut self.asm, Ymm::Ymm1, s2_r, disp, &mut self.stats);
                    emit_vpxor(
                        &mut self.asm,
                        Ymm::Ymm0,
                        Ymm::Ymm0,
                        Ymm::Ymm1,
                        &mut self.stats,
                    );
                    emit_vmovdqu_store(&mut self.asm, dst_r, disp, Ymm::Ymm0, &mut self.stats);
                }
                emit_vzeroupper(&mut self.asm, &mut self.stats);
                // Preserve exact final iter_slot value (`count = 32 * chunks`)!
                match self.loc(it)? {
                    SlotLoc::Reg(ir) => {
                        emit_mov_imm(&mut self.asm, ir, (chunks * 32) as u64, &mut self.stats);
                    }
                    SlotLoc::Stack(off) => {
                        emit_mov_imm(
                            &mut self.asm,
                            Gpr::Rax,
                            (chunks * 32) as u64,
                            &mut self.stats,
                        );
                        emit_store_stack(&mut self.asm, off, Gpr::Rax)?;
                    }
                    _ => {}
                }
                self.asm.bind_label(simd_end_lbl);
                self.stats.avx2_xor32_loops += 1;

                if need_guard {
                    self.asm.jmp(done_lbl);
                    self.asm.bind_label(fallback_lbl);
                    self.emit_scalar_for_loop(count_slot, iter_slot, body)?;
                    self.asm.bind_label(done_lbl);
                }
                Ok(())
            }

            SimdLoopPlan::Add32x8 {
                dst_slot,
                src1_slot,
                src2_slot,
                iter_slot: it,
                chunks,
                mirror_cond_slot,
                mirror_dst_slot,
            } => {
                let span = (chunks as i64) * 32;
                let no_ov1 =
                    provably_no_forward_overlap(dst_slot, 0, src1_slot, span, &self.plan.origins);
                let no_ov2 =
                    provably_no_forward_overlap(dst_slot, 0, src2_slot, span, &self.plan.origins);
                let no_ov_m = match mirror_dst_slot {
                    None => true,
                    Some(md) => {
                        provably_no_forward_overlap(md, 0, src1_slot, span, &self.plan.origins)
                            && provably_no_forward_overlap(md, 0, src2_slot, span, &self.plan.origins)
                            && provably_no_forward_overlap(md, 0, dst_slot, span, &self.plan.origins)
                    }
                };
                let need_guard = !no_ov1 || !no_ov2 || !no_ov_m;
                let fallback_lbl = self.asm.new_label();
                let done_lbl = self.asm.new_label();

                let simd_start_lbl = self.asm.new_label();
                let simd_end_lbl = self.asm.new_label();
                self.simd_sites.push(SuperoptSimdSite {
                    kind: if mirror_cond_slot.is_some() {
                        SuperoptSimdKind::Add32x8WithCondMirror
                    } else {
                        SuperoptSimdKind::Add32x8Lanes
                    },
                    byte_offset: 0,
                    byte_len: 0,
                    vector_chunks: chunks,
                    scalar_iters_replaced: chunks * 8,
                    runtime_alias_guarded: need_guard,
                });
                self.simd_label_ranges.push((simd_start_lbl, simd_end_lbl));
                self.asm.bind_label(simd_start_lbl);

                let dst_r = self.materialize_in_reg(dst_slot, Gpr::Rdx)?;
                let s1_r = self.materialize_in_reg(src1_slot, Gpr::Rcx)?;
                if need_guard {
                    if !no_ov1 {
                        self.emit_forward_overlap_guard(dst_r, 0, s1_r, fallback_lbl);
                    }
                    if !no_ov2 {
                        let s2_r = self.materialize_in_reg(src2_slot, Gpr::Rax)?;
                        if s2_r == Gpr::Rax {
                            emit_alu_rr(&mut self.asm, AluOp::Sub, Gpr::Rax, dst_r);
                            self.asm.push(SuperoptTypedInst::Neg64(Gpr::Rax));
                            emit_alu_ri(&mut self.asm, AluOp::Sub, Gpr::Rax, 1);
                            emit_cmp_ri(&mut self.asm, Gpr::Rax, 31);
                            self.asm.jcc(CondCode::Ult, fallback_lbl);
                        } else {
                            self.emit_forward_overlap_guard(dst_r, 0, s2_r, fallback_lbl);
                        }
                    }
                    if let Some(md) = mirror_dst_slot {
                        if !no_ov_m {
                            let md_r = self.materialize_in_reg(md, Gpr::Rax)?;
                            if md_r == Gpr::Rax {
                                // Conservative: if mirror dst is spilled, guard against s1_r.
                                self.asm.jmp(fallback_lbl);
                            } else {
                                self.emit_forward_overlap_guard(md_r, 0, s1_r, fallback_lbl);
                                let s2_c = self.materialize_in_reg(src2_slot, Gpr::Rax)?;
                                if s2_c != Gpr::Rax {
                                    self.emit_forward_overlap_guard(md_r, 0, s2_c, fallback_lbl);
                                } else {
                                    // Spilled src2 is materialized in Rax; emit forward-overlap
                                    // guard for `1 <= md_r - src2 < 32` without clobbering md_r:
                                    //   sub rax, md_r   -> rax = src2 - md_r
                                    //   neg rax         -> rax = md_r - src2
                                    //   sub rax, 1      -> rax = (md_r - src2) - 1
                                    //   cmp rax, 31
                                    //   jb fallback_lbl
                                    emit_alu_rr(&mut self.asm, AluOp::Sub, Gpr::Rax, md_r);
                                    self.asm.push(SuperoptTypedInst::Neg64(Gpr::Rax));
                                    emit_alu_ri(&mut self.asm, AluOp::Sub, Gpr::Rax, 1);
                                    emit_cmp_ri(&mut self.asm, Gpr::Rax, 31);
                                    self.asm.jcc(CondCode::Ult, fallback_lbl);
                                }
                                self.emit_forward_overlap_guard(md_r, 0, dst_r, fallback_lbl);
                            }
                        }
                    }
                }

                let s2_r = self.materialize_in_reg(src2_slot, Gpr::Rax)?;
                if let (Some(cond_slot), Some(md_slot)) = (mirror_cond_slot, mirror_dst_slot) {
                    let skip_mirror_lbl = self.asm.new_label();
                    let after_chunks_lbl = self.asm.new_label();
                    // Check mirror condition once outside the chunks!
                    match self.loc(cond_slot)? {
                        SlotLoc::Reg(cr) => emit_test_rr(&mut self.asm, cr),
                        SlotLoc::Stack(off) => {
                            // Preserve s2_r if it was in Rax by reloading after branch if needed
                            emit_load_stack(&mut self.asm, Gpr::Rax, off)?;
                            emit_test_rr(&mut self.asm, Gpr::Rax);
                        }
                        SlotLoc::Const(0) => {
                            self.asm.jmp(skip_mirror_lbl);
                        }
                        _ => {}
                    }
                    if !matches!(self.loc(cond_slot)?, SlotLoc::Const(_)) {
                        self.asm.jcc(CondCode::Eq, skip_mirror_lbl); // je skip_mirror
                    }
                    // Mirror-enabled path: write both dst and mirror_dst
                    let s2_r1 = self.materialize_in_reg(src2_slot, Gpr::Rax)?;
                    let md_in_reg = match self.loc(md_slot)? {
                        SlotLoc::Reg(r) => Some(r),
                        _ => None,
                    };
                    for c in 0..chunks {
                        let disp = (c * 32) as i32;
                        emit_vmovdqu_load(&mut self.asm, Ymm::Ymm0, s1_r, disp, &mut self.stats);
                        emit_vmovdqu_load(&mut self.asm, Ymm::Ymm1, s2_r1, disp, &mut self.stats);
                        emit_vpaddd(
                            &mut self.asm,
                            Ymm::Ymm0,
                            Ymm::Ymm0,
                            Ymm::Ymm1,
                            &mut self.stats,
                        );
                        emit_vmovdqu_store(&mut self.asm, dst_r, disp, Ymm::Ymm0, &mut self.stats);
                        let md_r = match md_in_reg {
                            Some(r) => r,
                            None => self.materialize_in_reg(md_slot, Gpr::Rax)?,
                        };
                        emit_vmovdqu_store(&mut self.asm, md_r, disp, Ymm::Ymm0, &mut self.stats);
                        if md_in_reg.is_none() && s2_r1 == Gpr::Rax {
                            let _ = self.materialize_in_reg(src2_slot, Gpr::Rax)?;
                        }
                    }
                    self.asm.jmp(after_chunks_lbl);

                    // Non-mirror path: write only dst
                    self.asm.bind_label(skip_mirror_lbl);
                    let s2_r2 = self.materialize_in_reg(src2_slot, Gpr::Rax)?;
                    for c in 0..chunks {
                        let disp = (c * 32) as i32;
                        emit_vmovdqu_load(&mut self.asm, Ymm::Ymm0, s1_r, disp, &mut self.stats);
                        emit_vmovdqu_load(&mut self.asm, Ymm::Ymm1, s2_r2, disp, &mut self.stats);
                        emit_vpaddd(
                            &mut self.asm,
                            Ymm::Ymm0,
                            Ymm::Ymm0,
                            Ymm::Ymm1,
                            &mut self.stats,
                        );
                        emit_vmovdqu_store(&mut self.asm, dst_r, disp, Ymm::Ymm0, &mut self.stats);
                    }
                    self.asm.bind_label(after_chunks_lbl);
                } else {
                    for c in 0..chunks {
                        let disp = (c * 32) as i32;
                        emit_vmovdqu_load(&mut self.asm, Ymm::Ymm0, s1_r, disp, &mut self.stats);
                        emit_vmovdqu_load(&mut self.asm, Ymm::Ymm1, s2_r, disp, &mut self.stats);
                        emit_vpaddd(
                            &mut self.asm,
                            Ymm::Ymm0,
                            Ymm::Ymm0,
                            Ymm::Ymm1,
                            &mut self.stats,
                        );
                        emit_vmovdqu_store(&mut self.asm, dst_r, disp, Ymm::Ymm0, &mut self.stats);
                    }
                }
                emit_vzeroupper(&mut self.asm, &mut self.stats);
                match self.loc(it)? {
                    SlotLoc::Reg(ir) => {
                        emit_mov_imm(&mut self.asm, ir, (chunks * 8) as u64, &mut self.stats);
                    }
                    SlotLoc::Stack(off) => {
                        emit_mov_imm(
                            &mut self.asm,
                            Gpr::Rax,
                            (chunks * 8) as u64,
                            &mut self.stats,
                        );
                        emit_store_stack(&mut self.asm, off, Gpr::Rax)?;
                    }
                    _ => {}
                }
                self.asm.bind_label(simd_end_lbl);
                self.stats.avx2_add32_8x_loops += 1;

                if need_guard {
                    self.asm.jmp(done_lbl);
                    self.asm.bind_label(fallback_lbl);
                    self.emit_scalar_for_loop(count_slot, iter_slot, body)?;
                    self.asm.bind_label(done_lbl);
                }
                Ok(())
            }

            SimdLoopPlan::Copy32 {
                dst_slot,
                dst_disp,
                src_slot,
                iter_slot: it,
                chunks,
            } => {
                let span = (chunks as i64) * 32;
                let no_ov = provably_no_forward_overlap(
                    dst_slot,
                    i64::from(dst_disp),
                    src_slot,
                    span,
                    &self.plan.origins,
                );
                let need_guard = !no_ov;
                let fallback_lbl = self.asm.new_label();
                let done_lbl = self.asm.new_label();

                let simd_start_lbl = self.asm.new_label();
                let simd_end_lbl = self.asm.new_label();
                self.simd_sites.push(SuperoptSimdSite {
                    kind: SuperoptSimdKind::Copy32Bytes,
                    byte_offset: 0,
                    byte_len: 0,
                    vector_chunks: chunks,
                    scalar_iters_replaced: chunks * 8,
                    runtime_alias_guarded: need_guard,
                });
                self.simd_label_ranges.push((simd_start_lbl, simd_end_lbl));
                self.asm.bind_label(simd_start_lbl);

                let dst_r = self.materialize_in_reg(dst_slot, Gpr::Rdx)?;
                let src_r = self.materialize_in_reg(src_slot, Gpr::Rcx)?;
                if need_guard {
                    self.emit_forward_overlap_guard(dst_r, dst_disp, src_r, fallback_lbl);
                }
                for c in 0..chunks {
                    let s_disp = c
                        .checked_mul(32)
                        .and_then(|v| i32::try_from(v).ok())
                        .ok_or_else(|| {
                            CallError::new(
                                "E_SUPEROPT_DISP_OVERFLOW",
                                "Copy32 source displacement exceeds i32",
                            )
                        })?;
                    let d_disp = dst_disp.checked_add(s_disp).ok_or_else(|| {
                        CallError::new(
                            "E_SUPEROPT_DISP_OVERFLOW",
                            "Copy32 destination displacement overflows i32",
                        )
                    })?;
                    emit_vmovdqu_load(&mut self.asm, Ymm::Ymm0, src_r, s_disp, &mut self.stats);
                    emit_vmovdqu_store(&mut self.asm, dst_r, d_disp, Ymm::Ymm0, &mut self.stats);
                }
                emit_vzeroupper(&mut self.asm, &mut self.stats);
                match self.loc(it)? {
                    SlotLoc::Reg(ir) => {
                        emit_mov_imm(&mut self.asm, ir, (chunks * 8) as u64, &mut self.stats);
                    }
                    SlotLoc::Stack(off) => {
                        emit_mov_imm(
                            &mut self.asm,
                            Gpr::Rax,
                            (chunks * 8) as u64,
                            &mut self.stats,
                        );
                        emit_store_stack(&mut self.asm, off, Gpr::Rax)?;
                    }
                    _ => {}
                }
                self.asm.bind_label(simd_end_lbl);
                self.stats.avx2_copy32_loops += 1;

                if need_guard {
                    self.asm.jmp(done_lbl);
                    self.asm.bind_label(fallback_lbl);
                    self.emit_scalar_for_loop(count_slot, iter_slot, body)?;
                    self.asm.bind_label(done_lbl);
                }
                Ok(())
            }
        }
    }

    fn emit_peephole(&mut self, kind: FusedPeephole) -> Result<(), CallError> {
        let is_non_mat = |loc: SlotLoc| {
            matches!(
                loc,
                SlotLoc::Dead
                    | SlotLoc::Const(_)
                    | SlotLoc::FusedCond
                    | SlotLoc::FusedTemp
                    | SlotLoc::FoldedAddr { .. }
            )
        };
        match kind {
            FusedPeephole::Rol64Imm {
                src_x,
                shamt,
                dst,
                ..
            } => {
                let dst_loc = self.loc(dst)?;
                if is_non_mat(dst_loc) {
                    return Ok(());
                }
                let target = match dst_loc {
                    SlotLoc::Reg(dr) => dr,
                    _ => Gpr::Rax,
                };
                self.load_slot_into(src_x, target)?;
                emit_rol64_imm(&mut self.asm, target, shamt);
                self.stats.rol64_fusions += 1;
                self.store_reg_to_slot(dst, target)
            }

            FusedPeephole::Rol64Var {
                src_x,
                rot_slot,
                dst,
                ..
            } => {
                let dst_loc = self.loc(dst)?;
                if is_non_mat(dst_loc) {
                    return Ok(());
                }
                let target = match dst_loc {
                    SlotLoc::Reg(dr) => dr,
                    _ => Gpr::Rax,
                };
                self.load_slot_into(rot_slot, Gpr::Rcx)?;
                self.load_slot_into(src_x, target)?;
                emit_rol64_cl(&mut self.asm, target);
                self.stats.rol64_fusions += 1;
                self.store_reg_to_slot(dst, target)
            }

            FusedPeephole::Rol32Imm {
                src_x,
                shamt,
                dst,
                ..
            } => {
                let dst_loc = self.loc(dst)?;
                if is_non_mat(dst_loc) {
                    return Ok(());
                }
                let target = match dst_loc {
                    SlotLoc::Reg(dr) => dr,
                    _ => Gpr::Rax,
                };
                self.load_slot_into(src_x, target)?;
                emit_rol32_imm(&mut self.asm, target, shamt);
                self.stats.rol32_fusions += 1;
                self.store_reg_to_slot(dst, target)
            }

            FusedPeephole::XorRol32Imm {
                lhs,
                rhs,
                shamt,
                dst,
                ..
            } => {
                let dst_loc = self.loc(dst)?;
                if is_non_mat(dst_loc) {
                    return Ok(());
                }
                let lhs_loc = self.loc(lhs)?;
                let rhs_loc = self.loc(rhs)?;
                // Compute `target = (lhs ^ rhs) mod 2^32`, alias-safe when `dst` is in a reg.
                let target = match dst_loc {
                    SlotLoc::Reg(dr) => {
                        if rhs_loc == SlotLoc::Reg(dr) {
                            let lr = self.materialize_in_reg(lhs, Gpr::Rax)?;
                            emit_alu32_rr(&mut self.asm, AluOp::Bxor, dr, lr);
                        } else if lhs_loc == SlotLoc::Reg(dr) {
                            if let SlotLoc::Const(c) = rhs_loc {
                                emit_alu32_ri(&mut self.asm, AluOp::Bxor, dr, (c as u32) as i32);
                            } else {
                                let rr = self.materialize_in_reg(rhs, Gpr::Rcx)?;
                                emit_alu32_rr(&mut self.asm, AluOp::Bxor, dr, rr);
                            }
                        } else {
                            self.load_slot_into(lhs, dr)?;
                            if let SlotLoc::Const(c) = rhs_loc {
                                emit_alu32_ri(&mut self.asm, AluOp::Bxor, dr, (c as u32) as i32);
                            } else {
                                let rr = self.materialize_in_reg(rhs, Gpr::Rcx)?;
                                emit_alu32_rr(&mut self.asm, AluOp::Bxor, dr, rr);
                            }
                        }
                        dr
                    }
                    _ => {
                        self.load_slot_into(lhs, Gpr::Rax)?;
                        if let SlotLoc::Const(c) = rhs_loc {
                            emit_alu32_ri(&mut self.asm, AluOp::Bxor, Gpr::Rax, (c as u32) as i32);
                        } else {
                            let rr = self.materialize_in_reg(rhs, Gpr::Rcx)?;
                            emit_alu32_rr(&mut self.asm, AluOp::Bxor, Gpr::Rax, rr);
                        }
                        Gpr::Rax
                    }
                };
                emit_rol32_imm(&mut self.asm, target, shamt);
                self.stats.rol32_fusions += 1;
                self.store_reg_to_slot(dst, target)
            }

            FusedPeephole::Add32Wrap { lhs, rhs, dst, .. } => {
                let dst_loc = self.loc(dst)?;
                if is_non_mat(dst_loc) {
                    return Ok(());
                }
                let lhs_loc = self.loc(lhs)?;
                let rhs_loc = self.loc(rhs)?;
                self.stats.alu32_wrap_folded += 1;

                let target = match dst_loc {
                    SlotLoc::Reg(dr) => dr,
                    _ => Gpr::Rax,
                };
                if let SlotLoc::Const(c) = rhs_loc {
                    let imm32 = (c as u32) as i32;
                    self.load_slot_into(lhs, target)?;
                    if imm32 == 0 {
                        emit_mov32_zext_rr(&mut self.asm, target, target);
                    } else {
                        emit_alu32_ri(&mut self.asm, AluOp::Add, target, imm32);
                        self.stats.imm_alu_folded += 1;
                    }
                    return self.store_reg_to_slot(dst, target);
                }
                if let SlotLoc::Const(c) = lhs_loc {
                    let imm32 = (c as u32) as i32;
                    self.load_slot_into(rhs, target)?;
                    if imm32 == 0 {
                        emit_mov32_zext_rr(&mut self.asm, target, target);
                    } else {
                        emit_alu32_ri(&mut self.asm, AluOp::Add, target, imm32);
                        self.stats.imm_alu_folded += 1;
                    }
                    return self.store_reg_to_slot(dst, target);
                }

                if let SlotLoc::Reg(dr) = dst_loc {
                    if let SlotLoc::Reg(rr) = rhs_loc {
                        if dr != rr {
                            self.load_slot_into(lhs, dr)?;
                            emit_alu32_rr(&mut self.asm, AluOp::Add, dr, rr);
                            return Ok(());
                        } else {
                            let lr = self.materialize_in_reg(lhs, Gpr::Rax)?;
                            emit_alu32_rr(&mut self.asm, AluOp::Add, dr, lr);
                            return Ok(());
                        }
                    }
                    if lhs_loc == SlotLoc::Reg(dr) {
                        let rr = self.materialize_in_reg(rhs, Gpr::Rcx)?;
                        emit_alu32_rr(&mut self.asm, AluOp::Add, dr, rr);
                        return Ok(());
                    }
                }
                self.load_slot_into(lhs, target)?;
                let rr = self.materialize_in_reg(rhs, Gpr::Rcx)?;
                emit_alu32_rr(&mut self.asm, AluOp::Add, target, rr);
                self.store_reg_to_slot(dst, target)
            }

            FusedPeephole::Add32Wrap3 { a, b, c, dst, .. } => {
                let dst_loc = self.loc(dst)?;
                if is_non_mat(dst_loc) {
                    return Ok(());
                }
                self.stats.alu32_wrap_folded += 1;
                let a_loc = self.loc(a)?;
                let b_loc = self.loc(b)?;
                let c_loc = self.loc(c)?;

                // Choose order so if any single operand already lives in `dr`, it goes first.
                let (target, s0, s1, s2) = if let SlotLoc::Reg(dr) = dst_loc {
                    let count_dr = usize::from(a_loc == SlotLoc::Reg(dr))
                        + usize::from(b_loc == SlotLoc::Reg(dr))
                        + usize::from(c_loc == SlotLoc::Reg(dr));
                    if count_dr == 0 {
                        (dr, a, b, c)
                    } else if count_dr == 1 {
                        if a_loc == SlotLoc::Reg(dr) {
                            (dr, a, b, c)
                        } else if b_loc == SlotLoc::Reg(dr) {
                            (dr, b, a, c)
                        } else {
                            (dr, c, a, b)
                        }
                    } else {
                        // Multiple operands alias `dr`; compute safely in `Gpr::Rax`.
                        (Gpr::Rax, a, b, c)
                    }
                } else {
                    (Gpr::Rax, a, b, c)
                };

                self.load_slot_into(s0, target)?;
                for op_slot in [s1, s2] {
                    match self.loc(op_slot)? {
                        SlotLoc::Const(val) => {
                            let imm32 = (val as u32) as i32;
                            if imm32 == 0 {
                                emit_mov32_zext_rr(&mut self.asm, target, target);
                            } else {
                                emit_alu32_ri(&mut self.asm, AluOp::Add, target, imm32);
                                self.stats.imm_alu_folded += 1;
                            }
                        }
                        _ => {
                            let sr = self.materialize_in_reg(op_slot, Gpr::Rcx)?;
                            emit_alu32_rr(&mut self.asm, AluOp::Add, target, sr);
                        }
                    }
                }
                self.store_reg_to_slot(dst, target)
            }

            FusedPeephole::Sub32Wrap { lhs, rhs, dst, .. } => {
                let dst_loc = self.loc(dst)?;
                if is_non_mat(dst_loc) {
                    return Ok(());
                }
                let lhs_loc = self.loc(lhs)?;
                let rhs_loc = self.loc(rhs)?;
                self.stats.alu32_wrap_folded += 1;
                let target = match dst_loc {
                    SlotLoc::Reg(dr) if rhs_loc != SlotLoc::Reg(dr) || lhs_loc == SlotLoc::Reg(dr) => {
                        dr
                    }
                    _ => Gpr::Rax,
                };
                self.load_slot_into(lhs, target)?;
                if let SlotLoc::Const(c) = rhs_loc {
                    let imm32 = (c as u32) as i32;
                    if imm32 == 0 {
                        emit_mov32_zext_rr(&mut self.asm, target, target);
                    } else {
                        emit_alu32_ri(&mut self.asm, AluOp::Sub, target, imm32);
                        self.stats.imm_alu_folded += 1;
                    }
                } else {
                    let rr = self.materialize_in_reg(rhs, Gpr::Rcx)?;
                    emit_alu32_rr(&mut self.asm, AluOp::Sub, target, rr);
                }
                self.store_reg_to_slot(dst, target)
            }

            FusedPeephole::Mul32ImmWrap {
                src_x,
                imm32,
                dst,
                ..
            } => {
                let dst_loc = self.loc(dst)?;
                if is_non_mat(dst_loc) {
                    return Ok(());
                }
                let target = match dst_loc {
                    SlotLoc::Reg(dr) => dr,
                    _ => Gpr::Rax,
                };
                let sr = self.materialize_in_reg(src_x, Gpr::Rax)?;
                emit_imul32_rri(&mut self.asm, target, sr, imm32);
                self.stats.imm_mul_folded += 1;
                self.stats.alu32_wrap_folded += 1;
                self.store_reg_to_slot(dst, target)
            }

            FusedPeephole::AddAddImmLea {
                a, b, disp, dst, ..
            } => {
                let dst_loc = self.loc(dst)?;
                if is_non_mat(dst_loc) {
                    return Ok(());
                }
                let target = match dst_loc {
                    SlotLoc::Reg(dr) => dr,
                    _ => Gpr::Rax,
                };
                let ar = self.materialize_in_reg(a, Gpr::Rax)?;
                let br = self.materialize_in_reg(b, Gpr::Rcx)?;
                emit_lea(&mut self.asm, target, ar, Some(br), disp);
                self.stats.lea_folded += 1;
                self.stats.imm_alu_folded += 1;
                self.store_reg_to_slot(dst, target)
            }

            FusedPeephole::Shl1AddSelf { src_x, dst, .. } => {
                let dst_loc = self.loc(dst)?;
                if is_non_mat(dst_loc) {
                    return Ok(());
                }
                let target = match dst_loc {
                    SlotLoc::Reg(dr) => dr,
                    _ => Gpr::Rax,
                };
                let sr = self.materialize_in_reg(src_x, Gpr::Rax)?;
                emit_imul_rri(&mut self.asm, target, sr, 3);
                self.stats.imm_mul_folded += 1;
                self.store_reg_to_slot(dst, target)
            }

            FusedPeephole::ParallelCopyPerm { moves, .. } => {
                let mut pending: Vec<(SlotLoc, SlotLoc)> = Vec::with_capacity(moves.len());
                for (dst, src) in moves {
                    let dl = self.loc(dst)?;
                    if is_non_mat(dl) {
                        continue;
                    }
                    let sl = self.loc(src)?;
                    if dl != sl {
                        pending.push((dl, sl));
                    }
                }
                if pending.is_empty() {
                    return Ok(());
                }
                self.stats.parallel_copy_blocks += 1;

                // Cycle-safe parallel copy over physical locations (`Reg` / `Stack` / `Const`),
                // using `Gpr::Rdx` (disjoint from `SUPEROPT_POOL`) as cycle-breaker and `Gpr::Rax`
                // as stack-to-stack transfer scratch.
                while !pending.is_empty() {
                    if let Some(pos) = pending
                        .iter()
                        .position(|&(dl, _)| !pending.iter().any(|&(_, sl)| sl == dl))
                    {
                        let (dl, sl) = pending.remove(pos);
                        self.emit_loc_move(dl, sl)?;
                    } else {
                        let (d0, s0) = pending.remove(0);
                        self.emit_loc_move(SlotLoc::Reg(Gpr::Rdx), s0)?;
                        for entry in &mut pending {
                            if entry.1 == s0 {
                                entry.1 = SlotLoc::Reg(Gpr::Rdx);
                            }
                        }
                        pending.push((d0, SlotLoc::Reg(Gpr::Rdx)));
                    }
                }
                Ok(())
            }
        }
    }

    fn emit_loc_move(&mut self, dst: SlotLoc, src: SlotLoc) -> Result<(), CallError> {
        if dst == src {
            return Ok(());
        }
        match (dst, src) {
            (SlotLoc::Reg(dr), SlotLoc::Reg(sr)) => {
                emit_mov_rr(&mut self.asm, dr, sr);
                Ok(())
            }
            (SlotLoc::Reg(dr), SlotLoc::Stack(off)) => emit_load_stack(&mut self.asm, dr, off),
            (SlotLoc::Reg(dr), SlotLoc::Const(c)) => {
                emit_mov_imm(&mut self.asm, dr, c, &mut self.stats);
                Ok(())
            }
            (SlotLoc::Stack(off), SlotLoc::Reg(sr)) => emit_store_stack(&mut self.asm, off, sr),
            (SlotLoc::Stack(d_off), SlotLoc::Stack(s_off)) => {
                emit_load_stack(&mut self.asm, Gpr::Rax, s_off)?;
                emit_store_stack(&mut self.asm, d_off, Gpr::Rax)
            }
            (SlotLoc::Stack(d_off), SlotLoc::Const(c)) => {
                emit_mov_imm(&mut self.asm, Gpr::Rax, c, &mut self.stats);
                emit_store_stack(&mut self.asm, d_off, Gpr::Rax)
            }
            _ => Ok(()),
        }
    }

    fn emit_stmt(&mut self, stmt: &StoreWorldStmt) -> Result<(), CallError> {
        let mut seq = Vec::new();
        flatten_pairs(stmt, &mut seq);
        let pctx = PeepholeCtx {
            consts: &self.plan.consts,
            known_u32: &self.plan.known_u32,
            eligible_temps: &self.plan.fused_temps,
        };
        let mut sub64_defs = BTreeMap::new();
        let mut i = 0usize;
        while i < seq.len() {
            if let Some(pm) = match_peephole_at(&seq, i, &sub64_defs, &pctx) {
                for &(t, _, _) in pm.temp_usages() {
                    sub64_defs.remove(&t);
                }
                let consumed = pm.kind.consumed();
                self.emit_peephole(pm.kind)?;
                for s in &seq[i..(i + consumed)] {
                    update_sub64_defs_for_stmt(
                        s,
                        &mut sub64_defs,
                        &self.plan.consts,
                        &self.plan.fused_temps,
                    );
                }
                i += consumed;
                continue;
            }
            // 4-stmt fused short-circuit:
            //   d1 = cmp1(l1, r1); d2 = cmp2(l2, r2); comb = (or|and)(d1, d2); (break_if|ifnz)(comb)
            if i + 3 < seq.len() {
                if let (
                    StoreWorldStmt::BinOp {
                        op: op1,
                        dst: d1,
                        lhs: l1,
                        rhs: r1,
                    },
                    StoreWorldStmt::BinOp {
                        op: op2,
                        dst: d2,
                        lhs: l2,
                        rhs: r2,
                    },
                    StoreWorldStmt::BinOp {
                        op: comb_op,
                        dst: comb,
                        lhs: cl,
                        rhs: cr,
                    },
                    tail_stmt,
                ) = (seq[i], seq[i + 1], seq[i + 2], seq[i + 3])
                {
                    let uses_d1_d2 = (*cl == *d1 && *cr == *d2) || (*cl == *d2 && *cr == *d1);
                    if is_cmp_op(*op1)
                        && is_cmp_op(*op2)
                        && uses_d1_d2
                        && self.loc(*d1)? == SlotLoc::FusedCond
                        && self.loc(*d2)? == SlotLoc::FusedCond
                        && self.loc(*comb)? == SlotLoc::FusedCond
                    {
                        match (comb_op, tail_stmt) {
                            (ScalarBinOp::Bor, StoreWorldStmt::BreakIf { cond_slot })
                                if *cond_slot == *comb =>
                            {
                                let exit = self.loop_exit.ok_or_else(|| {
                                    CallError::new(
                                        "E_SW_BREAK_OUTSIDE_LOOP",
                                        "break_if emitted outside any enclosing `for` loop",
                                    )
                                })?;
                                let sw1 = self.emit_cmp_slots_maybe_swap(*l1, *r1)?;
                                self.asm.jcc(cmp_jcc_swapped(*op1, sw1, true), exit);
                                let sw2 = self.emit_cmp_slots_maybe_swap(*l2, *r2)?;
                                self.asm.jcc(cmp_jcc_swapped(*op2, sw2, true), exit);
                                self.stats.break_cmp_fused += 1;
                                for s in &seq[i..(i + 4)] {
                                    update_sub64_defs_for_stmt(
                                        s,
                                        &mut sub64_defs,
                                        &self.plan.consts,
                                        &self.plan.fused_temps,
                                    );
                                }
                                i += 4;
                                continue;
                            }
                            (
                                ScalarBinOp::Band,
                                StoreWorldStmt::IfNz {
                                    cond,
                                    then_body,
                                    else_body,
                                },
                            ) if *cond == *comb => {
                                let then_empty = self.is_effectively_nop(then_body);
                                let else_empty = self.is_effectively_nop(else_body);
                                if !(then_empty && else_empty) {
                                    let sw1 = self.emit_cmp_slots_maybe_swap(*l1, *r1)?;
                                    let j1_false = cmp_jcc_swapped(*op1, sw1, false);
                                    if else_empty {
                                        let end_lbl = self.asm.new_label();
                                        self.asm.jcc(j1_false, end_lbl);
                                        let sw2 = self.emit_cmp_slots_maybe_swap(*l2, *r2)?;
                                        self.asm.jcc(cmp_jcc_swapped(*op2, sw2, false), end_lbl);
                                        self.emit_stmt(then_body)?;
                                        self.asm.bind_label(end_lbl);
                                    } else if then_empty {
                                        let else_lbl = self.asm.new_label();
                                        let end_lbl = self.asm.new_label();
                                        self.asm.jcc(j1_false, else_lbl);
                                        let sw2 = self.emit_cmp_slots_maybe_swap(*l2, *r2)?;
                                        self.asm.jcc(cmp_jcc_swapped(*op2, sw2, true), end_lbl);
                                        self.asm.bind_label(else_lbl);
                                        self.emit_stmt(else_body)?;
                                        self.asm.bind_label(end_lbl);
                                    } else {
                                        let else_lbl = self.asm.new_label();
                                        let end_lbl = self.asm.new_label();
                                        self.asm.jcc(j1_false, else_lbl);
                                        let sw2 = self.emit_cmp_slots_maybe_swap(*l2, *r2)?;
                                        self.asm.jcc(cmp_jcc_swapped(*op2, sw2, false), else_lbl);
                                        self.emit_stmt(then_body)?;
                                        self.asm.jmp(end_lbl);
                                        self.asm.bind_label(else_lbl);
                                        self.emit_stmt(else_body)?;
                                        self.asm.bind_label(end_lbl);
                                    }
                                }
                                for s in &seq[i..(i + 4)] {
                                    update_sub64_defs_for_stmt(
                                        s,
                                        &mut sub64_defs,
                                        &self.plan.consts,
                                        &self.plan.fused_temps,
                                    );
                                }
                                i += 4;
                                continue;
                            }
                            (
                                ScalarBinOp::Bor,
                                StoreWorldStmt::IfNz {
                                    cond,
                                    then_body,
                                    else_body,
                                },
                            ) if *cond == *comb => {
                                let then_empty = self.is_effectively_nop(then_body);
                                let else_empty = self.is_effectively_nop(else_body);
                                if !(then_empty && else_empty) {
                                    let sw1 = self.emit_cmp_slots_maybe_swap(*l1, *r1)?;
                                    let j1_true = cmp_jcc_swapped(*op1, sw1, true);
                                    if else_empty {
                                        let then_lbl = self.asm.new_label();
                                        let end_lbl = self.asm.new_label();
                                        self.asm.jcc(j1_true, then_lbl);
                                        let sw2 = self.emit_cmp_slots_maybe_swap(*l2, *r2)?;
                                        self.asm.jcc(cmp_jcc_swapped(*op2, sw2, false), end_lbl);
                                        self.asm.bind_label(then_lbl);
                                        self.emit_stmt(then_body)?;
                                        self.asm.bind_label(end_lbl);
                                    } else if then_empty {
                                        let end_lbl = self.asm.new_label();
                                        self.asm.jcc(j1_true, end_lbl);
                                        let sw2 = self.emit_cmp_slots_maybe_swap(*l2, *r2)?;
                                        self.asm.jcc(cmp_jcc_swapped(*op2, sw2, true), end_lbl);
                                        self.emit_stmt(else_body)?;
                                        self.asm.bind_label(end_lbl);
                                    } else {
                                        let then_lbl = self.asm.new_label();
                                        let else_lbl = self.asm.new_label();
                                        let end_lbl = self.asm.new_label();
                                        self.asm.jcc(j1_true, then_lbl);
                                        let sw2 = self.emit_cmp_slots_maybe_swap(*l2, *r2)?;
                                        self.asm.jcc(cmp_jcc_swapped(*op2, sw2, false), else_lbl);
                                        self.asm.bind_label(then_lbl);
                                        self.emit_stmt(then_body)?;
                                        self.asm.jmp(end_lbl);
                                        self.asm.bind_label(else_lbl);
                                        self.emit_stmt(else_body)?;
                                        self.asm.bind_label(end_lbl);
                                    }
                                }
                                for s in &seq[i..(i + 4)] {
                                    update_sub64_defs_for_stmt(
                                        s,
                                        &mut sub64_defs,
                                        &self.plan.consts,
                                        &self.plan.fused_temps,
                                    );
                                }
                                i += 4;
                                continue;
                            }
                            _ => {}
                        }
                    }
                }
            }
            if i + 1 < seq.len() {
                match (seq[i], seq[i + 1]) {
                    (
                        StoreWorldStmt::BinOp { op, dst, lhs, rhs },
                        StoreWorldStmt::IfNz {
                            cond,
                            then_body,
                            else_body,
                        },
                    ) if is_cmp_op(*op) && *dst == *cond && self.loc(*dst)? == SlotLoc::FusedCond => {
                        if !(self.is_effectively_nop(then_body)
                            && self.is_effectively_nop(else_body))
                        {
                            let swapped = self.emit_cmp_slots_maybe_swap(*lhs, *rhs)?;
                            self.emit_branch_bodies(
                                cmp_jcc_swapped(*op, swapped, false),
                                cmp_jcc_swapped(*op, swapped, true),
                                then_body,
                                else_body,
                            )?;
                        }
                        update_sub64_defs_for_stmt(
                            seq[i],
                            &mut sub64_defs,
                            &self.plan.consts,
                            &self.plan.fused_temps,
                        );
                        update_sub64_defs_for_stmt(
                            seq[i + 1],
                            &mut sub64_defs,
                            &self.plan.consts,
                            &self.plan.fused_temps,
                        );
                        i += 2;
                        continue;
                    }
                    (
                        StoreWorldStmt::BinOp { op, dst, lhs, rhs },
                        StoreWorldStmt::BreakIf { cond_slot },
                    ) if is_cmp_op(*op)
                        && *dst == *cond_slot
                        && self.loc(*dst)? == SlotLoc::FusedCond =>
                    {
                        let exit = self.loop_exit.ok_or_else(|| {
                            CallError::new(
                                "E_SW_BREAK_OUTSIDE_LOOP",
                                "break_if emitted outside any enclosing `for` loop",
                            )
                        })?;
                        let swapped = self.emit_cmp_slots_maybe_swap(*lhs, *rhs)?;
                        self.asm.jcc(cmp_jcc_swapped(*op, swapped, true), exit);
                        self.stats.break_cmp_fused += 1;
                        update_sub64_defs_for_stmt(
                            seq[i],
                            &mut sub64_defs,
                            &self.plan.consts,
                            &self.plan.fused_temps,
                        );
                        update_sub64_defs_for_stmt(
                            seq[i + 1],
                            &mut sub64_defs,
                            &self.plan.consts,
                            &self.plan.fused_temps,
                        );
                        i += 2;
                        continue;
                    }
                    _ => {}
                }
            }
            update_sub64_defs_for_stmt(
                seq[i],
                &mut sub64_defs,
                &self.plan.consts,
                &self.plan.fused_temps,
            );
            self.emit_single_stmt(seq[i])?;
            i += 1;
        }
        Ok(())
    }

    fn emit_single_stmt(&mut self, stmt: &StoreWorldStmt) -> Result<(), CallError> {
        match stmt {
            StoreWorldStmt::Nop | StoreWorldStmt::Pair(_, _) => Ok(()),

            StoreWorldStmt::SetConst { dst, imm } => match self.loc(*dst)? {
                SlotLoc::Const(_)
                | SlotLoc::Dead
                | SlotLoc::FusedCond
                | SlotLoc::FusedTemp
                | SlotLoc::FoldedAddr { .. } => Ok(()),
                SlotLoc::Reg(dr) => {
                    emit_mov_imm(&mut self.asm, dr, *imm, &mut self.stats);
                    Ok(())
                }
                SlotLoc::Stack(off) => {
                    emit_mov_imm(&mut self.asm, Gpr::Rax, *imm, &mut self.stats);
                    emit_store_stack(&mut self.asm, off, Gpr::Rax)
                }
            },

            StoreWorldStmt::Copy { dst, src } => {
                if dst == src {
                    return Ok(());
                }
                match self.loc(*dst)? {
                    SlotLoc::Dead
                    | SlotLoc::Const(_)
                    | SlotLoc::FusedCond
                    | SlotLoc::FusedTemp
                    | SlotLoc::FoldedAddr { .. } => Ok(()),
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

            StoreWorldStmt::Call { .. } | StoreWorldStmt::CallSW { .. } => Err(CallError::new(
                "E_SUPEROPT_NON_LEAF",
                "compile_store_world_superopt supports leaf StoreWorld programs only",
            )),

            StoreWorldStmt::IfNz {
                cond,
                then_body,
                else_body,
            } => {
                if let SlotLoc::Const(v) = self.loc(*cond)? {
                    return if v != 0 {
                        self.emit_stmt(then_body)
                    } else {
                        self.emit_stmt(else_body)
                    };
                }
                if self.is_effectively_nop(then_body) && self.is_effectively_nop(else_body) {
                    return Ok(());
                }
                match self.loc(*cond)? {
                    SlotLoc::Reg(cr) => emit_test_rr(&mut self.asm, cr),
                    SlotLoc::Stack(off) => {
                        emit_load_stack(&mut self.asm, Gpr::Rax, off)?;
                        emit_test_rr(&mut self.asm, Gpr::Rax);
                    }
                    _ => unreachable!(),
                }
                self.emit_branch_bodies(CondCode::Eq, CondCode::Ne, then_body, else_body)
            }

            StoreWorldStmt::ForLoop {
                count_slot,
                iter_slot,
                body,
            } => {
                if iter_slot == count_slot
                    || !crate::store_world_regalloc::sw_slot_not_written(*count_slot, body)
                    || !crate::store_world_regalloc::sw_slot_not_written(*iter_slot, body)
                {
                    return Err(CallError::new(
                        "E_SUPEROPT_LOOP_ALIAS",
                        format!(
                            "forLoop requires distinct unwritten count ({count_slot}) and iter ({iter_slot})"
                        ),
                    ));
                }
                let ord = self.loop_ord;
                self.loop_ord += 1;
                if let Some(simd_plan) = self.plan.simd_loops.get(&ord).copied() {
                    self.emit_simd_for_loop(simd_plan, *count_slot, *iter_slot, body)
                } else {
                    let (head, exit) = self.emit_scalar_for_loop(*count_slot, *iter_slot, body)?;
                    self.loops.push(LoopLabels {
                        ordinal: ord,
                        head,
                        exit,
                        iter_slot: *iter_slot,
                        count_slot: *count_slot,
                    });
                    Ok(())
                }
            }

            StoreWorldStmt::BreakIf { cond_slot } => {
                let exit = self.loop_exit.ok_or_else(|| {
                    CallError::new(
                        "E_SW_BREAK_OUTSIDE_LOOP",
                        "break_if emitted outside any enclosing `for` loop",
                    )
                })?;
                if let SlotLoc::Const(value) = self.loc(*cond_slot)? {
                    if value != 0 {
                        self.asm.jmp(exit);
                    }
                } else {
                    let reg = self.materialize_in_reg(*cond_slot, Gpr::Rax)?;
                    emit_test_rr(&mut self.asm, reg);
                    self.asm.jcc(CondCode::Ne, exit); // JNZ
                }
                Ok(())
            }
        }
    }
}

// ============================================================================
// Pass 4: Post-Emission Basic-Block Machine Peephole & Spill/Move Optimizer
// ============================================================================

fn spill_disp_offset(disp: SpillDisp) -> u32 {
    match disp {
        SpillDisp::Disp8(off) => u32::from(off),
        SpillDisp::Disp32(off) => off,
    }
}

fn load_spill_info(inst: SuperoptTypedInst) -> Option<(Gpr, u32)> {
    match inst {
        SuperoptTypedInst::Base(RegAllocInst::LoadSpill { dst, disp8 }) => {
            Some((dst, u32::from(disp8)))
        }
        SuperoptTypedInst::Base(RegAllocInst::LoadSpillNeg128 { dst }) => Some((dst, 128)),
        SuperoptTypedInst::Base(RegAllocInst::LoadSpill32 { dst, disp32 }) => Some((dst, disp32)),
        _ => None,
    }
}

fn store_spill_info(inst: SuperoptTypedInst) -> Option<(u32, Gpr)> {
    match inst {
        SuperoptTypedInst::Base(RegAllocInst::StoreSpill { disp8, src }) => {
            Some((u32::from(disp8), src))
        }
        SuperoptTypedInst::Base(RegAllocInst::StoreSpillNeg128 { src }) => Some((128, src)),
        SuperoptTypedInst::Base(RegAllocInst::StoreSpill32 { disp32, src }) => Some((disp32, src)),
        _ => None,
    }
}

/// Exact `(uses_mask, defs_mask, reads_flags, writes_all_flags, pure_reg_def, reads_spill_off, writes_spill_off)`
/// for a single [`SuperoptTypedInst`] (exhaustive, zero wildcards).
#[derive(Clone, Copy, Debug)]
struct InstEffect {
    uses_mask: u16,
    defs_mask: u16,
    reads_flags: bool,
    writes_all_flags: bool,
    /// True iff instruction has NO memory/stack/side effect and can be deleted when its def reg
    /// (and flags, if `writes_all_flags`) are dead.
    pure_elim_ok: bool,
    /// True iff instruction resets abstract basic-block tracking (stack-pointer / call / ret / trap).
    barrier: bool,
    read_spill: Option<u32>,
    write_spill: Option<u32>,
}

const fn rbit(g: Gpr) -> u16 {
    1u16 << g.enc()
}

fn superopt_inst_effect(inst: SuperoptTypedInst) -> InstEffect {
    let base = |uses_mask: u16,
                defs_mask: u16,
                reads_flags: bool,
                writes_all_flags: bool,
                pure_elim_ok: bool,
                barrier: bool,
                read_spill: Option<u32>,
                write_spill: Option<u32>| InstEffect {
        uses_mask,
        defs_mask,
        reads_flags,
        writes_all_flags,
        pure_elim_ok,
        barrier,
        read_spill,
        write_spill,
    };

    match inst {
        SuperoptTypedInst::Base(ri) => match ri {
            RegAllocInst::PushReg(r) => {
                base(rbit(r) | rbit(Gpr::Rsp), rbit(Gpr::Rsp), false, false, false, true, None, None)
            }
            RegAllocInst::PopReg(r) => {
                base(rbit(Gpr::Rsp), rbit(r) | rbit(Gpr::Rsp), false, false, false, true, None, None)
            }
            RegAllocInst::MovRR { dst, src } => {
                let barrier = dst == Gpr::Rsp || dst == Gpr::Rbp;
                base(rbit(src), rbit(dst), false, false, !barrier, barrier, None, None)
            }
            RegAllocInst::MovImm64 { dst, .. }
            | RegAllocInst::MovImm32Z { dst, .. }
            | RegAllocInst::MovImm32S { dst, .. } => {
                let barrier = dst == Gpr::Rsp || dst == Gpr::Rbp;
                base(0, rbit(dst), false, false, !barrier, barrier, None, None)
            }
            RegAllocInst::XorSelf32 { dst } => {
                let barrier = dst == Gpr::Rsp || dst == Gpr::Rbp;
                base(0, rbit(dst), false, true, !barrier, barrier, None, None)
            }
            RegAllocInst::AluRR { op: _, dst, src } => {
                let barrier = dst == Gpr::Rsp || dst == Gpr::Rbp;
                base(rbit(dst) | rbit(src), rbit(dst), false, true, !barrier, barrier, None, None)
            }
            RegAllocInst::AluRI8 { op: _, dst, imm8: _ }
            | RegAllocInst::AluRI32 { op: _, dst, imm32: _ } => {
                let barrier = dst == Gpr::Rsp || dst == Gpr::Rbp;
                base(rbit(dst), rbit(dst), false, true, !barrier, barrier, None, None)
            }
            RegAllocInst::ImulRR { dst, src } => {
                base(rbit(dst) | rbit(src), rbit(dst), false, false, true, false, None, None)
            }
            RegAllocInst::ShiftCl { op: _, dst } => {
                base(rbit(dst) | rbit(Gpr::Rcx), rbit(dst), false, false, true, false, None, None)
            }
            RegAllocInst::ShiftImm8 { op: _, dst, shamt: _ }
            | RegAllocInst::ShiftOne { op: _, dst } => {
                base(rbit(dst), rbit(dst), false, false, true, false, None, None)
            }
            RegAllocInst::CmpRR { lhs, rhs } => {
                base(rbit(lhs) | rbit(rhs), 0, false, true, true, false, None, None)
            }
            RegAllocInst::CmpRI8 { lhs, .. } | RegAllocInst::CmpRI32 { lhs, .. } => {
                base(rbit(lhs), 0, false, true, true, false, None, None)
            }
            RegAllocInst::TestSelf(r) => {
                base(rbit(r), 0, false, true, true, false, None, None)
            }
            RegAllocInst::IncReg(r) => {
                base(rbit(r), rbit(r), false, false, true, false, None, None)
            }
            RegAllocInst::SetccAl(_) => {
                // Partial write to AL: conservatively reads+writes Rax and reads flags.
                base(rbit(Gpr::Rax), rbit(Gpr::Rax), true, false, false, false, None, None)
            }
            RegAllocInst::MovzxAl { dst } => {
                base(rbit(Gpr::Rax), rbit(dst), false, false, true, false, None, None)
            }
            RegAllocInst::LoadSpill { dst, disp8 } => {
                base(rbit(Gpr::Rbp), rbit(dst), false, false, true, false, Some(u32::from(disp8)), None)
            }
            RegAllocInst::LoadSpillNeg128 { dst } => {
                base(rbit(Gpr::Rbp), rbit(dst), false, false, true, false, Some(128), None)
            }
            RegAllocInst::LoadSpill32 { dst, disp32 } => {
                base(rbit(Gpr::Rbp), rbit(dst), false, false, true, false, Some(disp32), None)
            }
            RegAllocInst::StoreSpill { disp8, src } => {
                base(rbit(Gpr::Rbp) | rbit(src), 0, false, false, false, false, None, Some(u32::from(disp8)))
            }
            RegAllocInst::StoreSpillNeg128 { src } => {
                base(rbit(Gpr::Rbp) | rbit(src), 0, false, false, false, false, None, Some(128))
            }
            RegAllocInst::StoreSpill32 { disp32, src } => {
                base(rbit(Gpr::Rbp) | rbit(src), 0, false, false, false, false, None, Some(disp32))
            }
            RegAllocInst::CmpSpillImm8 { disp, .. } | RegAllocInst::CmpSpillImm32 { disp, .. } => {
                base(rbit(Gpr::Rbp), 0, false, true, false, false, Some(spill_disp_offset(disp)), None)
            }
            RegAllocInst::LoadMemIdx { dst, base: b, idx }
            | RegAllocInst::LoadMemIdxSubForcedRex {
                dst, base: b, idx, ..
            }
            | RegAllocInst::LoadMemIdxSubCompact {
                dst, base: b, idx, ..
            } => base(rbit(b) | rbit(idx), rbit(dst), false, false, false, false, None, None),
            RegAllocInst::LoadMemDisp { dst, base: b, .. } => {
                base(rbit(b), rbit(dst), false, false, false, false, None, None)
            }
            RegAllocInst::StoreMemIdx { base: b, idx, src }
            | RegAllocInst::StoreMemIdxSubForcedRex {
                base: b, idx, src, ..
            }
            | RegAllocInst::StoreMemIdxSubCompact {
                base: b, idx, src, ..
            } => base(rbit(b) | rbit(idx) | rbit(src), 0, false, false, false, false, None, None),
            RegAllocInst::StoreMemDisp { base: b, src, .. } => {
                base(rbit(b) | rbit(src), 0, false, false, false, false, None, None)
            }
            RegAllocInst::Bswap16Reg(r)
            | RegAllocInst::Bswap32Reg(r)
            | RegAllocInst::Bswap64Reg(r) => {
                base(rbit(r), rbit(r), false, false, true, false, None, None)
            }
            RegAllocInst::JccRel32 { .. }
            | RegAllocInst::JccRel8 { .. }
            | RegAllocInst::JmpRel32 { .. }
            | RegAllocInst::JmpRel8 { .. }
            | RegAllocInst::CallRel32 { .. }
            | RegAllocInst::Ret
            | RegAllocInst::Int3 => base(0xFFFF, 0xFFFF, true, false, false, true, None, None),
        },
        SuperoptTypedInst::Mov32ZextRR { dst, src }
        | SuperoptTypedInst::ImulRRI8 { dst, src, .. }
        | SuperoptTypedInst::ImulRRI32 { dst, src, .. }
        | SuperoptTypedInst::Imul32RRI8 { dst, src, .. }
        | SuperoptTypedInst::Imul32RRI32 { dst, src, .. } => {
            base(rbit(src), rbit(dst), false, false, true, false, None, None)
        }
        SuperoptTypedInst::Alu32RR { op: _, dst, src } => {
            base(rbit(dst) | rbit(src), rbit(dst), false, true, true, false, None, None)
        }
        SuperoptTypedInst::Alu32RI8 { op: _, dst, .. }
        | SuperoptTypedInst::Alu32RI32 { op: _, dst, .. } => {
            base(rbit(dst), rbit(dst), false, true, true, false, None, None)
        }
        SuperoptTypedInst::Rol64One(r)
        | SuperoptTypedInst::Ror64One(r)
        | SuperoptTypedInst::Rol64Imm8 { dst: r, .. }
        | SuperoptTypedInst::Rol32One(r)
        | SuperoptTypedInst::Ror32One(r)
        | SuperoptTypedInst::Rol32Imm8 { dst: r, .. } => {
            base(rbit(r), rbit(r), false, false, true, false, None, None)
        }
        SuperoptTypedInst::Rol64Cl(r) => {
            base(rbit(r) | rbit(Gpr::Rcx), rbit(r), false, false, true, false, None, None)
        }
        SuperoptTypedInst::Neg64(r) => {
            base(rbit(r), rbit(r), false, true, true, false, None, None)
        }
        SuperoptTypedInst::LeaDisp { dst, base: b, .. } => {
            base(rbit(b), rbit(dst), false, false, true, false, None, None)
        }
        SuperoptTypedInst::LeaIdxDisp { dst, base: b, idx, .. } => {
            base(rbit(b) | rbit(idx), rbit(dst), false, false, true, false, None, None)
        }
        SuperoptTypedInst::LoadMemIdxDisp { dst, base: b, idx, .. } => {
            base(rbit(b) | rbit(idx), rbit(dst), false, false, false, false, None, None)
        }
        SuperoptTypedInst::StoreMemIdxDisp { base: b, idx, src, .. } => {
            base(rbit(b) | rbit(idx) | rbit(src), 0, false, false, false, false, None, None)
        }
        SuperoptTypedInst::VmovdquLoad { base: b, .. }
        | SuperoptTypedInst::VmovdquStore { base: b, .. } => {
            base(rbit(b), 0, false, false, false, false, None, None)
        }
        SuperoptTypedInst::VmovdquLoadIdx { base: b, idx, .. }
        | SuperoptTypedInst::VmovdquStoreIdx { base: b, idx, .. } => {
            base(rbit(b) | rbit(idx), 0, false, false, false, false, None, None)
        }
        SuperoptTypedInst::Vpaddd { .. }
        | SuperoptTypedInst::Vpxor { .. }
        | SuperoptTypedInst::Vzeroupper => {
            base(0, 0, false, false, false, false, None, None)
        }
    }
}

fn disp_kind_to_i32(d: DispKind) -> i32 {
    match d {
        DispKind::Zero => 0,
        DispKind::Disp8(v) => i32::from(v),
        DispKind::Disp32(v) => v,
    }
}

/// Forward copy-source registers into read-only source operands of `inst` when the original
/// source register still holds the exact same value number. Exposes dead `MovRR` instructions
/// for backward elimination in Sub-pass 2.
fn forward_superopt_read_operands(
    inst: SuperoptTypedInst,
    reg_vn: &[u32; 16],
    reg_copy_src: &[Option<Gpr>; 16],
) -> (SuperoptTypedInst, bool) {
    let fwd = |r: Gpr| -> (Gpr, bool) {
        if let Some(orig) = reg_copy_src[usize::from(r.enc())] {
            if orig != r
                && orig != Gpr::Rsp
                && orig != Gpr::Rbp
                && reg_vn[usize::from(orig.enc())] == reg_vn[usize::from(r.enc())]
            {
                return (orig, true);
            }
        }
        (r, false)
    };
    match inst {
        SuperoptTypedInst::Base(ri) => match ri {
            RegAllocInst::AluRR { op, dst, src } => {
                let (ns, c) = fwd(src);
                (SuperoptTypedInst::Base(RegAllocInst::AluRR { op, dst, src: ns }), c)
            }
            RegAllocInst::ImulRR { dst, src } => {
                let (ns, c) = fwd(src);
                (SuperoptTypedInst::Base(RegAllocInst::ImulRR { dst, src: ns }), c)
            }
            RegAllocInst::CmpRR { lhs, rhs } => {
                let (nl, c1) = fwd(lhs);
                let (nr, c2) = fwd(rhs);
                (
                    SuperoptTypedInst::Base(RegAllocInst::CmpRR { lhs: nl, rhs: nr }),
                    c1 || c2,
                )
            }
            RegAllocInst::CmpRI8 { lhs, imm8 } => {
                let (nl, c) = fwd(lhs);
                (SuperoptTypedInst::Base(RegAllocInst::CmpRI8 { lhs: nl, imm8 }), c)
            }
            RegAllocInst::CmpRI32 { lhs, imm32 } => {
                let (nl, c) = fwd(lhs);
                (SuperoptTypedInst::Base(RegAllocInst::CmpRI32 { lhs: nl, imm32 }), c)
            }
            RegAllocInst::TestSelf(r) => {
                let (nr, c) = fwd(r);
                (SuperoptTypedInst::Base(RegAllocInst::TestSelf(nr)), c)
            }
            RegAllocInst::StoreSpill { disp8, src } => {
                let (ns, c) = fwd(src);
                (SuperoptTypedInst::Base(RegAllocInst::StoreSpill { disp8, src: ns }), c)
            }
            RegAllocInst::StoreSpillNeg128 { src } => {
                let (ns, c) = fwd(src);
                (SuperoptTypedInst::Base(RegAllocInst::StoreSpillNeg128 { src: ns }), c)
            }
            RegAllocInst::StoreSpill32 { disp32, src } => {
                let (ns, c) = fwd(src);
                (SuperoptTypedInst::Base(RegAllocInst::StoreSpill32 { disp32, src: ns }), c)
            }
            RegAllocInst::LoadMemDisp {
                width,
                dst,
                base,
                disp,
            } => {
                let (nb, c) = fwd(base);
                let nd = if c {
                    DispKind::shortest_for_base(nb, disp_kind_to_i32(disp))
                } else {
                    disp
                };
                (
                    SuperoptTypedInst::Base(RegAllocInst::LoadMemDisp {
                        width,
                        dst,
                        base: nb,
                        disp: nd,
                    }),
                    c,
                )
            }
            RegAllocInst::StoreMemDisp {
                width,
                base,
                disp,
                src,
            } => {
                let (nb, c1) = fwd(base);
                let (ns, c2) = fwd(src);
                let nd = if c1 {
                    DispKind::shortest_for_base(nb, disp_kind_to_i32(disp))
                } else {
                    disp
                };
                (
                    SuperoptTypedInst::Base(RegAllocInst::StoreMemDisp {
                        width,
                        base: nb,
                        disp: nd,
                        src: ns,
                    }),
                    c1 || c2,
                )
            }
            _ => (inst, false),
        },
        SuperoptTypedInst::Alu32RR { op, dst, src } => {
            let (ns, c) = fwd(src);
            (SuperoptTypedInst::Alu32RR { op, dst, src: ns }, c)
        }
        SuperoptTypedInst::Mov32ZextRR { dst, src } => {
            let (ns, c) = fwd(src);
            (SuperoptTypedInst::Mov32ZextRR { dst, src: ns }, c)
        }
        SuperoptTypedInst::ImulRRI8 { dst, src, imm8 } => {
            let (ns, c) = fwd(src);
            (SuperoptTypedInst::ImulRRI8 { dst, src: ns, imm8 }, c)
        }
        SuperoptTypedInst::ImulRRI32 { dst, src, imm32 } => {
            let (ns, c) = fwd(src);
            (SuperoptTypedInst::ImulRRI32 { dst, src: ns, imm32 }, c)
        }
        SuperoptTypedInst::Imul32RRI8 { dst, src, imm8 } => {
            let (ns, c) = fwd(src);
            (SuperoptTypedInst::Imul32RRI8 { dst, src: ns, imm8 }, c)
        }
        SuperoptTypedInst::Imul32RRI32 { dst, src, imm32 } => {
            let (ns, c) = fwd(src);
            (SuperoptTypedInst::Imul32RRI32 { dst, src: ns, imm32 }, c)
        }
        SuperoptTypedInst::LeaDisp { dst, base, disp } => {
            let (nb, c) = fwd(base);
            let nd = if c {
                DispKind::shortest_for_base(nb, disp_kind_to_i32(disp))
            } else {
                disp
            };
            (SuperoptTypedInst::LeaDisp { dst, base: nb, disp: nd }, c)
        }
        SuperoptTypedInst::LeaIdxDisp {
            dst,
            base,
            idx,
            disp,
        } => {
            let (nb, c1) = fwd(base);
            let (ni, c2) = fwd(idx);
            let nd = if c1 {
                DispKind::shortest_for_base(nb, disp_kind_to_i32(disp))
            } else {
                disp
            };
            (
                SuperoptTypedInst::LeaIdxDisp {
                    dst,
                    base: nb,
                    idx: ni,
                    disp: nd,
                },
                c1 || c2,
            )
        }
        SuperoptTypedInst::LoadMemIdxDisp {
            width,
            dst,
            base,
            idx,
            disp,
        } => {
            let (nb, c1) = fwd(base);
            let (ni, c2) = fwd(idx);
            let nd = if c1 {
                DispKind::shortest_for_base(nb, disp_kind_to_i32(disp))
            } else {
                disp
            };
            (
                SuperoptTypedInst::LoadMemIdxDisp {
                    width,
                    dst,
                    base: nb,
                    idx: ni,
                    disp: nd,
                },
                c1 || c2,
            )
        }
        SuperoptTypedInst::StoreMemIdxDisp {
            width,
            base,
            idx,
            disp,
            src,
        } => {
            let (nb, c1) = fwd(base);
            let (ni, c2) = fwd(idx);
            let (ns, c3) = fwd(src);
            let nd = if c1 {
                DispKind::shortest_for_base(nb, disp_kind_to_i32(disp))
            } else {
                disp
            };
            (
                SuperoptTypedInst::StoreMemIdxDisp {
                    width,
                    base: nb,
                    idx: ni,
                    disp: nd,
                    src: ns,
                },
                c1 || c2 || c3,
            )
        }
        _ => (inst, false),
    }
}

/// Basic-block value-numbering, store-to-reload forwarding, dead-store/dead-move elimination,
/// `mov + add/sub -> lea` fusion, redundant `test` elision, and fallthrough `jmp` elimination.
/// Preserves every `LabelId` and emits strictly valid [`SuperoptTypedInst`] encodings.
fn optimize_superopt_asm(
    asm: TypedAsmProgram<SuperoptTypedInst>,
    stats: &mut SuperoptPassStats,
) -> TypedAsmProgram<SuperoptTypedInst> {
    let mut items: Vec<TypedAsmItem<SuperoptTypedInst>> = asm.items().to_vec();

    for _round in 0..3 {
        let mut changed = false;

        // --- Sub-pass 1: Forward basic-block value-numbering & spill/const/move forwarding ---
        {
            let mut out: Vec<TypedAsmItem<SuperoptTypedInst>> = Vec::with_capacity(items.len());
            let mut reg_vn: [u32; 16] = [0; 16];
            let mut reg_copy_src: [Option<Gpr>; 16] = [None; 16];
            let mut next_vn: u32 = 0;
            let mut const_vn: BTreeMap<u64, u32> = BTreeMap::new();
            let mut vn_const: BTreeMap<u32, u64> = BTreeMap::new();
            let mut spill_vn: BTreeMap<u32, u32> = BTreeMap::new();

            let reset_bb = |reg_vn: &mut [u32; 16],
                            reg_copy_src: &mut [Option<Gpr>; 16],
                            next_vn: &mut u32,
                            const_vn: &mut BTreeMap<u64, u32>,
                            vn_const: &mut BTreeMap<u32, u64>,
                            spill_vn: &mut BTreeMap<u32, u32>| {
                for (idx, slot) in reg_vn.iter_mut().enumerate() {
                    *slot = idx as u32;
                }
                *reg_copy_src = [None; 16];
                *next_vn = 16;
                const_vn.clear();
                vn_const.clear();
                spill_vn.clear();
            };
            reset_bb(
                &mut reg_vn,
                &mut reg_copy_src,
                &mut next_vn,
                &mut const_vn,
                &mut vn_const,
                &mut spill_vn,
            );

            let kill_copy_src = |reg_copy_src: &mut [Option<Gpr>; 16], dst: Gpr| {
                reg_copy_src[usize::from(dst.enc())] = None;
                for slot in reg_copy_src.iter_mut() {
                    if *slot == Some(dst) {
                        *slot = None;
                    }
                }
            };

            let find_reg_with_vn = |reg_vn: &[u32; 16], target_vn: u32| -> Option<Gpr> {
                // Prefer non-scratch allocatable regs first so forwarded sources stay live longer!
                const PREF_GPRS: [Gpr; 14] = [
                    Gpr::Rdi,
                    Gpr::Rsi,
                    Gpr::R8,
                    Gpr::R9,
                    Gpr::R10,
                    Gpr::R11,
                    Gpr::Rbx,
                    Gpr::R12,
                    Gpr::R13,
                    Gpr::R14,
                    Gpr::R15,
                    Gpr::Rax,
                    Gpr::Rcx,
                    Gpr::Rdx,
                ];
                PREF_GPRS
                    .into_iter()
                    .find(|&g| reg_vn[usize::from(g.enc())] == target_vn)
            };

            for idx in 0..items.len() {
                let item = items[idx];
                match item {
                    TypedAsmItem::Label(_)
                    | TypedAsmItem::JccLabel { .. }
                    | TypedAsmItem::JmpLabel { .. }
                    | TypedAsmItem::CallSite { .. } => {
                        reset_bb(
                            &mut reg_vn,
                            &mut reg_copy_src,
                            &mut next_vn,
                            &mut const_vn,
                            &mut vn_const,
                            &mut spill_vn,
                        );
                        out.push(item);
                    }
                    TypedAsmItem::Inst(raw_inst) => {
                        let raw_eff = superopt_inst_effect(raw_inst);
                        if raw_eff.barrier {
                            reset_bb(
                                &mut reg_vn,
                                &mut reg_copy_src,
                                &mut next_vn,
                                &mut const_vn,
                                &mut vn_const,
                                &mut spill_vn,
                            );
                            out.push(item);
                            continue;
                        }

                        // 1. Redundant MovRR elimination & alias propagation.
                        if let SuperoptTypedInst::Base(RegAllocInst::MovRR { dst, src }) = raw_inst
                        {
                            let actual_src = match reg_copy_src[usize::from(src.enc())] {
                                Some(orig)
                                    if orig != Gpr::Rsp
                                        && orig != Gpr::Rbp
                                        && reg_vn[usize::from(orig.enc())]
                                            == reg_vn[usize::from(src.enc())] =>
                                {
                                    orig
                                }
                                _ => src,
                            };
                            let s_vn = reg_vn[usize::from(actual_src.enc())];
                            if reg_vn[usize::from(dst.enc())] == s_vn {
                                stats.peephole_moves_elided += 1;
                                changed = true;
                                continue;
                            }
                            if actual_src != src {
                                changed = true;
                            }
                            kill_copy_src(&mut reg_copy_src, dst);
                            reg_vn[usize::from(dst.enc())] = s_vn;
                            reg_copy_src[usize::from(dst.enc())] = Some(actual_src);
                            out.push(TypedAsmItem::Inst(SuperoptTypedInst::Base(
                                RegAllocInst::MovRR {
                                    dst,
                                    src: actual_src,
                                },
                            )));
                            continue;
                        }

                        // 2. Redundant constant materialization elimination / 10B movabs -> 3B mov r, r.
                        let const_def = match raw_inst {
                            SuperoptTypedInst::Base(RegAllocInst::XorSelf32 { dst }) => {
                                let next_reads_flags = items.get(idx + 1).is_some_and(|ni| {
                                    matches!(ni, TypedAsmItem::JccLabel { .. })
                                        || matches!(
                                            ni,
                                            TypedAsmItem::Inst(i)
                                                if superopt_inst_effect(*i).reads_flags
                                        )
                                });
                                Some((dst, 0u64, false, !next_reads_flags))
                            }
                            SuperoptTypedInst::Base(RegAllocInst::MovImm32Z { dst, imm }) => {
                                Some((dst, u64::from(imm), false, true))
                            }
                            SuperoptTypedInst::Base(RegAllocInst::MovImm32S { dst, imm }) => {
                                Some((dst, (imm as i64) as u64, false, true))
                            }
                            SuperoptTypedInst::Base(RegAllocInst::MovImm64 { dst, imm }) => {
                                Some((dst, imm, true, true))
                            }
                            _ => None,
                        };
                        if let Some((dst, cval, is_mov64, can_elide)) = const_def {
                            let cur_vn = reg_vn[usize::from(dst.enc())];
                            if can_elide && vn_const.get(&cur_vn).copied() == Some(cval) {
                                stats.peephole_moves_elided += 1;
                                changed = true;
                                continue;
                            }
                            let c_vn = *const_vn.entry(cval).or_insert_with(|| {
                                let v = next_vn;
                                next_vn += 1;
                                vn_const.insert(v, cval);
                                v
                            });
                            if is_mov64 {
                                if let Some(holder) = find_reg_with_vn(&reg_vn, c_vn) {
                                    if holder != dst {
                                        kill_copy_src(&mut reg_copy_src, dst);
                                        reg_vn[usize::from(dst.enc())] = c_vn;
                                        reg_copy_src[usize::from(dst.enc())] = Some(holder);
                                        out.push(TypedAsmItem::Inst(SuperoptTypedInst::Base(
                                            RegAllocInst::MovRR { dst, src: holder },
                                        )));
                                        stats.peephole_moves_elided += 1;
                                        changed = true;
                                        continue;
                                    }
                                }
                            }
                            kill_copy_src(&mut reg_copy_src, dst);
                            reg_vn[usize::from(dst.enc())] = c_vn;
                            out.push(item);
                            continue;
                        }

                        // Forward copy-source operands into read-only slots before processing!
                        let (inst, fwd_changed) =
                            forward_superopt_read_operands(raw_inst, &reg_vn, &reg_copy_src);
                        if fwd_changed {
                            changed = true;
                        }
                        let eff = superopt_inst_effect(inst);

                        // 3. Redundant StoreSpill elimination & spill value recording.
                        if let Some((off, src)) = store_spill_info(inst) {
                            let s_vn = reg_vn[usize::from(src.enc())];
                            if spill_vn.get(&off).copied() == Some(s_vn) {
                                stats.peephole_spills_elided += 1;
                                changed = true;
                                continue;
                            }
                            spill_vn.insert(off, s_vn);
                            out.push(TypedAsmItem::Inst(inst));
                            continue;
                        }

                        // 4. Store-to-reload & duplicate-reload forwarding (`LoadSpill` -> nop or `MovRR`).
                        if let Some((dst, off)) = load_spill_info(inst) {
                            if let Some(&s_vn) = spill_vn.get(&off) {
                                if reg_vn[usize::from(dst.enc())] == s_vn {
                                    stats.peephole_spills_elided += 1;
                                    changed = true;
                                    continue;
                                }
                                if let Some(holder) = find_reg_with_vn(&reg_vn, s_vn) {
                                    kill_copy_src(&mut reg_copy_src, dst);
                                    reg_vn[usize::from(dst.enc())] = s_vn;
                                    reg_copy_src[usize::from(dst.enc())] = Some(holder);
                                    out.push(TypedAsmItem::Inst(SuperoptTypedInst::Base(
                                        RegAllocInst::MovRR { dst, src: holder },
                                    )));
                                    stats.peephole_spills_elided += 1;
                                    changed = true;
                                    continue;
                                }
                                kill_copy_src(&mut reg_copy_src, dst);
                                reg_vn[usize::from(dst.enc())] = s_vn;
                                out.push(TypedAsmItem::Inst(inst));
                                continue;
                            }
                            let fresh = next_vn;
                            next_vn += 1;
                            kill_copy_src(&mut reg_copy_src, dst);
                            reg_vn[usize::from(dst.enc())] = fresh;
                            spill_vn.insert(off, fresh);
                            out.push(TypedAsmItem::Inst(inst));
                            continue;
                        }

                        // 5. General instruction: assign fresh value numbers to every defined GPR.
                        if eff.defs_mask != 0 {
                            for enc in 0..16u8 {
                                if (eff.defs_mask & (1u16 << enc)) != 0 {
                                    if let Ok(g) = Gpr::from_enc(enc) {
                                        kill_copy_src(&mut reg_copy_src, g);
                                    }
                                    reg_vn[usize::from(enc)] = next_vn;
                                    next_vn += 1;
                                }
                            }
                        }
                        out.push(TypedAsmItem::Inst(inst));
                    }
                }
            }
            items = out;
        }

        // --- Sub-pass 2: Backward basic-block dead-def, dead-spill-store & flag-liveness ---
        let mut flags_live_after = vec![true; items.len()];
        let mut keep = vec![true; items.len()];
        {
            let mut live_regs: u16 = 0xFFFF;
            let mut flags_live: bool = true;
            let mut dead_spills: BTreeSet<u32> = BTreeSet::new();

            for idx in (0..items.len()).rev() {
                match items[idx] {
                    TypedAsmItem::Label(_) => {
                        live_regs = 0xFFFF;
                        flags_live = true;
                        dead_spills.clear();
                    }
                    TypedAsmItem::JccLabel { .. } => {
                        live_regs = 0xFFFF;
                        flags_live = true;
                        dead_spills.clear();
                    }
                    TypedAsmItem::JmpLabel { .. } | TypedAsmItem::CallSite { .. } => {
                        live_regs = 0xFFFF;
                        flags_live = false;
                        dead_spills.clear();
                    }
                    TypedAsmItem::Inst(inst) => {
                        flags_live_after[idx] = flags_live;
                        let eff = superopt_inst_effect(inst);
                        if matches!(inst, SuperoptTypedInst::Base(RegAllocInst::Ret)) {
                            // SysV AMD64 return: rax + callee-saved regs + rbp/rsp live; scratch rcx/rdx dead.
                            live_regs = rbit(Gpr::Rax)
                                | rbit(Gpr::Rbx)
                                | rbit(Gpr::Rbp)
                                | rbit(Gpr::Rsp)
                                | rbit(Gpr::R12)
                                | rbit(Gpr::R13)
                                | rbit(Gpr::R14)
                                | rbit(Gpr::R15);
                            flags_live = false;
                            dead_spills.clear();
                            continue;
                        }
                        if eff.barrier {
                            live_regs = 0xFFFF;
                            flags_live = true;
                            dead_spills.clear();
                            continue;
                        }

                        // Dead spill store overwritten in the same basic block before any read/exit.
                        if let Some(w_off) = eff.write_spill {
                            if dead_spills.contains(&w_off) {
                                keep[idx] = false;
                                stats.peephole_spills_elided += 1;
                                changed = true;
                                continue;
                            }
                            dead_spills.insert(w_off);
                            live_regs |= eff.uses_mask;
                            continue;
                        }

                        // Pure instruction whose defined regs (and flags, if written) are completely dead.
                        let defs_dead = (eff.defs_mask & live_regs) == 0;
                        let flags_dead = !eff.writes_all_flags || !flags_live;
                        if eff.pure_elim_ok && defs_dead && flags_dead {
                            keep[idx] = false;
                            if eff.read_spill.is_some() {
                                stats.peephole_spills_elided += 1;
                            } else {
                                stats.peephole_moves_elided += 1;
                            }
                            changed = true;
                            continue;
                        }

                        if let Some(r_off) = eff.read_spill {
                            dead_spills.remove(&r_off);
                        }
                        // Normal backward liveness transfer: kill defs (only for full-register writes),
                        // then add uses.
                        if !matches!(inst, SuperoptTypedInst::Base(RegAllocInst::SetccAl(_))) {
                            live_regs &= !eff.defs_mask;
                        }
                        live_regs |= eff.uses_mask;
                        if eff.writes_all_flags {
                            flags_live = false;
                        }
                        if eff.reads_flags {
                            flags_live = true;
                        }
                    }
                }
            }
        }

        // --- Sub-pass 3: Peephole fusions (`mov + add/sub -> lea`, `add r, 1 -> inc`,
        //                 redundant `test` after flag-setting ALU, fallthrough `jmp` elision) ---
        {
            let mut compact_items: Vec<TypedAsmItem<SuperoptTypedInst>> =
                Vec::with_capacity(items.len());
            let mut compact_flags: Vec<bool> = Vec::with_capacity(items.len());
            for (i, item) in items.into_iter().enumerate() {
                if keep[i] {
                    compact_items.push(item);
                    compact_flags.push(flags_live_after[i]);
                }
            }

            let mut out: Vec<TypedAsmItem<SuperoptTypedInst>> =
                Vec::with_capacity(compact_items.len());
            let mut i = 0usize;
            while i < compact_items.len() {
                // Fallthrough `jmp L` immediately followed by `Label(L)`.
                if i + 1 < compact_items.len() {
                    if let (
                        TypedAsmItem::JmpLabel { target },
                        TypedAsmItem::Label(lbl),
                    ) = (compact_items[i], compact_items[i + 1])
                    {
                        if target == lbl {
                            stats.peephole_moves_elided += 1;
                            changed = true;
                            i += 1;
                            continue;
                        }
                    }
                }

                // Redundant `test r, r` immediately after 64-bit flag-setting ALU on `r`,
                // followed by `je`/`jne`.
                if i + 2 < compact_items.len() {
                    if let (
                        TypedAsmItem::Inst(alu_inst),
                        TypedAsmItem::Inst(SuperoptTypedInst::Base(RegAllocInst::TestSelf(tr))),
                        TypedAsmItem::JccLabel {
                            cc: CondCode::Eq | CondCode::Ne,
                            ..
                        },
                    ) = (compact_items[i], compact_items[i + 1], compact_items[i + 2])
                    {
                        let alu_dst = match alu_inst {
                            SuperoptTypedInst::Base(
                                RegAllocInst::AluRR { dst, .. }
                                | RegAllocInst::AluRI8 { dst, .. }
                                | RegAllocInst::AluRI32 { dst, .. },
                            ) => Some(dst),
                            _ => None,
                        };
                        if alu_dst == Some(tr) {
                            out.push(compact_items[i]);
                            out.push(compact_items[i + 2]);
                            stats.peephole_flags_elided += 1;
                            changed = true;
                            i += 3;
                            continue;
                        }
                    }
                }

                // `mov dst, src; add/sub dst, imm` -> `lea dst, [src + disp]` (when flags dead).
                // `mov dst, src; add dst, src2` -> `lea dst, [src + src2]` (when flags dead).
                if i + 1 < compact_items.len() && !compact_flags[i + 1] {
                    if let (
                        TypedAsmItem::Inst(SuperoptTypedInst::Base(RegAllocInst::MovRR {
                            dst,
                            src,
                        })),
                        TypedAsmItem::Inst(next_inst),
                    ) = (compact_items[i], compact_items[i + 1])
                    {
                        if src != Gpr::Rbp && dst != Gpr::Rsp {
                            match next_inst {
                                SuperoptTypedInst::Base(RegAllocInst::AluRI8 {
                                    op: AluOp::Add,
                                    dst: d2,
                                    imm8,
                                }) if d2 == dst => {
                                    out.push(TypedAsmItem::Inst(SuperoptTypedInst::LeaDisp {
                                        dst,
                                        base: src,
                                        disp: DispKind::shortest_for_base(src, i32::from(imm8)),
                                    }));
                                    stats.lea_folded += 1;
                                    changed = true;
                                    i += 2;
                                    continue;
                                }
                                SuperoptTypedInst::Base(RegAllocInst::AluRI32 {
                                    op: AluOp::Add,
                                    dst: d2,
                                    imm32,
                                }) if d2 == dst => {
                                    out.push(TypedAsmItem::Inst(SuperoptTypedInst::LeaDisp {
                                        dst,
                                        base: src,
                                        disp: DispKind::shortest_for_base(src, imm32),
                                    }));
                                    stats.lea_folded += 1;
                                    changed = true;
                                    i += 2;
                                    continue;
                                }
                                SuperoptTypedInst::Base(RegAllocInst::AluRI8 {
                                    op: AluOp::Sub,
                                    dst: d2,
                                    imm8,
                                }) if d2 == dst && imm8 != i8::MIN => {
                                    out.push(TypedAsmItem::Inst(SuperoptTypedInst::LeaDisp {
                                        dst,
                                        base: src,
                                        disp: DispKind::shortest_for_base(src, -i32::from(imm8)),
                                    }));
                                    stats.lea_folded += 1;
                                    changed = true;
                                    i += 2;
                                    continue;
                                }
                                SuperoptTypedInst::Base(RegAllocInst::AluRR {
                                    op: AluOp::Add,
                                    dst: d2,
                                    src: src2,
                                }) if d2 == dst && src2 != dst && src2 != Gpr::Rsp => {
                                    out.push(TypedAsmItem::Inst(SuperoptTypedInst::LeaIdxDisp {
                                        dst,
                                        base: src,
                                        idx: src2,
                                        disp: DispKind::shortest_for_base(src, 0),
                                    }));
                                    stats.lea_folded += 1;
                                    changed = true;
                                    i += 2;
                                    continue;
                                }
                                _ => {}
                            }
                        }
                    }
                }

                // Compact `add r, 1` -> 3-byte `inc r` when flags are dead.
                if !compact_flags[i] {
                    if let TypedAsmItem::Inst(SuperoptTypedInst::Base(RegAllocInst::AluRI8 {
                        op: AluOp::Add,
                        dst,
                        imm8: 1,
                    })) = compact_items[i]
                    {
                        if dst != Gpr::Rsp && dst != Gpr::Rbp {
                            out.push(TypedAsmItem::Inst(SuperoptTypedInst::Base(
                                RegAllocInst::IncReg(dst),
                            )));
                            stats.peephole_moves_elided += 1;
                            changed = true;
                            i += 1;
                            continue;
                        }
                    }
                }

                out.push(compact_items[i]);
                i += 1;
            }
            items = out;
        }

        if !changed {
            break;
        }
    }

    let mut rebuilt = TypedAsmProgram::new();
    for item in items {
        match item {
            TypedAsmItem::Inst(inst) => rebuilt.push(inst),
            TypedAsmItem::Label(lbl) => rebuilt.bind_label(lbl),
            TypedAsmItem::JccLabel { cc, target } => rebuilt.jcc(cc, target),
            TypedAsmItem::JmpLabel { target } => rebuilt.jmp(target),
            TypedAsmItem::CallSite { .. } => {
                let _ = rebuilt.call_site();
            }
        }
    }
    rebuilt
}

// ============================================================================
// Public Entry Points
// ============================================================================

/// Compile any leaf `StoreWorldSsaProgram` using the untrusted superoptimizing + AVX2 SIMD backend.
///
/// Emits a strictly data-only [`SuperoptWitness`] (ZERO Lean code, ZERO `independent_kernel_verified`).
pub fn compile_store_world_superopt(
    prog: &StoreWorldSsaProgram,
) -> Result<SuperoptStoreWorldArtifact, CallError> {
    if prog.arity() > ENTRY_ARG_REGS.len() {
        return Err(CallError::new(
            "E_SUPEROPT_ARITY_EXCEEDED",
            format!(
                "function `{}` has arity {}, exceeding System V AMD64 register arg cap ({})",
                prog.fn_name(),
                prog.arity(),
                ENTRY_ARG_REGS.len()
            ),
        ));
    }
    if prog.body().call_count() > 0 {
        return Err(CallError::new(
            "E_SUPEROPT_NON_LEAF",
            format!(
                "function `{}` has {} call sites; compile_store_world_superopt supports leaf programs only",
                prog.fn_name(),
                prog.body().call_count()
            ),
        ));
    }

    let baseline = compile_store_world_regalloc(prog)?;
    let plan = build_superopt_plan(prog)?;
    let mut emitter = SuperoptEmitter::new(&plan);

    // System V AMD64 Prologue
    for &reg in &plan.saved_callee_regs {
        emit_push(&mut emitter.asm, reg);
    }
    if plan.frame_bytes > 0 {
        emit_push(&mut emitter.asm, Gpr::Rbp);
        emit_mov_rr(&mut emitter.asm, Gpr::Rbp, Gpr::Rsp);
        emit_sub_rsp(&mut emitter.asm, plan.frame_bytes)?;
    }

    // Move live entry args into allocated slots (cycle-safe parallel move via `rax`!).
    // 1. Store any spilled args first while `rdi, rsi, rdx, rcx, r8, r9` are completely unmodified.
    let mut reg_moves: Vec<(Gpr, Gpr)> = Vec::new();
    for (slot_idx, &arg_reg) in ENTRY_ARG_REGS.iter().enumerate().take(prog.arity()) {
        match plan.slot_locs[slot_idx] {
            SlotLoc::Stack(off) => emit_store_stack(&mut emitter.asm, off, arg_reg)?,
            SlotLoc::Reg(dr) if dr != arg_reg => reg_moves.push((arg_reg, dr)),
            _ => {}
        }
    }
    // 2. Emit register-to-register parallel moves (topologically ordered; break any 2-cycle via `rax`).
    while !reg_moves.is_empty() {
        if let Some(pos) = reg_moves
            .iter()
            .position(|&(_, dst)| !reg_moves.iter().any(|&(s, _)| s == dst))
        {
            let (src, dst) = reg_moves.remove(pos);
            emit_mov_rr(&mut emitter.asm, dst, src);
        } else {
            let (src, dst) = reg_moves.remove(0);
            emit_mov_rr(&mut emitter.asm, Gpr::Rax, src);
            for mv in &mut reg_moves {
                if mv.0 == src {
                    mv.0 = Gpr::Rax;
                }
            }
            reg_moves.push((Gpr::Rax, dst));
        }
    }

    emitter.emit_stmt(prog.body())?;
    let epilogue_lbl = emitter.asm.new_label();
    emitter.asm.bind_label(epilogue_lbl);

    // Epilogue
    emitter.load_slot_into(prog.ret_slot(), Gpr::Rax)?;
    if plan.frame_bytes > 0 {
        emit_add_rsp(&mut emitter.asm, plan.frame_bytes)?;
        emit_pop(&mut emitter.asm, Gpr::Rbp);
    }
    for &reg in plan.saved_callee_regs.iter().rev() {
        emit_pop(&mut emitter.asm, reg);
    }
    emitter.asm.push(SuperoptTypedInst::Base(RegAllocInst::Ret));

    let mut simd_sites = emitter.simd_sites;
    let simd_label_ranges = emitter.simd_label_ranges;
    let mut stats = emitter.stats;
    stats.imm64_hoisted = plan.imm64_hoisted;
    let loop_labels = emitter.loops;
    let optimized_asm = optimize_superopt_asm(emitter.asm, &mut stats);
    let encoded = optimized_asm
        .encode_leaf(BranchRelaxPolicy::RelaxShort)
        .map_err(superopt_encode_err)?;
    stats.short_branch_relaxed = encoded.short_branch_count;
    let offset_of = |label: LabelId| {
        encoded
            .label_offset(label)
            .map_err(|e| superopt_encode_err(X86ExtEncodeError::Base(e)))
    };
    for (site, &(start_lbl, end_lbl)) in simd_sites.iter_mut().zip(simd_label_ranges.iter()) {
        let start = offset_of(start_lbl)?;
        let end = offset_of(end_lbl)?;
        site.byte_offset = start;
        site.byte_len = end.saturating_sub(start);
    }
    let epilogue_offset = offset_of(epilogue_lbl)?;
    let mut loops = Vec::with_capacity(loop_labels.len());
    for l in &loop_labels {
        loops.push(EmittedLoop {
            ordinal: l.ordinal,
            head_offset: offset_of(l.head)?,
            exit_offset: offset_of(l.exit)?,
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

    let baseline_len = baseline.text_len;
    let superopt_len = text_bytes.len();
    let size_reduction_bytes = (baseline_len as isize) - (superopt_len as isize);
    let size_reduction_pct = if baseline_len > 0 {
        (size_reduction_bytes as f64) * 100.0 / (baseline_len as f64)
    } else {
        0.0
    };

    let isa_required = if stats.avx2_instructions_emitted > 0 {
        "x86_64+avx2".to_string()
    } else {
        "x86_64".to_string()
    };

    let witness = SuperoptWitness {
        schema: SUPEROPT_WITNESS_SCHEMA.to_string(),
        trust_role: "untrusted-superopt-emitter".to_string(),
        fn_name: prog.fn_name().to_string(),
        ssa_blake3: prog.ssa_blake3().to_string(),
        text_blake3: text_blake3.clone(),
        raw_text_blake3: raw_text_blake3.clone(),
        isa_required,
        stats,
        simd_sites,
    };
    let locations = location_report(
        prog,
        ImageFacts {
            lowering: "superopt",
            raw_text_blake3: raw_text_blake3.clone(),
            text_bytes: superopt_len,
            saved_callee_regs: saved_callee_regs.clone(),
            frame_bytes: plan.frame_bytes,
            epilogue_offset,
        },
        plan.slot_locs.iter().map(|&loc| loc.report_location()).collect(),
        &loops,
        &|slot| plan.slot_locs.get(slot).and_then(|&loc| loc.const_value()),
    )?;

    Ok(SuperoptStoreWorldArtifact {
        fn_name: prog.fn_name().to_string(),
        ssa_blake3: prog.ssa_blake3().to_string(),
        text_len: superopt_len,
        baseline_regalloc_text_len: baseline_len,
        size_reduction_bytes,
        size_reduction_pct,
        frame_bytes: plan.frame_bytes,
        static_stack_bound_bytes,
        saved_callee_regs,
        text_blake3,
        raw_text_blake3,
        elf_blake3,
        witness,
        locations,
        text_bytes,
        elf_bytes,
    })
}

/// Parse and compile a leaf `StoreWorld` `.nssa` source string via `compile_store_world_superopt`.
pub fn compile_store_world_ssa_superopt(
    ssa_src: &str,
    fn_name_override: Option<&str>,
) -> Result<SuperoptStoreWorldArtifact, CallError> {
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let parsed = parse_store_world_ssa(ssa_src, &reg)?;
    let mut art = compile_store_world_superopt(&parsed)?;
    if let Some(custom) = fn_name_override.map(str::trim).filter(|s| !s.is_empty()) {
        if custom != art.fn_name {
            art.fn_name = custom.to_string();
            art.witness.fn_name = custom.to_string();
            art.locations.fn_name = custom.to_string();
            art.elf_bytes = package_linked_pic_elf64_so(custom, &art.text_bytes, &[])?;
            art.elf_blake3 = blake3::hash(&art.elf_bytes).to_hex().to_string();
        }
    }
    Ok(art)
}

/// Canonical 32-byte SIMD XOR + 8×u32 SIMD ADD leaf `.nssa` kernel used to exercise BOTH
/// verified AVX2 primitives (`vpxor` + `vpaddd` + `vmovdqu` + `vzeroupper`) under live
/// Zen 5 `PROT_NONE` parity testing (disjoint, in-place, and forward-overlap fallback).
pub const SIMD_XOR_ADD_KERNEL_NSSA: &str = r#"
@pre writable_const 0 64
@pre writable_const 1 64
fn superopt_simd_xor_add_exec(buf.u8 %dst, buf.u8 %src1, buf.u8 %src2, %op: i64) -> i64 {
  %c0 = const 0
  %c1 = const 1
  %c2 = const 2
  %c8 = const 8
  %c32 = const 32
  %m32 = const 0xffffffff
  let mut %rc = const -1
  %is_xor = i64.eq %op, %c1
  if %is_xor {
    for %i in 0..%c32 {
      %a = buf.load.u8 %src1, %i
      %b = buf.load.u8 %src2, %i
      %x = i64.xor %a, %b
      buf.store.u8 %dst, %i, %x
    }
    set %rc = const 32
  } else {
    %is_add = i64.eq %op, %c2
    if %is_add {
      for %j in 0..%c8 {
        %off = i64.shl %j, %c2
        %u = buf.load.u32 %src1, %off
        %v = buf.load.u32 %src2, %off
        %s = i64.add %u, %v
        %sm = i64.and %s, %m32
        buf.store.u32 %dst, %off, %sm
      }
      set %rc = const 8
    } else {
    }
  }
  ret %rc
}
"#;

pub fn find_clang_binary() -> String {
    for var in ["NOBLE_CLANG", "CLANG", "CC"] {
        if let Ok(val) = std::env::var(var) {
            let trimmed = val.trim();
            if !trimmed.is_empty() && Path::new(trimmed).is_file() {
                return trimmed.to_string();
            }
        }
    }
    let pinned = "/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang";
    if Path::new(pinned).is_file() {
        return pinned.to_string();
    }
    let raw = "/nix/store/0skhb15j2szcq05929gs9m1dbpiydhb7-clang-21.1.8/bin/clang";
    if Path::new(raw).is_file() {
        return raw.to_string();
    }
    "clang".to_string()
}

fn create_private_superopt_temp_dir(prefix: &str) -> Result<std::path::PathBuf, CallError> {
    let pid = std::process::id();
    for _ in 0..64 {
        let seq = PARITY_RUN_SEQ.fetch_add(1, Ordering::Relaxed);
        let nanos = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0);
        let mut h = blake3::Hasher::new();
        h.update(&pid.to_le_bytes());
        h.update(&seq.to_le_bytes());
        h.update(&nanos.to_le_bytes());
        let nonce = &h.finalize().to_hex()[..16];
        let dir = std::env::temp_dir().join(format!("{prefix}-{pid}-{seq}-{nonce}"));
        let mut builder = std::fs::DirBuilder::new();
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt;
            builder.mode(0o700);
        }
        match builder.create(&dir) {
            Ok(()) => return Ok(dir),
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(e) => {
                return Err(CallError::new(
                    "E_SUPEROPT_IO",
                    format!("mkdir private tmp {}: {e}", dir.display()),
                ));
            }
        }
    }
    Err(CallError::new(
        "E_SUPEROPT_IO",
        "exhausted retries creating private temp dir",
    ))
}

/// Run `>= 5,000` live AMD Zen 5 `PROT_NONE` guard-page + 4 KiB stack-poisoned (`0xA5A5A5A5DEADBEEF`)
/// differential parity calls comparing `compile_store_world_superopt` against baseline
/// `compile_store_world_regalloc` across 4 real kernels:
/// 1. `kernels/os/os_nvme_queue_v2_ai_b.nssa` (1,500 calls)
/// 2. `kernels/crypto/chacha20_block.nssa` (1,000 calls)
/// 3. `kernels/crypto/mlkem1024_ntt.nssa` (1,000 calls)
/// 4. `superopt_simd_xor_add_exec` (2,500 calls: disjoint, in-place, backward & forward overlap)
///
/// Total = 6,000 live guarded silicon parity calls!
pub fn run_superopt_guarded_silicon_parity(
    repo_root: &Path,
) -> Result<SuperoptSiliconParityReport, CallError> {
    let nvme_src = std::fs::read_to_string(repo_root.join("kernels/os/os_nvme_queue_v2_ai_b.nssa"))
        .map_err(|e| CallError::new("E_SUPEROPT_IO", format!("read nvme nssa: {e}")))?;
    let chacha_src = std::fs::read_to_string(repo_root.join("kernels/crypto/chacha20_block.nssa"))
        .map_err(|e| CallError::new("E_SUPEROPT_IO", format!("read chacha nssa: {e}")))?;
    let mlkem_src = std::fs::read_to_string(repo_root.join("kernels/crypto/mlkem1024_ntt.nssa"))
        .map_err(|e| CallError::new("E_SUPEROPT_IO", format!("read mlkem nssa: {e}")))?;

    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let nvme_prog = parse_store_world_ssa(&nvme_src, &reg)?;
    let chacha_prog = parse_store_world_ssa(&chacha_src, &reg)?;
    let mlkem_prog = parse_store_world_ssa(&mlkem_src, &reg)?;
    let simd_prog = parse_store_world_ssa(SIMD_XOR_ADD_KERNEL_NSSA, &reg)?;

    let nvme_base = compile_store_world_regalloc(&nvme_prog)?;
    let nvme_opt = compile_store_world_superopt(&nvme_prog)?;
    let chacha_base = compile_store_world_regalloc(&chacha_prog)?;
    let chacha_opt = compile_store_world_superopt(&chacha_prog)?;
    let mlkem_base = compile_store_world_regalloc(&mlkem_prog)?;
    let mlkem_opt = compile_store_world_superopt(&mlkem_prog)?;
    let simd_base = compile_store_world_regalloc(&simd_prog)?;
    let simd_opt = compile_store_world_superopt(&simd_prog)?;

    let tmp_dir = create_private_superopt_temp_dir("noble-superopt-zen5-parity")?;

    let write_bin = |name: &str, bytes: &[u8]| -> Result<std::path::PathBuf, CallError> {
        let p = tmp_dir.join(name);
        std::fs::write(&p, bytes)
            .map_err(|e| CallError::new("E_SUPEROPT_IO", format!("write {name}: {e}")))?;
        Ok(p)
    };

    let p_nvme_b = write_bin("nvme_base.bin", &nvme_base.text_bytes)?;
    let p_nvme_o = write_bin("nvme_opt.bin", &nvme_opt.text_bytes)?;
    let p_chacha_b = write_bin("chacha_base.bin", &chacha_base.text_bytes)?;
    let p_chacha_o = write_bin("chacha_opt.bin", &chacha_opt.text_bytes)?;
    let p_mlkem_b = write_bin("mlkem_base.bin", &mlkem_base.text_bytes)?;
    let p_mlkem_o = write_bin("mlkem_opt.bin", &mlkem_opt.text_bytes)?;
    let p_simd_b = write_bin("simd_base.bin", &simd_base.text_bytes)?;
    let p_simd_o = write_bin("simd_opt.bin", &simd_opt.text_bytes)?;

    let tramp_s = tmp_dir.join("trampoline.S");
    let harness_c = tmp_dir.join("harness.c");
    let harness_bin = tmp_dir.join("superopt_zen5_parity");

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
#include <time.h>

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
    if (raw == MAP_FAILED) { perror("mmap rw"); exit(2); }
    uint8_t *b = (uint8_t *)raw;
    if (mprotect(b, page, PROT_NONE) != 0) { perror("mprotect lo"); exit(2); }
    if (mprotect(b + page + data_pages_bytes, page, PROT_NONE) != 0) { perror("mprotect hi"); exit(2); }
    GuardedMem g = { b, b + page, data_pages_bytes, total };
    return g;
}

static GuardedMem load_guarded_rx(const char *path) {
    FILE *f = fopen(path, "rb");
    if (!f) { perror(path); exit(2); }
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    if (sz <= 0) { fprintf(stderr, "empty bin %s\n", path); exit(2); }
    rewind(f);
    size_t n = (size_t)sz;
    size_t pages = ((n + 4095) / 4096) * 4096;
    GuardedMem g = alloc_guarded_rw(pages);
    memset(g.data, 0xCC, pages);
    if (fread(g.data, 1, n, f) != n) { perror("fread"); exit(2); }
    fclose(f);
    if (mprotect(g.data, pages, PROT_READ | PROT_EXEC) != 0) { perror("mprotect rx"); exit(2); }
    return g;
}

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static uint64_t xorshift64(uint64_t *st) {
    uint64_t x = *st;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    *st = x;
    return x;
}

static void fill_rand(uint8_t *p, size_t n, uint64_t *rng) {
    for (size_t i = 0; i < n; i++) p[i] = (uint8_t)(xorshift64(rng) & 0xFF);
}

static void write_u64_le(uint8_t *buf, size_t off, uint64_t v) { memcpy(buf + off, &v, 8); }
static void write_u16_le(uint8_t *buf, size_t off, uint16_t v) { memcpy(buf + off, &v, 2); }

typedef uint64_t (*sw_direct_fn)(uint64_t, uint64_t, uint64_t, uint64_t);

int main(int argc, char **argv) {
    if (argc != 9) {
        fprintf(stderr, "need 8 binary paths\n");
        return 2;
    }
    GuardedMem nvme_b   = load_guarded_rx(argv[1]);
    GuardedMem nvme_o   = load_guarded_rx(argv[2]);
    GuardedMem chacha_b = load_guarded_rx(argv[3]);
    GuardedMem chacha_o = load_guarded_rx(argv[4]);
    GuardedMem mlkem_b  = load_guarded_rx(argv[5]);
    GuardedMem mlkem_o  = load_guarded_rx(argv[6]);
    GuardedMem simd_b   = load_guarded_rx(argv[7]);
    GuardedMem simd_o   = load_guarded_rx(argv[8]);

    uint64_t rng = 0x50E30771D192ED03ULL;
    volatile uint64_t sink = 0;

    /* 1. NVMe Queue v2 (1,500 PROT_NONE + stack-poisoned parity calls + 20,000 direct bench calls) */
    {
        GuardedMem w_b = alloc_guarded_rw(4096), w_o = alloc_guarded_rw(4096);
        GuardedMem io_b_m = alloc_guarded_rw(4096), io_o_m = alloc_guarded_rw(4096);
        uint64_t calls = 1500, mis = 0, clob = 0;
        for (uint64_t i = 0; i < calls; i++) {
            uint8_t *io_b = (i & 1) ? (io_b_m.data + 4096 - 128) : io_b_m.data;
            uint8_t *io_o = (i & 1) ? (io_o_m.data + 4096 - 128) : io_o_m.data;
            memset(w_b.data, 0, 4096);
            memset(io_b, 0, 128);
            write_u64_le(w_b.data, 0, (i % 17 == 0) ? 8 : 16);
            write_u64_le(w_b.data, 8, i & 15);
            write_u64_le(w_b.data, 16, (i >> 2) & 15);
            write_u64_le(w_b.data, 24, i & 1);
            write_u64_le(w_b.data, 32, 4096);
            write_u64_le(w_b.data, 40, (i % 13 == 0) ? 16 : (i & 7));
            write_u64_le(w_b.data, 48, 0);
            size_t cqe_off = 1088 + (size_t)(((i >> 2) & 15) * 16);
            write_u16_le(w_b.data, cqe_off + 12, (uint16_t)(i & 0xFFFF));
            write_u16_le(w_b.data, cqe_off + 14, (uint16_t)((i % 5 == 0 ? 4 : 0) | ((i + (i % 3 == 0)) & 1)));
            write_u64_le(io_b, 32, i % 4);
            write_u64_le(io_b, 40, (i % 11 == 0) ? 2 : 1);
            write_u64_le(io_b, 48, i & 511);
            write_u64_le(io_b, 56, 1 + (i & 7));
            write_u64_le(io_b, 64, (i % 9 == 0) ? 0x20001 : 0x20000);
            memcpy(w_o.data, w_b.data, 4096);
            memcpy(io_o, io_b, 128);
            uint64_t op = (i % 7 == 0) ? 3 : ((i & 1) ? 1 : 2);
            uint64_t cb = 0, co = 0;
            uint64_t rb = call_abi_checked(nvme_b.data, (uint64_t)w_b.data, (uint64_t)io_b, op, 1, &cb);
            uint64_t ro = call_abi_checked(nvme_o.data, (uint64_t)w_o.data, (uint64_t)io_o, op, 1, &co);
            if (cb || co) clob++;
            if (rb != ro || memcmp(w_b.data, w_o.data, 4096) != 0 || memcmp(io_b, io_o, 128) != 0) mis++;
        }
        /* Direct Zen 5 kernel timing (no stack-poison overhead, submit hot path) */
        sw_direct_fn fb = (sw_direct_fn)nvme_b.data, fo = (sw_direct_fn)nvme_o.data;
        memset(w_b.data, 0, 4096); memset(io_b_m.data, 0, 128);
        write_u64_le(w_b.data, 0, 16); write_u64_le(w_b.data, 32, 4096);
        write_u64_le(io_b_m.data, 32, 2); write_u64_le(io_b_m.data, 40, 1);
        write_u64_le(io_b_m.data, 48, 8); write_u64_le(io_b_m.data, 56, 4); write_u64_le(io_b_m.data, 64, 0x20000);
        memcpy(w_o.data, w_b.data, 4096); memcpy(io_o_m.data, io_b_m.data, 128);
        const uint64_t reps = 20000;
        uint64_t t0 = now_ns();
        for (uint64_t i = 0; i < reps; i++) {
            write_u64_le(w_b.data, 40, 0);
            sink ^= fb((uint64_t)w_b.data, (uint64_t)io_b_m.data, 1, 1);
        }
        uint64_t t1 = now_ns();
        for (uint64_t i = 0; i < reps; i++) {
            write_u64_le(w_o.data, 40, 0);
            sink ^= fo((uint64_t)w_o.data, (uint64_t)io_o_m.data, 1, 1);
        }
        uint64_t t2 = now_ns();
        printf("RESULT os_nvme_queue_v2_ai_b %llu %llu %llu %.3f %.3f\n",
               (unsigned long long)calls, (unsigned long long)mis, (unsigned long long)clob,
               (double)(t1 - t0) / (double)reps, (double)(t2 - t1) / (double)reps);
    }

    /* 2. ChaCha20 Block & XOR (1,000 PROT_NONE parity calls + 5,000 direct bench calls) */
    {
        GuardedMem c_b_m = alloc_guarded_rw(4096), c_o_m = alloc_guarded_rw(4096);
        GuardedMem io_b_m = alloc_guarded_rw(4096), io_o_m = alloc_guarded_rw(4096);
        uint64_t calls = 1000, mis = 0, clob = 0;
        for (uint64_t i = 0; i < calls; i++) {
            uint8_t *c_b  = (i & 1) ? (c_b_m.data + 4096 - 256)  : c_b_m.data;
            uint8_t *c_o  = (i & 1) ? (c_o_m.data + 4096 - 256)  : c_o_m.data;
            uint8_t *io_b = (i & 1) ? (io_b_m.data + 4096 - 2048) : io_b_m.data;
            uint8_t *io_o = (i & 1) ? (io_o_m.data + 4096 - 2048) : io_o_m.data;
            fill_rand(c_b, 256, &rng);
            fill_rand(io_b, 2048, &rng);
            memcpy(c_o, c_b, 256);
            memcpy(io_o, io_b, 2048);
            uint64_t op = (i % 10 == 0) ? 9 : ((i & 1) ? 1 : 2);
            uint64_t len = (i % 19 == 0) ? 1025 : ((i * 37) % 257);
            uint64_t cb = 0, co = 0;
            uint64_t rb = call_abi_checked(chacha_b.data, (uint64_t)c_b, (uint64_t)io_b, op, len, &cb);
            uint64_t ro = call_abi_checked(chacha_o.data, (uint64_t)c_o, (uint64_t)io_o, op, len, &co);
            if (cb || co) clob++;
            if (rb != ro || memcmp(c_b, c_o, 256) != 0 || memcmp(io_b, io_o, 2048) != 0) mis++;
        }
        sw_direct_fn fb = (sw_direct_fn)chacha_b.data, fo = (sw_direct_fn)chacha_o.data;
        const uint64_t reps = 5000;
        uint64_t t0 = now_ns();
        for (uint64_t i = 0; i < reps; i++) {
            sink ^= fb((uint64_t)c_b_m.data, (uint64_t)io_b_m.data, 1, 64);
        }
        uint64_t t1 = now_ns();
        for (uint64_t i = 0; i < reps; i++) {
            sink ^= fo((uint64_t)c_o_m.data, (uint64_t)io_o_m.data, 1, 64);
        }
        uint64_t t2 = now_ns();
        printf("RESULT chacha20_block %llu %llu %llu %.3f %.3f\n",
               (unsigned long long)calls, (unsigned long long)mis, (unsigned long long)clob,
               (double)(t1 - t0) / (double)reps, (double)(t2 - t1) / (double)reps);
    }

    /* 3. ML-KEM-1024 NTT (1,000 PROT_NONE parity calls + 2,000 direct bench calls) */
    {
        GuardedMem c_b_m = alloc_guarded_rw(4096), c_o_m = alloc_guarded_rw(4096);
        GuardedMem io_b_m = alloc_guarded_rw(4096), io_o_m = alloc_guarded_rw(4096);
        uint64_t calls = 1000, mis = 0, clob = 0;
        for (uint64_t i = 0; i < calls; i++) {
            uint8_t *c_b  = (i & 1) ? (c_b_m.data + 4096 - 1024) : c_b_m.data;
            uint8_t *c_o  = (i & 1) ? (c_o_m.data + 4096 - 1024) : c_o_m.data;
            uint8_t *io_b = (i & 1) ? (io_b_m.data + 4096 - 2048) : io_b_m.data;
            uint8_t *io_o = (i & 1) ? (io_o_m.data + 4096 - 2048) : io_o_m.data;
            memset(c_b, 0, 1024);
            memset(io_b, 0, 2048);
            for (size_t k = 0; k < 512; k++) {
                uint16_t v = (uint16_t)(xorshift64(&rng) % 3329);
                write_u16_le(io_b, k * 2, v);
            }
            memcpy(c_o, c_b, 1024);
            memcpy(io_o, io_b, 2048);
            uint64_t op = (i % 5) + 1;
            uint64_t arg = xorshift64(&rng) % (3329ULL * 65536ULL);
            uint64_t cb = 0, co = 0;
            uint64_t rb = call_abi_checked(mlkem_b.data, (uint64_t)c_b, (uint64_t)io_b, op, arg, &cb);
            uint64_t ro = call_abi_checked(mlkem_o.data, (uint64_t)c_o, (uint64_t)io_o, op, arg, &co);
            if (cb || co) clob++;
            if (rb != ro || memcmp(c_b, c_o, 1024) != 0 || memcmp(io_b, io_o, 2048) != 0) mis++;
        }
        sw_direct_fn fb = (sw_direct_fn)mlkem_b.data, fo = (sw_direct_fn)mlkem_o.data;
        const uint64_t reps = 2000;
        uint64_t t0 = now_ns();
        for (uint64_t i = 0; i < reps; i++) {
            sink ^= fb((uint64_t)c_b_m.data, (uint64_t)io_b_m.data, 1, 0);
        }
        uint64_t t1 = now_ns();
        for (uint64_t i = 0; i < reps; i++) {
            sink ^= fo((uint64_t)c_o_m.data, (uint64_t)io_o_m.data, 1, 0);
        }
        uint64_t t2 = now_ns();
        printf("RESULT mlkem1024_ntt %llu %llu %llu %.3f %.3f\n",
               (unsigned long long)calls, (unsigned long long)mis, (unsigned long long)clob,
               (double)(t1 - t0) / (double)reps, (double)(t2 - t1) / (double)reps);
    }

    /* 4. AVX2 SIMD 32B XOR + 8x u32 ADD (2,500 PROT_NONE parity calls + 50,000 direct bench calls) */
    {
        GuardedMem b_b = alloc_guarded_rw(4096), b_o = alloc_guarded_rw(4096);
        uint64_t calls = 2500, mis = 0, clob = 0;
        for (uint64_t i = 0; i < calls; i++) {
            size_t base_off = (i & 1) ? (4096 - 192) : 0;
            uint8_t *p_b = b_b.data + base_off;
            uint8_t *p_o = b_o.data + base_off;
            fill_rand(p_b, 192, &rng);
            memcpy(p_o, p_b, 192);

            size_t d_off, s1_off, s2_off;
            switch (i % 5) {
                case 0: d_off = 0;  s1_off = 64; s2_off = 128; break; /* disjoint */
                case 1: d_off = 0;  s1_off = 0;  s2_off = 64;  break; /* in-place dst==src1 */
                case 2: d_off = 0;  s1_off = 64; s2_off = 0;   break; /* in-place dst==src2 */
                case 3: d_off = 0;  s1_off = 4;  s2_off = 64;  break; /* backward overlap dst < src1 */
                default: d_off = 1 + (i % 28); s1_off = 0; s2_off = 64; break; /* forward overlap! */
            }
            uint64_t op = (i % 2 == 0) ? 1 : 2;
            uint64_t cb = 0, co = 0;
            uint64_t rb = call_abi_checked(simd_b.data, (uint64_t)(p_b + d_off), (uint64_t)(p_b + s1_off), (uint64_t)(p_b + s2_off), op, &cb);
            uint64_t ro = call_abi_checked(simd_o.data, (uint64_t)(p_o + d_off), (uint64_t)(p_o + s1_off), (uint64_t)(p_o + s2_off), op, &co);
            if (cb || co) clob++;
            if (rb != ro || memcmp(p_b, p_o, 192) != 0) mis++;
        }
        sw_direct_fn fb = (sw_direct_fn)simd_b.data, fo = (sw_direct_fn)simd_o.data;
        const uint64_t reps = 50000;
        uint64_t t0 = now_ns();
        for (uint64_t i = 0; i < reps; i++) {
            sink ^= fb((uint64_t)b_b.data, (uint64_t)(b_b.data + 64), (uint64_t)(b_b.data + 128), 1);
            sink ^= fb((uint64_t)b_b.data, (uint64_t)(b_b.data + 64), (uint64_t)(b_b.data + 128), 2);
        }
        uint64_t t1 = now_ns();
        for (uint64_t i = 0; i < reps; i++) {
            sink ^= fo((uint64_t)b_o.data, (uint64_t)(b_o.data + 64), (uint64_t)(b_o.data + 128), 1);
            sink ^= fo((uint64_t)b_o.data, (uint64_t)(b_o.data + 64), (uint64_t)(b_o.data + 128), 2);
        }
        uint64_t t2 = now_ns();
        printf("RESULT superopt_simd_xor_add %llu %llu %llu %.3f %.3f\n",
               (unsigned long long)calls, (unsigned long long)mis, (unsigned long long)clob,
               (double)(t1 - t0) / (double)(reps * 2), (double)(t2 - t1) / (double)(reps * 2));
    }

    (void)sink;
    return 0;
}
"#;

    std::fs::write(&tramp_s, tramp_src)
        .map_err(|e| CallError::new("E_SUPEROPT_IO", format!("write trampoline: {e}")))?;
    std::fs::write(&harness_c, harness_src)
        .map_err(|e| CallError::new("E_SUPEROPT_IO", format!("write harness: {e}")))?;

    let clang = find_clang_binary();
    let cc_out = Command::new(&clang)
        .args(["-O2", "-Wall", "-Wextra", "-o"])
        .arg(&harness_bin)
        .arg(&harness_c)
        .arg(&tramp_s)
        .output()
        .map_err(|e| CallError::new("E_SUPEROPT_CC", format!("failed spawning {clang}: {e}")))?;
    if !cc_out.status.success() {
        return Err(CallError::new(
            "E_SUPEROPT_CC",
            format!(
                "clang failed:\nstdout: {}\nstderr: {}",
                String::from_utf8_lossy(&cc_out.stdout),
                String::from_utf8_lossy(&cc_out.stderr)
            ),
        ));
    }

    let run_out = Command::new(&harness_bin)
        .args([
            &p_nvme_b, &p_nvme_o, &p_chacha_b, &p_chacha_o, &p_mlkem_b, &p_mlkem_o, &p_simd_b,
            &p_simd_o,
        ])
        .output()
        .map_err(|e| CallError::new("E_SUPEROPT_RUN", format!("failed running parity bin: {e}")))?;
    let _ = std::fs::remove_dir_all(&tmp_dir);

    if !run_out.status.success() {
        return Err(CallError::new(
            "E_SUPEROPT_PARITY_CRASH",
            format!(
                "Zen 5 PROT_NONE parity harness exited {}:\nstdout: {}\nstderr: {}",
                run_out.status,
                String::from_utf8_lossy(&run_out.stdout),
                String::from_utf8_lossy(&run_out.stderr)
            ),
        ));
    }

    let stdout = String::from_utf8_lossy(&run_out.stdout);
    let meta = [
        (
            "os_nvme_queue_v2_ai_b",
            nvme_base.text_len,
            nvme_opt.text_len,
            nvme_opt.size_reduction_pct,
            nvme_opt.witness.stats.avx2_instructions_emitted,
        ),
        (
            "chacha20_block",
            chacha_base.text_len,
            chacha_opt.text_len,
            chacha_opt.size_reduction_pct,
            chacha_opt.witness.stats.avx2_instructions_emitted,
        ),
        (
            "mlkem1024_ntt",
            mlkem_base.text_len,
            mlkem_opt.text_len,
            mlkem_opt.size_reduction_pct,
            mlkem_opt.witness.stats.avx2_instructions_emitted,
        ),
        (
            "superopt_simd_xor_add",
            simd_base.text_len,
            simd_opt.text_len,
            simd_opt.size_reduction_pct,
            simd_opt.witness.stats.avx2_instructions_emitted,
        ),
    ];

    let mut kernels = Vec::new();
    let mut total_calls = 0u64;
    let mut total_mismatches = 0u64;
    let mut total_clobbers = 0u64;

    for line in stdout.lines() {
        let parts: Vec<&str> = line.split_whitespace().collect();
        if parts.len() == 7 && parts[0] == "RESULT" {
            let name = parts[1];
            let calls: u64 = parts[2]
                .parse()
                .map_err(|_| CallError::new("E_SUPEROPT_PARSE", "bad calls"))?;
            let mismatches: u64 = parts[3]
                .parse()
                .map_err(|_| CallError::new("E_SUPEROPT_PARSE", "bad mismatches"))?;
            let clobbers: u64 = parts[4]
                .parse()
                .map_err(|_| CallError::new("E_SUPEROPT_PARSE", "bad clobbers"))?;
            let base_ns: f64 = parts[5]
                .parse()
                .map_err(|_| CallError::new("E_SUPEROPT_PARSE", "bad base_ns"))?;
            let opt_ns: f64 = parts[6]
                .parse()
                .map_err(|_| CallError::new("E_SUPEROPT_PARSE", "bad opt_ns"))?;
            let &(_, b_len, o_len, red_pct, avx2_insns) = meta
                .iter()
                .find(|m| m.0 == name)
                .ok_or_else(|| CallError::new("E_SUPEROPT_PARSE", format!("unknown kernel {name}")))?;
            let speedup = if opt_ns > 0.0 { base_ns / opt_ns } else { 1.0 };
            total_calls += calls;
            total_mismatches += mismatches;
            total_clobbers += clobbers;
            kernels.push(SuperoptKernelParityResult {
                kernel_name: name.to_string(),
                calls_executed: calls,
                mismatches,
                clobbers,
                baseline_text_len: b_len,
                superopt_text_len: o_len,
                size_reduction_pct: red_pct,
                baseline_ns_per_call: base_ns,
                superopt_ns_per_call: opt_ns,
                speedup_ratio: speedup,
                avx2_instructions: avx2_insns,
            });
        }
    }

    if kernels.len() != 4 {
        return Err(CallError::new(
            "E_SUPEROPT_PARSE",
            format!("expected 4 kernel parity results, got {}:\n{stdout}", kernels.len()),
        ));
    }

    Ok(SuperoptSiliconParityReport {
        total_calls,
        total_mismatches,
        total_clobbers,
        kernels,
    })
}

#[cfg(test)]
const ZEN5_ABI_TRAMPOLINE_ASM: &str = r#"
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

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;

    fn repo_root() -> PathBuf {
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .and_then(|p| p.parent())
            .expect("workspace root")
            .to_path_buf()
    }

    #[test]
    fn superopt_real_kernels_reduce_code_size_and_emit_data_only_witness() {
        let root = repo_root();
        let nvme_src = std::fs::read_to_string(root.join("kernels/os/os_nvme_queue_v2_ai_b.nssa"))
            .expect("read nvme");
        let chacha_src = std::fs::read_to_string(root.join("kernels/crypto/chacha20_block.nssa"))
            .expect("read chacha");
        let mlkem_src = std::fs::read_to_string(root.join("kernels/crypto/mlkem1024_ntt.nssa"))
            .expect("read mlkem");

        let nvme = compile_store_world_ssa_superopt(&nvme_src, None).expect("superopt nvme");
        let chacha = compile_store_world_ssa_superopt(&chacha_src, None).expect("superopt chacha");
        let mlkem = compile_store_world_ssa_superopt(&mlkem_src, None).expect("superopt mlkem");
        let simd = compile_store_world_ssa_superopt(SIMD_XOR_ADD_KERNEL_NSSA, None)
            .expect("superopt simd");

        // All 3 real committed kernels MUST be strictly smaller than baseline `compile_store_world_regalloc`!
        assert!(
            nvme.text_len < nvme.baseline_regalloc_text_len,
            "nvme should shrink: {} vs {}",
            nvme.text_len,
            nvme.baseline_regalloc_text_len
        );
        assert!(
            chacha.text_len < chacha.baseline_regalloc_text_len,
            "chacha should shrink: {} vs {}",
            chacha.text_len,
            chacha.baseline_regalloc_text_len
        );
        assert!(
            mlkem.text_len < mlkem.baseline_regalloc_text_len,
            "mlkem should shrink: {} vs {}",
            mlkem.text_len,
            mlkem.baseline_regalloc_text_len
        );

        // Verify real superopt rewrites actually fired!
        assert!(nvme.witness.stats.addr_index_folded >= 8, "nvme addr_index_folded");
        assert!(chacha.witness.stats.avx2_add32_8x_loops >= 1, "chacha AVX2 vpaddd");
        assert!(chacha.witness.stats.avx2_copy32_loops >= 2, "chacha AVX2 copy");
        assert!(chacha.witness.stats.mov32_zext_folded >= 10, "chacha mov32 zext");
        assert!(mlkem.witness.stats.imm_mul_folded >= 6, "mlkem imul imm");
        assert_eq!(simd.witness.stats.avx2_xor32_loops, 1);
        assert_eq!(simd.witness.stats.avx2_add32_8x_loops, 1);
        assert_eq!(simd.witness.isa_required, "x86_64+avx2");

        // Verify witness is strictly data-only (never fabricates verification claims!).
        let w_json = serde_json::to_string(&simd.witness).expect("serialize witness");
        assert!(!w_json.contains("independent_kernel_verified"));
        assert!(!w_json.contains("sorry"));
        assert!(!w_json.contains("theorem"));
        assert_eq!(simd.witness.trust_role, "untrusted-superopt-emitter");
    }

    #[test]
    fn superopt_avx2_vex_bytes_match_lean_superopt_sem() {
        let mut asm = TypedAsmProgram::new();
        let mut stats = SuperoptPassStats::default();
        emit_vmovdqu_load(&mut asm, Ymm::Ymm0, Gpr::Rsi, 0, &mut stats);
        emit_vmovdqu_load(&mut asm, Ymm::Ymm1, Gpr::Rdx, 0, &mut stats);
        emit_vpxor(&mut asm, Ymm::Ymm0, Ymm::Ymm0, Ymm::Ymm1, &mut stats);
        emit_vmovdqu_store(&mut asm, Gpr::Rdi, 0, Ymm::Ymm0, &mut stats);
        emit_vzeroupper(&mut asm, &mut stats);
        asm.push(SuperoptTypedInst::Base(RegAllocInst::Ret));
        let out = asm
            .encode_leaf(BranchRelaxPolicy::RelaxShort)
            .expect("encode xor kernel")
            .bytes;

        // Exact byte-for-byte match with `X86_64RegAllocSuperoptSem.avx2Xor32KernelBytes`!
        let expected_xor: [u8; 20] = [
            0xc5, 0xfe, 0x6f, 0x06,
            0xc5, 0xfe, 0x6f, 0x0a,
            0xc5, 0xfd, 0xef, 0xc1,
            0xc5, 0xfe, 0x7f, 0x07,
            0xc5, 0xf8, 0x77,
            0xc3,
        ];
        assert_eq!(out.as_slice(), &expected_xor);
        assert_eq!(stats.avx2_instructions_emitted, 5);

        let mut asm_add = TypedAsmProgram::new();
        emit_vmovdqu_load(&mut asm_add, Ymm::Ymm0, Gpr::Rsi, 0, &mut stats);
        emit_vmovdqu_load(&mut asm_add, Ymm::Ymm1, Gpr::Rdx, 0, &mut stats);
        emit_vpaddd(&mut asm_add, Ymm::Ymm0, Ymm::Ymm0, Ymm::Ymm1, &mut stats);
        emit_vmovdqu_store(&mut asm_add, Gpr::Rdi, 0, Ymm::Ymm0, &mut stats);
        emit_vzeroupper(&mut asm_add, &mut stats);
        asm_add.push(SuperoptTypedInst::Base(RegAllocInst::Ret));
        let out_add = asm_add
            .encode_leaf(BranchRelaxPolicy::RelaxShort)
            .expect("encode add kernel")
            .bytes;

        // Exact byte-for-byte match with `X86_64RegAllocSuperoptSem.avx2Add32x8KernelBytes`!
        let expected_add: [u8; 20] = [
            0xc5, 0xfe, 0x6f, 0x06,
            0xc5, 0xfe, 0x6f, 0x0a,
            0xc5, 0xfd, 0xfe, 0xc1,
            0xc5, 0xfe, 0x7f, 0x07,
            0xc5, 0xf8, 0x77,
            0xc3,
        ];
        assert_eq!(out_add.as_slice(), &expected_add);
    }

    #[test]
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    fn superopt_nested_break_if_guarded() {
        let src = r#"
@pre writable_const 0 32
@pre readable_const 1 32
fn nested_break(buf.u8 %dst, buf.u8 %src, %stop: i64, %last: i64) -> i64 {
  %zero = const 0
  %yes = const 2
  %n = const 32
  let mut %total = const 0
  if %zero {
    for %k in 0..%n {
      %a = buf.load.u8 %src, %k
      %b = buf.load.u8 %src, %k
      %x = i64.xor %a, %b
      buf.store.u8 %dst, %k, %x
    }
  } else {
  }
  for %i in 0..%n {
    for %j in 0..%n {
      break_if %zero
      %hit = i64.eq %j, %stop
      break_if %hit
      %total = i64.add %total, 1
    }
    %total = i64.add %total, 100
    %end = i64.eq %i, %last
    if %end {
      break_if %yes
    } else {
    }
  }
  ret %total
}
"#;
        let artifact = compile_store_world_ssa_superopt(src, None).expect("compile nested break");
        assert!(artifact.witness.simd_sites.is_empty());
        let bad = "fn bad(%c: i64) -> i64 {\n  break_if %c\n  ret %c\n}\n";
        let error = compile_store_world_ssa_superopt(bad, None).expect_err("out-of-loop break");
        assert_eq!(error.code, "E_SW_BREAK_OUTSIDE_LOOP");

        let dir = create_private_superopt_temp_dir("noble-break").expect("create private test dir");
        std::fs::write(dir.join("nested.so"), artifact.elf_bytes).expect("write ELF");
        let harness = r#"
#include "zen5_guard.c"
int main(void) {
    void *runner = runner_open("./nested.so", "nested_break", 32, 32);
    if (!runner) return 1;
    for (int stop = 0; stop < 80; ++stop) {
        for (int last = 0; last < 80; ++last) {
            int clobber;
            int64_t got = runner_exec(runner, NULL, NULL, NULL, NULL, stop, last, &clobber);
            int want = (100 + (stop < 32 ? stop : 32)) * (last < 32 ? last + 1 : 32);
            if (got != want || clobber) return 2;
        }
    }
    runner_close(runner);
    return 0;
}
"#;
        std::fs::write(dir.join("check.c"), harness).expect("write harness");
        let build = Command::new(find_clang_binary())
            .current_dir(&dir)
            .arg("-I")
            .arg(repo_root().join("tools/pqc-silicon-harness"))
            .args(["-O2", "check.c", "-ldl", "-o", "check"])
            .status()
            .expect("build harness");
        assert!(build.success());
        let run = Command::new(dir.join("check"))
            .current_dir(&dir)
            .status()
            .expect("run harness");
        std::fs::remove_dir_all(dir).expect("clean test directory");
        assert!(run.success(), "nested break parity: {run}");
    }

    #[test]
    fn superopt_live_zen5_prot_none_6000_calls_zero_mismatches() {
        let report = run_superopt_guarded_silicon_parity(&repo_root())
            .expect("live Zen 5 PROT_NONE guarded parity");
        assert!(
            report.total_calls >= 5_000,
            "must execute >= 5,000 live Zen 5 parity calls, got {}",
            report.total_calls
        );
        assert_eq!(
            report.total_mismatches, 0,
            "expected 0 silicon parity mismatches: {report:#?}"
        );
        assert_eq!(
            report.total_clobbers, 0,
            "expected 0 System V callee-saved/RSP clobbers: {report:#?}"
        );
        eprintln!("=== Zen 5 PROT_NONE Superopt + AVX2 Parity Report ({} calls) ===", report.total_calls);
        for k in &report.kernels {
            eprintln!(
                "  {:<24} calls={:<5} base={}B opt={}B ({:+.1}%) base={:.1}ns opt={:.1}ns ({:.2}x) avx2_insns={}",
                k.kernel_name,
                k.calls_executed,
                k.baseline_text_len,
                k.superopt_text_len,
                -k.size_reduction_pct,
                k.baseline_ns_per_call,
                k.superopt_ns_per_call,
                k.speedup_ratio,
                k.avx2_instructions,
            );
        }
    }

    #[test]
    fn superopt_add32x8_mirror_spilled_src2_forward_overlap_guard_parity() {
        // Construct a 4-arg kernel whose `Add32x8` loop has a conditional mirror store
        // (`mirror_dst_slot` = `%mdst`) and high live register pressure across the loop so
        // `src2_slot` (`%src2`, arg 2) spills to the stack (`SlotLoc::Stack`) while `%mdst`
        // (arg 3) remains in a GPR (`SlotLoc::Reg`), triggering the exact P1-4 branch
        // (`!no_ov_m && md_r != Rax && s2_c == Gpr::Rax`).
        const KERNEL_NSSA: &str = r#"
@pre writable_const 0 64
@pre readable_const 1 64
@pre readable_const 2 64
@pre writable_const 3 64
fn superopt_spilled_src2_mirror_add(buf.u8 %dst, buf.u8 %src1, buf.u8 %src2, buf.u8 %mdst) -> i64 {
  %c0 = const 0
  %c1 = const 1
  %c2 = const 2
  %c4 = const 4
  %c8 = const 8
  %c12 = const 12
  %c16 = const 16
  %c20 = const 20
  %c24 = const 24
  %c28 = const 28
  %c32 = const 32
  %c36 = const 36
  %c40 = const 40
  %c44 = const 44
  %m60 = const 60
  %m32 = const 0xffffffff

  // Create 12 independent loaded scalars (cannot be folded as FoldedAddr!) live across the
  // SIMD loop + repeated hot uses of %mdst so %mdst stays in a GPR while %src2 spills to stack.
  %h0 = buf.load.u32 %src1, %c0
  %h1 = buf.load.u32 %src1, %c4
  %h2 = buf.load.u32 %src1, %c8
  %h3 = buf.load.u32 %src1, %c12
  %h4 = buf.load.u32 %src1, %c16
  %h5 = buf.load.u32 %src1, %c20
  %h6 = buf.load.u32 %src1, %c24
  %h7 = buf.load.u32 %src1, %c28
  %h8 = buf.load.u32 %src1, %c32
  %h9 = buf.load.u32 %src1, %c36
  %h10 = buf.load.u32 %src1, %c40
  %h11 = buf.load.u32 %src1, %c44
  %cond = i64.or %c1, %c0

  // Reference %mdst before and after the loop so its spill priority strictly beats %src2.
  %pre_m = buf.load.u32 %mdst, %c0

  for %i in 0..%c16 {
    %sh = i64.shl %i, %c2
    %off = i64.and %sh, %m60
    %a = buf.load.u32 %src1, %off
    %b = buf.load.u32 %src2, %off
    %sum = i64.add %a, %b
    %out_w = i64.and %sum, %m32
    buf.store.u32 %dst, %off, %out_w
    if %cond {
      buf.store.u32 %mdst, %off, %out_w
    } else {
    }
  }

  // Keep %h0..%h11 and %mdst hot inside a post-loop so their register-allocation priority
  // strictly beats %src2 (which is only touched once at the SIMD loop), forcing %src2 to spill
  // to `SlotLoc::Stack` while %mdst stays in `SlotLoc::Reg`!
  let mut %acc = 0
  for %j0 in 0..%c1 {
    for %j1 in 0..%c2 {
      for %j2 in 0..%c4 {
        %m0 = buf.load.u32 %mdst, %c0
        %m1 = buf.load.u32 %mdst, %c8
        %acc = i64.xor %acc, %h0
        %acc = i64.add %acc, %h0
        %acc = i64.xor %acc, %h1
        %acc = i64.add %acc, %h1
        %acc = i64.xor %acc, %h2
        %acc = i64.add %acc, %h2
        %acc = i64.xor %acc, %h3
        %acc = i64.add %acc, %h3
        %acc = i64.xor %acc, %h4
        %acc = i64.add %acc, %h4
        %acc = i64.xor %acc, %h5
        %acc = i64.add %acc, %h5
        %acc = i64.xor %acc, %h6
        %acc = i64.add %acc, %h6
        %acc = i64.xor %acc, %h7
        %acc = i64.add %acc, %h7
        %acc = i64.xor %acc, %h8
        %acc = i64.add %acc, %h8
        %acc = i64.xor %acc, %h9
        %acc = i64.add %acc, %h9
        %acc = i64.xor %acc, %h10
        %acc = i64.add %acc, %h10
        %acc = i64.xor %acc, %h11
        %acc = i64.add %acc, %h11
        %acc = i64.xor %acc, %m0
        %acc = i64.xor %acc, %m1
        %acc = i64.xor %acc, %pre_m
      }
    }
  }
  ret %acc
}
"#;
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let prog = parse_store_world_ssa(KERNEL_NSSA, &reg).expect("parse kernel");
        let plan = build_superopt_plan(&prog).expect("build superopt plan");

        // Confirm the exact P1-4 trigger conditions are satisfied:
        // 1. Add32x8 with mirror_dst_slot matched
        let (src2_slot, md_slot) = plan
            .simd_loops
            .values()
            .find_map(|p| match *p {
                SimdLoopPlan::Add32x8 {
                    src2_slot,
                    mirror_dst_slot: Some(md_slot),
                    ..
                } => Some((src2_slot, md_slot)),
                _ => None,
            })
            .expect("expected Add32x8 with conditional mirror_dst_slot");
        assert!(
            matches!(plan.slot_locs[src2_slot], SlotLoc::Stack(_)),
            "regression test must spill src2_slot (got {:?})",
            plan.slot_locs[src2_slot]
        );
        assert!(
            matches!(plan.slot_locs[md_slot], SlotLoc::Reg(_)),
            "regression test must keep mirror_dst_slot in a GPR (got {:?})",
            plan.slot_locs[md_slot]
        );

        let base = compile_store_world_regalloc(&prog).expect("compile baseline");
        let opt = compile_store_world_ssa_superopt(KERNEL_NSSA, None).expect("compile superopt");
        assert_eq!(opt.witness.stats.avx2_add32_8x_loops, 1);
        assert_eq!(opt.witness.simd_sites.len(), 1);
        assert_eq!(
            opt.witness.simd_sites[0].kind,
            SuperoptSimdKind::Add32x8WithCondMirror
        );
        assert!(
            opt.witness.simd_sites[0].runtime_alias_guarded,
            "mirror_dst vs spilled src2 must be runtime alias guarded"
        );

        // Live AMD Zen 5 PROT_NONE + poisoned-stack parity harness sweeping ALL forward-overlap
        // deltas `mirror_dst - src2 ∈ 0..=32` (specifically catching 1..=31 where missing guard
        // miscompiles!).
        let tmp_dir = create_private_superopt_temp_dir("noble-p1-4-spilled-src2-guard")
            .expect("create private test dir");

        let base_bin = tmp_dir.join("base.bin");
        let opt_bin = tmp_dir.join("opt.bin");
        let tramp_s = tmp_dir.join("tramp.S");
        let harness_c = tmp_dir.join("harness.c");
        let exe = tmp_dir.join("p1_4_parity");

        std::fs::write(&base_bin, &base.text_bytes).expect("write base");
        std::fs::write(&opt_bin, &opt.text_bytes).expect("write opt");
        std::fs::write(&tramp_s, ZEN5_ABI_TRAMPOLINE_ASM).expect("write tramp");

        let c_src = r#"
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

extern uint64_t call_abi_checked(
    void *fn, uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3, uint64_t *clob
);

static uint8_t *alloc_guarded(size_t pages_bytes) {
    size_t total = 4096 + pages_bytes + 4096;
    uint8_t *b = mmap(NULL, total, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (b == MAP_FAILED) { perror("mmap"); exit(2); }
    if (mprotect(b, 4096, PROT_NONE) != 0) exit(2);
    if (mprotect(b + 4096 + pages_bytes, 4096, PROT_NONE) != 0) exit(2);
    return b + 4096;
}

static void *load_rx(const char *path) {
    FILE *f = fopen(path, "rb");
    if (!f) exit(2);
    fseek(f, 0, SEEK_END);
    long n = ftell(f);
    rewind(f);
    size_t pages = (((size_t)n + 4095) / 4096) * 4096;
    uint8_t *p = alloc_guarded(pages);
    memset(p, 0xCC, pages);
    if (fread(p, 1, (size_t)n, f) != (size_t)n) exit(2);
    fclose(f);
    if (mprotect(p, pages, PROT_READ | PROT_EXEC) != 0) exit(2);
    return p;
}

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    void *fn_base = load_rx(argv[1]);
    void *fn_opt  = load_rx(argv[2]);

    uint8_t *dst_b  = alloc_guarded(4096);
    uint8_t *dst_o  = alloc_guarded(4096);
    uint8_t *src1   = alloc_guarded(4096);
    uint8_t *shared_b = alloc_guarded(4096);
    uint8_t *shared_o = alloc_guarded(4096);

    uint64_t mismatches = 0, clobbers = 0, calls = 0;
    for (int trial = 0; trial < 32; trial++) {
        for (int delta = 0; delta <= 36; delta++) {
            for (int k = 0; k < 256; k++) {
                src1[k] = (uint8_t)((k * 37 + trial * 13 + 7) & 0xff);
                uint8_t v = (uint8_t)((k * 53 + delta * 11 + trial * 5 + 1) & 0xff);
                shared_b[k] = v;
                shared_o[k] = v;
            }
            memset(dst_b, 0xAA, 128);
            memset(dst_o, 0xAA, 128);

            uint64_t clob_b = 0, clob_o = 0;
            uint64_t rb = call_abi_checked(
                fn_base,
                (uint64_t)(uintptr_t)dst_b,
                (uint64_t)(uintptr_t)src1,
                (uint64_t)(uintptr_t)shared_b,
                (uint64_t)(uintptr_t)(shared_b + delta),
                &clob_b
            );
            uint64_t ro = call_abi_checked(
                fn_opt,
                (uint64_t)(uintptr_t)dst_o,
                (uint64_t)(uintptr_t)src1,
                (uint64_t)(uintptr_t)shared_o,
                (uint64_t)(uintptr_t)(shared_o + delta),
                &clob_o
            );
            calls++;
            if (clob_b != 0 || clob_o != 0) clobbers++;
            if (rb != ro || memcmp(dst_b, dst_o, 128) != 0 || memcmp(shared_b, shared_o, 256) != 0) {
                if (mismatches < 5) {
                    fprintf(stderr, "MISMATCH trial=%d delta=%d rb=0x%llx ro=0x%llx\n",
                        trial, delta, (unsigned long long)rb, (unsigned long long)ro);
                }
                mismatches++;
            }
        }
    }
    printf("CALLS=%llu MISMATCHES=%llu CLOBBERS=%llu\n",
        (unsigned long long)calls,
        (unsigned long long)mismatches,
        (unsigned long long)clobbers);
    return (mismatches == 0 && clobbers == 0) ? 0 : 1;
}
"#;
        std::fs::write(&harness_c, c_src).expect("write harness.c");

        let cc = std::env::var("CC")
            .ok()
            .filter(|s| !s.trim().is_empty())
            .unwrap_or_else(|| {
                let nix_clang =
                    "/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang";
                if std::path::Path::new(nix_clang).is_file() {
                    nix_clang.to_string()
                } else {
                    "cc".to_string()
                }
            });
        let comp = std::process::Command::new(&cc)
            .args(["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"])
            .arg(&harness_c)
            .arg(&tramp_s)
            .arg("-o")
            .arg(&exe)
            .output()
            .expect("compile harness");
        assert!(
            comp.status.success(),
            "harness compile failed: {}",
            String::from_utf8_lossy(&comp.stderr)
        );
        let run = std::process::Command::new(&exe)
            .arg(&base_bin)
            .arg(&opt_bin)
            .output()
            .expect("run harness");
        assert!(
            run.status.success(),
            "P1-4 spilled-src2 mirror forward-overlap parity failed:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&run.stdout),
            String::from_utf8_lossy(&run.stderr)
        );
        assert_eq!(
            String::from_utf8_lossy(&run.stdout).trim(),
            "CALLS=1184 MISMATCHES=0 CLOBBERS=0"
        );
        let _ = std::fs::remove_dir_all(&tmp_dir);
    }

    #[test]
    fn p2_3_detect_simd_loop_rejects_iter_slot_as_mirror_cond_dst_or_src() {
        let mut consts = BTreeMap::new();
        consts.insert(10usize, 2u64);
        consts.insert(11usize, 0xffff_ffffu64);
        consts.insert(12usize, 16u64);
        let count_slot = 12usize;
        let iter_slot = 0usize;
        let run_detect = |body: &StoreWorldStmt| {
            let mut reads: BTreeMap<usize, usize> = BTreeMap::new();
            count_slot_reads(body, &mut reads);
            detect_simd_loop(count_slot, iter_slot, body, &consts, &reads)
        };

        let make_add_body = |s1: usize, s2: usize, dst: usize, mirror_cond: Option<usize>, mirror_dst: Option<usize>| {
            let mut stmts = vec![
                StoreWorldStmt::BinOp {
                    op: ScalarBinOp::Shl,
                    dst: 20,
                    lhs: iter_slot,
                    rhs: 10,
                },
                StoreWorldStmt::Load {
                    rc: MemRegionClass::Ram,
                    width: LoadWidth::U32,
                    dst: 21,
                    base: s1,
                    idx: 20,
                },
                StoreWorldStmt::Load {
                    rc: MemRegionClass::Ram,
                    width: LoadWidth::U32,
                    dst: 22,
                    base: s2,
                    idx: 20,
                },
                StoreWorldStmt::BinOp {
                    op: ScalarBinOp::Add,
                    dst: 23,
                    lhs: 21,
                    rhs: 22,
                },
                StoreWorldStmt::BinOp {
                    op: ScalarBinOp::Band,
                    dst: 24,
                    lhs: 23,
                    rhs: 11,
                },
                StoreWorldStmt::Store {
                    rc: MemRegionClass::Ram,
                    width: StoreWidth::U32,
                    base: dst,
                    idx: 20,
                    val: 24,
                },
            ];
            if let (Some(mc), Some(md)) = (mirror_cond, mirror_dst) {
                stmts.push(StoreWorldStmt::IfNz {
                    cond: mc,
                    then_body: Box::new(StoreWorldStmt::Store {
                        rc: MemRegionClass::Ram,
                        width: StoreWidth::U32,
                        base: md,
                        idx: 20,
                        val: 24,
                    }),
                    else_body: Box::new(StoreWorldStmt::Nop),
                });
            }
            stmts
                .into_iter()
                .rev()
                .reduce(|acc, st| StoreWorldStmt::Pair(Box::new(st), Box::new(acc)))
                .unwrap()
        };

        // Positive control: distinct slots -> detected as Add32x8
        let good = make_add_body(1, 2, 3, Some(4), Some(5));
        assert!(matches!(run_detect(&good), Some(SimdLoopPlan::Add32x8 { .. })));

        // Negative controls (P2-3): iter_slot as mirror_cond (`if %i { store ... }`), mirror_dst, dst, s1, s2 MUST fall back to scalar!
        for (label, bad) in [
            ("mirror_cond == iter_slot", make_add_body(1, 2, 3, Some(iter_slot), Some(5))),
            ("mirror_dst == iter_slot", make_add_body(1, 2, 3, Some(4), Some(iter_slot))),
            ("dst == iter_slot", make_add_body(1, 2, iter_slot, Some(4), Some(5))),
            ("src1 == iter_slot", make_add_body(iter_slot, 2, 3, None, None)),
            ("src2 == iter_slot", make_add_body(1, iter_slot, 3, None, None)),
        ] {
            assert!(
                run_detect(&bad).is_none(),
                "Add32x8 MUST fall back to scalar when {label}"
            );
        }

        // Copy32 negative controls: iter_slot as src or dst MUST fall back to scalar!
        let make_copy_body = |src: usize, dst: usize| {
            StoreWorldStmt::Pair(
                Box::new(StoreWorldStmt::BinOp {
                    op: ScalarBinOp::Shl,
                    dst: 20,
                    lhs: iter_slot,
                    rhs: 10,
                }),
                Box::new(StoreWorldStmt::Pair(
                    Box::new(StoreWorldStmt::Load {
                        rc: MemRegionClass::Ram,
                        width: LoadWidth::U32,
                        dst: 21,
                        base: src,
                        idx: 20,
                    }),
                    Box::new(StoreWorldStmt::Store {
                        rc: MemRegionClass::Ram,
                        width: StoreWidth::U32,
                        base: dst,
                        idx: 20,
                        val: 21,
                    }),
                )),
            )
        };
        assert!(matches!(
            run_detect(&make_copy_body(1, 2)),
            Some(SimdLoopPlan::Copy32 { .. })
        ));
        assert!(
            run_detect(&make_copy_body(iter_slot, 2)).is_none(),
            "Copy32 MUST fall back to scalar when src == iter_slot"
        );
        assert!(
            run_detect(&make_copy_body(1, iter_slot)).is_none(),
            "Copy32 MUST fall back to scalar when dst == iter_slot"
        );
    }

    #[test]
    fn p2_1_copy32_rejects_unaligned_disp_and_mask_overflow() {
        let iter_slot = 0usize;
        let src_slot = 1usize;
        let dst_slot = 2usize;
        let shl_const_slot = 10usize;
        let count_slot = 11usize;
        let disp_slot = 12usize;
        let mask2_slot = 13usize;
        let mask1_slot = 14usize;

        let make_copy_disp_body = |with_mask1: bool| {
            let mut stmts = vec![StoreWorldStmt::BinOp {
                op: ScalarBinOp::Shl,
                dst: 20,
                lhs: iter_slot,
                rhs: shl_const_slot,
            }];
            let off_slot = if with_mask1 {
                stmts.push(StoreWorldStmt::BinOp {
                    op: ScalarBinOp::Band,
                    dst: 21,
                    lhs: 20,
                    rhs: mask1_slot,
                });
                21
            } else {
                20
            };
            stmts.push(StoreWorldStmt::Load {
                rc: MemRegionClass::Ram,
                width: LoadWidth::U32,
                dst: 22,
                base: src_slot,
                idx: off_slot,
            });
            stmts.push(StoreWorldStmt::BinOp {
                op: ScalarBinOp::Add,
                dst: 23,
                lhs: off_slot,
                rhs: disp_slot,
            });
            stmts.push(StoreWorldStmt::BinOp {
                op: ScalarBinOp::Band,
                dst: 24,
                lhs: 23,
                rhs: mask2_slot,
            });
            stmts.push(StoreWorldStmt::Store {
                rc: MemRegionClass::Ram,
                width: StoreWidth::U32,
                base: dst_slot,
                idx: 24,
                val: 22,
            });
            stmts
                .into_iter()
                .rev()
                .reduce(|acc, st| StoreWorldStmt::Pair(Box::new(st), Box::new(acc)))
                .expect("non-empty Copy32 body")
        };

        let run_case = |with_mask1: bool, mask1: u64, disp: u64, mask2: u64| {
            let mut consts = BTreeMap::new();
            consts.insert(shl_const_slot, 2u64);
            consts.insert(count_slot, 8u64);
            consts.insert(disp_slot, disp);
            consts.insert(mask2_slot, mask2);
            consts.insert(mask1_slot, mask1);
            let body = make_copy_disp_body(with_mask1);
            let mut reads = BTreeMap::new();
            count_slot_reads(&body, &mut reads);
            detect_simd_loop(count_slot, iter_slot, &body, &consts, &reads)
        };

        // Positive control: 4-byte-aligned disp = 16 with mask2 = 60 (`60 + 4 = 64 >= 16 + 32`).
        assert_eq!(
            run_case(true, 28, 16, 60),
            Some(SimdLoopPlan::Copy32 {
                dst_slot,
                dst_disp: 16,
                src_slot,
                iter_slot,
                chunks: 1,
            })
        );

        // Negative control (P2-1a): unaligned `disp_u64 = 1` (and 2, 3) with `mask2 = 60` MUST
        // NOT vectorize because `((i << 2) + disp) & 60` truncates the low 2 bits in scalar IR.
        for bad_disp in [1u64, 2u64, 3u64, 5u64] {
            assert!(
                run_case(false, 28, bad_disp, 60).is_none(),
                "Copy32 MUST reject unaligned dst displacement disp={bad_disp}"
            );
        }

        // End-to-end compile check: unaligned disp = 1 in full `.nssa` pipeline stays scalar
        // (zero AVX2 Copy32 sites emitted).
        const UNALIGNED_DISP_KERNEL_NSSA: &str = r#"
@pre writable_const 0 64
@pre writable_const 1 64
fn p2_1_unaligned_copy32(buf.u8 %dst, buf.u8 %src, %unused2: i64, %unused3: i64) -> i64 {
  %c2 = const 2
  %c8 = const 8
  %c1 = const 1
  %m60 = const 60
  for %i in 0..%c8 {
    %off = i64.shl %i, %c2
    %v = buf.load.u32 %src, %off
    %doff = i64.add %off, %c1
    %dmask = i64.and %doff, %m60
    buf.store.u32 %dst, %dmask, %v
  }
  %z = const 0
  ret %z
}
"#;
        let opt = compile_store_world_ssa_superopt(UNALIGNED_DISP_KERNEL_NSSA, None)
            .expect("compile unaligned-disp Copy32 kernel");
        assert_eq!(
            opt.witness.stats.avx2_copy32_loops, 0,
            "unaligned disp=1 Copy32 loop MUST NOT be vectorized"
        );
        assert!(
            opt.witness.simd_sites.is_empty(),
            "unaligned disp=1 Copy32 loop MUST emit zero SIMD sites"
        );

        // Negative control (P2-1b): `mask == u64::MAX - 3` in both `match_u32_offset` (`mask`)
        // and `Copy32` (`mask2`) MUST NOT panic/overflow and MUST reject vectorization.
        let overflow_mask = u64::MAX - 3;
        assert!(
            run_case(true, overflow_mask, 0, 60).is_none(),
            "match_u32_offset MUST fail closed without overflow on mask == u64::MAX - 3"
        );
        assert!(
            run_case(false, 28, 0, overflow_mask).is_none(),
            "Copy32 MUST fail closed without overflow on mask2 == u64::MAX - 3"
        );
    }

    #[test]
    fn p2_4_copy32_rejects_disp_plus_span_i32_overflow() {
        let dst_slot = 0usize;
        let src_slot = 1usize;
        let iter_slot = 4usize;
        let shl_const_slot = 10usize;
        let count_slot = 11usize;
        let disp_slot = 12usize;
        let mask2_slot = 13usize;

        let body = [
            StoreWorldStmt::BinOp {
                op: ScalarBinOp::Shl,
                dst: 20,
                lhs: iter_slot,
                rhs: shl_const_slot,
            },
            StoreWorldStmt::Load {
                rc: MemRegionClass::Ram,
                width: LoadWidth::U32,
                dst: 22,
                base: src_slot,
                idx: 20,
            },
            StoreWorldStmt::BinOp {
                op: ScalarBinOp::Add,
                dst: 23,
                lhs: 20,
                rhs: disp_slot,
            },
            StoreWorldStmt::BinOp {
                op: ScalarBinOp::Band,
                dst: 24,
                lhs: 23,
                rhs: mask2_slot,
            },
            StoreWorldStmt::Store {
                rc: MemRegionClass::Ram,
                width: StoreWidth::U32,
                base: dst_slot,
                idx: 24,
                val: 22,
            },
        ]
        .into_iter()
        .rev()
        .reduce(|acc, st| StoreWorldStmt::Pair(Box::new(st), Box::new(acc)))
        .expect("non-empty Copy32 body");

        let mut reads = BTreeMap::new();
        count_slot_reads(&body, &mut reads);

        let run_case = |count: u64, disp: u64, mask2: u64| {
            let mut consts = BTreeMap::new();
            consts.insert(shl_const_slot, 2u64);
            consts.insert(count_slot, count);
            consts.insert(disp_slot, disp);
            consts.insert(mask2_slot, mask2);
            detect_simd_loop(count_slot, iter_slot, &body, &consts, &reads)
        };

        // Exact P2-4 repro: `disp_u64 = 0x7fff_fffc`, `count = 16`, `mask2 = 0xffff_fffc`.
        // `disp_u64` alone fits in `i32`, and `mask2 + 4 = 2^32 >= 0x7fff_fffc + 64`,
        // but chunk 1's `dst_disp + 32` would overflow signed `i32`!
        assert!(
            run_case(16, 0x7fff_fffc, 0xffff_fffc).is_none(),
            "Copy32 MUST reject disp=0x7fff_fffc, count=16, mask2=0xffff_fffc (i32 overflow)"
        );
        // Tight boundary: `0x7fff_ffc0 + 64 = 0x8000_0000` (1 past i32::MAX) MUST reject.
        assert!(
            run_case(16, 0x7fff_ffc0, 0xffff_fffc).is_none(),
            "Copy32 MUST reject disp+span == 0x8000_0000 (exceeds i32::MAX)"
        );
        // Tight positive control: `0x7fff_ffbc + 64 = 0x7fff_fffc <= i32::MAX` fits in i32.
        assert_eq!(
            run_case(16, 0x7fff_ffbc, 0x7fff_fffc),
            Some(SimdLoopPlan::Copy32 {
                dst_slot,
                dst_disp: 0x7fff_ffbc,
                src_slot,
                iter_slot,
                chunks: 2,
            })
        );

        // End-to-end compile check: `disp = 0x7fff_fffc, count = 16, mask2 = 0xffff_fffc`
        // MUST fail closed to scalar without panicking or wrapping signed `i32`.
        const OVERFLOW_DISP_COPY32_NSSA: &str = r#"
@pre writable_const 0 4294967296
@pre writable_const 1 64
fn p2_4_overflow_disp_copy32(buf.u8 %dst, buf.u8 %src, %unused2: i64, %unused3: i64) -> i64 {
  %c2 = const 2
  %c16 = const 16
  %disp = const 2147483644
  %mask2 = const 4294967292
  for %i in 0..%c16 {
    %off = i64.shl %i, %c2
    %v = buf.load.u32 %src, %off
    %doff = i64.add %off, %disp
    %dmask = i64.and %doff, %mask2
    buf.store.u32 %dst, %dmask, %v
  }
  %z = const 0
  ret %z
}
"#;
        let opt = compile_store_world_ssa_superopt(OVERFLOW_DISP_COPY32_NSSA, None)
            .expect("compile overflow-disp Copy32 kernel without panic");
        assert_eq!(
            opt.witness.stats.avx2_copy32_loops, 0,
            "overflow-disp Copy32 loop MUST NOT be vectorized"
        );
        assert!(
            opt.witness.simd_sites.is_empty(),
            "overflow-disp Copy32 loop MUST emit zero SIMD sites"
        );
    }

    #[test]
    fn superopt_rotate_and_32bit_peephole_bytes_and_soundness_controls() {
        // 1. Exact x86-64 hardware byte encodings for rol64/ror64/rol32/ror32/rol64_cl/add32/imul32.
        let mut asm = TypedAsmProgram::new();
        emit_rol64_imm(&mut asm, Gpr::Rax, 1); // 48 d1 c0
        emit_rol64_imm(&mut asm, Gpr::R8, 63); // 49 d1 c8 (ror r8, 1)
        emit_rol64_imm(&mut asm, Gpr::Rdi, 13); // 48 c1 c7 0d
        emit_rol64_cl(&mut asm, Gpr::R12); // 49 d3 c4
        emit_rol32_imm(&mut asm, Gpr::Rax, 1); // d1 c0
        emit_rol32_imm(&mut asm, Gpr::R9, 31); // 41 d1 c9 (ror r9d, 1)
        emit_rol32_imm(&mut asm, Gpr::Rdx, 16); // c1 c2 10
        emit_alu32_rr(&mut asm, AluOp::Add, Gpr::Rax, Gpr::Rsi); // 01 f0
        emit_imul32_rri(&mut asm, Gpr::Rax, Gpr::Rdi, -58_728_449i32); // 69 c7 ...
        let bytes = asm
            .encode_leaf(BranchRelaxPolicy::RelaxShort)
            .expect("encode rotate/32-bit peepholes")
            .bytes;
        let expected_imm = (-58_728_449i32).to_le_bytes();
        let mut expected = vec![
            0x48, 0xd1, 0xc0, // rol rax, 1
            0x49, 0xd1, 0xc8, // ror r8, 1
            0x48, 0xc1, 0xc7, 0x0d, // rol rdi, 13
            0x49, 0xd3, 0xc4, // rol r12, cl
            0xd1, 0xc0, // rol eax, 1
            0x41, 0xd1, 0xc9, // ror r9d, 1
            0xc1, 0xc2, 0x10, // rol edx, 16
            0x01, 0xf0, // add eax, esi
            0x69, 0xc7, // imul eax, edi, imm32
        ];
        expected.extend_from_slice(&expected_imm);
        assert_eq!(bytes, expected);

        // 2. ChaCha20 & Keccak-f[1600] must trigger hardware rol32 & rol64 fusions!
        let root = repo_root();
        let chacha_src = std::fs::read_to_string(root.join("kernels/crypto/chacha20_block.nssa"))
            .expect("read chacha");
        let chacha = compile_store_world_ssa_superopt(&chacha_src, None).expect("superopt chacha");
        assert_eq!(
            chacha.witness.stats.rol32_fusions, 4,
            "chacha20_block must fuse all 4 quarter-round 32-bit rotates (got {})",
            chacha.witness.stats.rol32_fusions
        );
        assert!(
            chacha.witness.stats.alu32_wrap_folded >= 4,
            "chacha20_block must fuse >= 4 masked 32-bit adds (got {})",
            chacha.witness.stats.alu32_wrap_folded
        );

        let keccak_src = std::fs::read_to_string(root.join("kernels/crypto/keccak_f1600.nssa"))
            .expect("read keccak");
        let keccak = compile_store_world_ssa_superopt(&keccak_src, None).expect("superopt keccak");
        assert_eq!(
            keccak.witness.stats.rol64_fusions, 12,
            "keccak_f1600 must fuse 10 theta rol64-imm + 2 rho rol64-cl sites (got {})",
            keccak.witness.stats.rol64_fusions
        );

        // 3. Negative control: arbitrary 64-bit arg doing `((x << 12) & 0xffffffff) | (x >> 20)`
        // MUST NOT fuse into `rol r32, 12` because upper 32 bits of `x` are NOT proven zero!
        const NON_U32_ARG_NSSA: &str = r#"
fn neg_ctrl_non_u32_rot(buf.u8 %unused0, buf.u8 %unused1, %x: i64, %unused3: i64) -> i64 {
  %c12 = const 12
  %c20 = const 20
  %m32 = const 0xffffffff
  %l = i64.shl %x, %c12
  %lm = i64.and %l, %m32
  %r = i64.shr %x, %c20
  %out = i64.or %lm, %r
  ret %out
}
"#;
        let neg_u32 = compile_store_world_ssa_superopt(NON_U32_ARG_NSSA, None)
            .expect("compile non-u32 negative control");
        assert_eq!(
            neg_u32.witness.stats.rol32_fusions, 0,
            "non-u32 64-bit arg MUST NOT fuse into rol r32, imm8"
        );

        // 4. Negative control: variable rotate using `xor` instead of `or` MUST NOT fuse
        // into `rol r64, cl` because `x ^ x == 0 != x` when `rot % 64 == 0`!
        const VAR_ROT_XOR_NSSA: &str = r#"
fn neg_ctrl_var_rot_xor(buf.u8 %unused0, buf.u8 %unused1, %x: i64, %rot: i64) -> i64 {
  %c64 = const 64
  %rsub = i64.sub %c64, %rot
  %l = i64.shl %x, %rot
  %r = i64.shr %x, %rsub
  %out = i64.xor %l, %r
  ret %out
}
"#;
        let neg_var_xor = compile_store_world_ssa_superopt(VAR_ROT_XOR_NSSA, None)
            .expect("compile var-rot xor negative control");
        assert_eq!(
            neg_var_xor.witness.stats.rol64_fusions, 0,
            "variable rotate with xor MUST NOT fuse into rol r64, cl"
        );

        // 5. Negative control: mutated `rot` between `rsub = 64 - rot` and `shl x, rot` MUST NOT fuse!
        const VAR_ROT_CLOBBERED_NSSA: &str = r#"
fn neg_ctrl_var_rot_mut(buf.u8 %unused0, buf.u8 %unused1, %x: i64, %rot_in: i64) -> i64 {
  %c1 = const 1
  %c64 = const 64
  let mut %rot = copy %rot_in
  %rsub = i64.sub %c64, %rot
  %rot = i64.add %rot, %c1
  %l = i64.shl %x, %rot
  %r = i64.shr %x, %rsub
  %out = i64.or %l, %r
  ret %out
}
"#;
        let neg_var_mut = compile_store_world_ssa_superopt(VAR_ROT_CLOBBERED_NSSA, None)
            .expect("compile mutated-rot negative control");
        assert_eq!(
            neg_var_mut.witness.stats.rol64_fusions, 0,
            "mutated rot between rsub and shift MUST NOT fuse into rol r64, cl"
        );
    }

    #[test]
    fn r2_p2_20_provably_no_forward_overlap_handles_i64_extremes_without_overflow() {
        let mut origins = BTreeMap::new();
        origins.insert(0, PtrOrigin { root: 0, offset: i64::MAX });
        origins.insert(1, PtrOrigin { root: 0, offset: i64::MIN });
        origins.insert(2, PtrOrigin { root: 0, offset: 0 });
        origins.insert(3, PtrOrigin { root: 0, offset: 32 });

        // Overflowing dst_off or diff MUST fail closed (false) and NEVER panic!
        assert!(!provably_no_forward_overlap(0, 16, 1, 32, &origins));
        assert!(!provably_no_forward_overlap(0, 0, 1, 32, &origins));
        assert!(!provably_no_forward_overlap(1, -1, 2, 32, &origins));
        assert!(!provably_no_forward_overlap(3, 0, 2, 0, &origins));
        assert!(!provably_no_forward_overlap(3, 0, 2, -32, &origins));

        // Normal non-overlapping case still returns true.
        assert!(provably_no_forward_overlap(3, 0, 2, 32, &origins));
        // Forward RAW overlap (diff = 16 in 1..32) returns false.
        assert!(!provably_no_forward_overlap(2, 16, 2, 32, &origins));
    }

    #[test]
    fn r2_p1_22_folded_addr_invalidates_on_base_mutation_and_ifnz_branches() {
        // Case 1: base_idx (slot 1, an arg with writes == 1) is mutated AFTER `dst = base_idx + 8`
        // and BEFORE `load(buf, dst)`. Folding dst -> (slot 1, +8) would read the mutated slot 1!
        let c8 = StoreWorldStmt::SetConst { dst: 2, imm: 8 };
        let add = StoreWorldStmt::BinOp {
            op: ScalarBinOp::Add,
            dst: 3,
            lhs: 1,
            rhs: 2,
        };
        let mutate_base = StoreWorldStmt::SetConst { dst: 1, imm: 100 };
        let load = StoreWorldStmt::Load {
            rc: MemRegionClass::Ram,
            width: LoadWidth::U8,
            dst: 4,
            base: 0,
            idx: 3,
        };
        let body_mut = StoreWorldStmt::Pair(
            Box::new(c8),
            Box::new(StoreWorldStmt::Pair(
                Box::new(add),
                Box::new(StoreWorldStmt::Pair(Box::new(mutate_base), Box::new(load))),
            )),
        );
        let mut writes = BTreeMap::new();
        let mut reads = BTreeMap::new();
        let mut consts = BTreeMap::new();
        writes.insert(1, 1);
        writes.insert(2, 1);
        writes.insert(3, 1);
        writes.insert(4, 1);
        reads.insert(0, 1);
        reads.insert(1, 1);
        reads.insert(2, 1);
        reads.insert(3, 1);
        consts.insert(2, 8);
        let mut folded = BTreeMap::new();
        find_foldable_addr_indices(&body_mut, &writes, &reads, &consts, 2, 4, &mut folded);
        assert!(
            !folded.contains_key(&3),
            "slot 3 MUST NOT fold when base_idx slot 1 is mutated before load: {folded:?}"
        );

        // Case 2: `dst = base_idx + 8` defined ONLY inside `IfNz` then-branch, used after `IfNz`.
        // When cond == 0, dst must stay 0, NOT base_idx + 8!
        let body_ifnz = StoreWorldStmt::Pair(
            Box::new(StoreWorldStmt::SetConst { dst: 2, imm: 8 }),
            Box::new(StoreWorldStmt::Pair(
                Box::new(StoreWorldStmt::IfNz {
                    cond: 1,
                    then_body: Box::new(StoreWorldStmt::BinOp {
                        op: ScalarBinOp::Add,
                        dst: 3,
                        lhs: 1,
                        rhs: 2,
                    }),
                    else_body: Box::new(StoreWorldStmt::Nop),
                }),
                Box::new(StoreWorldStmt::Load {
                    rc: MemRegionClass::Ram,
                    width: LoadWidth::U8,
                    dst: 4,
                    base: 0,
                    idx: 3,
                }),
            )),
        );
        let mut folded_ifnz = BTreeMap::new();
        find_foldable_addr_indices(&body_ifnz, &writes, &reads, &consts, 2, 4, &mut folded_ifnz);
        assert!(
            !folded_ifnz.contains_key(&3),
            "slot 3 defined inside IfNz branch MUST NOT fold for downstream use: {folded_ifnz:?}"
        );

        // Case 3: `base_idx` mutated inside `IfNz` else-branch between def and use.
        let body_ifnz_mut = StoreWorldStmt::Pair(
            Box::new(StoreWorldStmt::SetConst { dst: 2, imm: 8 }),
            Box::new(StoreWorldStmt::Pair(
                Box::new(StoreWorldStmt::BinOp {
                    op: ScalarBinOp::Add,
                    dst: 3,
                    lhs: 1,
                    rhs: 2,
                }),
                Box::new(StoreWorldStmt::Pair(
                    Box::new(StoreWorldStmt::IfNz {
                        cond: 1,
                        then_body: Box::new(StoreWorldStmt::Nop),
                        else_body: Box::new(StoreWorldStmt::SetConst { dst: 1, imm: 99 }),
                    }),
                    Box::new(StoreWorldStmt::Load {
                        rc: MemRegionClass::Ram,
                        width: LoadWidth::U8,
                        dst: 4,
                        base: 0,
                        idx: 3,
                    }),
                )),
            )),
        );
        let mut folded_ifnz_mut = BTreeMap::new();
        find_foldable_addr_indices(
            &body_ifnz_mut,
            &writes,
            &reads,
            &consts,
            2,
            4,
            &mut folded_ifnz_mut,
        );
        assert!(
            !folded_ifnz_mut.contains_key(&3),
            "slot 3 MUST NOT fold when base_idx is mutated in an IfNz branch: {folded_ifnz_mut:?}"
        );

        // Case 4: Valid straight-line fold (base_idx never mutated) STILL folds!
        let body_valid = StoreWorldStmt::Pair(
            Box::new(StoreWorldStmt::SetConst { dst: 2, imm: 8 }),
            Box::new(StoreWorldStmt::Pair(
                Box::new(StoreWorldStmt::BinOp {
                    op: ScalarBinOp::Add,
                    dst: 3,
                    lhs: 1,
                    rhs: 2,
                }),
                Box::new(StoreWorldStmt::Load {
                    rc: MemRegionClass::Ram,
                    width: LoadWidth::U8,
                    dst: 4,
                    base: 0,
                    idx: 3,
                }),
            )),
        );
        let mut writes_valid = writes.clone();
        writes_valid.insert(1, 0);
        let mut folded_valid = BTreeMap::new();
        find_foldable_addr_indices(
            &body_valid,
            &writes_valid,
            &reads,
            &consts,
            2,
            4,
            &mut folded_valid,
        );
        assert_eq!(folded_valid.get(&3), Some(&(1, 8)));
    }

    #[test]
    fn r2_p1_21_superopt_loop_backedge_liveness_covers_loop_carried_and_cond_writes() {
        // Loop body:
        //   t (slot 5) = load(buf0, iter)        -- iteration-local temp before cond write
        //   store(buf0, iter, t)
        //   if t != 0 {
        //     cond_out (slot 6) = iter           -- conditional write, writes[6] == 1, live-out!
        //   }
        //   acc (slot 7) = acc + iter            -- loop-carried read-before-write, writes[7] == 1!
        // Return cond_out + acc.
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

        let consts = BTreeMap::new();
        let hoistable_imm64 = BTreeMap::new();
        let known_u32 = BTreeSet::new();
        let fused_temps = BTreeSet::new();
        let origins = BTreeMap::new();
        let folded_addr = BTreeMap::new();
        let simd_loops = BTreeMap::new();

        let mut live = LiveStats::new(9);
        live.touch(0, 0, 1);
        live.touch(1, 0, 1);
        let ctx = LiveScanCtx {
            consts: &consts,
            hoistable_imm64: &hoistable_imm64,
            known_u32: &known_u32,
            fused_temps: &fused_temps,
            origins: &origins,
            folded_addr: &folded_addr,
            simd_loops: &simd_loops,
        };
        let mut ord = 0;
        live.scan(&full_body, 0, &ctx, &mut ord);
        let end_pos = live.pos;
        live.touch(8, end_pos, 8);
        live.finalize_loop_liveness(8);

        let loop_rec = &live.loops[0];
        let ls = loop_rec.loop_start;
        let le = loop_rec.loop_end;

        // cond_out (slot 6) MUST have first[6] <= loop_start so temp slot 5 cannot clobber it!
        assert!(
            live.first[6].unwrap() <= ls && live.last[6].unwrap() >= le,
            "cond_out slot 6 must span [{ls}, {le}], got ({:?}, {:?})",
            live.first[6],
            live.last[6]
        );
        // loop-carried acc (slot 7, writes == 1) MUST span [loop_start, loop_end]!
        assert!(
            live.first[7].unwrap() <= ls && live.last[7].unwrap() >= le,
            "loop-carried acc slot 7 must span [{ls}, {le}], got ({:?}, {:?})",
            live.first[7],
            live.last[7]
        );
        // Temp slot 5 overlaps BOTH slot 6 and slot 7!
        let i5 = (live.first[5].unwrap(), live.last[5].unwrap());
        let i6 = (live.first[6].unwrap(), live.last[6].unwrap());
        let i7 = (live.first[7].unwrap(), live.last[7].unwrap());
        assert!(intervals_overlap(i5, i6), "temp 5 {i5:?} must overlap cond_out 6 {i6:?}");
        assert!(intervals_overlap(i5, i7), "temp 5 {i5:?} must overlap acc 7 {i7:?}");
    }
}
