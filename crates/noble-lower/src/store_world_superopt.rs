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

use serde::{Deserialize, Serialize};

use noble_ssa::nssa_call_ir::{CallError, LoadWidth, ScalarBinOp};
use noble_ssa::nssa_store_world_ir::{
    MemRegionClass, StoreWidth, StoreWorldSsaProgram, StoreWorldStmt,
};
use noble_ssa::pcc_ssa::hash_pcc_text_bytes;

use crate::nssa_call_emit::package_linked_pic_elf64_so;
use crate::shared_ra::kits::x86_64::{
    backward_dead_def_elim, compact_kept_items, forward_bb_value_numbering, forward_copy_gpr,
    forward_regalloc_read_operands, invert_cc, is_fallthrough_jmp, rebuild_typed_asm_program,
    regalloc_inst_effect, remap_disp_for_base, try_compact_add1_to_inc, PeepholeInst,
    RaInstEffect as InstEffect,
};
use crate::store_world_locations::{
    location_report, EmittedLoop, ImageFacts, LocationReport, SlotLocation,
};
use crate::store_world_regalloc::{
    alu_op_and_commutative, check_for_loop_slots, compile_store_world_regalloc,
    compute_uevar_mustdef, emit_alu_reg_dst_common, emit_branch_bodies_with, emit_copy_common,
    emit_frame_prologue, emit_inc_iter_common, emit_load_slot_into_common, emit_mul_common,
    emit_set_const_common, emit_setcc_into_common, emit_shift_cl_common, emit_store_common,
    emit_store_reg_to_slot_common, emit_test_cond_common, emit_zero_iter_common, fits_i32,
    flatten_pairs, intervals_overlap, is_cmp_op, load_width_to_mem as load_width_to_mem_width,
    materialize_in_reg_common, parse_and_compile_store_world_ssa, require_leaf_store_world,
    resolve_const_or_stack_index_common, size_reduction_pct, slot_loc_checked,
    store_width_to_mem as store_width_to_mem_width, visit_if_bodies, visit_stmt_read_slots,
    CommonSlotEmitter, CommonSlotLoc, IntoCommonSlotLoc,
};
use crate::x86_typed::{
    AluOp, BranchRelaxPolicy, CondCode, DispKind, Gpr, LabelId, MemWidth, RegAllocInst, ShiftOp,
    SpillDisp, SuperoptTypedInst, TypedAsmItem, TypedAsmProgram, X86ExtEncodeError, Ymm,
};

/// Data-only schema identifier for untrusted superoptimizer witnesses.
pub const SUPEROPT_WITNESS_SCHEMA: &str = "noble-store-world-superopt-witness/v1";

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

const ENTRY_ARG_REGS: [Gpr; 6] = [Gpr::Rdi, Gpr::Rsi, Gpr::Rdx, Gpr::Rcx, Gpr::R8, Gpr::R9];

/// AVX2 SIMD vectorization pattern recognized by the superoptimizer.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum SuperoptSimdKind {
    Xor32Bytes,
    Add32x8Lanes,
    Copy32Bytes,
    Add32x8WithCondMirror,
    DynamicXor32Bytes,
    DynamicCopy32Bytes,
    ZeroFill32Bytes,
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
    #[serde(default)]
    pub mul_strength_reduced: usize,
    #[serde(default)]
    pub add_shl_folded: usize,
    #[serde(default)]
    pub redundant_zext_elided: usize,
    #[serde(default)]
    pub swar_unrolled_4x_loops: usize,
    #[serde(default)]
    pub avx2_dynamic_xor32_loops: usize,
    #[serde(default)]
    pub avx2_dynamic_copy32_loops: usize,
    #[serde(default)]
    pub avx2_zerofill32_loops: usize,
}

/// Data-only schema identifier for untrusted superoptimizer portfolio candidate witnesses.
pub const SUPEROPT_CANDIDATE_WITNESS_SCHEMA: &str = "noble-superopt-candidate-witness/v1";

/// Explicit deterministic lowering profile in the multi-candidate superoptimizer portfolio.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum LowerCandidateProfile {
    /// Register-allocating baseline (`compile_store_world_regalloc`).
    BaselineRegalloc,
    /// Full scalar superoptimization & peephole fusion (strict `x86_64` baseline ISA).
    SuperoptPeephole,
    /// Scalar superoptimization + 4x SWAR loop unrolling (high-ILP scalar loops, zero AVX2).
    SwarUnrolled4x,
    /// Full superoptimization + 4x SWAR unrolling + AVX2 256-bit SIMD vectorization.
    SimdAvx2Vectorized,
}

impl LowerCandidateProfile {
    pub const ALL: [Self; 4] = [
        Self::BaselineRegalloc,
        Self::SuperoptPeephole,
        Self::SwarUnrolled4x,
        Self::SimdAvx2Vectorized,
    ];

    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::BaselineRegalloc => "baseline_regalloc",
            Self::SuperoptPeephole => "superopt_peephole",
            Self::SwarUnrolled4x => "swar_unrolled_4x",
            Self::SimdAvx2Vectorized => "simd_avx2_vectorized",
        }
    }

    #[must_use]
    pub fn parse_profile(raw: &str) -> Option<Self> {
        match raw.trim() {
            "baseline_regalloc" | "baseline-regalloc" | "baseline" => Some(Self::BaselineRegalloc),
            "superopt_peephole" | "superopt-peephole" | "superopt" => Some(Self::SuperoptPeephole),
            "swar_unrolled_4x" | "swar-unrolled-4x" | "swar4x" => Some(Self::SwarUnrolled4x),
            "simd_avx2_vectorized" | "simd-avx2-vectorized" | "avx2" => {
                Some(Self::SimdAvx2Vectorized)
            }
            _ => None,
        }
    }
}

/// Strictly data-only structural witness emitted alongside every portfolio candidate.
/// Contains ZERO Lean code, ZERO proof terms, and ZERO verification status claims.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CandidateStructuralWitness {
    pub schema: String,
    pub trust_role: String,
    pub profile: LowerCandidateProfile,
    pub fn_name: String,
    pub ssa_blake3: String,
    pub text_blake3: String,
    pub raw_text_blake3: String,
    pub text_len: usize,
    pub static_stack_bound_bytes: usize,
    pub frame_bytes: usize,
    pub isa_required: String,
    pub peephole_fusions_total: usize,
    pub swar_unrolled_4x_loops: usize,
    pub simd_vector_sites: usize,
    pub avx2_instructions_emitted: usize,
    pub stats: SuperoptPassStats,
    pub simd_sites: Vec<SuperoptSimdSite>,
}

/// Single lowered candidate in the multi-profile superoptimizer portfolio.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct PortfolioCandidateArtifact {
    pub profile: LowerCandidateProfile,
    pub candidate_digest_blake3: String,
    pub structural_witness: CandidateStructuralWitness,
    pub artifact: SuperoptStoreWorldArtifact,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct SuperoptOptions {
    enable_swar_unroll_4x: bool,
    enable_avx2_simd: bool,
    enable_v12_peepholes: bool,
}

impl SuperoptOptions {
    const fn default_superopt() -> Self {
        Self {
            enable_swar_unroll_4x: false,
            enable_avx2_simd: true,
            enable_v12_peepholes: false,
        }
    }

    const fn for_profile(profile: LowerCandidateProfile) -> Self {
        match profile {
            LowerCandidateProfile::BaselineRegalloc => Self {
                enable_swar_unroll_4x: false,
                enable_avx2_simd: false,
                enable_v12_peepholes: false,
            },
            LowerCandidateProfile::SuperoptPeephole => Self {
                enable_swar_unroll_4x: false,
                enable_avx2_simd: false,
                enable_v12_peepholes: true,
            },
            LowerCandidateProfile::SwarUnrolled4x => Self {
                enable_swar_unroll_4x: true,
                enable_avx2_simd: false,
                enable_v12_peepholes: true,
            },
            LowerCandidateProfile::SimdAvx2Vectorized => Self {
                enable_swar_unroll_4x: true,
                enable_avx2_simd: true,
                enable_v12_peepholes: true,
            },
        }
    }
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
    let size_reduction_vs_baseline_pct = size_reduction_pct(baseline_text_bytes, artifact.text_len);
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
    fn to_common(self) -> CommonSlotLoc {
        match self {
            SlotLoc::Reg(r) => CommonSlotLoc::Reg(r),
            SlotLoc::Stack(off) => CommonSlotLoc::Stack(off),
            SlotLoc::Const(v) => CommonSlotLoc::Const(v),
            SlotLoc::FusedCond | SlotLoc::FusedTemp | SlotLoc::FoldedAddr { .. } => {
                CommonSlotLoc::Folded
            }
            SlotLoc::Dead => CommonSlotLoc::Dead,
        }
    }

    fn is_non_materialized(self) -> bool {
        matches!(
            self,
            SlotLoc::Dead
                | SlotLoc::Const(_)
                | SlotLoc::FusedCond
                | SlotLoc::FusedTemp
                | SlotLoc::FoldedAddr { .. }
        )
    }

    fn const_value(self) -> Option<u64> {
        self.to_common().const_value()
    }

    fn report_location(self) -> SlotLocation {
        self.to_common().report_location()
    }
}

impl IntoCommonSlotLoc for SlotLoc {
    fn into_common(self) -> CommonSlotLoc {
        self.to_common()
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
    /// Fused `xor` + 64-bit constant rotate left (`rol64(lhs ^ rhs, k)`).
    XorRol64Imm {
        lhs: usize,
        rhs: usize,
        shamt: u8,
        dst: usize,
        consumed: usize,
    },
    /// Fused `a + (x << 1)` -> `lea rcx, [x + x]; lea dst, [a + rcx]`, eliminating temp slot.
    AddShl1 {
        base_a: usize,
        shifted_x: usize,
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
            | Self::XorRol64Imm { consumed, .. }
            | Self::AddShl1 { consumed, .. }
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
    /// `for i in 0..(32 * chunks)`: `dst[i] = 0` (u8 zero-fill, zero alias hazard).
    ZeroFill32Const {
        dst_slot: usize,
        iter_slot: usize,
        chunks: usize,
    },
    /// Dynamic-length `for i in 0..count`: `dst[i] = src1[i] ^ src2[i]` (u8, 32 B/iter AVX2 + tail).
    DynamicXor32 {
        dst_slot: usize,
        src1_slot: usize,
        src2_slot: usize,
        iter_slot: usize,
        count_slot: usize,
    },
    /// Dynamic-length `for i in 0..count`: `dst[i] = src[i]` (u8, 32 B/iter AVX2 + tail).
    DynamicCopy32 {
        dst_slot: usize,
        src_slot: usize,
        iter_slot: usize,
        count_slot: usize,
    },
    /// Dynamic-length `for i in 0..count`: `dst[i] = 0` (u8 zero-fill, 32 B/iter AVX2 + tail).
    DynamicZeroFill32 {
        dst_slot: usize,
        iter_slot: usize,
        count_slot: usize,
    },
}

fn fits_i8(v: i32) -> Option<i8> {
    i8::try_from(v).ok()
}

/// Count writes per SSA slot inside `stmt` (`dst` adds 1; `ForLoop::iter_slot` adds 2).
pub fn collect_written_slots(stmt: &StoreWorldStmt, out: &mut BTreeMap<usize, usize>) {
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

/// Collect the unique set of SSA slots written anywhere inside `stmt`.
pub fn collect_written_slot_set(stmt: &StoreWorldStmt) -> BTreeSet<usize> {
    let mut counts = BTreeMap::new();
    collect_written_slots(stmt, &mut counts);
    counts.into_keys().collect()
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
            StoreWorldStmt::Pair(a, b) => visit_if_bodies(a, b, |s| {
                walk(s, ctx, in_branch, scope_reads);
            }),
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
        StoreWorldStmt::Pair(a, b) => visit_if_bodies(a, b, |s| {
            collect_top_level_ptr_origins(s, writes, consts, arity, out);
        }),
        StoreWorldStmt::BinOp {
            op: ScalarBinOp::Add,
            dst,
            lhs,
            rhs,
        } if *dst >= arity && writes.get(dst).copied().unwrap_or(0) == 1 => {
            let pair = out
                .get(lhs)
                .copied()
                .zip(consts.get(rhs).copied())
                .or_else(|| out.get(rhs).copied().zip(consts.get(lhs).copied()));
            if let Some((base, c)) = pair {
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
    let mut seq = Vec::new();
    flatten_pairs(body, &mut seq);

    // Helper: check that a temporary slot is only read inside the loop (never escapes after loop)
    // by verifying its total read count equals expected_reads.
    let single_use = |s: usize, expected: usize| -> bool {
        slot_reads.get(&s).copied().unwrap_or(0) == expected
    };

    // Dynamic-length SIMD patterns when `count_slot` is NOT a compile-time constant:
    let Some(&count) = consts.get(&count_slot) else {
        // Pattern D1: Dynamic-length byte XOR loop:
        //   %a = load.u8 %s1, %i; %b = load.u8 %s2, %i; %x = xor %a, %b; store.u8 %dst, %i, %x
        if seq.len() == 4 {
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
                    && *a != count_slot
                    && *b != count_slot
                    && *x != count_slot
                    && single_use(*a, 1)
                    && single_use(*b, 1)
                    && single_use(*x, 1)
                {
                    return Some(SimdLoopPlan::DynamicXor32 {
                        dst_slot: *dst,
                        src1_slot: *s1,
                        src2_slot: *s2,
                        iter_slot,
                        count_slot,
                    });
                }
            }
        }
        // Pattern D2: Dynamic-length byte copy loop:
        //   %v = load.u8 %src, %i; store.u8 %dst, %i, %v
        if seq.len() == 2 {
            if let (
                StoreWorldStmt::Load {
                    rc: MemRegionClass::Ram,
                    width: LoadWidth::U8,
                    dst: v,
                    base: src,
                    idx: i1,
                },
                StoreWorldStmt::Store {
                    rc: MemRegionClass::Ram,
                    width: StoreWidth::U8,
                    base: dst,
                    idx: i2,
                    val,
                },
            ) = (seq[0], seq[1])
            {
                if *i1 == iter_slot
                    && *i2 == iter_slot
                    && *val == *v
                    && *src != iter_slot
                    && *dst != iter_slot
                    && *v != iter_slot
                    && *v != *dst
                    && *v != *src
                    && *v != count_slot
                    && single_use(*v, 1)
                {
                    return Some(SimdLoopPlan::DynamicCopy32 {
                        dst_slot: *dst,
                        src_slot: *src,
                        iter_slot,
                        count_slot,
                    });
                }
            }
        }
        // Pattern D3: Dynamic-length byte zero-fill loop:
        //   store.u8 %dst, %i, %zero (where %zero == Const(0))
        if seq.len() == 1 {
            if let StoreWorldStmt::Store {
                rc: MemRegionClass::Ram,
                width: StoreWidth::U8,
                base: dst,
                idx: i1,
                val,
            } = seq[0]
            {
                if *i1 == iter_slot
                    && *dst != iter_slot
                    && *dst != count_slot
                    && consts.get(val).copied() == Some(0)
                {
                    return Some(SimdLoopPlan::DynamicZeroFill32 {
                        dst_slot: *dst,
                        iter_slot,
                        count_slot,
                    });
                }
            }
        }
        return None;
    };

    // Pattern 0: 32*K byte zero-fill loop (`store.u8 %dst, %i, %zero`, zero alias hazard):
    if count >= 32 && count % 32 == 0 && count <= 4096 && seq.len() == 1 {
        if let StoreWorldStmt::Store {
            rc: MemRegionClass::Ram,
            width: StoreWidth::U8,
            base: dst,
            idx: i1,
            val,
        } = seq[0]
        {
            if *i1 == iter_slot && *dst != iter_slot && consts.get(val).copied() == Some(0) {
                return Some(SimdLoopPlan::ZeroFill32Const {
                    dst_slot: *dst,
                    iter_slot,
                    chunks: (count / 32) as usize,
                });
            }
        }
    }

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
                    let mask_is_u32 = (*m_lhs == *sum
                        && consts.get(m_rhs).copied() == Some(0xffff_ffff))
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
                    let comm_const = |l: usize, r: usize, target: usize| {
                        if l == target {
                            consts.get(&r).copied()
                        } else if r == target {
                            consts.get(&l).copied()
                        } else {
                            None
                        }
                    };
                    let disp_opt = comm_const(*a_lhs, *a_rhs, off_slot);
                    let mask2_opt = comm_const(*m_lhs, *m_rhs, *d_off);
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
    visit_stmt_read_slots(stmt, false, &mut |s| {
        *reads.entry(s).or_insert(0) += 1;
    });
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
                (StoreWorldStmt::BinOp { op, dst, .. }, StoreWorldStmt::BreakIf { cond_slot })
                    if is_cmp_op(*op) && *dst == *cond_slot && single_def_use(*dst) =>
                {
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
            } => visit_if_bodies(then_body, else_body, |b| {
                find_fused_conds(b, writes, reads, fused);
            }),
            StoreWorldStmt::ForLoop { body, .. } => {
                find_fused_conds(body, writes, reads, fused);
            }
            _ => {}
        }
        idx += 1;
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

    fn record_mem_idx_use(idx: usize, active: &BTreeMap<usize, (usize, i32)>, ctx: &mut Ctx<'_>) {
        if active.contains_key(&idx) {
            ctx.mem_idx_uses.insert(idx);
        } else {
            ctx.poisoned.insert(idx);
        }
    }

    fn walk(stmt: &StoreWorldStmt, active: &mut BTreeMap<usize, (usize, i32)>, ctx: &mut Ctx<'_>) {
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
            StoreWorldStmt::Load { dst, base, idx, .. }
            | StoreWorldStmt::LoadBE { dst, base, idx, .. } => {
                ctx.non_mem_idx_uses.insert(*base);
                record_mem_idx_use(*idx, active, ctx);
                invalidate_slot(*dst, active);
            }
            StoreWorldStmt::Store { base, idx, val, .. }
            | StoreWorldStmt::StoreBE { base, idx, val, .. } => {
                ctx.non_mem_idx_uses.insert(*base);
                ctx.non_mem_idx_uses.insert(*val);
                record_mem_idx_use(*idx, active, ctx);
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
                let mut loop_written = collect_written_slot_set(body);
                loop_written.insert(*iter_slot);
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
            StoreWorldStmt::Pair(a, b) => visit_if_bodies(a, b, |s| {
                prune_non_u32_writes(s, consts, known, changed);
            }),
            StoreWorldStmt::IfNz {
                then_body,
                else_body,
                ..
            } => visit_if_bodies(then_body, else_body, |s| {
                prune_non_u32_writes(s, consts, known, changed);
            }),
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
                            || consts.get(rhs).is_some_and(|&sh| (sh & 63) >= 32)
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
    collect_loop_iter_slots(stmt, &mut iters);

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

fn match_u32_mask_operand(lhs: usize, rhs: usize, consts: &BTreeMap<usize, u64>) -> Option<usize> {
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
    let check_r3 = |comb_op: ScalarBinOp,
                    x1: usize,
                    x2: usize,
                    t1: usize,
                    t1m: usize,
                    t2: usize,
                    m_lhs: usize,
                    m_rhs: usize,
                    c_lhs: usize,
                    c_rhs: usize,
                    dst: usize,
                    k_slot: usize,
                    rk_slot: usize,
                    temps: [usize; 3]|
     -> Option<(usize, u8, usize, [usize; 3])> {
        if matches!(comb_op, ScalarBinOp::Bor | ScalarBinOp::Bxor)
            && x1 == x2
            && is_u32(x1)
            && match_u32_mask_operand(m_lhs, m_rhs, consts) == Some(t1)
            && ((c_lhs == t1m && c_rhs == t2) || (c_lhs == t2 && c_rhs == t1m))
            && t1 != x1
            && t1m != x1
            && t2 != x1
            && t1 != t1m
            && t1 != t2
            && t1m != t2
            && dst != t1
            && dst != t1m
            && dst != t2
            && temp_ok(t1)
            && temp_ok(t1m)
            && temp_ok(t2)
        {
            if let (Some(&k_raw), Some(&rk_raw)) = (consts.get(&k_slot), consts.get(&rk_slot)) {
                let k = k_raw & 63;
                let rk = rk_raw & 63;
                if (1..=31).contains(&k) && k + rk == 32 {
                    return Some((x1, k as u8, dst, temps));
                }
            }
        }
        None
    };

    // Variants R3a & R3b
    let r3_prefix = match (seq[idx], seq[idx + 1], seq[idx + 2]) {
        (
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
        ) => Some((
            *x1,
            *x2,
            *t1,
            *t1m,
            *t2,
            *m_lhs,
            *m_rhs,
            *k_slot,
            *rk_slot,
            [*t1, *t1m, *t2],
        )),
        (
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
        ) => Some((
            *x1,
            *x2,
            *t1,
            *t1m,
            *t2,
            *m_lhs,
            *m_rhs,
            *k_slot,
            *rk_slot,
            [*t2, *t1, *t1m],
        )),
        _ => None,
    };
    if let (
        Some((x1, x2, t1, t1m, t2, m_lhs, m_rhs, k_slot, rk_slot, temps)),
        StoreWorldStmt::BinOp {
            op: comb_op,
            dst,
            lhs: c_lhs,
            rhs: c_rhs,
        },
    ) = (r3_prefix, seq[idx + 3])
    {
        if let Some(m) = check_r3(
            *comb_op, x1, x2, t1, t1m, t2, m_lhs, m_rhs, *c_lhs, *c_rhs, *dst, k_slot, rk_slot,
            temps,
        ) {
            return Some(m);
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
                if let (Some(&k_raw), Some(&rk_raw)) = (consts.get(&k_slot), consts.get(&rk_slot)) {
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
    let is_u32 =
        |s: usize| known_u32.contains(&s) || consts.get(&s).is_some_and(|&v| v <= 0xffff_ffff);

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
            if is_u32(*lhs) && is_u32(*rhs) && *xor_d != *lhs && *xor_d != *rhs && temp_ok(*xor_d) {
                if let Some((rot_x, shamt, dst, rtemps)) =
                    match_rol32_imm_4(seq, idx + 1, ctx, Some(*xor_d))
                {
                    if rot_x == *xor_d && dst != *xor_d && !rtemps.contains(xor_d) {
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

    // 1c. Fused `xor` + 64-bit constant rotate (`rol64(lhs ^ rhs, k)`, 4 stmts):
    if idx + 3 < seq.len() {
        if let (
            StoreWorldStmt::BinOp {
                op: ScalarBinOp::Bxor,
                dst: xor_d,
                lhs,
                rhs,
            },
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
        ) = (seq[idx], seq[idx + 1], seq[idx + 2], seq[idx + 3])
        {
            let shift_pair = match (*op1, *op2) {
                (ScalarBinOp::Shl, ScalarBinOp::Shr) => Some((*s1_slot, *s2_slot)),
                (ScalarBinOp::Shr, ScalarBinOp::Shl) => Some((*s2_slot, *s1_slot)),
                _ => None,
            };
            if let Some((shl_slot, shr_slot)) = shift_pair {
                if matches!(comb_op, ScalarBinOp::Bor | ScalarBinOp::Bxor)
                    && *x1 == *xor_d
                    && *x2 == *xor_d
                    && *xor_d != *lhs
                    && *xor_d != *rhs
                    && ((*c_lhs == *t1 && *c_rhs == *t2) || (*c_lhs == *t2 && *c_rhs == *t1))
                    && *t1 != *xor_d
                    && *t2 != *xor_d
                    && *t1 != *t2
                    && *dst != *xor_d
                    && *dst != *t1
                    && *dst != *t2
                    && temp_ok(*xor_d)
                    && temp_ok(*t1)
                    && temp_ok(*t2)
                {
                    if let (Some(&k_raw), Some(&rk_raw)) =
                        (consts.get(&shl_slot), consts.get(&shr_slot))
                    {
                        let k = k_raw & 63;
                        let rk = rk_raw & 63;
                        if (1..=63).contains(&k) && k + rk == 64 {
                            return Some(PeepholeMatch::with_temp_usage(
                                FusedPeephole::XorRol64Imm {
                                    lhs: *lhs,
                                    rhs: *rhs,
                                    shamt: k as u8,
                                    dst: *dst,
                                    consumed: 4,
                                },
                                vec![(*xor_d, 1, 2), (*t1, 1, 1), (*t2, 1, 1)],
                            ));
                        }
                    }
                }
            }
        }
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
                op: op @ (ScalarBinOp::Add | ScalarBinOp::Sub),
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
                let fused = if *op == ScalarBinOp::Add {
                    FusedPeephole::Add32Wrap {
                        lhs: *lhs,
                        rhs: *rhs,
                        dst: *dst,
                        consumed: 2,
                    }
                } else {
                    FusedPeephole::Sub32Wrap {
                        lhs: *lhs,
                        rhs: *rhs,
                        dst: *dst,
                        consumed: 2,
                    }
                };
                return Some(PeepholeMatch::with_temps(fused, &[*t]));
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
            if *dst != *t && temp_ok(*t) && !consts.contains_key(a) && !consts.contains_key(b) {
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
            if consts.get(sh_slot).copied() == Some(1) && *t != *x && *dst != *t && temp_ok(*t) {
                if (*l2 == *t && *r2 == *x) || (*l2 == *x && *r2 == *t) {
                    return Some(PeepholeMatch::with_temps(
                        FusedPeephole::Shl1AddSelf {
                            src_x: *x,
                            dst: *dst,
                            consumed: 2,
                        },
                        &[*t],
                    ));
                }
                let other_base = if *l2 == *t && *r2 != *t {
                    Some(*r2)
                } else if *r2 == *t && *l2 != *t {
                    Some(*l2)
                } else {
                    None
                };
                if let Some(base_a) = other_base {
                    if !consts.contains_key(&base_a) && !consts.contains_key(x) {
                        return Some(PeepholeMatch::with_temps(
                            FusedPeephole::AddShl1 {
                                base_a,
                                shifted_x: *x,
                                dst: *dst,
                                consumed: 2,
                            },
                            &[*t],
                        ));
                    }
                }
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
            update_sub64_defs_slice(
                &seq[i..(i + consumed)],
                &mut sub64_defs,
                ctx.consts,
                ctx.eligible_temps,
            );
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
                    this.touch_if_non_const(slot, p, w, ctx);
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
                        src_x: s0,
                        rot_slot: s1,
                        dst,
                        ..
                    }
                    | FusedPeephole::XorRol32Imm {
                        lhs: s0,
                        rhs: s1,
                        dst,
                        ..
                    }
                    | FusedPeephole::XorRol64Imm {
                        lhs: s0,
                        rhs: s1,
                        dst,
                        ..
                    }
                    | FusedPeephole::AddShl1 {
                        base_a: s0,
                        shifted_x: s1,
                        dst,
                        ..
                    }
                    | FusedPeephole::Add32Wrap {
                        lhs: s0,
                        rhs: s1,
                        dst,
                        ..
                    }
                    | FusedPeephole::Sub32Wrap {
                        lhs: s0,
                        rhs: s1,
                        dst,
                        ..
                    }
                    | FusedPeephole::AddAddImmLea {
                        a: s0, b: s1, dst, ..
                    } => {
                        touch_non_const(self, *s0);
                        touch_non_const(self, *s1);
                        self.touch(*dst, p, w);
                    }
                    FusedPeephole::Add32Wrap3 { a, b, c, dst, .. } => {
                        touch_non_const(self, *a);
                        touch_non_const(self, *b);
                        touch_non_const(self, *c);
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
                update_sub64_defs_slice(
                    &seq[i..(i + consumed)],
                    &mut sub64_defs,
                    ctx.consts,
                    ctx.fused_temps,
                );
                i += consumed;
                continue;
            }
            update_sub64_defs_for_stmt(seq[i], &mut sub64_defs, ctx.consts, ctx.fused_temps);
            self.scan_single(seq[i], depth, ctx, loop_ord);
            i += 1;
        }
    }

    fn touch_if_non_const(&mut self, slot: usize, pos: usize, w: u64, ctx: &LiveScanCtx<'_>) {
        if !ctx.consts.contains_key(&slot) || ctx.hoistable_imm64.contains_key(&slot) {
            self.touch(slot, pos, w);
        }
    }

    fn touch_use_slot(&mut self, slot: usize, pos: usize, w: u64, ctx: &LiveScanCtx<'_>) {
        let target = ctx
            .folded_addr
            .get(&slot)
            .map_or(slot, |&(base_idx, _)| base_idx);
        self.touch_if_non_const(target, pos, w, ctx);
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
            this.touch_use_slot(slot, pos, w, ctx);
        };

        match stmt {
            StoreWorldStmt::BreakIf { cond_slot } => {
                let p = self.pos;
                self.pos += 1;
                touch_use(self, *cond_slot, p);
            }
            StoreWorldStmt::Nop => {}
            StoreWorldStmt::Pair(a, b) => visit_if_bodies(a, b, |s| {
                self.scan(s, depth, ctx, loop_ord);
            }),
            StoreWorldStmt::SetConst { dst, .. } => {
                let p = self.pos;
                self.pos += 1;
                self.touch_if_non_const(*dst, p, w, ctx);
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
                for &u in &[*base, *idx] {
                    touch_use(self, u, p);
                }
                self.touch(*dst, p, w);
            }
            StoreWorldStmt::Store { base, idx, val, .. }
            | StoreWorldStmt::StoreBE { base, idx, val, .. } => {
                let p = self.pos;
                self.pos += 1;
                for &u in &[*base, *idx, *val] {
                    touch_use(self, u, p);
                }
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
                    visit_if_bodies(then_body, else_body, |s| {
                        self.scan(s, depth, ctx, loop_ord);
                    });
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
                        SimdLoopPlan::ZeroFill32Const { dst_slot, .. } => {
                            touch_use(self, dst_slot, loop_start);
                            true
                        }
                        SimdLoopPlan::DynamicXor32 {
                            dst_slot,
                            src1_slot,
                            src2_slot,
                            ..
                        } => {
                            touch_use(self, dst_slot, loop_start);
                            touch_use(self, src1_slot, loop_start);
                            touch_use(self, src2_slot, loop_start);
                            false
                        }
                        SimdLoopPlan::DynamicCopy32 {
                            dst_slot, src_slot, ..
                        } => {
                            touch_use(self, dst_slot, loop_start);
                            touch_use(self, src_slot, loop_start);
                            false
                        }
                        SimdLoopPlan::DynamicZeroFill32 { dst_slot, .. } => {
                            touch_use(self, dst_slot, loop_start);
                            false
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
        StoreWorldStmt::Pair(a, b) => visit_if_bodies(a, b, |s| {
            collect_simd_loops(s, consts, reads, loop_ord, out);
        }),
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
                visit_if_bodies(then_body, else_body, |s| {
                    collect_simd_loops(s, consts, reads, loop_ord, out);
                });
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
    options: SuperoptOptions,
}

fn build_superopt_plan(
    prog: &StoreWorldSsaProgram,
    options: SuperoptOptions,
) -> Result<SuperoptPlan, CallError> {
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
    if options.enable_avx2_simd {
        let mut loop_ord = 0usize;
        collect_simd_loops(prog.body(), &consts, &reads, &mut loop_ord, &mut simd_loops);
    }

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
    for (slots, loc) in [
        (&fused_conds, SlotLoc::FusedCond),
        (&fused_temps, SlotLoc::FusedTemp),
    ] {
        for &s in slots {
            if slot_locs[s] == SlotLoc::Dead {
                slot_locs[s] = loc;
            }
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
        options,
    })
}

// ============================================================================
// Pass 2: Typed x86-64 + AVX2 VEX Instruction Stream Builders
// ============================================================================

fn superopt_encode_err(err: X86ExtEncodeError) -> CallError {
    let code = match err {
        X86ExtEncodeError::Base(crate::x86_typed::X86EncodeError::InvalidSpillOffset {
            ..
        })
        | X86ExtEncodeError::Base(crate::x86_typed::X86EncodeError::InvalidSpillDisp8 { .. })
        | X86ExtEncodeError::Base(crate::x86_typed::X86EncodeError::InvalidSpillDisp32 {
            ..
        }) => "E_SUPEROPT_FRAME_OVERFLOW",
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

fn update_sub64_defs_slice(
    stmts: &[&StoreWorldStmt],
    sub64_defs: &mut BTreeMap<usize, usize>,
    consts: &BTreeMap<usize, u64>,
    fused_temps: &BTreeSet<usize>,
) {
    for s in stmts {
        update_sub64_defs_for_stmt(s, sub64_defs, consts, fused_temps);
    }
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

fn emit_adjust_rsp(
    asm: &mut TypedAsmProgram<SuperoptTypedInst>,
    op: AluOp,
    bytes: usize,
) -> Result<(), CallError> {
    if bytes == 0 {
        return Ok(());
    }
    let imm = i32::try_from(bytes)
        .map_err(|_| CallError::new("E_SUPEROPT_FRAME_OVERFLOW", "frame exceeds i32"))?;
    emit_alu_ri(asm, op, Gpr::Rsp, imm);
    Ok(())
}

fn emit_alu_rr_sized(
    asm: &mut TypedAsmProgram<SuperoptTypedInst>,
    is_32: bool,
    op: AluOp,
    dst: Gpr,
    src: Gpr,
) {
    let inst = if is_32 {
        SuperoptTypedInst::Alu32RR { op, dst, src }
    } else {
        SuperoptTypedInst::Base(RegAllocInst::AluRR { op, dst, src })
    };
    asm.push(inst);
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

/// 3-operand `imul dst, src, imm8/imm32` (64-bit or zero-extending 32-bit).
fn emit_imul_rri_sized(
    asm: &mut TypedAsmProgram<SuperoptTypedInst>,
    is_32: bool,
    dst: Gpr,
    src: Gpr,
    imm: i32,
) {
    let inst = match (is_32, fits_i8(imm)) {
        (false, Some(imm8)) => SuperoptTypedInst::ImulRRI8 { dst, src, imm8 },
        (false, None) => SuperoptTypedInst::ImulRRI32 {
            dst,
            src,
            imm32: imm,
        },
        (true, Some(imm8)) => SuperoptTypedInst::Imul32RRI8 { dst, src, imm8 },
        (true, None) => SuperoptTypedInst::Imul32RRI32 {
            dst,
            src,
            imm32: imm,
        },
    };
    asm.push(inst);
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

/// Hardware 64-bit or 32-bit rotate left (`rol dst, 1` / `ror dst, 1` / `rol dst, imm8`).
fn emit_rol_imm(asm: &mut TypedAsmProgram<SuperoptTypedInst>, is_32: bool, dst: Gpr, shamt: u8) {
    let mask = if is_32 { 31 } else { 63 };
    let sh = shamt & mask;
    if sh == 0 {
        if is_32 {
            emit_mov32_zext_rr(asm, dst, dst);
        }
        return;
    }
    let inst = match (is_32, sh) {
        (false, 1) => SuperoptTypedInst::Rol64One(dst),
        (false, 63) => SuperoptTypedInst::Ror64One(dst),
        (false, _) => SuperoptTypedInst::Rol64Imm8 { dst, shamt: sh },
        (true, 1) => SuperoptTypedInst::Rol32One(dst),
        (true, 31) => SuperoptTypedInst::Ror32One(dst),
        (true, _) => SuperoptTypedInst::Rol32Imm8 { dst, shamt: sh },
    };
    asm.push(inst);
}

/// Hardware 64-bit variable rotate left (`rol dst64, cl`: `REX.W D3 /0`).
fn emit_rol64_cl(asm: &mut TypedAsmProgram<SuperoptTypedInst>, dst: Gpr) {
    asm.push(SuperoptTypedInst::Rol64Cl(dst));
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

fn emit_test_rr(asm: &mut TypedAsmProgram<SuperoptTypedInst>, reg: Gpr) {
    asm.push(SuperoptTypedInst::Base(RegAllocInst::TestSelf(reg)));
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
    let disp =
        SpillDisp::from_offset(off).map_err(|e| superopt_encode_err(X86ExtEncodeError::Base(e)))?;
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

fn emit_avx2_inst(
    asm: &mut TypedAsmProgram<SuperoptTypedInst>,
    inst: SuperoptTypedInst,
    stats: &mut SuperoptPassStats,
) {
    asm.push(inst);
    stats.avx2_instructions_emitted += 1;
}

fn cmp_cc_swapped(op: ScalarBinOp, swapped: bool) -> Result<CondCode, CallError> {
    match (op, swapped) {
        (ScalarBinOp::Eq, _) => Ok(CondCode::Eq),
        (ScalarBinOp::Ne, _) => Ok(CondCode::Ne),
        (ScalarBinOp::Ult, false) => Ok(CondCode::Ult),
        (ScalarBinOp::Ult, true) => Ok(CondCode::Ugt), // rhs >_u lhs
        (ScalarBinOp::Ule, false) => Ok(CondCode::Ule),
        (ScalarBinOp::Ule, true) => Ok(CondCode::Uge), // rhs >=_u lhs
        (ScalarBinOp::Slt, false) => Ok(CondCode::Slt),
        (ScalarBinOp::Slt, true) => Ok(CondCode::Sgt), // rhs >_s lhs
        (ScalarBinOp::Sle, false) => Ok(CondCode::Sle),
        (ScalarBinOp::Sle, true) => Ok(CondCode::Sge), // rhs >=_s lhs
        _ => Err(CallError::new(
            "E_SUPEROPT_NON_CMP_OP",
            "expected comparison operator in cmp_cc_swapped",
        )),
    }
}

fn cmp_jcc_swapped(
    op: ScalarBinOp,
    swapped: bool,
    jump_if_true: bool,
) -> Result<CondCode, CallError> {
    let cc = cmp_cc_swapped(op, swapped)?;
    if jump_if_true {
        Ok(cc)
    } else {
        Ok(invert_cc(cc))
    }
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

impl<'a> CommonSlotEmitter for SuperoptEmitter<'a> {
    type Inst = SuperoptTypedInst;
    type Slot = SlotLoc;
    fn asm_mut(&mut self) -> &mut TypedAsmProgram<SuperoptTypedInst> {
        &mut self.asm
    }
    fn slot_locs(&self) -> &[SlotLoc] {
        &self.plan.slot_locs
    }
    fn err_codes(&self) -> (&'static str, &'static str, &'static str) {
        (
            "E_SUPEROPT_SLOT_OOB",
            "E_SUPEROPT_NON_MATERIALIZED",
            "E_SUPEROPT_FRAME_OVERFLOW",
        )
    }
    fn on_mov32_zext(&mut self) {
        self.stats.mov32_zext_folded += 1;
    }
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
        slot_loc_checked(&self.plan.slot_locs, slot, "E_SUPEROPT_SLOT_OOB")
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

    fn resolve_base_index(
        &mut self,
        base_slot: usize,
        idx_slot: usize,
    ) -> Result<(Gpr, Option<Gpr>, i32), CallError> {
        // Use `rdx` as base scratch (disjoint from `rax` value scratch & `rcx` index scratch
        // AND disjoint from the 11-reg allocatable pool!).
        let base_reg = self.materialize_in_reg(base_slot, Gpr::Rdx)?;
        if let SlotLoc::FoldedAddr {
            base_idx_slot,
            disp,
        } = self.loc(idx_slot)?
        {
            let ir = self.materialize_in_reg(base_idx_slot, Gpr::Rcx)?;
            self.stats.addr_index_folded += 1;
            self.stats.disp_mem_folded += 1;
            return Ok((base_reg, Some(ir), disp));
        }
        resolve_const_or_stack_index_common(self, base_reg, idx_slot, |e| {
            e.stats.disp_mem_folded += 1;
        })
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
            StoreWorldStmt::Pair(a, b) => self.is_effectively_nop(a) && self.is_effectively_nop(b),
            _ => false,
        }
    }

    /// Emit `cmp` for `(lhs, rhs)`, folding immediate constants on EITHER side.
    /// Returns `Ok(true)` iff operands were swapped (`cmp rhs, lhs`) so the caller must
    /// flip directional condition codes via [`cmp_cc_swapped`] / [`cmp_jcc_swapped`].
    fn emit_cmp_slots_maybe_swap(&mut self, lhs: usize, rhs: usize) -> Result<bool, CallError> {
        let (lloc, rloc) = (self.loc(lhs)?, self.loc(rhs)?);
        let imm_side = match (lloc, rloc) {
            (other @ (SlotLoc::Stack(_) | SlotLoc::Reg(_)), SlotLoc::Const(c)) => {
                fits_i32(c).map(|imm| (other, imm, false))
            }
            // Swapped-immediate folding: catches `i64.uge %x, const` (desugared as `Ule const, %x`)!
            (SlotLoc::Const(c), other @ (SlotLoc::Stack(_) | SlotLoc::Reg(_))) => {
                fits_i32(c).map(|imm| (other, imm, true))
            }
            _ => None,
        };
        if let Some((loc, imm, swapped)) = imm_side {
            self.stats.imm_cmp_folded += 1;
            match loc {
                SlotLoc::Stack(off) => emit_cmp_stack_imm(&mut self.asm, off, imm)?,
                SlotLoc::Reg(r) => emit_cmp_ri(&mut self.asm, r, imm),
                SlotLoc::Const(_)
                | SlotLoc::FusedCond
                | SlotLoc::FusedTemp
                | SlotLoc::FoldedAddr { .. }
                | SlotLoc::Dead => {
                    return Err(CallError::new(
                        "E_SUPEROPT_CMP_LOC",
                        "unexpected non-reg/stack operand in immediate-folded cmp",
                    ));
                }
            }
            return Ok(swapped);
        }
        let lr = self.materialize_in_reg(lhs, Gpr::Rax)?;
        match rloc {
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

    fn emit_branch_bodies(
        &mut self,
        jcc_if_false: CondCode,
        jcc_if_true: CondCode,
        then_body: &StoreWorldStmt,
        else_body: &StoreWorldStmt,
    ) -> Result<(), CallError> {
        let then_empty = self.is_effectively_nop(then_body);
        let else_empty = self.is_effectively_nop(else_body);
        emit_branch_bodies_with(
            self,
            |s| &mut s.asm,
            then_empty,
            else_empty,
            jcc_if_false,
            jcc_if_true,
            |s| s.emit_stmt(then_body),
            |s| s.emit_stmt(else_body),
        )
    }

    fn emit_forward_overlap_guard_maybe_rax(
        &mut self,
        dst_r: Gpr,
        src_r: Gpr,
        fallback_lbl: LabelId,
    ) {
        if src_r == Gpr::Rax {
            // Spilled source is materialized in Rax; emit forward-overlap guard
            // for `1 <= dst_r - src < 32` without clobbering dst_r:
            //   sub rax, dst_r; neg rax; sub rax, 1; cmp rax, 31; jb fallback_lbl
            emit_alu_rr_sized(&mut self.asm, false, AluOp::Sub, Gpr::Rax, dst_r);
            self.asm.push(SuperoptTypedInst::Neg64(Gpr::Rax));
            emit_alu_ri(&mut self.asm, AluOp::Sub, Gpr::Rax, 1);
            emit_cmp_ri(&mut self.asm, Gpr::Rax, 31);
            self.asm.jcc(CondCode::Ult, fallback_lbl);
        } else {
            self.emit_forward_overlap_guard(dst_r, 0, src_r, fallback_lbl);
        }
    }

    fn emit_avx2_binary_chunks(
        &mut self,
        chunks: usize,
        dst_r: Gpr,
        s1_r: Gpr,
        s2_r: Gpr,
        is_xor: bool,
    ) {
        for c in 0..chunks {
            let disp = (c * 32) as i32;
            emit_vmovdqu_load(&mut self.asm, Ymm::Ymm0, s1_r, disp, &mut self.stats);
            emit_vmovdqu_load(&mut self.asm, Ymm::Ymm1, s2_r, disp, &mut self.stats);
            let vec_inst = if is_xor {
                SuperoptTypedInst::Vpxor {
                    dst: Ymm::Ymm0,
                    src1: Ymm::Ymm0,
                    src2: Ymm::Ymm1,
                }
            } else {
                SuperoptTypedInst::Vpaddd {
                    dst: Ymm::Ymm0,
                    src1: Ymm::Ymm0,
                    src2: Ymm::Ymm1,
                }
            };
            emit_avx2_inst(&mut self.asm, vec_inst, &mut self.stats);
            emit_vmovdqu_store(&mut self.asm, dst_r, disp, Ymm::Ymm0, &mut self.stats);
        }
    }

    fn emit_store_simd_iter_final(
        &mut self,
        iter_slot: usize,
        final_val: u64,
    ) -> Result<(), CallError> {
        match self.loc(iter_slot)? {
            SlotLoc::Reg(ir) => {
                emit_mov_imm(&mut self.asm, ir, final_val, &mut self.stats);
            }
            SlotLoc::Stack(off) => {
                emit_mov_imm(&mut self.asm, Gpr::Rax, final_val, &mut self.stats);
                emit_store_stack(&mut self.asm, off, Gpr::Rax)?;
            }
            _ => {}
        }
        Ok(())
    }

    fn emit_load_stmt(
        &mut self,
        rc: MemRegionClass,
        width: LoadWidth,
        dst: usize,
        base: usize,
        idx: usize,
        big_endian: bool,
    ) -> Result<(), CallError> {
        let dst_loc = self.loc(dst)?;
        if matches!(dst_loc, SlotLoc::Dead) && rc == MemRegionClass::Ram {
            return Ok(());
        }
        let (base_reg, idx_reg, disp) = self.resolve_base_index(base, idx)?;
        let target = match dst_loc {
            SlotLoc::Reg(dr) => dr,
            _ => Gpr::Rax,
        };
        emit_mem_load(&mut self.asm, width, target, base_reg, idx_reg, disp);
        if big_endian {
            emit_bswap_load(&mut self.asm, width, target);
        }
        self.store_reg_to_slot(dst, target)
    }

    fn emit_fused_short_circuit_if(
        &mut self,
        is_or: bool,
        op1: ScalarBinOp,
        l1: usize,
        r1: usize,
        op2: ScalarBinOp,
        l2: usize,
        r2: usize,
        then_body: &StoreWorldStmt,
        else_body: &StoreWorldStmt,
    ) -> Result<(), CallError> {
        let then_empty = self.is_effectively_nop(then_body);
        let else_empty = self.is_effectively_nop(else_body);
        if then_empty && else_empty {
            return Ok(());
        }
        let sw1 = self.emit_cmp_slots_maybe_swap(l1, r1)?;
        let j1 = cmp_jcc_swapped(op1, sw1, is_or)?;
        let end_lbl = self.asm.new_label();
        match (is_or, then_empty, else_empty) {
            (_, true, true) => return Ok(()),
            (true, false, false) => {
                let then_lbl = self.asm.new_label();
                let else_lbl = self.asm.new_label();
                self.asm.jcc(j1, then_lbl);
                let sw2 = self.emit_cmp_slots_maybe_swap(l2, r2)?;
                self.asm.jcc(cmp_jcc_swapped(op2, sw2, false)?, else_lbl);
                self.asm.bind_label(then_lbl);
                self.emit_stmt(then_body)?;
                self.asm.jmp(end_lbl);
                self.asm.bind_label(else_lbl);
                self.emit_stmt(else_body)?;
            }
            (false, false, false) => {
                let else_lbl = self.asm.new_label();
                self.asm.jcc(j1, else_lbl);
                let sw2 = self.emit_cmp_slots_maybe_swap(l2, r2)?;
                self.asm.jcc(cmp_jcc_swapped(op2, sw2, false)?, else_lbl);
                self.emit_stmt(then_body)?;
                self.asm.jmp(end_lbl);
                self.asm.bind_label(else_lbl);
                self.emit_stmt(else_body)?;
            }
            (false, false, true) => {
                self.asm.jcc(j1, end_lbl);
                let sw2 = self.emit_cmp_slots_maybe_swap(l2, r2)?;
                self.asm.jcc(cmp_jcc_swapped(op2, sw2, false)?, end_lbl);
                self.emit_stmt(then_body)?;
            }
            (true, false, true) => {
                let then_lbl = self.asm.new_label();
                self.asm.jcc(j1, then_lbl);
                let sw2 = self.emit_cmp_slots_maybe_swap(l2, r2)?;
                self.asm.jcc(cmp_jcc_swapped(op2, sw2, false)?, end_lbl);
                self.asm.bind_label(then_lbl);
                self.emit_stmt(then_body)?;
            }
            (true, true, false) => {
                self.asm.jcc(j1, end_lbl);
                let sw2 = self.emit_cmp_slots_maybe_swap(l2, r2)?;
                self.asm.jcc(cmp_jcc_swapped(op2, sw2, true)?, end_lbl);
                self.emit_stmt(else_body)?;
            }
            (false, true, false) => {
                let else_lbl = self.asm.new_label();
                self.asm.jcc(j1, else_lbl);
                let sw2 = self.emit_cmp_slots_maybe_swap(l2, r2)?;
                self.asm.jcc(cmp_jcc_swapped(op2, sw2, true)?, end_lbl);
                self.asm.bind_label(else_lbl);
                self.emit_stmt(else_body)?;
            }
        }
        self.asm.bind_label(end_lbl);
        Ok(())
    }

    fn emit_alu_ri_if_effectful(&mut self, op: ScalarBinOp, alu_op: AluOp, dst: Gpr, imm: i32) {
        if imm != 0 || op == ScalarBinOp::Band {
            emit_alu_ri(&mut self.asm, alu_op, dst, imm);
            self.stats.imm_alu_folded += 1;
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
        if dst_loc.is_non_materialized() {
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
                let reg_const = match (lhs_loc, rhs_loc) {
                    (SlotLoc::Reg(r), SlotLoc::Const(c)) | (SlotLoc::Const(c), SlotLoc::Reg(r)) => {
                        Some((r, c))
                    }
                    _ => None,
                };
                if let Some((base_r, c)) = reg_const {
                    if dr != base_r {
                        if let Some(disp) = fits_i32(c) {
                            emit_lea(&mut self.asm, dr, base_r, None, disp);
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

        let (alu_op, commutative) = alu_op_and_commutative(op);
        let both_u32_bitwise =
            matches!(op, ScalarBinOp::Band | ScalarBinOp::Bor | ScalarBinOp::Bxor)
                && (self.plan.known_u32.contains(&lhs)
                    || matches!(lhs_loc, SlotLoc::Const(v) if v <= 0xffff_ffff))
                && (self.plan.known_u32.contains(&rhs)
                    || matches!(rhs_loc, SlotLoc::Const(v) if v <= 0xffff_ffff));

        if let SlotLoc::Reg(dr) = dst_loc {
            if emit_alu_reg_dst_common(
                self,
                dr,
                lhs,
                rhs,
                lhs_loc.to_common(),
                rhs_loc.to_common(),
                commutative,
                |e, d, imm| e.emit_alu_ri_if_effectful(op, alu_op, d, imm),
                |e, d, s| emit_alu_rr_sized(&mut e.asm, both_u32_bitwise, alu_op, d, s),
            )? {
                return Ok(());
            }
        }

        if commutative {
            if let SlotLoc::Const(c) = lhs_loc {
                if let Some(imm) = fits_i32(c) {
                    self.load_slot_into(rhs, Gpr::Rax)?;
                    self.emit_alu_ri_if_effectful(op, alu_op, Gpr::Rax, imm);
                    return self.store_reg_to_slot(dst, Gpr::Rax);
                }
            }
        }

        self.load_slot_into(lhs, Gpr::Rax)?;
        if let Some(imm) = match rhs_loc {
            SlotLoc::Const(c) => fits_i32(c),
            _ => None,
        } {
            self.emit_alu_ri_if_effectful(op, alu_op, Gpr::Rax, imm);
        } else {
            let rr = self.materialize_in_reg(rhs, Gpr::Rcx)?;
            emit_alu_rr_sized(&mut self.asm, both_u32_bitwise, alu_op, Gpr::Rax, rr);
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
        if dst_loc.is_non_materialized() {
            return Ok(());
        }
        match op {
            ScalarBinOp::Add
            | ScalarBinOp::Sub
            | ScalarBinOp::Band
            | ScalarBinOp::Bor
            | ScalarBinOp::Bxor => self.emit_alu_binop(op, dst, lhs, rhs),

            // Superopt A.10: Strength reduction for power-of-two/trivial multiplies + 3-operand `imul dst, src, imm8/imm32`!
            ScalarBinOp::Mul => {
                let lhs_loc = self.loc(lhs)?;
                let rhs_loc = self.loc(rhs)?;
                let target = match dst_loc {
                    SlotLoc::Reg(dr) => dr,
                    _ => Gpr::Rax,
                };
                let const_mul = match (lhs_loc, rhs_loc) {
                    (_, SlotLoc::Const(c)) => Some((lhs, c)),
                    (SlotLoc::Const(c), _) => Some((rhs, c)),
                    _ => None,
                };
                if let Some((src_slot, c)) = const_mul {
                    if c == 0 {
                        self.asm
                            .push(SuperoptTypedInst::Base(RegAllocInst::XorSelf32 {
                                dst: target,
                            }));
                        self.stats.mul_strength_reduced += 1;
                        return self.store_reg_to_slot(dst, target);
                    }
                    if c == 1 {
                        self.load_slot_into(src_slot, target)?;
                        self.stats.mul_strength_reduced += 1;
                        return self.store_reg_to_slot(dst, target);
                    }
                    if c == 2 {
                        let sr = self.materialize_in_reg(src_slot, Gpr::Rax)?;
                        if sr != Gpr::Rsp {
                            emit_lea(&mut self.asm, target, sr, Some(sr), 0);
                            self.stats.mul_strength_reduced += 1;
                            self.stats.lea_folded += 1;
                            return self.store_reg_to_slot(dst, target);
                        }
                    }
                    if c.is_power_of_two() && c >= 4 {
                        let sh = c.trailing_zeros() as u8;
                        self.load_slot_into(src_slot, target)?;
                        emit_shift_imm(&mut self.asm, false, target, sh);
                        self.stats.mul_strength_reduced += 1;
                        self.stats.imm_shift_folded += 1;
                        return self.store_reg_to_slot(dst, target);
                    }
                    if let Some(imm) = fits_i32(c) {
                        let sr = self.materialize_in_reg(src_slot, Gpr::Rax)?;
                        emit_imul_rri_sized(&mut self.asm, false, target, sr, imm);
                        self.stats.imm_mul_folded += 1;
                        return self.store_reg_to_slot(dst, target);
                    }
                }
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
                let swapped = self.emit_cmp_slots_maybe_swap(lhs, rhs)?;
                let cc = cmp_cc_swapped(op, swapped)?;
                emit_setcc_into_common(self, cc, dst_loc.to_common())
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
        emit_alu_rr_sized(&mut self.asm, false, AluOp::Sub, Gpr::Rax, src_reg); // sub rax, src_reg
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
        emit_zero_iter_common(self, iter_slot, "E_SUPEROPT_INVALID_ITER")?;
        let head_lbl = self.asm.new_label();
        let exit_lbl = self.asm.new_label();
        self.asm.bind_label(head_lbl);
        let swapped = self.emit_cmp_slots_maybe_swap(iter_slot, count_slot)?;
        self.asm
            .jcc(cmp_jcc_swapped(ScalarBinOp::Ult, swapped, false)?, exit_lbl); // exit if !(iter < count)
                                                                                // A break skips the increment, and exits only the innermost loop.
        let outer = self.loop_exit.replace(exit_lbl);
        let result = self.emit_stmt(body);
        self.loop_exit = outer;
        result?;
        emit_inc_iter_common(self, iter_loc.to_common())?;
        self.asm.jmp(head_lbl);
        self.asm.bind_label(exit_lbl);
        Ok((head_lbl, exit_lbl))
    }

    /// Emit a 4x SWAR-unrolled scalar `ForLoop` (cutting branch/loop-control overhead 4x)
    /// for simple counted loops free of `BreakIf`, nested loops, and calls.
    fn emit_scalar_for_loop_unrolled_4x(
        &mut self,
        count_slot: usize,
        iter_slot: usize,
        body: &StoreWorldStmt,
    ) -> Result<(LabelId, LabelId), CallError> {
        let iter_loc = self.loc(iter_slot)?;
        emit_zero_iter_common(self, iter_slot, "E_SUPEROPT_INVALID_ITER")?;
        let head4_lbl = self.asm.new_label();
        let exit_lbl = self.asm.new_label();

        if let SlotLoc::Const(c) = self.loc(count_slot)? {
            let main_count = c - (c % 4);
            let rem = (c % 4) as usize;
            let Some(main_imm) = fits_i32(main_count) else {
                return self.emit_scalar_for_loop(count_slot, iter_slot, body);
            };
            let after_main_lbl = if rem > 0 {
                self.asm.new_label()
            } else {
                exit_lbl
            };
            self.asm.bind_label(head4_lbl);
            match iter_loc {
                SlotLoc::Reg(ir) => emit_cmp_ri(&mut self.asm, ir, main_imm),
                SlotLoc::Stack(off) => emit_cmp_stack_imm(&mut self.asm, off, main_imm)?,
                _ => {
                    return Err(CallError::new(
                        "E_SUPEROPT_INVALID_ITER",
                        "unrolled loop iter slot is not materialized",
                    ));
                }
            }
            self.asm.jcc(CondCode::Uge, after_main_lbl);
            for _ in 0..4 {
                self.emit_stmt(body)?;
                emit_inc_iter_common(self, iter_loc.to_common())?;
            }
            self.asm.jmp(head4_lbl);
            if rem > 0 {
                self.asm.bind_label(after_main_lbl);
                for _ in 0..rem {
                    self.emit_stmt(body)?;
                    emit_inc_iter_common(self, iter_loc.to_common())?;
                }
            }
            self.asm.bind_label(exit_lbl);
            self.stats.swar_unrolled_4x_loops += 1;
            return Ok((head4_lbl, exit_lbl));
        }

        // Dynamic trip count: overflow-free `(count - iter) >= 4` main loop + scalar tail.
        let tail_lbl = self.asm.new_label();
        self.asm.bind_label(head4_lbl);
        self.load_slot_into(count_slot, Gpr::Rax)?;
        let iter_r = self.materialize_in_reg(iter_slot, Gpr::Rcx)?;
        emit_alu_rr_sized(&mut self.asm, false, AluOp::Sub, Gpr::Rax, iter_r);
        emit_cmp_ri(&mut self.asm, Gpr::Rax, 4);
        self.asm.jcc(CondCode::Ult, tail_lbl);
        for _ in 0..4 {
            self.emit_stmt(body)?;
            emit_inc_iter_common(self, iter_loc.to_common())?;
        }
        self.asm.jmp(head4_lbl);

        self.asm.bind_label(tail_lbl);
        let swapped = self.emit_cmp_slots_maybe_swap(iter_slot, count_slot)?;
        self.asm
            .jcc(cmp_jcc_swapped(ScalarBinOp::Ult, swapped, false)?, exit_lbl);
        self.emit_stmt(body)?;
        emit_inc_iter_common(self, iter_loc.to_common())?;
        self.asm.jmp(tail_lbl);

        self.asm.bind_label(exit_lbl);
        self.stats.swar_unrolled_4x_loops += 1;
        Ok((head4_lbl, exit_lbl))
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
                        self.emit_forward_overlap_guard_maybe_rax(dst_r, s2_check, fallback_lbl);
                    }
                }

                let s2_r = self.materialize_in_reg(src2_slot, Gpr::Rax)?;
                self.emit_avx2_binary_chunks(chunks, dst_r, s1_r, s2_r, true);
                emit_avx2_inst(
                    &mut self.asm,
                    SuperoptTypedInst::Vzeroupper,
                    &mut self.stats,
                );
                // Preserve exact final iter_slot value (`count = 32 * chunks`)!
                self.emit_store_simd_iter_final(it, (chunks * 32) as u64)?;
                self.asm.bind_label(simd_end_lbl);
                self.stats.avx2_xor32_loops += 1;

                self.emit_simd_guard_fallback(
                    need_guard,
                    fallback_lbl,
                    done_lbl,
                    count_slot,
                    iter_slot,
                    body,
                )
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
                            && provably_no_forward_overlap(
                                md,
                                0,
                                src2_slot,
                                span,
                                &self.plan.origins,
                            )
                            && provably_no_forward_overlap(
                                md,
                                0,
                                dst_slot,
                                span,
                                &self.plan.origins,
                            )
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
                        self.emit_forward_overlap_guard_maybe_rax(dst_r, s2_r, fallback_lbl);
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
                                self.emit_forward_overlap_guard_maybe_rax(md_r, s2_c, fallback_lbl);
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
                        emit_avx2_inst(
                            &mut self.asm,
                            SuperoptTypedInst::Vpaddd {
                                dst: Ymm::Ymm0,
                                src1: Ymm::Ymm0,
                                src2: Ymm::Ymm1,
                            },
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
                    self.emit_avx2_binary_chunks(chunks, dst_r, s1_r, s2_r2, false);
                    self.asm.bind_label(after_chunks_lbl);
                } else {
                    self.emit_avx2_binary_chunks(chunks, dst_r, s1_r, s2_r, false);
                }
                emit_avx2_inst(
                    &mut self.asm,
                    SuperoptTypedInst::Vzeroupper,
                    &mut self.stats,
                );
                self.emit_store_simd_iter_final(it, (chunks * 8) as u64)?;
                self.asm.bind_label(simd_end_lbl);
                self.stats.avx2_add32_8x_loops += 1;

                self.emit_simd_guard_fallback(
                    need_guard,
                    fallback_lbl,
                    done_lbl,
                    count_slot,
                    iter_slot,
                    body,
                )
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
                emit_avx2_inst(
                    &mut self.asm,
                    SuperoptTypedInst::Vzeroupper,
                    &mut self.stats,
                );
                self.emit_store_simd_iter_final(it, (chunks * 8) as u64)?;
                self.asm.bind_label(simd_end_lbl);
                self.stats.avx2_copy32_loops += 1;

                self.emit_simd_guard_fallback(
                    need_guard,
                    fallback_lbl,
                    done_lbl,
                    count_slot,
                    iter_slot,
                    body,
                )
            }

            SimdLoopPlan::ZeroFill32Const {
                dst_slot,
                iter_slot: it,
                chunks,
            } => {
                let simd_start_lbl = self.asm.new_label();
                let simd_end_lbl = self.asm.new_label();
                self.simd_sites.push(SuperoptSimdSite {
                    kind: SuperoptSimdKind::ZeroFill32Bytes,
                    byte_offset: 0,
                    byte_len: 0,
                    vector_chunks: chunks,
                    scalar_iters_replaced: chunks * 32,
                    runtime_alias_guarded: false,
                });
                self.simd_label_ranges.push((simd_start_lbl, simd_end_lbl));
                self.asm.bind_label(simd_start_lbl);

                let dst_r = self.materialize_in_reg(dst_slot, Gpr::Rdx)?;
                emit_avx2_inst(
                    &mut self.asm,
                    SuperoptTypedInst::Vpxor {
                        dst: Ymm::Ymm0,
                        src1: Ymm::Ymm0,
                        src2: Ymm::Ymm0,
                    },
                    &mut self.stats,
                );
                for c in 0..chunks {
                    let disp = (c * 32) as i32;
                    emit_vmovdqu_store(&mut self.asm, dst_r, disp, Ymm::Ymm0, &mut self.stats);
                }
                emit_avx2_inst(
                    &mut self.asm,
                    SuperoptTypedInst::Vzeroupper,
                    &mut self.stats,
                );
                self.emit_store_simd_iter_final(it, (chunks * 32) as u64)?;
                self.asm.bind_label(simd_end_lbl);
                self.stats.avx2_zerofill32_loops += 1;
                Ok(())
            }

            SimdLoopPlan::DynamicXor32 {
                dst_slot,
                src1_slot,
                src2_slot,
                iter_slot: it,
                count_slot: cnt,
            } => {
                let (
                    SlotLoc::Reg(dst_r),
                    SlotLoc::Reg(s1_r),
                    SlotLoc::Reg(s2_r),
                    SlotLoc::Reg(iter_r),
                ) = (
                    self.loc(dst_slot)?,
                    self.loc(src1_slot)?,
                    self.loc(src2_slot)?,
                    self.loc(it)?,
                )
                else {
                    let _ = self.emit_scalar_for_loop(count_slot, iter_slot, body)?;
                    return Ok(());
                };
                let simd_start_lbl = self.asm.new_label();
                let simd_loop_lbl = self.asm.new_label();
                let simd_done_lbl = self.asm.new_label();
                let tail_lbl = self.asm.new_label();
                let exit_lbl = self.asm.new_label();

                self.simd_sites.push(SuperoptSimdSite {
                    kind: SuperoptSimdKind::DynamicXor32Bytes,
                    byte_offset: 0,
                    byte_len: 0,
                    vector_chunks: 1,
                    scalar_iters_replaced: 32,
                    runtime_alias_guarded: true,
                });
                self.simd_label_ranges.push((simd_start_lbl, simd_done_lbl));
                self.asm.bind_label(simd_start_lbl);

                self.asm
                    .push(SuperoptTypedInst::Base(RegAllocInst::XorSelf32 {
                        dst: iter_r,
                    }));
                self.emit_forward_overlap_guard(dst_r, 0, s1_r, tail_lbl);
                self.emit_forward_overlap_guard(dst_r, 0, s2_r, tail_lbl);

                self.asm.bind_label(simd_loop_lbl);
                self.load_slot_into(cnt, Gpr::Rax)?;
                emit_alu_rr_sized(&mut self.asm, false, AluOp::Sub, Gpr::Rax, iter_r);
                emit_cmp_ri(&mut self.asm, Gpr::Rax, 32);
                self.asm.jcc(CondCode::Ult, simd_done_lbl);
                emit_avx2_inst(
                    &mut self.asm,
                    SuperoptTypedInst::VmovdquLoadIdx {
                        dst: Ymm::Ymm0,
                        base: s1_r,
                        idx: iter_r,
                    },
                    &mut self.stats,
                );
                emit_avx2_inst(
                    &mut self.asm,
                    SuperoptTypedInst::VmovdquLoadIdx {
                        dst: Ymm::Ymm1,
                        base: s2_r,
                        idx: iter_r,
                    },
                    &mut self.stats,
                );
                emit_avx2_inst(
                    &mut self.asm,
                    SuperoptTypedInst::Vpxor {
                        dst: Ymm::Ymm0,
                        src1: Ymm::Ymm0,
                        src2: Ymm::Ymm1,
                    },
                    &mut self.stats,
                );
                emit_avx2_inst(
                    &mut self.asm,
                    SuperoptTypedInst::VmovdquStoreIdx {
                        base: dst_r,
                        idx: iter_r,
                        src: Ymm::Ymm0,
                    },
                    &mut self.stats,
                );
                emit_alu_ri(&mut self.asm, AluOp::Add, iter_r, 32);
                self.asm.jmp(simd_loop_lbl);

                self.asm.bind_label(simd_done_lbl);
                emit_avx2_inst(
                    &mut self.asm,
                    SuperoptTypedInst::Vzeroupper,
                    &mut self.stats,
                );
                self.stats.avx2_dynamic_xor32_loops += 1;

                self.asm.bind_label(tail_lbl);
                let swapped = self.emit_cmp_slots_maybe_swap(it, cnt)?;
                self.asm
                    .jcc(cmp_jcc_swapped(ScalarBinOp::Ult, swapped, false)?, exit_lbl);
                self.emit_stmt(body)?;
                emit_inc_iter_common(self, SlotLoc::Reg(iter_r).to_common())?;
                self.asm.jmp(tail_lbl);
                self.asm.bind_label(exit_lbl);
                Ok(())
            }

            SimdLoopPlan::DynamicCopy32 {
                dst_slot,
                src_slot,
                iter_slot: it,
                count_slot: cnt,
            } => {
                let (SlotLoc::Reg(dst_r), SlotLoc::Reg(src_r), SlotLoc::Reg(iter_r)) =
                    (self.loc(dst_slot)?, self.loc(src_slot)?, self.loc(it)?)
                else {
                    let _ = self.emit_scalar_for_loop(count_slot, iter_slot, body)?;
                    return Ok(());
                };
                let simd_start_lbl = self.asm.new_label();
                let simd_loop_lbl = self.asm.new_label();
                let simd_done_lbl = self.asm.new_label();
                let tail_lbl = self.asm.new_label();
                let exit_lbl = self.asm.new_label();

                self.simd_sites.push(SuperoptSimdSite {
                    kind: SuperoptSimdKind::DynamicCopy32Bytes,
                    byte_offset: 0,
                    byte_len: 0,
                    vector_chunks: 1,
                    scalar_iters_replaced: 32,
                    runtime_alias_guarded: true,
                });
                self.simd_label_ranges.push((simd_start_lbl, simd_done_lbl));
                self.asm.bind_label(simd_start_lbl);

                self.asm
                    .push(SuperoptTypedInst::Base(RegAllocInst::XorSelf32 {
                        dst: iter_r,
                    }));
                self.emit_forward_overlap_guard(dst_r, 0, src_r, tail_lbl);

                self.asm.bind_label(simd_loop_lbl);
                self.load_slot_into(cnt, Gpr::Rax)?;
                emit_alu_rr_sized(&mut self.asm, false, AluOp::Sub, Gpr::Rax, iter_r);
                emit_cmp_ri(&mut self.asm, Gpr::Rax, 32);
                self.asm.jcc(CondCode::Ult, simd_done_lbl);
                emit_avx2_inst(
                    &mut self.asm,
                    SuperoptTypedInst::VmovdquLoadIdx {
                        dst: Ymm::Ymm0,
                        base: src_r,
                        idx: iter_r,
                    },
                    &mut self.stats,
                );
                emit_avx2_inst(
                    &mut self.asm,
                    SuperoptTypedInst::VmovdquStoreIdx {
                        base: dst_r,
                        idx: iter_r,
                        src: Ymm::Ymm0,
                    },
                    &mut self.stats,
                );
                emit_alu_ri(&mut self.asm, AluOp::Add, iter_r, 32);
                self.asm.jmp(simd_loop_lbl);

                self.asm.bind_label(simd_done_lbl);
                emit_avx2_inst(
                    &mut self.asm,
                    SuperoptTypedInst::Vzeroupper,
                    &mut self.stats,
                );
                self.stats.avx2_dynamic_copy32_loops += 1;

                self.asm.bind_label(tail_lbl);
                let swapped = self.emit_cmp_slots_maybe_swap(it, cnt)?;
                self.asm
                    .jcc(cmp_jcc_swapped(ScalarBinOp::Ult, swapped, false)?, exit_lbl);
                self.emit_stmt(body)?;
                emit_inc_iter_common(self, SlotLoc::Reg(iter_r).to_common())?;
                self.asm.jmp(tail_lbl);
                self.asm.bind_label(exit_lbl);
                Ok(())
            }

            SimdLoopPlan::DynamicZeroFill32 {
                dst_slot,
                iter_slot: it,
                count_slot: cnt,
            } => {
                let (SlotLoc::Reg(dst_r), SlotLoc::Reg(iter_r)) =
                    (self.loc(dst_slot)?, self.loc(it)?)
                else {
                    let _ = self.emit_scalar_for_loop(count_slot, iter_slot, body)?;
                    return Ok(());
                };
                let simd_start_lbl = self.asm.new_label();
                let simd_loop_lbl = self.asm.new_label();
                let simd_done_lbl = self.asm.new_label();
                let tail_lbl = self.asm.new_label();
                let exit_lbl = self.asm.new_label();

                self.simd_sites.push(SuperoptSimdSite {
                    kind: SuperoptSimdKind::ZeroFill32Bytes,
                    byte_offset: 0,
                    byte_len: 0,
                    vector_chunks: 1,
                    scalar_iters_replaced: 32,
                    runtime_alias_guarded: false,
                });
                self.simd_label_ranges.push((simd_start_lbl, simd_done_lbl));
                self.asm.bind_label(simd_start_lbl);

                self.asm
                    .push(SuperoptTypedInst::Base(RegAllocInst::XorSelf32 {
                        dst: iter_r,
                    }));
                emit_avx2_inst(
                    &mut self.asm,
                    SuperoptTypedInst::Vpxor {
                        dst: Ymm::Ymm0,
                        src1: Ymm::Ymm0,
                        src2: Ymm::Ymm0,
                    },
                    &mut self.stats,
                );

                self.asm.bind_label(simd_loop_lbl);
                self.load_slot_into(cnt, Gpr::Rax)?;
                emit_alu_rr_sized(&mut self.asm, false, AluOp::Sub, Gpr::Rax, iter_r);
                emit_cmp_ri(&mut self.asm, Gpr::Rax, 32);
                self.asm.jcc(CondCode::Ult, simd_done_lbl);
                emit_avx2_inst(
                    &mut self.asm,
                    SuperoptTypedInst::VmovdquStoreIdx {
                        base: dst_r,
                        idx: iter_r,
                        src: Ymm::Ymm0,
                    },
                    &mut self.stats,
                );
                emit_alu_ri(&mut self.asm, AluOp::Add, iter_r, 32);
                self.asm.jmp(simd_loop_lbl);

                self.asm.bind_label(simd_done_lbl);
                emit_avx2_inst(
                    &mut self.asm,
                    SuperoptTypedInst::Vzeroupper,
                    &mut self.stats,
                );
                self.stats.avx2_zerofill32_loops += 1;

                self.asm.bind_label(tail_lbl);
                let swapped = self.emit_cmp_slots_maybe_swap(it, cnt)?;
                self.asm
                    .jcc(cmp_jcc_swapped(ScalarBinOp::Ult, swapped, false)?, exit_lbl);
                self.emit_stmt(body)?;
                emit_inc_iter_common(self, SlotLoc::Reg(iter_r).to_common())?;
                self.asm.jmp(tail_lbl);
                self.asm.bind_label(exit_lbl);
                Ok(())
            }
        }
    }

    fn emit_simd_guard_fallback(
        &mut self,
        need_guard: bool,
        fallback_lbl: LabelId,
        done_lbl: LabelId,
        count_slot: usize,
        iter_slot: usize,
        body: &StoreWorldStmt,
    ) -> Result<(), CallError> {
        if need_guard {
            self.asm.jmp(done_lbl);
            self.asm.bind_label(fallback_lbl);
            self.emit_scalar_for_loop(count_slot, iter_slot, body)?;
            self.asm.bind_label(done_lbl);
        }
        Ok(())
    }

    fn peephole_dst_reg(&self, dst: usize) -> Result<Option<Gpr>, CallError> {
        let dst_loc = self.loc(dst)?;
        if dst_loc.is_non_materialized() {
            return Ok(None);
        }
        Ok(Some(match dst_loc {
            SlotLoc::Reg(dr) => dr,
            _ => Gpr::Rax,
        }))
    }

    fn emit_alu32_imm_or_zext(&mut self, op: AluOp, target: Gpr, imm32: i32) {
        if imm32 == 0 {
            emit_mov32_zext_rr(&mut self.asm, target, target);
        } else {
            emit_alu32_ri(&mut self.asm, op, target, imm32);
            self.stats.imm_alu_folded += 1;
        }
    }

    fn emit_alu32_rhs_slot(
        &mut self,
        op: AluOp,
        target: Gpr,
        rhs_slot: usize,
        zext_zero_imm: bool,
    ) -> Result<(), CallError> {
        match self.loc(rhs_slot)? {
            SlotLoc::Const(c) => {
                let imm32 = (c as u32) as i32;
                if zext_zero_imm {
                    self.emit_alu32_imm_or_zext(op, target, imm32);
                } else {
                    emit_alu32_ri(&mut self.asm, op, target, imm32);
                }
            }
            _ => {
                let rr = self.materialize_in_reg(rhs_slot, Gpr::Rcx)?;
                emit_alu_rr_sized(&mut self.asm, true, op, target, rr);
            }
        }
        Ok(())
    }

    fn emit_peephole(&mut self, kind: FusedPeephole) -> Result<(), CallError> {
        match kind {
            FusedPeephole::Rol64Imm {
                src_x, shamt, dst, ..
            }
            | FusedPeephole::Rol32Imm {
                src_x, shamt, dst, ..
            } => {
                let is_32 = matches!(kind, FusedPeephole::Rol32Imm { .. });
                let Some(target) = self.peephole_dst_reg(dst)? else {
                    return Ok(());
                };
                self.load_slot_into(src_x, target)?;
                emit_rol_imm(&mut self.asm, is_32, target, shamt);
                if is_32 {
                    self.stats.rol32_fusions += 1;
                } else {
                    self.stats.rol64_fusions += 1;
                }
                self.store_reg_to_slot(dst, target)
            }

            FusedPeephole::Rol64Var {
                src_x,
                rot_slot,
                dst,
                ..
            } => {
                let Some(target) = self.peephole_dst_reg(dst)? else {
                    return Ok(());
                };
                self.load_slot_into(rot_slot, Gpr::Rcx)?;
                self.load_slot_into(src_x, target)?;
                emit_rol64_cl(&mut self.asm, target);
                self.stats.rol64_fusions += 1;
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
                if dst_loc.is_non_materialized() {
                    return Ok(());
                }
                let lhs_loc = self.loc(lhs)?;
                let rhs_loc = self.loc(rhs)?;
                // Compute `target = (lhs ^ rhs) mod 2^32`, alias-safe when `dst` is in a reg.
                let target = match dst_loc {
                    SlotLoc::Reg(dr) => {
                        if rhs_loc == SlotLoc::Reg(dr) {
                            let lr = self.materialize_in_reg(lhs, Gpr::Rax)?;
                            emit_alu_rr_sized(&mut self.asm, true, AluOp::Bxor, dr, lr);
                        } else {
                            if lhs_loc != SlotLoc::Reg(dr) {
                                self.load_slot_into(lhs, dr)?;
                            }
                            self.emit_alu32_rhs_slot(AluOp::Bxor, dr, rhs, false)?;
                        }
                        dr
                    }
                    _ => {
                        self.load_slot_into(lhs, Gpr::Rax)?;
                        self.emit_alu32_rhs_slot(AluOp::Bxor, Gpr::Rax, rhs, false)?;
                        Gpr::Rax
                    }
                };
                emit_rol_imm(&mut self.asm, true, target, shamt);
                self.stats.rol32_fusions += 1;
                self.store_reg_to_slot(dst, target)
            }

            FusedPeephole::Add32Wrap { lhs, rhs, dst, .. } => {
                let dst_loc = self.loc(dst)?;
                if dst_loc.is_non_materialized() {
                    return Ok(());
                }
                let lhs_loc = self.loc(lhs)?;
                let rhs_loc = self.loc(rhs)?;
                self.stats.alu32_wrap_folded += 1;

                let target = match dst_loc {
                    SlotLoc::Reg(dr) => dr,
                    _ => Gpr::Rax,
                };
                let const_pair = match (lhs_loc, rhs_loc) {
                    (_, SlotLoc::Const(c)) => Some((lhs, c)),
                    (SlotLoc::Const(c), _) => Some((rhs, c)),
                    _ => None,
                };
                if let Some((src_slot, c)) = const_pair {
                    self.load_slot_into(src_slot, target)?;
                    self.emit_alu32_imm_or_zext(AluOp::Add, target, (c as u32) as i32);
                    return self.store_reg_to_slot(dst, target);
                }

                if let SlotLoc::Reg(dr) = dst_loc {
                    if let SlotLoc::Reg(rr) = rhs_loc {
                        if dr != rr {
                            self.load_slot_into(lhs, dr)?;
                            emit_alu_rr_sized(&mut self.asm, true, AluOp::Add, dr, rr);
                            return Ok(());
                        } else {
                            let lr = self.materialize_in_reg(lhs, Gpr::Rax)?;
                            emit_alu_rr_sized(&mut self.asm, true, AluOp::Add, dr, lr);
                            return Ok(());
                        }
                    }
                    if lhs_loc == SlotLoc::Reg(dr) {
                        let rr = self.materialize_in_reg(rhs, Gpr::Rcx)?;
                        emit_alu_rr_sized(&mut self.asm, true, AluOp::Add, dr, rr);
                        return Ok(());
                    }
                }
                self.load_slot_into(lhs, target)?;
                let rr = self.materialize_in_reg(rhs, Gpr::Rcx)?;
                emit_alu_rr_sized(&mut self.asm, true, AluOp::Add, target, rr);
                self.store_reg_to_slot(dst, target)
            }

            FusedPeephole::Add32Wrap3 { a, b, c, dst, .. } => {
                let dst_loc = self.loc(dst)?;
                if dst_loc.is_non_materialized() {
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
                    self.emit_alu32_rhs_slot(AluOp::Add, target, op_slot, true)?;
                }
                self.store_reg_to_slot(dst, target)
            }

            FusedPeephole::Sub32Wrap { lhs, rhs, dst, .. } => {
                let dst_loc = self.loc(dst)?;
                if dst_loc.is_non_materialized() {
                    return Ok(());
                }
                let lhs_loc = self.loc(lhs)?;
                let rhs_loc = self.loc(rhs)?;
                self.stats.alu32_wrap_folded += 1;
                let target = match dst_loc {
                    SlotLoc::Reg(dr)
                        if rhs_loc != SlotLoc::Reg(dr) || lhs_loc == SlotLoc::Reg(dr) =>
                    {
                        dr
                    }
                    _ => Gpr::Rax,
                };
                self.load_slot_into(lhs, target)?;
                self.emit_alu32_rhs_slot(AluOp::Sub, target, rhs, true)?;
                self.store_reg_to_slot(dst, target)
            }

            FusedPeephole::Mul32ImmWrap {
                src_x, imm32, dst, ..
            } => {
                let Some(target) = self.peephole_dst_reg(dst)? else {
                    return Ok(());
                };
                let sr = self.materialize_in_reg(src_x, Gpr::Rax)?;
                emit_imul_rri_sized(&mut self.asm, true, target, sr, imm32);
                self.stats.imm_mul_folded += 1;
                self.stats.alu32_wrap_folded += 1;
                self.store_reg_to_slot(dst, target)
            }

            FusedPeephole::AddAddImmLea {
                a, b, disp, dst, ..
            } => {
                let Some(target) = self.peephole_dst_reg(dst)? else {
                    return Ok(());
                };
                let ar = self.materialize_in_reg(a, Gpr::Rax)?;
                let br = self.materialize_in_reg(b, Gpr::Rcx)?;
                emit_lea(&mut self.asm, target, ar, Some(br), disp);
                self.stats.lea_folded += 1;
                self.stats.imm_alu_folded += 1;
                self.store_reg_to_slot(dst, target)
            }

            FusedPeephole::XorRol64Imm {
                lhs,
                rhs,
                shamt,
                dst,
                ..
            } => {
                let dst_loc = self.loc(dst)?;
                if dst_loc.is_non_materialized() {
                    return Ok(());
                }
                let lhs_loc = self.loc(lhs)?;
                let rhs_loc = self.loc(rhs)?;
                let target = match dst_loc {
                    SlotLoc::Reg(dr) => {
                        if rhs_loc == SlotLoc::Reg(dr) {
                            let lr = self.materialize_in_reg(lhs, Gpr::Rax)?;
                            emit_alu_rr_sized(&mut self.asm, false, AluOp::Bxor, dr, lr);
                        } else {
                            if lhs_loc != SlotLoc::Reg(dr) {
                                self.load_slot_into(lhs, dr)?;
                            }
                            if let SlotLoc::Const(c) = rhs_loc {
                                if let Some(imm) = fits_i32(c) {
                                    emit_alu_ri(&mut self.asm, AluOp::Bxor, dr, imm);
                                    self.stats.imm_alu_folded += 1;
                                } else {
                                    let rr = self.materialize_in_reg(rhs, Gpr::Rcx)?;
                                    emit_alu_rr_sized(&mut self.asm, false, AluOp::Bxor, dr, rr);
                                }
                            } else {
                                let rr = self.materialize_in_reg(rhs, Gpr::Rcx)?;
                                emit_alu_rr_sized(&mut self.asm, false, AluOp::Bxor, dr, rr);
                            }
                        }
                        dr
                    }
                    _ => {
                        self.load_slot_into(lhs, Gpr::Rax)?;
                        if let SlotLoc::Const(c) = rhs_loc {
                            if let Some(imm) = fits_i32(c) {
                                emit_alu_ri(&mut self.asm, AluOp::Bxor, Gpr::Rax, imm);
                                self.stats.imm_alu_folded += 1;
                            } else {
                                let rr = self.materialize_in_reg(rhs, Gpr::Rcx)?;
                                emit_alu_rr_sized(&mut self.asm, false, AluOp::Bxor, Gpr::Rax, rr);
                            }
                        } else {
                            let rr = self.materialize_in_reg(rhs, Gpr::Rcx)?;
                            emit_alu_rr_sized(&mut self.asm, false, AluOp::Bxor, Gpr::Rax, rr);
                        }
                        Gpr::Rax
                    }
                };
                emit_rol_imm(&mut self.asm, false, target, shamt);
                self.stats.rol64_fusions += 1;
                self.store_reg_to_slot(dst, target)
            }

            FusedPeephole::AddShl1 {
                base_a,
                shifted_x,
                dst,
                ..
            } => {
                let Some(target) = self.peephole_dst_reg(dst)? else {
                    return Ok(());
                };
                let ar = self.materialize_in_reg(base_a, Gpr::Rax)?;
                let xr = self.materialize_in_reg(shifted_x, Gpr::Rcx)?;
                if target == ar {
                    emit_lea(&mut self.asm, Gpr::Rcx, xr, Some(xr), 0);
                    emit_alu_rr_sized(&mut self.asm, false, AluOp::Add, target, Gpr::Rcx);
                } else {
                    emit_lea(&mut self.asm, target, xr, Some(xr), 0);
                    emit_alu_rr_sized(&mut self.asm, false, AluOp::Add, target, ar);
                }
                self.stats.add_shl_folded += 1;
                self.stats.lea_folded += 1;
                self.store_reg_to_slot(dst, target)
            }

            FusedPeephole::Shl1AddSelf { src_x, dst, .. } => {
                let Some(target) = self.peephole_dst_reg(dst)? else {
                    return Ok(());
                };
                let sr = self.materialize_in_reg(src_x, Gpr::Rax)?;
                emit_imul_rri_sized(&mut self.asm, false, target, sr, 3);
                self.stats.imm_mul_folded += 1;
                self.store_reg_to_slot(dst, target)
            }

            FusedPeephole::ParallelCopyPerm { moves, .. } => {
                let mut pending: Vec<(SlotLoc, SlotLoc)> = Vec::with_capacity(moves.len());
                for (dst, src) in moves {
                    let dl = self.loc(dst)?;
                    if dl.is_non_materialized() {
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
                                self.asm.jcc(cmp_jcc_swapped(*op1, sw1, true)?, exit);
                                let sw2 = self.emit_cmp_slots_maybe_swap(*l2, *r2)?;
                                self.asm.jcc(cmp_jcc_swapped(*op2, sw2, true)?, exit);
                                self.stats.break_cmp_fused += 1;
                                update_sub64_defs_slice(
                                    &seq[i..(i + 4)],
                                    &mut sub64_defs,
                                    &self.plan.consts,
                                    &self.plan.fused_temps,
                                );
                                i += 4;
                                continue;
                            }
                            (
                                comb_op @ (ScalarBinOp::Band | ScalarBinOp::Bor),
                                StoreWorldStmt::IfNz {
                                    cond,
                                    then_body,
                                    else_body,
                                },
                            ) if *cond == *comb => {
                                self.emit_fused_short_circuit_if(
                                    *comb_op == ScalarBinOp::Bor,
                                    *op1,
                                    *l1,
                                    *r1,
                                    *op2,
                                    *l2,
                                    *r2,
                                    then_body,
                                    else_body,
                                )?;
                                update_sub64_defs_slice(
                                    &seq[i..(i + 4)],
                                    &mut sub64_defs,
                                    &self.plan.consts,
                                    &self.plan.fused_temps,
                                );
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
                    ) if is_cmp_op(*op)
                        && *dst == *cond
                        && self.loc(*dst)? == SlotLoc::FusedCond =>
                    {
                        if !(self.is_effectively_nop(then_body)
                            && self.is_effectively_nop(else_body))
                        {
                            let swapped = self.emit_cmp_slots_maybe_swap(*lhs, *rhs)?;
                            self.emit_branch_bodies(
                                cmp_jcc_swapped(*op, swapped, false)?,
                                cmp_jcc_swapped(*op, swapped, true)?,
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
                        self.asm.jcc(cmp_jcc_swapped(*op, swapped, true)?, exit);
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

            StoreWorldStmt::SetConst { dst, imm } => emit_set_const_common(self, *dst, *imm),

            StoreWorldStmt::Copy { dst, src } => emit_copy_common(self, *dst, *src),

            StoreWorldStmt::BinOp { op, dst, lhs, rhs } => self.emit_binop(*op, *dst, *lhs, *rhs),

            StoreWorldStmt::Load {
                rc,
                width,
                dst,
                base,
                idx,
            } => self.emit_load_stmt(*rc, *width, *dst, *base, *idx, false),

            StoreWorldStmt::LoadBE {
                rc,
                width,
                dst,
                base,
                idx,
            } => self.emit_load_stmt(*rc, *width, *dst, *base, *idx, true),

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
                emit_test_cond_common(self, *cond)?;
                self.emit_branch_bodies(CondCode::Eq, CondCode::Ne, then_body, else_body)
            }

            StoreWorldStmt::ForLoop {
                count_slot,
                iter_slot,
                body,
            } => {
                check_for_loop_slots(*count_slot, *iter_slot, body, "E_SUPEROPT_LOOP_ALIAS", "")?;
                let ord = self.loop_ord;
                self.loop_ord += 1;
                if let Some(simd_plan) = self.plan.simd_loops.get(&ord).copied() {
                    self.emit_simd_for_loop(simd_plan, *count_slot, *iter_slot, body)
                } else if self.plan.options.enable_swar_unroll_4x
                    && is_swar_unroll_4x_eligible(*count_slot, *iter_slot, body, &self.plan.consts)
                {
                    let (head, exit) =
                        self.emit_scalar_for_loop_unrolled_4x(*count_slot, *iter_slot, body)?;
                    self.loops.push(LoopLabels {
                        ordinal: ord,
                        head,
                        exit,
                        iter_slot: *iter_slot,
                        count_slot: *count_slot,
                    });
                    Ok(())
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

const fn rbit(g: Gpr) -> u16 {
    1u16 << g.enc()
}

/// Exact instruction side-effect summary for a [`SuperoptTypedInst`], explicitly separating
/// `writes_all_flags` (overwrites all condition flags and kills live flags in backward liveness)
/// from `clobbers_any_flag` (includes partial CF/OF clobbers from `imul`, `rol`/`ror`, shifts,
/// and `inc` so flag-preservation peepholes never misclassify partial flag writers).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SuperoptInstEffect {
    pub uses_mask: u16,
    pub defs_mask: u16,
    pub reads_flags: bool,
    pub writes_all_flags: bool,
    pub clobbers_any_flag: bool,
    pub pure_elim_ok: bool,
    pub barrier: bool,
    pub read_spill: Option<u32>,
    pub write_spill: Option<u32>,
}

impl SuperoptInstEffect {
    /// Returns `true` iff the instruction preserves all EFLAGS bits unmodified.
    #[must_use]
    pub const fn preserves_all_flags(self) -> bool {
        !self.clobbers_any_flag
    }

    const fn to_ra_effect(self) -> InstEffect {
        let Self {
            uses_mask,
            defs_mask,
            reads_flags,
            writes_all_flags,
            clobbers_any_flag: _,
            pure_elim_ok,
            barrier,
            read_spill,
            write_spill,
        } = self;
        InstEffect {
            uses_mask,
            defs_mask,
            reads_flags,
            writes_all_flags,
            pure_elim_ok,
            barrier,
            read_spill,
            write_spill,
        }
    }
}

/// Exact `(uses_mask, defs_mask, reads_flags, writes_all_flags, clobbers_any_flag, pure_elim_ok,
/// barrier, read_spill, write_spill)` for a single [`SuperoptTypedInst`] (exhaustive, zero wildcards).
///
/// ```
/// use noble_lower::store_world_superopt::superopt_inst_effect;
/// use noble_lower::x86_typed::{AluOp, DispKind, Gpr, SuperoptTypedInst};
///
/// let imul_eff = superopt_inst_effect(SuperoptTypedInst::ImulRRI8 {
///     dst: Gpr::Rax,
///     src: Gpr::Rdi,
///     imm8: 3,
/// });
/// assert!(imul_eff.clobbers_any_flag);
/// assert!(!imul_eff.writes_all_flags);
/// assert!(!imul_eff.preserves_all_flags());
///
/// let rol_eff = superopt_inst_effect(SuperoptTypedInst::Rol64Imm8 {
///     dst: Gpr::Rax,
///     shamt: 7,
/// });
/// assert!(rol_eff.clobbers_any_flag);
/// assert!(!rol_eff.writes_all_flags);
///
/// let ror_eff = superopt_inst_effect(SuperoptTypedInst::Ror32One(Gpr::Rax));
/// assert!(ror_eff.clobbers_any_flag);
/// assert!(!ror_eff.writes_all_flags);
///
/// let lea_eff = superopt_inst_effect(SuperoptTypedInst::LeaDisp {
///     dst: Gpr::Rax,
///     base: Gpr::Rdi,
///     disp: DispKind::Disp8(8),
/// });
/// assert!(!lea_eff.clobbers_any_flag);
/// assert!(!lea_eff.writes_all_flags);
/// assert!(lea_eff.preserves_all_flags());
///
/// let alu_eff = superopt_inst_effect(SuperoptTypedInst::Alu32RR {
///     op: AluOp::Add,
///     dst: Gpr::Rax,
///     src: Gpr::Rdi,
/// });
/// assert!(alu_eff.clobbers_any_flag);
/// assert!(alu_eff.writes_all_flags);
/// ```
#[must_use]
pub fn superopt_inst_effect(inst: SuperoptTypedInst) -> SuperoptInstEffect {
    let base = |uses_mask: u16,
                defs_mask: u16,
                reads_flags: bool,
                writes_all_flags: bool,
                clobbers_any_flag: bool,
                pure_elim_ok: bool,
                barrier: bool,
                read_spill: Option<u32>,
                write_spill: Option<u32>| SuperoptInstEffect {
        uses_mask,
        defs_mask,
        reads_flags,
        writes_all_flags,
        clobbers_any_flag: writes_all_flags || clobbers_any_flag,
        pure_elim_ok,
        barrier,
        read_spill,
        write_spill,
    };

    match inst {
        SuperoptTypedInst::Base(ri) => {
            let ra = regalloc_inst_effect(ri);
            let partial_flag_clobber = matches!(
                ri,
                RegAllocInst::ImulRR { .. }
                    | RegAllocInst::ShiftCl { .. }
                    | RegAllocInst::ShiftImm8 { .. }
                    | RegAllocInst::ShiftOne { .. }
                    | RegAllocInst::IncReg(_)
            );
            SuperoptInstEffect {
                uses_mask: ra.uses_mask,
                defs_mask: ra.defs_mask,
                reads_flags: ra.reads_flags,
                writes_all_flags: ra.writes_all_flags,
                clobbers_any_flag: ra.writes_all_flags || partial_flag_clobber,
                pure_elim_ok: ra.pure_elim_ok,
                barrier: ra.barrier,
                read_spill: ra.read_spill,
                write_spill: ra.write_spill,
            }
        }
        SuperoptTypedInst::Mov32ZextRR { dst, src }
        | SuperoptTypedInst::LeaDisp { dst, base: src, .. } => base(
            rbit(src),
            rbit(dst),
            false,
            false,
            false,
            true,
            false,
            None,
            None,
        ),
        SuperoptTypedInst::ImulRRI8 { dst, src, .. }
        | SuperoptTypedInst::ImulRRI32 { dst, src, .. }
        | SuperoptTypedInst::Imul32RRI8 { dst, src, .. }
        | SuperoptTypedInst::Imul32RRI32 { dst, src, .. } => base(
            rbit(src),
            rbit(dst),
            false,
            false,
            true,
            true,
            false,
            None,
            None,
        ),
        SuperoptTypedInst::Alu32RR { op: _, dst, src } => base(
            rbit(dst) | rbit(src),
            rbit(dst),
            false,
            true,
            true,
            true,
            false,
            None,
            None,
        ),
        SuperoptTypedInst::Alu32RI8 { op: _, dst, .. }
        | SuperoptTypedInst::Alu32RI32 { op: _, dst, .. }
        | SuperoptTypedInst::Neg64(dst) => base(
            rbit(dst),
            rbit(dst),
            false,
            true,
            true,
            true,
            false,
            None,
            None,
        ),
        SuperoptTypedInst::Rol64One(r)
        | SuperoptTypedInst::Ror64One(r)
        | SuperoptTypedInst::Rol64Imm8 { dst: r, .. }
        | SuperoptTypedInst::Rol32One(r)
        | SuperoptTypedInst::Ror32One(r)
        | SuperoptTypedInst::Rol32Imm8 { dst: r, .. } => base(
            rbit(r),
            rbit(r),
            false,
            false,
            true,
            true,
            false,
            None,
            None,
        ),
        SuperoptTypedInst::Rol64Cl(r) => base(
            rbit(r) | rbit(Gpr::Rcx),
            rbit(r),
            false,
            false,
            true,
            true,
            false,
            None,
            None,
        ),
        SuperoptTypedInst::LeaIdxDisp {
            dst, base: b, idx, ..
        } => base(
            rbit(b) | rbit(idx),
            rbit(dst),
            false,
            false,
            false,
            true,
            false,
            None,
            None,
        ),
        SuperoptTypedInst::LoadMemIdxDisp {
            dst, base: b, idx, ..
        } => base(
            rbit(b) | rbit(idx),
            rbit(dst),
            false,
            false,
            false,
            false,
            false,
            None,
            None,
        ),
        SuperoptTypedInst::StoreMemIdxDisp {
            base: b, idx, src, ..
        } => base(
            rbit(b) | rbit(idx) | rbit(src),
            0,
            false,
            false,
            false,
            false,
            false,
            None,
            None,
        ),
        SuperoptTypedInst::VmovdquLoad { base: b, .. }
        | SuperoptTypedInst::VmovdquStore { base: b, .. } => {
            base(rbit(b), 0, false, false, false, false, false, None, None)
        }
        SuperoptTypedInst::VmovdquLoadIdx { base: b, idx, .. }
        | SuperoptTypedInst::VmovdquStoreIdx { base: b, idx, .. } => base(
            rbit(b) | rbit(idx),
            0,
            false,
            false,
            false,
            false,
            false,
            None,
            None,
        ),
        SuperoptTypedInst::Vpaddd { .. }
        | SuperoptTypedInst::Vpxor { .. }
        | SuperoptTypedInst::Vzeroupper => {
            base(0, 0, false, false, false, false, false, None, None)
        }
    }
}

/// Forward copy-source registers into read-only source operands of `inst` when the original
/// source register still holds the exact same value number. Exposes dead `MovRR` instructions
/// for backward elimination in Sub-pass 2.
fn forward_superopt_read_operands(
    mut inst: SuperoptTypedInst,
    reg_vn: &[u32; 16],
    reg_copy_src: &[Option<Gpr>; 16],
) -> (SuperoptTypedInst, bool) {
    let fwd = |r: Gpr| forward_copy_gpr(r, reg_vn, reg_copy_src);
    match &mut inst {
        SuperoptTypedInst::Base(ri) => {
            let (nri, c) = forward_regalloc_read_operands(*ri, reg_vn, reg_copy_src);
            *ri = nri;
            (inst, c)
        }
        SuperoptTypedInst::Alu32RR { src, .. }
        | SuperoptTypedInst::Mov32ZextRR { src, .. }
        | SuperoptTypedInst::ImulRRI8 { src, .. }
        | SuperoptTypedInst::ImulRRI32 { src, .. }
        | SuperoptTypedInst::Imul32RRI8 { src, .. }
        | SuperoptTypedInst::Imul32RRI32 { src, .. } => {
            let (ns, c) = fwd(*src);
            *src = ns;
            (inst, c)
        }
        SuperoptTypedInst::LeaDisp { base, disp, .. } => {
            let (nb, c) = fwd(*base);
            *base = nb;
            *disp = remap_disp_for_base(nb, *disp, c);
            (inst, c)
        }
        SuperoptTypedInst::LeaIdxDisp {
            base, idx, disp, ..
        }
        | SuperoptTypedInst::LoadMemIdxDisp {
            base, idx, disp, ..
        } => {
            let (nb, c1) = fwd(*base);
            let (ni, c2) = fwd(*idx);
            *base = nb;
            *idx = ni;
            *disp = remap_disp_for_base(nb, *disp, c1);
            (inst, c1 || c2)
        }
        SuperoptTypedInst::StoreMemIdxDisp {
            base,
            idx,
            disp,
            src,
            ..
        } => {
            let (nb, c1) = fwd(*base);
            let (ni, c2) = fwd(*idx);
            let (ns, c3) = fwd(*src);
            *base = nb;
            *idx = ni;
            *disp = remap_disp_for_base(nb, *disp, c1);
            *src = ns;
            (inst, c1 || c2 || c3)
        }
        _ => (inst, false),
    }
}

impl PeepholeInst for SuperoptTypedInst {
    fn as_base_regalloc(self) -> Option<RegAllocInst> {
        match self {
            SuperoptTypedInst::Base(base) => Some(base),
            _ => None,
        }
    }

    fn from_base_regalloc(inst: RegAllocInst) -> Self {
        SuperoptTypedInst::Base(inst)
    }

    fn inst_effect(self) -> InstEffect {
        superopt_inst_effect(self).to_ra_effect()
    }

    fn forward_read_operands(
        self,
        reg_vn: &[u32; 16],
        reg_copy_src: &[Option<Gpr>; 16],
    ) -> (Self, bool) {
        forward_superopt_read_operands(self, reg_vn, reg_copy_src)
    }
}

/// Check whether a scalar `ForLoop` is eligible for sound 4x SWAR loop unrolling:
/// compact body (`1..=24` statements), zero `BreakIf`, zero nested loops or calls,
/// neither `count_slot` nor `iter_slot` mutated in body, and if `count_slot` is a constant,
/// `count >= 4` and fits in `i32`.
fn is_swar_unroll_4x_eligible(
    count_slot: usize,
    iter_slot: usize,
    body: &StoreWorldStmt,
    consts: &BTreeMap<usize, u64>,
) -> bool {
    fn inspect(stmt: &StoreWorldStmt, count: &mut usize) -> bool {
        match stmt {
            StoreWorldStmt::Nop => true,
            StoreWorldStmt::Pair(a, b) => inspect(a, count) && inspect(b, count),
            StoreWorldStmt::IfNz {
                then_body,
                else_body,
                ..
            } => {
                *count += 1;
                *count <= 24 && inspect(then_body, count) && inspect(else_body, count)
            }
            StoreWorldStmt::BreakIf { .. }
            | StoreWorldStmt::ForLoop { .. }
            | StoreWorldStmt::Call { .. }
            | StoreWorldStmt::CallSW { .. } => false,
            StoreWorldStmt::SetConst { .. }
            | StoreWorldStmt::Copy { .. }
            | StoreWorldStmt::BinOp { .. }
            | StoreWorldStmt::Load { .. }
            | StoreWorldStmt::LoadBE { .. }
            | StoreWorldStmt::Store { .. }
            | StoreWorldStmt::StoreBE { .. } => {
                *count += 1;
                *count <= 24
            }
        }
    }

    if let Some(&c) = consts.get(&count_slot) {
        if c < 4 || fits_i32(c - (c % 4)).is_none() {
            return false;
        }
    }
    let mut stmt_count = 0usize;
    if !inspect(body, &mut stmt_count) || stmt_count == 0 {
        return false;
    }
    let written = collect_written_slot_set(body);
    !written.contains(&count_slot) && !written.contains(&iter_slot)
}

fn disp_kind_to_i32(disp: DispKind) -> i32 {
    match disp {
        DispKind::Zero => 0,
        DispKind::Disp8(d) => i32::from(d),
        DispKind::Disp32(d) => d,
    }
}

/// Update basic-block `known_zext32` register mask (bit `r` set iff upper 32 bits of `r` are
/// guaranteed zero after executing `inst`).
fn update_known_zext32(inst: SuperoptTypedInst, known_zext32: u16) -> u16 {
    let eff = superopt_inst_effect(inst);
    let mut next = known_zext32 & !eff.defs_mask;
    match inst {
        SuperoptTypedInst::Base(
            RegAllocInst::XorSelf32 { dst }
            | RegAllocInst::MovImm32Z { dst, .. }
            | RegAllocInst::MovzxAl { dst }
            | RegAllocInst::LoadMemDisp {
                width: MemWidth::U8 | MemWidth::U16 | MemWidth::U32,
                dst,
                ..
            }
            | RegAllocInst::LoadMemIdxSubForcedRex { dst, .. },
        )
        | SuperoptTypedInst::Mov32ZextRR { dst, .. }
        | SuperoptTypedInst::Alu32RR { dst, .. }
        | SuperoptTypedInst::Alu32RI8 { dst, .. }
        | SuperoptTypedInst::Alu32RI32 { dst, .. }
        | SuperoptTypedInst::Imul32RRI8 { dst, .. }
        | SuperoptTypedInst::Imul32RRI32 { dst, .. }
        | SuperoptTypedInst::Rol32One(dst)
        | SuperoptTypedInst::Ror32One(dst)
        | SuperoptTypedInst::Rol32Imm8 { dst, .. }
        | SuperoptTypedInst::LoadMemIdxDisp {
            width: MemWidth::U8 | MemWidth::U16 | MemWidth::U32,
            dst,
            ..
        } => {
            next |= rbit(dst);
        }
        SuperoptTypedInst::Base(RegAllocInst::MovRR { dst, src }) => {
            if (known_zext32 & rbit(src)) != 0 {
                next |= rbit(dst);
            }
        }
        _ => {}
    }
    next
}

/// Basic-block value-numbering, store-to-reload forwarding, dead-store/dead-move elimination,
/// redundant 32-bit zero-extension elimination, `mov + add/sub/shl -> lea` and `lea` chaining
/// fusion, redundant `test` elision, and fallthrough `jmp` elimination.
/// Preserves every `LabelId` and emits strictly valid [`SuperoptTypedInst`] encodings.
fn optimize_superopt_asm(
    asm: TypedAsmProgram<SuperoptTypedInst>,
    stats: &mut SuperoptPassStats,
    enable_v12_peepholes: bool,
) -> TypedAsmProgram<SuperoptTypedInst> {
    // Prefer non-scratch allocatable regs first so forwarded sources stay live longer.
    const SUPEROPT_PREF_GPRS: [Gpr; 14] = [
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
    let mut items: Vec<TypedAsmItem<SuperoptTypedInst>> = asm.items().to_vec();

    for _round in 0..3 {
        let mut changed = false;

        // --- Sub-pass 1: Forward basic-block value-numbering & spill/const/move forwarding ---
        let forward = forward_bb_value_numbering(&items, &SUPEROPT_PREF_GPRS);
        stats.peephole_spills_elided += forward.spills_elided;
        stats.peephole_moves_elided += forward.moves_elided;
        if forward.changed {
            changed = true;
        }
        items = forward.items;

        // --- Sub-pass 2: Backward basic-block dead-def, dead-spill-store & flag-liveness ---
        let backward = backward_dead_def_elim(&items);
        if backward.spills_elided > 0 || backward.moves_elided > 0 {
            stats.peephole_spills_elided += backward.spills_elided;
            stats.peephole_moves_elided += backward.moves_elided;
            changed = true;
        }
        let flags_live_after = backward.flags_live_after;
        let keep = backward.keep;

        // --- Sub-pass 3: Peephole fusions (`mov + add/sub/shl -> lea`, `lea` chaining,
        //                 redundant `mov32` zext & self-mov elision, `add r, 1 -> inc`,
        //                 redundant `test` after 64/32-bit ALU, fallthrough `jmp` elision) ---
        {
            let (compact_items, compact_flags) =
                compact_kept_items(items, &keep, &flags_live_after);

            let mut out: Vec<TypedAsmItem<SuperoptTypedInst>> =
                Vec::with_capacity(compact_items.len());
            let mut known_zext32: u16 = 0;
            let mut i = 0usize;
            while i < compact_items.len() {
                // Reset basic-block zext tracking at labels and control-flow transfers.
                match compact_items[i] {
                    TypedAsmItem::Label(_)
                    | TypedAsmItem::JmpLabel { target: _ }
                    | TypedAsmItem::JccLabel { .. }
                    | TypedAsmItem::CallSite { id: _ } => {
                        known_zext32 = 0;
                    }
                    TypedAsmItem::Inst(_) => {}
                }

                // Fallthrough `jmp L` immediately followed by `Label(L)`.
                if is_fallthrough_jmp(&compact_items, i) {
                    stats.peephole_moves_elided += 1;
                    changed = true;
                    i += 1;
                    continue;
                }

                // Redundant self-move `mov r, r`.
                if let TypedAsmItem::Inst(SuperoptTypedInst::Base(RegAllocInst::MovRR {
                    dst,
                    src,
                })) = compact_items[i]
                {
                    if dst == src {
                        stats.peephole_moves_elided += 1;
                        changed = true;
                        i += 1;
                        continue;
                    }
                }

                // Redundant in-place 32-bit zero-extension `mov r32, r32` when upper 32 bits
                // of `r` are already provably zero in this basic block.
                if enable_v12_peepholes {
                    if let TypedAsmItem::Inst(SuperoptTypedInst::Mov32ZextRR { dst, src }) =
                        compact_items[i]
                    {
                        if dst == src && (known_zext32 & rbit(src)) != 0 {
                            stats.redundant_zext_elided += 1;
                            changed = true;
                            i += 1;
                            continue;
                        }
                    }
                }

                // Redundant `test r, r` immediately after 64-bit or 32-bit flag-setting ALU
                // on `r`, followed by `je`/`jne` (strictly when flags are dead after the branch,
                // because `test` clears CF/OF and sets 64-bit SF whereas ALU sets CF/OF and
                // 32-bit ALU sets 32-bit SF).
                if i + 2 < compact_items.len() && !compact_flags[i + 2] {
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
                            )
                            | SuperoptTypedInst::Alu32RR { dst, .. }
                            | SuperoptTypedInst::Alu32RI8 { dst, .. }
                            | SuperoptTypedInst::Alu32RI32 { dst, .. } => Some(dst),
                            _ => None,
                        };
                        if alu_dst == Some(tr) {
                            out.push(compact_items[i]);
                            out.push(compact_items[i + 2]);
                            known_zext32 = 0;
                            stats.peephole_flags_elided += 1;
                            changed = true;
                            i += 3;
                            continue;
                        }
                    }
                }

                // `mov dst, src; add/sub dst, imm` -> `lea dst, [src + disp]` (when flags dead).
                // `mov dst, src; add dst, src2` -> `lea dst, [src + src2]` (when flags dead).
                // `mov dst, src; shl dst, 1` -> `lea dst, [src + src]` (when flags dead).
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
                            let lea_disp = match next_inst {
                                SuperoptTypedInst::Base(RegAllocInst::AluRI8 {
                                    op: AluOp::Add,
                                    dst: d2,
                                    imm8,
                                }) if d2 == dst => Some(i32::from(imm8)),
                                SuperoptTypedInst::Base(RegAllocInst::AluRI32 {
                                    op: AluOp::Add,
                                    dst: d2,
                                    imm32,
                                }) if d2 == dst => Some(imm32),
                                SuperoptTypedInst::Base(RegAllocInst::AluRI8 {
                                    op: AluOp::Sub,
                                    dst: d2,
                                    imm8,
                                }) if d2 == dst && imm8 != i8::MIN => Some(-i32::from(imm8)),
                                _ => None,
                            };
                            if let Some(disp) = lea_disp {
                                let fused = SuperoptTypedInst::LeaDisp {
                                    dst,
                                    base: src,
                                    disp: DispKind::shortest_for_base(src, disp),
                                };
                                out.push(TypedAsmItem::Inst(fused));
                                known_zext32 = update_known_zext32(fused, known_zext32);
                                stats.lea_folded += 1;
                                changed = true;
                                i += 2;
                                continue;
                            }
                            match next_inst {
                                SuperoptTypedInst::Base(RegAllocInst::AluRR {
                                    op: AluOp::Add,
                                    dst: d2,
                                    src: src2,
                                }) if d2 == dst && src2 != dst && src2 != Gpr::Rsp => {
                                    let fused = SuperoptTypedInst::LeaIdxDisp {
                                        dst,
                                        base: src,
                                        idx: src2,
                                        disp: DispKind::shortest_for_base(src, 0),
                                    };
                                    out.push(TypedAsmItem::Inst(fused));
                                    known_zext32 = update_known_zext32(fused, known_zext32);
                                    stats.lea_folded += 1;
                                    changed = true;
                                    i += 2;
                                    continue;
                                }
                                SuperoptTypedInst::Base(RegAllocInst::ShiftOne {
                                    op: ShiftOp::Shl,
                                    dst: d2,
                                }) if enable_v12_peepholes && d2 == dst && src != Gpr::Rsp => {
                                    let fused = SuperoptTypedInst::LeaIdxDisp {
                                        dst,
                                        base: src,
                                        idx: src,
                                        disp: DispKind::shortest_for_base(src, 0),
                                    };
                                    out.push(TypedAsmItem::Inst(fused));
                                    known_zext32 = update_known_zext32(fused, known_zext32);
                                    stats.lea_folded += 1;
                                    changed = true;
                                    i += 2;
                                    continue;
                                }
                                _ => {}
                            }
                        }
                    }

                    // `lea` chaining fusion (when flags dead):
                    // - `lea dst, [base + d1]; add/sub dst, d2` -> `lea dst, [base + (d1 + d2)]`
                    // - `lea dst, [base + d1]; add dst, idx` -> `lea dst, [base + idx + d1]`
                    // - `lea dst, [base + idx + d1]; add/sub dst, d2` -> `lea dst, [base + idx + (d1 + d2)]`
                    if enable_v12_peepholes {
                        if let (TypedAsmItem::Inst(first_inst), TypedAsmItem::Inst(next_inst)) =
                            (compact_items[i], compact_items[i + 1])
                        {
                            let imm_delta = |expected_dst: Gpr| -> Option<i32> {
                                match next_inst {
                                    SuperoptTypedInst::Base(RegAllocInst::AluRI8 {
                                        op: AluOp::Add,
                                        dst: d2,
                                        imm8,
                                    }) if d2 == expected_dst => Some(i32::from(imm8)),
                                    SuperoptTypedInst::Base(RegAllocInst::AluRI32 {
                                        op: AluOp::Add,
                                        dst: d2,
                                        imm32,
                                    }) if d2 == expected_dst => Some(imm32),
                                    SuperoptTypedInst::Base(RegAllocInst::AluRI8 {
                                        op: AluOp::Sub,
                                        dst: d2,
                                        imm8,
                                    }) if d2 == expected_dst && imm8 != i8::MIN => {
                                        Some(-i32::from(imm8))
                                    }
                                    _ => None,
                                }
                            };
                            match first_inst {
                                SuperoptTypedInst::LeaDisp { dst, base, disp }
                                    if base != Gpr::Rsp && dst != Gpr::Rsp =>
                                {
                                    if let Some(delta) = imm_delta(dst) {
                                        if let Some(total) =
                                            disp_kind_to_i32(disp).checked_add(delta)
                                        {
                                            let fused = SuperoptTypedInst::LeaDisp {
                                                dst,
                                                base,
                                                disp: DispKind::shortest_for_base(base, total),
                                            };
                                            out.push(TypedAsmItem::Inst(fused));
                                            known_zext32 = update_known_zext32(fused, known_zext32);
                                            stats.lea_folded += 1;
                                            changed = true;
                                            i += 2;
                                            continue;
                                        }
                                    }
                                    if let SuperoptTypedInst::Base(RegAllocInst::AluRR {
                                        op: AluOp::Add,
                                        dst: d2,
                                        src: idx,
                                    }) = next_inst
                                    {
                                        if d2 == dst && idx != dst && idx != Gpr::Rsp {
                                            let fused = SuperoptTypedInst::LeaIdxDisp {
                                                dst,
                                                base,
                                                idx,
                                                disp: DispKind::shortest_for_base(
                                                    base,
                                                    disp_kind_to_i32(disp),
                                                ),
                                            };
                                            out.push(TypedAsmItem::Inst(fused));
                                            known_zext32 = update_known_zext32(fused, known_zext32);
                                            stats.lea_folded += 1;
                                            changed = true;
                                            i += 2;
                                            continue;
                                        }
                                    }
                                }
                                SuperoptTypedInst::LeaIdxDisp {
                                    dst,
                                    base,
                                    idx,
                                    disp,
                                } if base != Gpr::Rsp && idx != Gpr::Rsp && dst != Gpr::Rsp => {
                                    if let Some(delta) = imm_delta(dst) {
                                        if let Some(total) =
                                            disp_kind_to_i32(disp).checked_add(delta)
                                        {
                                            let fused = SuperoptTypedInst::LeaIdxDisp {
                                                dst,
                                                base,
                                                idx,
                                                disp: DispKind::shortest_for_base(base, total),
                                            };
                                            out.push(TypedAsmItem::Inst(fused));
                                            known_zext32 = update_known_zext32(fused, known_zext32);
                                            stats.lea_folded += 1;
                                            changed = true;
                                            i += 2;
                                            continue;
                                        }
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                }

                // Compact `add r, 1` -> 3-byte `inc r` when flags are dead.
                if let Some(inc) = try_compact_add1_to_inc(compact_items[i], compact_flags[i]) {
                    out.push(TypedAsmItem::Inst(inc));
                    known_zext32 = update_known_zext32(inc, known_zext32);
                    stats.peephole_moves_elided += 1;
                    changed = true;
                    i += 1;
                    continue;
                }

                if let TypedAsmItem::Inst(inst) = compact_items[i] {
                    known_zext32 = update_known_zext32(inst, known_zext32);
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

    rebuild_typed_asm_program(items)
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
    compile_store_world_superopt_with_options(prog, SuperoptOptions::default_superopt())
}

fn compile_store_world_superopt_with_options(
    prog: &StoreWorldSsaProgram,
    options: SuperoptOptions,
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
    require_leaf_store_world(prog, "E_SUPEROPT_NON_LEAF", "compile_store_world_superopt")?;

    let baseline = compile_store_world_regalloc(prog)?;
    let plan = build_superopt_plan(prog, options)?;
    let mut emitter = SuperoptEmitter::new(&plan);

    // System V AMD64 Prologue
    emit_frame_prologue(
        &mut emitter.asm,
        &plan.saved_callee_regs,
        plan.frame_bytes,
        |asm, r| asm.push(SuperoptTypedInst::Base(RegAllocInst::PushReg(r))),
        emit_mov_rr,
        |asm, bytes| emit_adjust_rsp(asm, AluOp::Sub, bytes),
    )?;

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
        emit_adjust_rsp(&mut emitter.asm, AluOp::Add, plan.frame_bytes)?;
        emitter
            .asm
            .push(SuperoptTypedInst::Base(RegAllocInst::PopReg(Gpr::Rbp)));
    }
    for &reg in plan.saved_callee_regs.iter().rev() {
        emitter
            .asm
            .push(SuperoptTypedInst::Base(RegAllocInst::PopReg(reg)));
    }
    emitter.asm.push(SuperoptTypedInst::Base(RegAllocInst::Ret));

    let mut simd_sites = emitter.simd_sites;
    let simd_label_ranges = emitter.simd_label_ranges;
    let mut stats = emitter.stats;
    stats.imm64_hoisted = plan.imm64_hoisted;
    let loop_labels = emitter.loops;
    let optimized_asm =
        optimize_superopt_asm(emitter.asm, &mut stats, options.enable_v12_peepholes);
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
        plan.slot_locs
            .iter()
            .map(|&loc| loc.report_location())
            .collect(),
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
    parse_and_compile_store_world_ssa(
        ssa_src,
        fn_name_override,
        compile_store_world_superopt,
        |art| {
            (
                &mut art.fn_name,
                &mut art.witness.fn_name,
                &mut art.locations.fn_name,
                &art.text_bytes,
                &mut art.elf_bytes,
                &mut art.elf_blake3,
            )
        },
    )
}

/// Compile a leaf `StoreWorldSsaProgram` under an explicit [`LowerCandidateProfile`].
///
/// Strictly untrusted and data-only: emits ZERO Lean code, ZERO proof terms, and ZERO
/// `independent_kernel_verified` flags.
pub fn compile_store_world_with_profile(
    prog: &StoreWorldSsaProgram,
    profile: LowerCandidateProfile,
) -> Result<SuperoptStoreWorldArtifact, CallError> {
    match profile {
        LowerCandidateProfile::BaselineRegalloc => {
            let base = compile_store_world_regalloc(prog)?;
            let text_len = base.text_len;
            let raw_text_blake3 = blake3::hash(&base.text_bytes).to_hex().to_string();
            let witness = SuperoptWitness {
                schema: SUPEROPT_WITNESS_SCHEMA.to_string(),
                trust_role: "untrusted-baseline-regalloc-emitter".to_string(),
                fn_name: base.fn_name.clone(),
                ssa_blake3: base.ssa_blake3.clone(),
                text_blake3: base.text_blake3.clone(),
                raw_text_blake3: raw_text_blake3.clone(),
                isa_required: "x86_64".to_string(),
                stats: SuperoptPassStats::default(),
                simd_sites: Vec::new(),
            };
            Ok(SuperoptStoreWorldArtifact {
                fn_name: base.fn_name,
                ssa_blake3: base.ssa_blake3,
                text_len,
                baseline_regalloc_text_len: text_len,
                size_reduction_bytes: 0,
                size_reduction_pct: 0.0,
                frame_bytes: base.frame_bytes,
                static_stack_bound_bytes: base.static_stack_bound_bytes,
                saved_callee_regs: base.saved_callee_regs,
                text_blake3: base.text_blake3,
                raw_text_blake3,
                elf_blake3: base.elf_blake3,
                witness,
                locations: base.locations,
                text_bytes: base.text_bytes,
                elf_bytes: base.elf_bytes,
            })
        }
        LowerCandidateProfile::SuperoptPeephole
        | LowerCandidateProfile::SwarUnrolled4x
        | LowerCandidateProfile::SimdAvx2Vectorized => {
            compile_store_world_superopt_with_options(prog, SuperoptOptions::for_profile(profile))
        }
    }
}

/// Parse and compile a leaf `StoreWorld` `.nssa` source string under an explicit
/// [`LowerCandidateProfile`].
pub fn compile_store_world_ssa_with_profile(
    ssa_src: &str,
    fn_name_override: Option<&str>,
    profile: LowerCandidateProfile,
) -> Result<SuperoptStoreWorldArtifact, CallError> {
    parse_and_compile_store_world_ssa(
        ssa_src,
        fn_name_override,
        |prog| compile_store_world_with_profile(prog, profile),
        |art| {
            (
                &mut art.fn_name,
                &mut art.witness.fn_name,
                &mut art.locations.fn_name,
                &art.text_bytes,
                &mut art.elf_bytes,
                &mut art.elf_blake3,
            )
        },
    )
}

/// Build the data-only [`CandidateStructuralWitness`] and deterministic digest for a lowered
/// [`SuperoptStoreWorldArtifact`] under `profile`.
#[must_use]
pub fn build_candidate_structural_witness(
    profile: LowerCandidateProfile,
    artifact: &SuperoptStoreWorldArtifact,
) -> (String, CandidateStructuralWitness) {
    let s = &artifact.witness.stats;
    let peephole_fusions_total = s
        .imm_alu_folded
        .saturating_add(s.imm_cmp_folded)
        .saturating_add(s.imm_shift_folded)
        .saturating_add(s.imm_mul_folded)
        .saturating_add(s.mov32_zext_folded)
        .saturating_add(s.rol64_fusions)
        .saturating_add(s.rol32_fusions)
        .saturating_add(s.alu32_wrap_folded)
        .saturating_add(s.disp_mem_folded)
        .saturating_add(s.addr_index_folded)
        .saturating_add(s.lea_folded)
        .saturating_add(s.break_cmp_fused)
        .saturating_add(s.parallel_copy_blocks)
        .saturating_add(s.peephole_spills_elided)
        .saturating_add(s.peephole_moves_elided)
        .saturating_add(s.peephole_flags_elided)
        .saturating_add(s.mul_strength_reduced)
        .saturating_add(s.add_shl_folded)
        .saturating_add(s.redundant_zext_elided);

    let mut hasher = blake3::Hasher::new();
    hasher.update(b"noble-superopt-portfolio-candidate/v1\0");
    hasher.update(profile.as_str().as_bytes());
    hasher.update(&[0u8]);
    hasher.update(artifact.ssa_blake3.as_bytes());
    hasher.update(&[0u8]);
    hasher.update(artifact.raw_text_blake3.as_bytes());
    hasher.update(&(artifact.text_len as u64).to_le_bytes());
    hasher.update(&(artifact.static_stack_bound_bytes as u64).to_le_bytes());
    let candidate_digest_blake3 = hasher.finalize().to_hex().to_string();

    let witness = CandidateStructuralWitness {
        schema: SUPEROPT_CANDIDATE_WITNESS_SCHEMA.to_string(),
        trust_role: "untrusted_superopt_portfolio_emitter".to_string(),
        profile,
        fn_name: artifact.fn_name.clone(),
        ssa_blake3: artifact.ssa_blake3.clone(),
        text_blake3: artifact.text_blake3.clone(),
        raw_text_blake3: artifact.raw_text_blake3.clone(),
        text_len: artifact.text_len,
        static_stack_bound_bytes: artifact.static_stack_bound_bytes,
        frame_bytes: artifact.frame_bytes,
        isa_required: artifact.witness.isa_required.clone(),
        peephole_fusions_total,
        swar_unrolled_4x_loops: s.swar_unrolled_4x_loops,
        simd_vector_sites: artifact.witness.simd_sites.len(),
        avx2_instructions_emitted: s.avx2_instructions_emitted,
        stats: s.clone(),
        simd_sites: artifact.witness.simd_sites.clone(),
    };
    (candidate_digest_blake3, witness)
}

/// Compile a leaf `StoreWorldSsaProgram` across ALL 4 deterministic lowering profiles
/// (`BaselineRegalloc`, `SuperoptPeephole`, `SwarUnrolled4x`, `SimdAvx2Vectorized`), returning
/// exact machine code + data-only structural witness metadata for each candidate.
pub fn compile_store_world_portfolio(
    prog: &StoreWorldSsaProgram,
) -> Result<Vec<PortfolioCandidateArtifact>, CallError> {
    let mut out = Vec::with_capacity(LowerCandidateProfile::ALL.len());
    for profile in LowerCandidateProfile::ALL {
        let artifact = compile_store_world_with_profile(prog, profile)?;
        let (candidate_digest_blake3, structural_witness) =
            build_candidate_structural_witness(profile, &artifact);
        out.push(PortfolioCandidateArtifact {
            profile,
            candidate_digest_blake3,
            structural_witness,
            artifact,
        });
    }
    Ok(out)
}

/// Parse a leaf `StoreWorld` `.nssa` source string and compile ALL 4 deterministic lowering
/// profiles (`BaselineRegalloc`, `SuperoptPeephole`, `SwarUnrolled4x`, `SimdAvx2Vectorized`).
pub fn compile_store_world_ssa_portfolio(
    ssa_src: &str,
    fn_name_override: Option<&str>,
) -> Result<Vec<PortfolioCandidateArtifact>, CallError> {
    let mut out = Vec::with_capacity(LowerCandidateProfile::ALL.len());
    for profile in LowerCandidateProfile::ALL {
        let artifact = compile_store_world_ssa_with_profile(ssa_src, fn_name_override, profile)?;
        let (candidate_digest_blake3, structural_witness) =
            build_candidate_structural_witness(profile, &artifact);
        out.push(PortfolioCandidateArtifact {
            profile,
            candidate_digest_blake3,
            structural_witness,
            artifact,
        });
    }
    Ok(out)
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
    let pinned = "clang";
    if Path::new(pinned).is_file() {
        return pinned.to_string();
    }
    let raw = "clang";
    if Path::new(raw).is_file() {
        return raw.to_string();
    }
    "clang".to_string()
}
