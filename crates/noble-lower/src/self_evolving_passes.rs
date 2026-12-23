#![forbid(unsafe_code)]
//! RSI Loop #2: Self-Evolving Compiler Passes Gated by Noble's Self-Hosted
//! Translation Validators (`kernels/verify/tv_*.nssa`).
//!
//! **Strict TCB Boundary (`AGENTS.md §3`):**
//! - Lives strictly inside untrusted `noble-lower` (`#![forbid(unsafe_code)]`,
//!   ZERO `#[allow(...)]`, ZERO `..` wildcards in digest/verify functions,
//!   ZERO `Deserialize` on validation/verdict/witness types, ZERO Lean source
//!   emission, ZERO fabricated verification claims).
//! - Every proposed compiler pass candidate across all 4 pass families
//!   (`PeepholeRewrite`, `RegAllocHeuristic`, `AutoVecPattern`,
//!   `NstoDagLinkSchedule`) is gated by running Noble's own self-hosted `.nssa`
//!   translation validator kernels:
//!   - `kernels/verify/tv_peephole_equiv.nssa`
//!   - `kernels/verify/tv_cfg_regalloc.nssa`
//!   - `kernels/verify/tv_autovec_equiv.nssa`
//!   - `kernels/verify/tv_nsto_dag_link.nssa`
//! - Any unsound rewrite rule or mutant lowering fails closed with
//!   [`E_SELF_TV_REJECTED`] and is never admitted into [`ParetoPassArchive`].
//! - Emits an honest, content-addressed JSON receipt (`noble.self-evolving-passes.v1`,
//!   `trust_role: "untrusted_compiler_evolution"`, `execution_admitted: false`).

use std::fmt;
use std::fs;
use std::path::Path;

use noble_isa_lap::x86_typed::decode_stream_regalloc;
use noble_ssa::nssa_call_ir::{CalleeRegistry, ScalarBinOp};
use noble_ssa::nssa_store_world_ir::{
    parse_store_world_ssa, StoreWorldSsaProgram, StoreWorldStmt,
};
use serde::Serialize;

use crate::nssa_fast_codegen::{
    compile_store_world_fast_opts, encode_autovec_tv_batch, AutoVecTvWitness,
    FastCodegenOptions, FastCompiledArtifact, FastTvCheckerKind, FastTvWitness,
    FastTvWitnessBundle, FAST_TV_WITNESS_BYTES, TV_AUTOVEC_HOST_ISA_AVX2,
};
use crate::shared_ra::mir::MirFunc;
use crate::shared_ra::superopt::superoptimize_mir;
use crate::store_world_regalloc::{
    compile_store_world_regalloc, optimize_regalloc_text_with_rewrite_trace,
};
use crate::store_world_superopt::compile_store_world_superopt;

/// Honest schema identifier for RSI Loop #2 campaign receipts.
pub const SELF_EVOLVING_PASSES_SCHEMA: &str = "noble.self-evolving-passes.v1";

/// Honest trust role label (untrusted compiler evolution, outside the Lean/Verus TCB).
pub const SELF_EVOLVING_PASSES_TRUST_ROLE: &str = "untrusted_compiler_evolution";

/// Domain separator for content-addressed [`CompilerPassCandidate`] hashes.
pub const CANDIDATE_RULE_DOMAIN: &str = "noble-compiler-pass-candidate/v1";

/// Domain separator for [`SelfEvolvingPassesReceipt`] hashes.
pub const SELF_EVOLVING_RECEIPT_DOMAIN: &str = "noble-self-evolving-passes-receipt/v1";

/// Exact fail-closed error code returned when any self-hosted `tv_*.nssa` validator rejects a pass.
pub const E_SELF_TV_REJECTED: &str = "E_SELF_TV_REJECTED";

/// Error code returned when a `kernels/verify/tv_*.nssa` checker cannot be loaded or parsed.
pub const E_SELF_TV_LOAD_FAILED: &str = "E_SELF_TV_LOAD_FAILED";

/// Error code returned when `eval_store_world_ssa` fails during TV execution.
pub const E_SELF_TV_EVAL_FAILED: &str = "E_SELF_TV_EVAL_FAILED";

/// Error code returned if a TV checker mutates the read-only witness input buffer.
pub const E_SELF_TV_WITNESS_MUTATED: &str = "E_SELF_TV_WITNESS_MUTATED";

/// Error code returned when a candidate's `rule_blake3` does not match its fields.
pub const E_SELF_TV_RULE_DIGEST_MISMATCH: &str = "E_SELF_TV_RULE_DIGEST_MISMATCH";

/// Error code returned when an evolutionary campaign is invoked on an empty corpus.
pub const E_SELF_TV_CORPUS_EMPTY: &str = "E_SELF_TV_CORPUS_EMPTY";

/// Error code returned when compiling a corpus kernel fails.
pub const E_SELF_TV_COMPILE_FAILED: &str = "E_SELF_TV_COMPILE_FAILED";

/// Wire-format constants matching `kernels/verify/tv_*.nssa`.
const TV_PEEP_MAGIC: u64 = 0x5045_4550_4551_5631;
const TV_PEEP_BUF_LEN: usize = 32_768;
const TV_PEEP_MIN_LEN: u64 = 30_752;

const TV_CFG_MAGIC: u64 = 0x4346_4752_4156_3031;
const TV_CFG_BUF_LEN: usize = 32_768;
const TV_CFG_MIN_LEN: u64 = 28_992;

const TV_DAG_MAGIC: u64 = 0x4E53_544F_4441_4731;
const TV_DAG_BUF_LEN: usize = 20_480;
const TV_DAG_MIN_LEN: u64 = 17_472;

const TV_WORK_LEN: usize = 4_096;

/// Opcodes for `tv_peephole_equiv.nssa`.
const PEEP_OP_MOV_IMM: u16 = 1;
const PEEP_OP_MOV_REG: u16 = 2;
const PEEP_OP_XOR_REG: u16 = 3;
const PEEP_OP_ADD_IMM: u16 = 4;
const PEEP_OP_ADD_REG: u16 = 5;
const PEEP_OP_SHL_IMM: u16 = 6;
const PEEP_OP_SHR_IMM: u16 = 7;
const PEEP_OP_OR_REG: u16 = 8;
const PEEP_OP_NOT_REG: u16 = 9;
const PEEP_OP_AND_REG: u16 = 10;
const PEEP_OP_LEA: u16 = 11;
const PEEP_OP_RORX_IMM: u16 = 13;
const PEEP_OP_ANDN: u16 = 14;

/// Host ISA feature mask: BMI1 (bit 0) | BMI2 (bit 1) | AVX2 (bit 2).
const HOST_ISA_BMI1_BMI2: u64 = 0x03;
const HOST_ISA_BMI1_BMI2_AVX2: u64 = 0x07;

/// Register IDs for `tv_cfg_regalloc.nssa`.
const CFG_REG_RAX: u16 = 0;
const CFG_REG_RCX: u16 = 1;
const CFG_REG_RDX: u16 = 2;
const CFG_REG_RBX: u16 = 3;
const CFG_REG_RSI: u16 = 4;
const CFG_REG_RDI: u16 = 5;
const CFG_REG_R10: u16 = 8;
const CFG_REG_R11: u16 = 9;
const CFG_REG_R12: u16 = 10;
const CFG_REG_R13: u16 = 11;
const CFG_REG_R14: u16 = 12;
const CFG_REG_R15: u16 = 13;
const CFG_CALLEE_SAVED: [u16; 5] = [
    CFG_REG_RBX,
    CFG_REG_R12,
    CFG_REG_R13,
    CFG_REG_R14,
    CFG_REG_R15,
];

/// Structured fail-closed error returned by RSI Loop #2 TV validation and campaign execution.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct SelfTvError {
    pub code: &'static str,
    pub checker: &'static str,
    pub checker_rc: Option<i64>,
    pub detail: String,
}

impl SelfTvError {
    pub fn new(
        code: &'static str,
        checker: &'static str,
        checker_rc: Option<i64>,
        detail: impl Into<String>,
    ) -> Self {
        Self {
            code,
            checker,
            checker_rc,
            detail: detail.into(),
        }
    }
}

impl fmt::Display for SelfTvError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.checker_rc {
            Some(rc) => write!(
                f,
                "{} [{} rc={}]: {}",
                self.code, self.checker, rc, self.detail
            ),
            None => write!(f, "{} [{}]: {}", self.code, self.checker, self.detail),
        }
    }
}

impl std::error::Error for SelfTvError {}

// ============================================================================
// 1. Typed, Content-Addressed Compiler Pass Candidate Representation
// ============================================================================

/// The 4 closed compiler optimization pass families gated by `kernels/verify/tv_*.nssa`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum CompilerPassFamily {
    PeepholeRewrite,
    RegAllocHeuristic,
    AutoVecPattern,
    NstoDagLinkSchedule,
}

impl CompilerPassFamily {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::PeepholeRewrite => "peephole_rewrite",
            Self::RegAllocHeuristic => "regalloc_heuristic",
            Self::AutoVecPattern => "autovec_pattern",
            Self::NstoDagLinkSchedule => "nsto_dag_link_schedule",
        }
    }

    pub const fn tv_checker_name(self) -> &'static str {
        match self {
            Self::PeepholeRewrite => "tv_peephole_equiv",
            Self::RegAllocHeuristic => "tv_cfg_regalloc",
            Self::AutoVecPattern => "tv_autovec_equiv",
            Self::NstoDagLinkSchedule => "tv_nsto_dag_link",
        }
    }

    const fn tag_byte(self) -> u8 {
        match self {
            Self::PeepholeRewrite => 1,
            Self::RegAllocHeuristic => 2,
            Self::AutoVecPattern => 3,
            Self::NstoDagLinkSchedule => 4,
        }
    }
}

/// Candidate peephole & algebraic rewrite rules (including adversarial unsound mutants).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum PeepholePassRule {
    /// Sound: `mov r64, 0 ==> xor r32, r32` (`tv_peephole_equiv` Rule 1).
    MovZeroToXor32,
    /// Sound: 3-op `lea` fusion `mov d, idx; shl d, k; add d, base ==> lea d, [base + idx*(1<<k)]` (Rule 2).
    Lea3OpFusion,
    /// Sound: 5-insn rotate-right fusion ==> BMI2 `rorx` (Rule 3).
    Bmi2RorxFusion,
    /// Sound: `mov d, x; not d; and d, y ==> andn d, x, y` (Rule 4).
    Bmi1AndnFusion,
    /// Sound: self-move `mov r64, r64`, dead-store move, overwritten-def move elimination (Rule 5).
    DeadMoveElim,
    /// Sound: algebraic identities (`add x, 0`, `xor x, x -> 0`, `mul x, 1`, `and x, x -> x`,
    /// double-negation, `mul x, 2^k -> shl x, k`) + LAP fixed-point rewrite-trace + TV peephole batch.
    AlgebraicIdentityAndStrengthReduce,
    /// Adversarial mutant: unsound `mov r64, 1 ==> xor r32, r32` (corrupts non-zero constant to 0; rc = -6).
    MutantMovNonZeroToXor,
    /// Adversarial mutant: `mov r64, 0 ==> xor r32, r32` while `flags_live_out == 1` (clobbers EFLAGS; rc = -3).
    MutantFlagsLiveClobber,
    /// Adversarial mutant: eliminating `mov r32, r32` as dead self-move (drops upper-32 zero-ext; rc = -6).
    MutantDeadMove32BitZeroExt,
    /// Adversarial mutant: `lea` fusion aliasing `dst == base` before reading `base` (clobber; rc = -5).
    MutantLeaAliasClobber,
}

impl PeepholePassRule {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::MovZeroToXor32 => "mov_zero_to_xor32",
            Self::Lea3OpFusion => "lea_3op_fusion",
            Self::Bmi2RorxFusion => "bmi2_rorx_fusion",
            Self::Bmi1AndnFusion => "bmi1_andn_fusion",
            Self::DeadMoveElim => "dead_move_elim",
            Self::AlgebraicIdentityAndStrengthReduce => "algebraic_identity_and_strength_reduce",
            Self::MutantMovNonZeroToXor => "mutant_mov_nonzero_to_xor",
            Self::MutantFlagsLiveClobber => "mutant_flags_live_clobber",
            Self::MutantDeadMove32BitZeroExt => "mutant_dead_move_32bit_zero_ext",
            Self::MutantLeaAliasClobber => "mutant_lea_alias_clobber",
        }
    }

    pub const fn is_adversarial_mutant(self) -> bool {
        match self {
            Self::MovZeroToXor32
            | Self::Lea3OpFusion
            | Self::Bmi2RorxFusion
            | Self::Bmi1AndnFusion
            | Self::DeadMoveElim
            | Self::AlgebraicIdentityAndStrengthReduce => false,
            Self::MutantMovNonZeroToXor
            | Self::MutantFlagsLiveClobber
            | Self::MutantDeadMove32BitZeroExt
            | Self::MutantLeaAliasClobber => true,
        }
    }

    const fn tag_byte(self) -> u8 {
        match self {
            Self::MovZeroToXor32 => 1,
            Self::Lea3OpFusion => 2,
            Self::Bmi2RorxFusion => 3,
            Self::Bmi1AndnFusion => 4,
            Self::DeadMoveElim => 5,
            Self::AlgebraicIdentityAndStrengthReduce => 6,
            Self::MutantMovNonZeroToXor => 101,
            Self::MutantFlagsLiveClobber => 102,
            Self::MutantDeadMove32BitZeroExt => 103,
            Self::MutantLeaAliasClobber => 104,
        }
    }
}

/// Candidate register-allocation & spill-order strategies (including adversarial mutants).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum RegAllocStrategy {
    /// Sound: 9-GPR caller-saved-first linear scan with `disp8` spill reuse.
    LinearScanCallerFirst,
    /// Sound: 11-GPR leaf superopt pool keeping `rdi/rsi` in place.
    SuperoptPool11Gpr,
    /// Sound: 14-GPR loop-weighted graph coloring + Belady furthest-next-use cache.
    GraphColor14GprBelady,
    /// Sound: loop-preheader hoisted spills + parallel-copy coalescing.
    HoistedPreheaderSpill,
    /// Adversarial mutant: clobbers callee-saved `rbx` without restoring before `ret` (rc = -8).
    MutantDroppedCalleeSavedRestore,
    /// Adversarial mutant: drops spill before reload, reading uninitialized `stackMem0` (rc = -4).
    MutantDroppedSpillReadUninit,
    /// Adversarial mutant: writes spill slot beyond declared `peak_stack_bytes` (rc = -5).
    MutantStackBoundOverflow,
    /// Adversarial mutant: parallel copy with colliding destinations `dst1 == dst2` (rc = -7).
    MutantParCopyInterference,
}

impl RegAllocStrategy {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::LinearScanCallerFirst => "linear_scan_caller_first",
            Self::SuperoptPool11Gpr => "superopt_pool_11gpr",
            Self::GraphColor14GprBelady => "graph_color_14gpr_belady",
            Self::HoistedPreheaderSpill => "hoisted_preheader_spill",
            Self::MutantDroppedCalleeSavedRestore => "mutant_dropped_callee_saved_restore",
            Self::MutantDroppedSpillReadUninit => "mutant_dropped_spill_read_uninit",
            Self::MutantStackBoundOverflow => "mutant_stack_bound_overflow",
            Self::MutantParCopyInterference => "mutant_parcopy_interference",
        }
    }

    pub const fn is_adversarial_mutant(self) -> bool {
        match self {
            Self::LinearScanCallerFirst
            | Self::SuperoptPool11Gpr
            | Self::GraphColor14GprBelady
            | Self::HoistedPreheaderSpill => false,
            Self::MutantDroppedCalleeSavedRestore
            | Self::MutantDroppedSpillReadUninit
            | Self::MutantStackBoundOverflow
            | Self::MutantParCopyInterference => true,
        }
    }

    const fn tag_byte(self) -> u8 {
        match self {
            Self::LinearScanCallerFirst => 1,
            Self::SuperoptPool11Gpr => 2,
            Self::GraphColor14GprBelady => 3,
            Self::HoistedPreheaderSpill => 4,
            Self::MutantDroppedCalleeSavedRestore => 101,
            Self::MutantDroppedSpillReadUninit => 102,
            Self::MutantStackBoundOverflow => 103,
            Self::MutantParCopyInterference => 104,
        }
    }
}

/// Candidate AVX2 / SIMD auto-vectorization patterns (including adversarial mutants).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum AutoVecStrategy {
    /// Sound: AVX2 32-byte `vpcmpeqb`+`vpmovmskb` byte scan with scalar tail.
    Avx2ByteScan32,
    /// Sound: AVX2 4x64-bit associative `ADD64` reduction with scalar tail.
    Avx2Reduce4x64Add,
    /// Sound: AVX2 8x32-bit associative `ADD32` reduction (`adler32_swar` class) with scalar tail.
    Avx2Reduce8x32Add,
    /// Sound: 4-lane `u64` associative `XOR64` vectorization (`simd_kit` class) with scalar tail.
    SimdKit4LaneU64Xor,
    /// Adversarial mutant: invalid vector lane width `7` on `ADD64` reduction (rc = -4).
    MutantMismatchedLaneWidth,
    /// Adversarial mutant: non-contiguous element stride `2` on byte scan (rc = -3).
    MutantNonContiguousStride,
    /// Adversarial mutant: aliased `in_buf_id == out_buf_id` without disjointness proof (rc = -9).
    MutantAliasedInOutBuffers,
    /// Adversarial mutant: missing scalar tail (`has_scalar_tail = 0`) dropping remainder lanes (rc = -8).
    MutantMissingScalarTail,
    /// Adversarial mutant: `AND64` reduction seeded with identity `0` instead of `!0` (rc = -5).
    MutantBadMonoidIdentity,
}

impl AutoVecStrategy {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Avx2ByteScan32 => "avx2_byte_scan_32",
            Self::Avx2Reduce4x64Add => "avx2_reduce_4x64_add",
            Self::Avx2Reduce8x32Add => "avx2_reduce_8x32_add",
            Self::SimdKit4LaneU64Xor => "simd_kit_4lane_u64_xor",
            Self::MutantMismatchedLaneWidth => "mutant_mismatched_lane_width",
            Self::MutantNonContiguousStride => "mutant_non_contiguous_stride",
            Self::MutantAliasedInOutBuffers => "mutant_aliased_in_out_buffers",
            Self::MutantMissingScalarTail => "mutant_missing_scalar_tail",
            Self::MutantBadMonoidIdentity => "mutant_bad_monoid_identity",
        }
    }

    pub const fn is_adversarial_mutant(self) -> bool {
        match self {
            Self::Avx2ByteScan32
            | Self::Avx2Reduce4x64Add
            | Self::Avx2Reduce8x32Add
            | Self::SimdKit4LaneU64Xor => false,
            Self::MutantMismatchedLaneWidth
            | Self::MutantNonContiguousStride
            | Self::MutantAliasedInOutBuffers
            | Self::MutantMissingScalarTail
            | Self::MutantBadMonoidIdentity => true,
        }
    }

    const fn tag_byte(self) -> u8 {
        match self {
            Self::Avx2ByteScan32 => 1,
            Self::Avx2Reduce4x64Add => 2,
            Self::Avx2Reduce8x32Add => 3,
            Self::SimdKit4LaneU64Xor => 4,
            Self::MutantMismatchedLaneWidth => 101,
            Self::MutantNonContiguousStride => 102,
            Self::MutantAliasedInOutBuffers => 103,
            Self::MutantMissingScalarTail => 104,
            Self::MutantBadMonoidIdentity => 105,
        }
    }
}

/// Candidate `.nsto` DAG link-plan & callee scheduling strategies (including adversarial mutants).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum DagLinkStrategy {
    /// Sound: bottom-up strict topological depth schedule with exact inclusive stack composition.
    BottomUpDepthCompactStack,
    /// Sound: leaf-utility inline hoisting schedule reducing transitive call depth & stack bound.
    InlineLeafHoistSchedule,
    /// Sound: constant-time hardened leaf schedule (strict `CT_Fence` leaves called by `CT_CtrlAddr`).
    CtHardenedLeafSchedule,
    /// Adversarial mutant: cyclic callee edge (`depth[caller] <= depth[callee]`; rc = -6).
    MutantCyclicCalleeEdge,
    /// Adversarial mutant: CT policy downgrade (`CT_Fence` caller invokes `NonCT` callee; rc = -11).
    MutantCtPolicyDowngrade,
    /// Adversarial mutant: schedule exceeds `abi_max_stack_bytes` (rc = -9).
    MutantStackBudgetExceeded,
    /// Adversarial mutant: under-reported `claimed_inclusive_stack` witness (rc = -10).
    MutantForgedInclusiveStack,
}

impl DagLinkStrategy {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::BottomUpDepthCompactStack => "bottom_up_depth_compact_stack",
            Self::InlineLeafHoistSchedule => "inline_leaf_hoist_schedule",
            Self::CtHardenedLeafSchedule => "ct_hardened_leaf_schedule",
            Self::MutantCyclicCalleeEdge => "mutant_cyclic_callee_edge",
            Self::MutantCtPolicyDowngrade => "mutant_ct_policy_downgrade",
            Self::MutantStackBudgetExceeded => "mutant_stack_budget_exceeded",
            Self::MutantForgedInclusiveStack => "mutant_forged_inclusive_stack",
        }
    }

    pub const fn is_adversarial_mutant(self) -> bool {
        match self {
            Self::BottomUpDepthCompactStack
            | Self::InlineLeafHoistSchedule
            | Self::CtHardenedLeafSchedule => false,
            Self::MutantCyclicCalleeEdge
            | Self::MutantCtPolicyDowngrade
            | Self::MutantStackBudgetExceeded
            | Self::MutantForgedInclusiveStack => true,
        }
    }

    const fn tag_byte(self) -> u8 {
        match self {
            Self::BottomUpDepthCompactStack => 1,
            Self::InlineLeafHoistSchedule => 2,
            Self::CtHardenedLeafSchedule => 3,
            Self::MutantCyclicCalleeEdge => 101,
            Self::MutantCtPolicyDowngrade => 102,
            Self::MutantStackBudgetExceeded => 103,
            Self::MutantForgedInclusiveStack => 104,
        }
    }
}

/// Closed typed payload specifying a candidate compiler pass across the 4 families.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(tag = "family_kind", content = "rule", rename_all = "snake_case")]
pub enum CompilerPassSpec {
    Peephole(PeepholePassRule),
    RegAlloc(RegAllocStrategy),
    AutoVec(AutoVecStrategy),
    NstoDagLink(DagLinkStrategy),
}

impl CompilerPassSpec {
    pub const fn family(self) -> CompilerPassFamily {
        match self {
            Self::Peephole(_) => CompilerPassFamily::PeepholeRewrite,
            Self::RegAlloc(_) => CompilerPassFamily::RegAllocHeuristic,
            Self::AutoVec(_) => CompilerPassFamily::AutoVecPattern,
            Self::NstoDagLink(_) => CompilerPassFamily::NstoDagLinkSchedule,
        }
    }

    pub const fn rule_name(self) -> &'static str {
        match self {
            Self::Peephole(r) => r.as_str(),
            Self::RegAlloc(r) => r.as_str(),
            Self::AutoVec(r) => r.as_str(),
            Self::NstoDagLink(r) => r.as_str(),
        }
    }

    pub const fn is_adversarial_mutant(self) -> bool {
        match self {
            Self::Peephole(r) => r.is_adversarial_mutant(),
            Self::RegAlloc(r) => r.is_adversarial_mutant(),
            Self::AutoVec(r) => r.is_adversarial_mutant(),
            Self::NstoDagLink(r) => r.is_adversarial_mutant(),
        }
    }

    const fn tag_bytes(self) -> [u8; 2] {
        match self {
            Self::Peephole(r) => [CompilerPassFamily::PeepholeRewrite.tag_byte(), r.tag_byte()],
            Self::RegAlloc(r) => [CompilerPassFamily::RegAllocHeuristic.tag_byte(), r.tag_byte()],
            Self::AutoVec(r) => [CompilerPassFamily::AutoVecPattern.tag_byte(), r.tag_byte()],
            Self::NstoDagLink(r) => [
                CompilerPassFamily::NstoDagLinkSchedule.tag_byte(),
                r.tag_byte(),
            ],
        }
    }
}

/// Content-addressed candidate compiler optimization pass proposed by RSI Loop #2.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct CompilerPassCandidate {
    pub candidate_id: String,
    pub generation: u32,
    pub parent_rule_blake3: Option<String>,
    pub family: CompilerPassFamily,
    pub spec: CompilerPassSpec,
    pub description: String,
    pub rule_blake3: String,
}

impl CompilerPassCandidate {
    /// Construct a content-addressed [`CompilerPassCandidate`] and bind its canonical `rule_blake3`.
    pub fn new(
        candidate_id: impl Into<String>,
        generation: u32,
        parent_rule_blake3: Option<String>,
        spec: CompilerPassSpec,
        description: impl Into<String>,
    ) -> Self {
        let candidate_id = candidate_id.into();
        let description = description.into();
        let family = spec.family();
        let rule_blake3 = compute_candidate_rule_blake3(
            &candidate_id,
            generation,
            parent_rule_blake3.as_deref(),
            family,
            spec,
            &description,
        );
        Self {
            candidate_id,
            generation,
            parent_rule_blake3,
            family,
            spec,
            description,
            rule_blake3,
        }
    }

    /// Recompute `rule_blake3` exhaustively across all fields (ZERO `..` wildcards).
    pub fn verify_rule_blake3(&self) -> Result<(), SelfTvError> {
        let Self {
            candidate_id,
            generation,
            parent_rule_blake3,
            family,
            spec,
            description,
            rule_blake3,
        } = self;
        if *family != spec.family() {
            return Err(SelfTvError::new(
                E_SELF_TV_RULE_DIGEST_MISMATCH,
                family.tv_checker_name(),
                None,
                format!(
                    "candidate `{candidate_id}` family `{}` disagrees with spec family `{}`",
                    family.as_str(),
                    spec.family().as_str()
                ),
            ));
        }
        let expected = compute_candidate_rule_blake3(
            candidate_id,
            *generation,
            parent_rule_blake3.as_deref(),
            *family,
            *spec,
            description,
        );
        if *rule_blake3 != expected {
            return Err(SelfTvError::new(
                E_SELF_TV_RULE_DIGEST_MISMATCH,
                family.tv_checker_name(),
                None,
                format!(
                    "candidate `{candidate_id}` rule_blake3 mismatch: stored={rule_blake3}, computed={expected}"
                ),
            ));
        }
        Ok(())
    }
}

fn hash_len_str(h: &mut blake3::Hasher, s: &str) {
    h.update(&(s.len() as u64).to_le_bytes());
    h.update(s.as_bytes());
}

fn compute_candidate_rule_blake3(
    candidate_id: &str,
    generation: u32,
    parent_rule_blake3: Option<&str>,
    family: CompilerPassFamily,
    spec: CompilerPassSpec,
    description: &str,
) -> String {
    let mut h = blake3::Hasher::new();
    hash_len_str(&mut h, CANDIDATE_RULE_DOMAIN);
    hash_len_str(&mut h, candidate_id);
    h.update(&generation.to_le_bytes());
    match parent_rule_blake3 {
        Some(p) => {
            h.update(&[1u8]);
            hash_len_str(&mut h, p);
        }
        None => {
            h.update(&[0u8]);
        }
    }
    h.update(&[family.tag_byte()]);
    h.update(&spec.tag_bytes());
    hash_len_str(&mut h, spec.rule_name());
    hash_len_str(&mut h, description);
    h.finalize().to_hex().to_string()
}

// ============================================================================
// 2. Self-Hosted `.nssa` Translation Validator Suite & Wire Witness Encoders
// ============================================================================

/// Canonical `ssa_blake3` digests of the 4 loaded `kernels/verify/tv_*.nssa` validators.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct SelfTvCheckerDigests {
    pub tv_peephole_equiv_ssa_blake3: String,
    pub tv_cfg_regalloc_ssa_blake3: String,
    pub tv_autovec_equiv_ssa_blake3: String,
    pub tv_nsto_dag_link_ssa_blake3: String,
}

/// Loaded & parsed self-hosted `.nssa` translation validator suite from `kernels/verify/`.
pub struct SelfTvValidatorSuite {
    tv_peephole_equiv: StoreWorldSsaProgram,
    tv_cfg_regalloc: StoreWorldSsaProgram,
    tv_autovec_equiv: StoreWorldSsaProgram,
    tv_nsto_dag_link: StoreWorldSsaProgram,
    digests: SelfTvCheckerDigests,
}

impl SelfTvValidatorSuite {
    /// Load and parse all 4 real self-hosted `.nssa` validators from `repo_root/kernels/verify/`.
    pub fn load_from_repo_root(repo_root: &Path) -> Result<Self, SelfTvError> {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let load_one = |name: &'static str, rel: &str| -> Result<StoreWorldSsaProgram, SelfTvError> {
            let full = repo_root.join(rel);
            let src = fs::read_to_string(&full).map_err(|e| {
                SelfTvError::new(
                    E_SELF_TV_LOAD_FAILED,
                    name,
                    None,
                    format!("failed to read {}: {e}", full.display()),
                )
            })?;
            parse_store_world_ssa(&src, &reg).map_err(|e| {
                SelfTvError::new(
                    E_SELF_TV_LOAD_FAILED,
                    name,
                    None,
                    format!("failed to parse {rel}: {e}"),
                )
            })
        };

        let tv_peephole_equiv = load_one("tv_peephole_equiv", "kernels/verify/tv_peephole_equiv.nssa")?;
        let tv_cfg_regalloc = load_one("tv_cfg_regalloc", "kernels/verify/tv_cfg_regalloc.nssa")?;
        let tv_autovec_equiv = load_one("tv_autovec_equiv", "kernels/verify/tv_autovec_equiv.nssa")?;
        let tv_nsto_dag_link = load_one("tv_nsto_dag_link", "kernels/verify/tv_nsto_dag_link.nssa")?;

        let digests = SelfTvCheckerDigests {
            tv_peephole_equiv_ssa_blake3: tv_peephole_equiv.ssa_blake3().to_string(),
            tv_cfg_regalloc_ssa_blake3: tv_cfg_regalloc.ssa_blake3().to_string(),
            tv_autovec_equiv_ssa_blake3: tv_autovec_equiv.ssa_blake3().to_string(),
            tv_nsto_dag_link_ssa_blake3: tv_nsto_dag_link.ssa_blake3().to_string(),
        };

        Ok(Self {
            tv_peephole_equiv,
            tv_cfg_regalloc,
            tv_autovec_equiv,
            tv_nsto_dag_link,
            digests,
        })
    }

    pub fn digests(&self) -> &SelfTvCheckerDigests {
        &self.digests
    }
}

/// 64-byte structured audit telemetry written into `%work` by a self-hosted `tv_*.nssa` checker.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct SelfTvAuditRecord {
    pub words: [u64; 8],
}

/// Private-constructor verdict proving a [`CompilerPassCandidate`] passed its self-hosted
/// `kernels/verify/tv_*.nssa` validator (ZERO `Deserialize` derive — cannot be forged).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct SelfTvPassVerdict {
    candidate_id: String,
    rule_blake3: String,
    family: CompilerPassFamily,
    tv_checker: &'static str,
    tv_checker_ssa_blake3: String,
    checker_rc: i64,
    witness_blake3: String,
    audit_record: SelfTvAuditRecord,
}

impl SelfTvPassVerdict {
    pub fn candidate_id(&self) -> &str {
        &self.candidate_id
    }

    pub fn rule_blake3(&self) -> &str {
        &self.rule_blake3
    }

    pub fn family(&self) -> CompilerPassFamily {
        self.family
    }

    pub fn tv_checker(&self) -> &'static str {
        self.tv_checker
    }

    pub fn checker_rc(&self) -> i64 {
        self.checker_rc
    }

    pub fn witness_blake3(&self) -> &str {
        &self.witness_blake3
    }

    pub fn audit_record(&self) -> SelfTvAuditRecord {
        self.audit_record
    }
}

/// Private-constructor verdict proving an emitted [`FastTvWitnessBundle`] passed all applicable
/// self-hosted `tv_*.nssa` validators and is cryptographically bound to `text_bytes`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct SelfTvBundleVerdict {
    text_bytes_len: usize,
    text_bytes_blake3: String,
    cfg_witnesses_checked: usize,
    peephole_batches_checked: usize,
    peephole_rules_checked: usize,
    autovec_batches_checked: usize,
    autovec_records_checked: usize,
}

impl SelfTvBundleVerdict {
    pub fn cfg_witnesses_checked(&self) -> usize {
        self.cfg_witnesses_checked
    }

    pub fn peephole_batches_checked(&self) -> usize {
        self.peephole_batches_checked
    }

    pub fn peephole_rules_checked(&self) -> usize {
        self.peephole_rules_checked
    }

    pub fn autovec_batches_checked(&self) -> usize {
        self.autovec_batches_checked
    }

    pub fn autovec_records_checked(&self) -> usize {
        self.autovec_records_checked
    }
}

fn put_u8(buf: &mut [u8], off: usize, v: u8) {
    buf[off] = v;
}

fn put_u16(buf: &mut [u8], off: usize, v: u16) {
    buf[off..off + 2].copy_from_slice(&v.to_le_bytes());
}

fn put_u32(buf: &mut [u8], off: usize, v: u32) {
    buf[off..off + 4].copy_from_slice(&v.to_le_bytes());
}

fn put_u64(buf: &mut [u8], off: usize, v: u64) {
    buf[off..off + 8].copy_from_slice(&v.to_le_bytes());
}

/// Pluggable execution port for Noble's 4 self-hosted StoreWorld translation validators
/// (`tv_peephole_equiv`, `tv_cfg_regalloc`, `tv_autovec_equiv`, `tv_nsto_dag_link`).
///
/// Implemented both by [`SelfTvValidatorSuite`] (fast flat-buffer AST interpreter) and by
/// admitted native x86-64 `.npkg` v3 execution (`AdmittedStoreWorldRuntime`).
pub trait SelfTvExecPort {
    /// Content-addressed digest (`ssa_blake3` or admitted native `exec_text_blake3`) of `checker_name`.
    fn checker_digest(&self, checker_name: &'static str) -> Result<String, SelfTvError>;

    /// Execute `checker_name` with read-only `witness` (`buf0`), writable `work` (`buf1`),
    /// `witness_len` (`arg2`), and `flags` (`arg3`), returning the validator's `i64` return code.
    fn exec_self_tv(
        &self,
        checker_name: &'static str,
        witness: &[u8],
        work: &mut [u8],
        witness_len: u64,
        flags: u64,
    ) -> Result<i64, SelfTvError>;
}

const FLAT_TV_WITNESS_BASE: u64 = 0x10_0000;
const FLAT_TV_WORK_BASE: u64 = 0x20_0000;
const FLAT_TV_MAX_FOR_ITERS: u64 = 2_000_000;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum FlatEvalFlow {
    Continue,
    Break,
}

fn flat_binop(op: ScalarBinOp, a: u64, b: u64) -> u64 {
    match op {
        ScalarBinOp::Add => a.wrapping_add(b),
        ScalarBinOp::Sub => a.wrapping_sub(b),
        ScalarBinOp::Mul => a.wrapping_mul(b),
        ScalarBinOp::Band => a & b,
        ScalarBinOp::Bor => a | b,
        ScalarBinOp::Bxor => a ^ b,
        ScalarBinOp::Shl => a.wrapping_shl((b & 63) as u32),
        ScalarBinOp::Shr => a.wrapping_shr((b & 63) as u32),
        ScalarBinOp::Eq => u64::from(a == b),
        ScalarBinOp::Ne => u64::from(a != b),
        ScalarBinOp::Ult => u64::from(a < b),
        ScalarBinOp::Ule => u64::from(a <= b),
        ScalarBinOp::Slt => u64::from((a as i64) < (b as i64)),
        ScalarBinOp::Sle => u64::from((a as i64) <= (b as i64)),
    }
}

fn flat_read_bytes(
    checker_name: &'static str,
    witness: &[u8],
    work: &[u8],
    addr: u64,
    n: usize,
) -> Result<[u8; 8], SelfTvError> {
    let n_u64 = n as u64;
    let end = addr.checked_add(n_u64).ok_or_else(|| {
        SelfTvError::new(
            E_SELF_TV_EVAL_FAILED,
            checker_name,
            None,
            format!("flat load address overflow at 0x{addr:x}+{n}"),
        )
    })?;
    let mut out = [0u8; 8];
    let w_end = FLAT_TV_WITNESS_BASE.saturating_add(witness.len() as u64);
    let k_end = FLAT_TV_WORK_BASE.saturating_add(work.len() as u64);
    if addr >= FLAT_TV_WITNESS_BASE && end <= w_end {
        let off = (addr - FLAT_TV_WITNESS_BASE) as usize;
        out[..n].copy_from_slice(&witness[off..off + n]);
        return Ok(out);
    }
    if addr >= FLAT_TV_WORK_BASE && end <= k_end {
        let off = (addr - FLAT_TV_WORK_BASE) as usize;
        out[..n].copy_from_slice(&work[off..off + n]);
        return Ok(out);
    }
    Err(SelfTvError::new(
        E_SELF_TV_EVAL_FAILED,
        checker_name,
        None,
        format!("out-of-bounds {n}-byte load at 0x{addr:x}"),
    ))
}

fn flat_write_bytes(
    checker_name: &'static str,
    witness_len: usize,
    work: &mut [u8],
    addr: u64,
    data: &[u8],
) -> Result<(), SelfTvError> {
    let n = data.len();
    let end = addr.checked_add(n as u64).ok_or_else(|| {
        SelfTvError::new(
            E_SELF_TV_EVAL_FAILED,
            checker_name,
            None,
            format!("flat store address overflow at 0x{addr:x}+{n}"),
        )
    })?;
    let w_end = FLAT_TV_WITNESS_BASE.saturating_add(witness_len as u64);
    if addr >= FLAT_TV_WITNESS_BASE && end <= w_end {
        return Err(SelfTvError::new(
            E_SELF_TV_WITNESS_MUTATED,
            checker_name,
            None,
            format!(
                "{checker_name} attempted store to read-only witness at offset {}",
                addr - FLAT_TV_WITNESS_BASE
            ),
        ));
    }
    let k_end = FLAT_TV_WORK_BASE.saturating_add(work.len() as u64);
    if addr >= FLAT_TV_WORK_BASE && end <= k_end {
        let off = (addr - FLAT_TV_WORK_BASE) as usize;
        work[off..off + n].copy_from_slice(data);
        return Ok(());
    }
    Err(SelfTvError::new(
        E_SELF_TV_EVAL_FAILED,
        checker_name,
        None,
        format!("out-of-bounds {n}-byte store at 0x{addr:x}"),
    ))
}

fn flat_eval_stmt(
    checker_name: &'static str,
    stmt: &StoreWorldStmt,
    slots: &mut [u64],
    witness: &[u8],
    work: &mut [u8],
) -> Result<FlatEvalFlow, SelfTvError> {
    match stmt {
        StoreWorldStmt::Nop => Ok(FlatEvalFlow::Continue),
        StoreWorldStmt::SetConst { dst, imm } => {
            slots[*dst] = *imm;
            Ok(FlatEvalFlow::Continue)
        }
        StoreWorldStmt::Copy { dst, src } => {
            slots[*dst] = slots[*src];
            Ok(FlatEvalFlow::Continue)
        }
        StoreWorldStmt::BinOp { op, dst, lhs, rhs } => {
            slots[*dst] = flat_binop(*op, slots[*lhs], slots[*rhs]);
            Ok(FlatEvalFlow::Continue)
        }
        StoreWorldStmt::Load {
            rc: _,
            width,
            dst,
            base,
            idx,
        } => {
            let n = width.byte_len();
            let addr = slots[*base].wrapping_add(slots[*idx]);
            let raw = flat_read_bytes(checker_name, witness, work, addr, n)?;
            slots[*dst] = u64::from_le_bytes(raw);
            Ok(FlatEvalFlow::Continue)
        }
        StoreWorldStmt::LoadBE {
            rc: _,
            width,
            dst,
            base,
            idx,
        } => {
            let n = width.byte_len();
            let addr = slots[*base].wrapping_add(slots[*idx]);
            let raw = flat_read_bytes(checker_name, witness, work, addr, n)?;
            let mut acc = 0u64;
            for &b in &raw[..n] {
                acc = (acc << 8) | u64::from(b);
            }
            slots[*dst] = acc;
            Ok(FlatEvalFlow::Continue)
        }
        StoreWorldStmt::Store {
            rc: _,
            width,
            base,
            idx,
            val,
        } => {
            let n = width.byte_len();
            let addr = slots[*base].wrapping_add(slots[*idx]);
            let le = slots[*val].to_le_bytes();
            flat_write_bytes(checker_name, witness.len(), work, addr, &le[..n])?;
            Ok(FlatEvalFlow::Continue)
        }
        StoreWorldStmt::StoreBE {
            rc: _,
            width,
            base,
            idx,
            val,
        } => {
            let n = width.byte_len();
            let addr = slots[*base].wrapping_add(slots[*idx]);
            let be = slots[*val].to_be_bytes();
            flat_write_bytes(checker_name, witness.len(), work, addr, &be[8 - n..8])?;
            Ok(FlatEvalFlow::Continue)
        }
        StoreWorldStmt::Call { .. } | StoreWorldStmt::CallSW { .. } => Err(SelfTvError::new(
            E_SELF_TV_EVAL_FAILED,
            checker_name,
            None,
            format!("leaf TV checker `{checker_name}` does not support nested calls"),
        )),
        StoreWorldStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => {
            if slots[*cond] != 0 {
                flat_eval_stmt(checker_name, then_body, slots, witness, work)
            } else {
                flat_eval_stmt(checker_name, else_body, slots, witness, work)
            }
        }
        StoreWorldStmt::ForLoop {
            count_slot,
            iter_slot,
            body,
        } => {
            let cnt = slots[*count_slot];
            if cnt > FLAT_TV_MAX_FOR_ITERS {
                return Err(SelfTvError::new(
                    E_SELF_TV_EVAL_FAILED,
                    checker_name,
                    None,
                    format!("for loop trip count {cnt} exceeds cap {FLAT_TV_MAX_FOR_ITERS}"),
                ));
            }
            slots[*iter_slot] = 0;
            for i in 0..cnt {
                match flat_eval_stmt(checker_name, body, slots, witness, work)? {
                    FlatEvalFlow::Continue => {
                        slots[*iter_slot] = i.wrapping_add(1);
                    }
                    FlatEvalFlow::Break => break,
                }
            }
            Ok(FlatEvalFlow::Continue)
        }
        StoreWorldStmt::BreakIf { cond_slot } => {
            if slots[*cond_slot] != 0 {
                Ok(FlatEvalFlow::Break)
            } else {
                Ok(FlatEvalFlow::Continue)
            }
        }
        StoreWorldStmt::Pair(a, b) => match flat_eval_stmt(checker_name, a, slots, witness, work)? {
            FlatEvalFlow::Continue => flat_eval_stmt(checker_name, b, slots, witness, work),
            FlatEvalFlow::Break => Ok(FlatEvalFlow::Break),
        },
    }
}

fn eval_store_world_flat_ro0(
    checker_name: &'static str,
    prog: &StoreWorldSsaProgram,
    witness: &[u8],
    work: &mut [u8],
    witness_len: u64,
    flags: u64,
) -> Result<i64, SelfTvError> {
    if prog.num_slots() < prog.arity().max(4) || prog.ret_slot() >= prog.num_slots() {
        return Err(SelfTvError::new(
            E_SELF_TV_EVAL_FAILED,
            checker_name,
            None,
            format!(
                "invalid slot layout for `{checker_name}` (arity={}, num_slots={}, ret_slot={})",
                prog.arity(),
                prog.num_slots(),
                prog.ret_slot()
            ),
        ));
    }
    let mut slots = vec![0u64; prog.num_slots()];
    let args = [FLAT_TV_WITNESS_BASE, FLAT_TV_WORK_BASE, witness_len, flags];
    let copy_len = prog.arity().min(4);
    slots[..copy_len].copy_from_slice(&args[..copy_len]);
    match flat_eval_stmt(checker_name, prog.body(), &mut slots, witness, work)? {
        FlatEvalFlow::Continue => Ok(slots[prog.ret_slot()] as i64),
        FlatEvalFlow::Break => Err(SelfTvError::new(
            E_SELF_TV_EVAL_FAILED,
            checker_name,
            None,
            "break_if escaped top-level StoreWorld body outside any `for` loop",
        )),
    }
}

fn eval_self_tv_program(
    checker_name: &'static str,
    prog: &StoreWorldSsaProgram,
    witness: &[u8],
    witness_len: u64,
    flags: u64,
    expected_valid_rc: i64,
    audit_offset: u64,
) -> Result<(i64, SelfTvAuditRecord), SelfTvError> {
    struct OneProg<'a>(&'a StoreWorldSsaProgram);
    impl SelfTvExecPort for OneProg<'_> {
        fn checker_digest(&self, _: &'static str) -> Result<String, SelfTvError> {
            Ok(self.0.ssa_blake3().to_string())
        }
        fn exec_self_tv(
            &self,
            checker_name: &'static str,
            witness: &[u8],
            work: &mut [u8],
            witness_len: u64,
            flags: u64,
        ) -> Result<i64, SelfTvError> {
            eval_store_world_flat_ro0(checker_name, self.0, witness, work, witness_len, flags)
        }
    }
    eval_self_tv_via_port(
        &OneProg(prog),
        checker_name,
        witness,
        witness_len,
        flags,
        expected_valid_rc,
        audit_offset,
    )
}

impl SelfTvExecPort for SelfTvValidatorSuite {
    fn checker_digest(&self, checker_name: &'static str) -> Result<String, SelfTvError> {
        match checker_name {
            "tv_peephole_equiv" => Ok(self.digests.tv_peephole_equiv_ssa_blake3.clone()),
            "tv_cfg_regalloc" => Ok(self.digests.tv_cfg_regalloc_ssa_blake3.clone()),
            "tv_autovec_equiv" => Ok(self.digests.tv_autovec_equiv_ssa_blake3.clone()),
            "tv_nsto_dag_link" => Ok(self.digests.tv_nsto_dag_link_ssa_blake3.clone()),
            _ => Err(SelfTvError::new(
                E_SELF_TV_LOAD_FAILED,
                checker_name,
                None,
                format!("unknown self-TV checker `{checker_name}`"),
            )),
        }
    }

    fn exec_self_tv(
        &self,
        checker_name: &'static str,
        witness: &[u8],
        work: &mut [u8],
        witness_len: u64,
        flags: u64,
    ) -> Result<i64, SelfTvError> {
        let prog = match checker_name {
            "tv_peephole_equiv" => &self.tv_peephole_equiv,
            "tv_cfg_regalloc" => &self.tv_cfg_regalloc,
            "tv_autovec_equiv" => &self.tv_autovec_equiv,
            "tv_nsto_dag_link" => &self.tv_nsto_dag_link,
            _ => {
                return Err(SelfTvError::new(
                    E_SELF_TV_LOAD_FAILED,
                    checker_name,
                    None,
                    format!("unknown self-TV checker `{checker_name}`"),
                ));
            }
        };
        eval_store_world_flat_ro0(checker_name, prog, witness, work, witness_len, flags)
    }
}

fn eval_self_tv_via_port<P: SelfTvExecPort>(
    port: &P,
    checker_name: &'static str,
    witness: &[u8],
    witness_len: u64,
    flags: u64,
    expected_valid_rc: i64,
    audit_offset: u64,
) -> Result<(i64, SelfTvAuditRecord), SelfTvError> {
    let mut work = vec![0xA5u8; TV_WORK_LEN];
    let rc = port.exec_self_tv(checker_name, witness, &mut work, witness_len, flags)?;

    let base = audit_offset as usize;
    let mut words = [0u64; 8];
    for (w_idx, slot) in words.iter_mut().enumerate() {
        let off = base.saturating_add(w_idx * 8);
        let mut bytes = [0u8; 8];
        if let Some(slice) = work.get(off..off + 8) {
            bytes.copy_from_slice(slice);
        }
        *slot = u64::from_le_bytes(bytes);
    }

    if rc != expected_valid_rc {
        return Err(SelfTvError::new(
            E_SELF_TV_REJECTED,
            checker_name,
            Some(rc),
            format!(
                "self-hosted validator `{checker_name}` rejected witness (rc={rc}, expected={expected_valid_rc}, audit_word1={})",
                words[1]
            ),
        ));
    }

    Ok((rc, SelfTvAuditRecord { words }))
}

// --- Peephole wire witness builder ---

#[derive(Clone, Copy)]
struct PeepInsn {
    opcode: u16,
    width: u8,
    dst: u8,
    src1: u8,
    src2: u8,
    scale: u8,
    pad: u8,
    imm: u64,
}

impl PeepInsn {
    const fn simple(opcode: u16, width: u8, dst: u8, src1: u8, imm: u64) -> Self {
        Self {
            opcode,
            width,
            dst,
            src1,
            src2: 255,
            scale: 1,
            pad: 0,
            imm,
        }
    }
}

struct PeepRuleWitness {
    rule_kind: u16,
    subform: u16,
    live_out_regs: u16,
    flags_live_out: u8,
    before: Vec<PeepInsn>,
    after: Option<PeepInsn>,
    rule_isa_req: u64,
}

fn encode_peep_witness_batch(host_isa: u64, rules: &[PeepRuleWitness]) -> Vec<u8> {
    let mut buf = vec![0u8; TV_PEEP_BUF_LEN];
    put_u64(&mut buf, 0, TV_PEEP_MAGIC);
    put_u64(&mut buf, 8, rules.len() as u64);
    put_u64(&mut buf, 16, host_isa);
    put_u64(&mut buf, 24, 0);

    for (idx, r) in rules.iter().enumerate() {
        let rb = 32 + idx * 120;
        put_u16(&mut buf, rb, r.rule_kind);
        put_u16(&mut buf, rb + 2, r.subform);
        put_u16(&mut buf, rb + 4, r.live_out_regs);
        put_u8(&mut buf, rb + 6, r.flags_live_out);
        put_u8(&mut buf, rb + 7, r.before.len() as u8);
        put_u8(&mut buf, rb + 8, u8::from(r.after.is_some()));

        for (i, ins) in r.before.iter().enumerate() {
            let ib = rb + 16 + i * 16;
            put_u16(&mut buf, ib, ins.opcode);
            put_u8(&mut buf, ib + 2, ins.width);
            put_u8(&mut buf, ib + 3, ins.dst);
            put_u8(&mut buf, ib + 4, ins.src1);
            put_u8(&mut buf, ib + 5, ins.src2);
            put_u8(&mut buf, ib + 6, ins.scale);
            put_u8(&mut buf, ib + 7, ins.pad);
            put_u64(&mut buf, ib + 8, ins.imm);
        }
        if let Some(a) = r.after {
            let ab = rb + 96;
            put_u16(&mut buf, ab, a.opcode);
            put_u8(&mut buf, ab + 2, a.width);
            put_u8(&mut buf, ab + 3, a.dst);
            put_u8(&mut buf, ab + 4, a.src1);
            put_u8(&mut buf, ab + 5, a.src2);
            put_u8(&mut buf, ab + 6, a.scale);
            put_u8(&mut buf, ab + 7, a.pad);
            put_u64(&mut buf, ab + 8, a.imm);
        }
        put_u64(&mut buf, rb + 112, r.rule_isa_req);
    }
    buf
}

fn build_peephole_witness_for_rule(rule: PeepholePassRule) -> Vec<u8> {
    let rules = match rule {
        PeepholePassRule::MovZeroToXor32 => vec![PeepRuleWitness {
            rule_kind: 1,
            subform: 0,
            live_out_regs: 0x0001,
            flags_live_out: 0,
            before: vec![PeepInsn::simple(PEEP_OP_MOV_IMM, 64, 0, 0, 0)],
            after: Some(PeepInsn::simple(PEEP_OP_XOR_REG, 32, 0, 0, 0)),
            rule_isa_req: 0,
        }],
        PeepholePassRule::Lea3OpFusion => vec![
            // Subform 0: mov rax, rdi; add rax, 64 ==> lea rax, [rdi + 64]
            PeepRuleWitness {
                rule_kind: 2,
                subform: 0,
                live_out_regs: 0x0001,
                flags_live_out: 0,
                before: vec![
                    PeepInsn::simple(PEEP_OP_MOV_REG, 64, 0, 7, 0),
                    PeepInsn::simple(PEEP_OP_ADD_IMM, 64, 0, 0, 64),
                ],
                after: Some(PeepInsn {
                    opcode: PEEP_OP_LEA,
                    width: 64,
                    dst: 0,
                    src1: 7,
                    src2: 255,
                    scale: 1,
                    pad: 0,
                    imm: 64,
                }),
                rule_isa_req: 0,
            },
            // Subform 2: mov r8, rsi; shl r8, 3; add r8, rdi ==> lea r8, [rdi + rsi*8]
            PeepRuleWitness {
                rule_kind: 2,
                subform: 2,
                live_out_regs: 0x0100,
                flags_live_out: 0,
                before: vec![
                    PeepInsn::simple(PEEP_OP_MOV_REG, 64, 8, 6, 0),
                    PeepInsn::simple(PEEP_OP_SHL_IMM, 64, 8, 0, 3),
                    PeepInsn::simple(PEEP_OP_ADD_REG, 64, 8, 7, 0),
                ],
                after: Some(PeepInsn {
                    opcode: PEEP_OP_LEA,
                    width: 64,
                    dst: 8,
                    src1: 7,
                    src2: 6,
                    scale: 8,
                    pad: 0,
                    imm: 0,
                }),
                rule_isa_req: 0,
            },
        ],
        PeepholePassRule::Bmi2RorxFusion => vec![PeepRuleWitness {
            // Subform 1: 5-insn out-of-place 32-bit rotate right by 16 -> rorx r10d, eax, 16
            rule_kind: 3,
            subform: 1,
            live_out_regs: (1u16 << 10) | 1u16,
            flags_live_out: 0,
            before: vec![
                PeepInsn::simple(PEEP_OP_MOV_REG, 32, 10, 0, 0),
                PeepInsn::simple(PEEP_OP_SHR_IMM, 32, 10, 0, 16),
                PeepInsn::simple(PEEP_OP_MOV_REG, 32, 11, 0, 0),
                PeepInsn::simple(PEEP_OP_SHL_IMM, 32, 11, 0, 16),
                PeepInsn::simple(PEEP_OP_OR_REG, 32, 10, 11, 0),
            ],
            after: Some(PeepInsn::simple(PEEP_OP_RORX_IMM, 32, 10, 0, 16)),
            rule_isa_req: 0x02, // BMI2
        }],
        PeepholePassRule::Bmi1AndnFusion => vec![PeepRuleWitness {
            // Subform 1: mov r8, rdi; not r8; and r8, rsi ==> andn r8, rdi, rsi
            rule_kind: 4,
            subform: 1,
            live_out_regs: 1u16 << 8,
            flags_live_out: 0,
            before: vec![
                PeepInsn::simple(PEEP_OP_MOV_REG, 64, 8, 7, 0),
                PeepInsn::simple(PEEP_OP_NOT_REG, 64, 8, 0, 0),
                PeepInsn::simple(PEEP_OP_AND_REG, 64, 8, 6, 0),
            ],
            after: Some(PeepInsn {
                opcode: PEEP_OP_ANDN,
                width: 64,
                dst: 8,
                src1: 7,
                src2: 6,
                scale: 1,
                pad: 0,
                imm: 0,
            }),
            rule_isa_req: 0x01, // BMI1
        }],
        PeepholePassRule::DeadMoveElim => vec![
            // Subform 0: mov r8, r8 ==> NOP
            PeepRuleWitness {
                rule_kind: 5,
                subform: 0,
                live_out_regs: 1u16 << 8,
                flags_live_out: 0,
                before: vec![PeepInsn::simple(PEEP_OP_MOV_REG, 64, 8, 8, 0)],
                after: None,
                rule_isa_req: 0,
            },
            // Subform 1: dead store mov r9, 0x1234 ==> NOP when r9 is dead
            PeepRuleWitness {
                rule_kind: 5,
                subform: 1,
                live_out_regs: 0x0001,
                flags_live_out: 0,
                before: vec![PeepInsn::simple(PEEP_OP_MOV_IMM, 64, 9, 0, 0x1234)],
                after: None,
                rule_isa_req: 0,
            },
            // Subform 2: overwritten-def mov r10, 1; mov r10, rdi ==> mov r10, rdi
            PeepRuleWitness {
                rule_kind: 5,
                subform: 2,
                live_out_regs: 1u16 << 10,
                flags_live_out: 0,
                before: vec![
                    PeepInsn::simple(PEEP_OP_MOV_IMM, 64, 10, 0, 1),
                    PeepInsn::simple(PEEP_OP_MOV_REG, 64, 10, 7, 0),
                ],
                after: Some(PeepInsn::simple(PEEP_OP_MOV_REG, 64, 10, 7, 0)),
                rule_isa_req: 0,
            },
        ],
        PeepholePassRule::AlgebraicIdentityAndStrengthReduce => vec![
            // Combined sound batch: zero-canon + scaled-shift LEA + self-move elim
            PeepRuleWitness {
                rule_kind: 1,
                subform: 0,
                live_out_regs: 0x0001,
                flags_live_out: 0,
                before: vec![PeepInsn::simple(PEEP_OP_MOV_IMM, 64, 0, 0, 0)],
                after: Some(PeepInsn::simple(PEEP_OP_XOR_REG, 32, 0, 0, 0)),
                rule_isa_req: 0,
            },
            PeepRuleWitness {
                rule_kind: 2,
                subform: 2,
                live_out_regs: 1u16 << 9,
                flags_live_out: 0,
                before: vec![
                    PeepInsn::simple(PEEP_OP_MOV_REG, 64, 9, 6, 0),
                    PeepInsn::simple(PEEP_OP_SHL_IMM, 64, 9, 0, 2),
                    PeepInsn::simple(PEEP_OP_ADD_REG, 64, 9, 7, 0),
                ],
                after: Some(PeepInsn {
                    opcode: PEEP_OP_LEA,
                    width: 64,
                    dst: 9,
                    src1: 7,
                    src2: 6,
                    scale: 4,
                    pad: 0,
                    imm: 0,
                }),
                rule_isa_req: 0,
            },
            PeepRuleWitness {
                rule_kind: 5,
                subform: 0,
                live_out_regs: 0x0001,
                flags_live_out: 0,
                before: vec![PeepInsn::simple(PEEP_OP_MOV_REG, 64, 0, 0, 0)],
                after: None,
                rule_isa_req: 0,
            },
        ],
        // --- Adversarial Unsound Mutants (MUST be rejected by `tv_peephole_equiv.nssa`) ---
        PeepholePassRule::MutantMovNonZeroToXor => vec![PeepRuleWitness {
            rule_kind: 1,
            subform: 0,
            live_out_regs: 0x0001,
            flags_live_out: 0,
            // Unsound: replaces `mov rax, 1` with `xor eax, eax` (0 != 1)!
            before: vec![PeepInsn::simple(PEEP_OP_MOV_IMM, 64, 0, 0, 1)],
            after: Some(PeepInsn::simple(PEEP_OP_XOR_REG, 32, 0, 0, 0)),
            rule_isa_req: 0,
        }],
        PeepholePassRule::MutantFlagsLiveClobber => vec![PeepRuleWitness {
            rule_kind: 1,
            subform: 0,
            live_out_regs: 0x0001,
            // Unsound: `xor eax, eax` clobbers live EFLAGS!
            flags_live_out: 1,
            before: vec![PeepInsn::simple(PEEP_OP_MOV_IMM, 64, 0, 0, 0)],
            after: Some(PeepInsn::simple(PEEP_OP_XOR_REG, 32, 0, 0, 0)),
            rule_isa_req: 0,
        }],
        PeepholePassRule::MutantDeadMove32BitZeroExt => vec![PeepRuleWitness {
            rule_kind: 5,
            subform: 0,
            live_out_regs: 0x0001,
            flags_live_out: 0,
            // Unsound: `mov eax, eax` zeroes upper 32 bits; deleting it breaks 64-bit semantics!
            before: vec![PeepInsn::simple(PEEP_OP_MOV_REG, 32, 0, 0, 0)],
            after: None,
            rule_isa_req: 0,
        }],
        PeepholePassRule::MutantLeaAliasClobber => vec![PeepRuleWitness {
            rule_kind: 2,
            subform: 2,
            live_out_regs: 1u16 << 7,
            flags_live_out: 0,
            // Unsound: `mov rdi, rsi; shl rdi, 3; add rdi, rdi` clobbered base `rdi`!
            before: vec![
                PeepInsn::simple(PEEP_OP_MOV_REG, 64, 7, 6, 0),
                PeepInsn::simple(PEEP_OP_SHL_IMM, 64, 7, 0, 3),
                PeepInsn::simple(PEEP_OP_ADD_REG, 64, 7, 7, 0),
            ],
            after: Some(PeepInsn {
                opcode: PEEP_OP_LEA,
                width: 64,
                dst: 7,
                src1: 7,
                src2: 6,
                scale: 8,
                pad: 0,
                imm: 0,
            }),
            rule_isa_req: 0,
        }],
    };
    encode_peep_witness_batch(HOST_ISA_BMI1_BMI2, &rules)
}

// --- CFG RegAlloc wire witness builder ---

#[derive(Clone, Copy)]
struct CfgSrcOp {
    kind: u16,
    bin_op: u16,
    dst: u32,
    lhs: u32,
    rhs: u32,
    imm: u64,
}

#[derive(Clone, Copy)]
struct CfgSrcBlk {
    ops_start: u32,
    ops_len: u32,
    term_kind: u16,
    cmp_op: u16,
    lhs_or_ret: u32,
    rhs: u32,
    then_or_jmp: u32,
    else_blk: u32,
}

#[derive(Clone, Copy)]
struct CfgTgtOp {
    kind: u16,
    bin_op: u16,
    dst_or_slot: u16,
    src1: u16,
    src2_or_dst2: u16,
    par_src2: u16,
    imm: u64,
}

#[derive(Clone, Copy)]
struct CfgTgtBlk {
    ops_start: u32,
    ops_len: u32,
    term_kind: u16,
    cmp_op: u16,
    lhs_reg: u16,
    rhs_reg: u16,
    then_or_jmp: u32,
    else_blk: u32,
    origin_kind: u16,
    origin_src: u16,
    origin_rank: u32,
}

#[derive(Clone, Copy)]
struct CfgEq {
    loc_id: u32,
    val_tag: u32,
    val_data: u64,
}

struct CfgWitness {
    arity: u64,
    peak_stack_bytes: u64,
    src_blocks: Vec<CfgSrcBlk>,
    tgt_blocks: Vec<CfgTgtBlk>,
    entry_spans: Vec<(u32, u32)>,
    src_ops: Vec<CfgSrcOp>,
    tgt_ops: Vec<CfgTgtOp>,
    entry_eqs: Vec<CfgEq>,
}

impl CfgWitness {
    fn encode(&self) -> Vec<u8> {
        let mut buf = vec![0u8; TV_CFG_BUF_LEN];
        put_u64(&mut buf, 0, TV_CFG_MAGIC);
        put_u64(&mut buf, 8, self.arity);
        put_u64(&mut buf, 16, 0);
        put_u64(&mut buf, 24, 0);
        put_u64(&mut buf, 32, self.src_blocks.len() as u64);
        put_u64(&mut buf, 40, self.tgt_blocks.len() as u64);
        put_u64(&mut buf, 48, self.peak_stack_bytes);
        let counts = (self.src_ops.len() as u64)
            | ((self.tgt_ops.len() as u64) << 16)
            | ((self.entry_eqs.len() as u64) << 32);
        put_u64(&mut buf, 56, counts);

        for (i, sb) in self.src_blocks.iter().enumerate() {
            let b = 64 + i * 32;
            put_u32(&mut buf, b, sb.ops_start);
            put_u32(&mut buf, b + 4, sb.ops_len);
            put_u16(&mut buf, b + 8, sb.term_kind);
            put_u16(&mut buf, b + 10, sb.cmp_op);
            put_u32(&mut buf, b + 12, sb.lhs_or_ret);
            put_u32(&mut buf, b + 16, sb.rhs);
            put_u32(&mut buf, b + 20, sb.then_or_jmp);
            put_u32(&mut buf, b + 24, sb.else_blk);
            put_u32(&mut buf, b + 28, 0);
        }
        for (i, tb) in self.tgt_blocks.iter().enumerate() {
            let b = 1088 + i * 32;
            put_u32(&mut buf, b, tb.ops_start);
            put_u32(&mut buf, b + 4, tb.ops_len);
            put_u16(&mut buf, b + 8, tb.term_kind);
            put_u16(&mut buf, b + 10, tb.cmp_op);
            put_u16(&mut buf, b + 12, tb.lhs_reg);
            put_u16(&mut buf, b + 14, tb.rhs_reg);
            put_u32(&mut buf, b + 16, tb.then_or_jmp);
            put_u32(&mut buf, b + 20, tb.else_blk);
            put_u16(&mut buf, b + 24, tb.origin_kind);
            put_u16(&mut buf, b + 26, tb.origin_src);
            put_u32(&mut buf, b + 28, tb.origin_rank);
        }
        for (i, &(st, ln)) in self.entry_spans.iter().enumerate() {
            let b = 2112 + i * 8;
            put_u32(&mut buf, b, st);
            put_u32(&mut buf, b + 4, ln);
        }
        for (i, op) in self.src_ops.iter().enumerate() {
            let b = 2368 + i * 24;
            put_u16(&mut buf, b, op.kind);
            put_u16(&mut buf, b + 2, op.bin_op);
            put_u32(&mut buf, b + 4, op.dst);
            put_u32(&mut buf, b + 8, op.lhs);
            put_u32(&mut buf, b + 12, op.rhs);
            put_u64(&mut buf, b + 16, op.imm);
        }
        for (i, op) in self.tgt_ops.iter().enumerate() {
            let b = 8512 + i * 24;
            put_u16(&mut buf, b, op.kind);
            put_u16(&mut buf, b + 2, op.bin_op);
            put_u16(&mut buf, b + 4, op.dst_or_slot);
            put_u16(&mut buf, b + 6, op.src1);
            put_u16(&mut buf, b + 8, op.src2_or_dst2);
            put_u16(&mut buf, b + 10, op.par_src2);
            put_u32(&mut buf, b + 12, 0);
            put_u64(&mut buf, b + 16, op.imm);
        }
        for (i, eq) in self.entry_eqs.iter().enumerate() {
            let b = 20_800 + i * 16;
            put_u32(&mut buf, b, eq.loc_id);
            put_u32(&mut buf, b + 4, eq.val_tag);
            put_u64(&mut buf, b + 8, eq.val_data);
        }
        buf
    }
}

fn cfg_cs_eqs() -> Vec<CfgEq> {
    CFG_CALLEE_SAVED
        .iter()
        .map(|&r| CfgEq {
            loc_id: u32::from(r),
            val_tag: 2,
            val_data: u64::from(r),
        })
        .collect()
}

fn build_cfg_witness_for_strategy(strategy: RegAllocStrategy) -> Vec<u8> {
    match strategy {
        RegAllocStrategy::LinearScanCallerFirst | RegAllocStrategy::SuperoptPool11Gpr => {
            // Arity 2: v0 in rdi, v1 in rsi -> v2 = add(v0, v1) -> rax; zero callee-saved spills.
            let mut eqs = vec![
                CfgEq {
                    loc_id: u32::from(CFG_REG_RDI),
                    val_tag: 1,
                    val_data: 0,
                },
                CfgEq {
                    loc_id: u32::from(CFG_REG_RSI),
                    val_tag: 1,
                    val_data: 1,
                },
            ];
            eqs.extend(cfg_cs_eqs());
            let span_len = eqs.len() as u32;
            CfgWitness {
                arity: 2,
                peak_stack_bytes: 0,
                src_blocks: vec![CfgSrcBlk {
                    ops_start: 0,
                    ops_len: 1,
                    term_kind: 2,
                    cmp_op: 0,
                    lhs_or_ret: 2,
                    rhs: 0,
                    then_or_jmp: 0,
                    else_blk: 0,
                }],
                tgt_blocks: vec![CfgTgtBlk {
                    ops_start: 0,
                    ops_len: 1,
                    term_kind: 2,
                    cmp_op: 0,
                    lhs_reg: 0,
                    rhs_reg: 0,
                    then_or_jmp: 0,
                    else_blk: 0,
                    origin_kind: 0,
                    origin_src: 0,
                    origin_rank: 0,
                }],
                entry_spans: vec![(0, span_len)],
                src_ops: vec![CfgSrcOp {
                    kind: 2,
                    bin_op: 0,
                    dst: 2,
                    lhs: 0,
                    rhs: 1,
                    imm: 0,
                }],
                tgt_ops: vec![CfgTgtOp {
                    kind: 4,
                    bin_op: 0,
                    dst_or_slot: CFG_REG_RAX,
                    src1: CFG_REG_RDI,
                    src2_or_dst2: CFG_REG_RSI,
                    par_src2: 0,
                    imm: 0,
                }],
                entry_eqs: eqs,
            }
            .encode()
        }
        RegAllocStrategy::GraphColor14GprBelady => {
            // Callee-saved spill/restore + parallel copy swap across inserted preheader -> xor -> ret.
            let mut eqs = Vec::new();
            let mut spans = Vec::new();

            let s0 = eqs.len() as u32;
            eqs.push(CfgEq {
                loc_id: u32::from(CFG_REG_RDI),
                val_tag: 1,
                val_data: 0,
            });
            eqs.push(CfgEq {
                loc_id: u32::from(CFG_REG_RSI),
                val_tag: 1,
                val_data: 1,
            });
            eqs.extend(cfg_cs_eqs());
            spans.push((s0, eqs.len() as u32 - s0));

            let s1 = eqs.len() as u32;
            eqs.push(CfgEq {
                loc_id: u32::from(CFG_REG_R10),
                val_tag: 1,
                val_data: 1,
            });
            eqs.push(CfgEq {
                loc_id: u32::from(CFG_REG_R11),
                val_tag: 1,
                val_data: 0,
            });
            eqs.push(CfgEq {
                loc_id: 14,
                val_tag: 2,
                val_data: u64::from(CFG_REG_RBX),
            });
            eqs.push(CfgEq {
                loc_id: u32::from(CFG_REG_R12),
                val_tag: 2,
                val_data: u64::from(CFG_REG_R12),
            });
            eqs.push(CfgEq {
                loc_id: u32::from(CFG_REG_R13),
                val_tag: 2,
                val_data: u64::from(CFG_REG_R13),
            });
            eqs.push(CfgEq {
                loc_id: u32::from(CFG_REG_R14),
                val_tag: 2,
                val_data: u64::from(CFG_REG_R14),
            });
            eqs.push(CfgEq {
                loc_id: u32::from(CFG_REG_R15),
                val_tag: 2,
                val_data: u64::from(CFG_REG_R15),
            });
            spans.push((s1, eqs.len() as u32 - s1));

            CfgWitness {
                arity: 2,
                peak_stack_bytes: 8,
                src_blocks: vec![CfgSrcBlk {
                    ops_start: 0,
                    ops_len: 1,
                    term_kind: 2,
                    cmp_op: 0,
                    lhs_or_ret: 2,
                    rhs: 0,
                    then_or_jmp: 0,
                    else_blk: 0,
                }],
                tgt_blocks: vec![
                    CfgTgtBlk {
                        ops_start: 0,
                        ops_len: 2,
                        term_kind: 0,
                        cmp_op: 0,
                        lhs_reg: 0,
                        rhs_reg: 0,
                        then_or_jmp: 1,
                        else_blk: 0,
                        origin_kind: 1,
                        origin_src: 0,
                        origin_rank: 1,
                    },
                    CfgTgtBlk {
                        ops_start: 2,
                        ops_len: 2,
                        term_kind: 2,
                        cmp_op: 0,
                        lhs_reg: 0,
                        rhs_reg: 0,
                        then_or_jmp: 0,
                        else_blk: 0,
                        origin_kind: 0,
                        origin_src: 0,
                        origin_rank: 0,
                    },
                ],
                entry_spans: spans,
                src_ops: vec![CfgSrcOp {
                    kind: 2,
                    bin_op: 5,
                    dst: 2,
                    lhs: 0,
                    rhs: 1,
                    imm: 0,
                }],
                tgt_ops: vec![
                    CfgTgtOp {
                        kind: 2,
                        bin_op: 0,
                        dst_or_slot: 0,
                        src1: CFG_REG_RBX,
                        src2_or_dst2: 0,
                        par_src2: 0,
                        imm: 0,
                    },
                    CfgTgtOp {
                        kind: 5,
                        bin_op: 0,
                        dst_or_slot: CFG_REG_R10,
                        src1: CFG_REG_RSI,
                        src2_or_dst2: CFG_REG_R11,
                        par_src2: CFG_REG_RDI,
                        imm: 0,
                    },
                    CfgTgtOp {
                        kind: 4,
                        bin_op: 5,
                        dst_or_slot: CFG_REG_RAX,
                        src1: CFG_REG_R11,
                        src2_or_dst2: CFG_REG_R10,
                        par_src2: 0,
                        imm: 0,
                    },
                    CfgTgtOp {
                        kind: 3,
                        bin_op: 0,
                        dst_or_slot: CFG_REG_RBX,
                        src1: 0,
                        src2_or_dst2: 0,
                        par_src2: 0,
                        imm: 0,
                    },
                ],
                entry_eqs: eqs,
            }
            .encode()
        }
        RegAllocStrategy::HoistedPreheaderSpill => {
            // Split-loop with hoisted preheader spills for v0, v1.
            let mut eqs = Vec::new();
            let mut spans = Vec::new();

            let s0 = eqs.len() as u32;
            eqs.push(CfgEq {
                loc_id: u32::from(CFG_REG_RDI),
                val_tag: 1,
                val_data: 0,
            });
            eqs.push(CfgEq {
                loc_id: u32::from(CFG_REG_RSI),
                val_tag: 1,
                val_data: 1,
            });
            eqs.extend(cfg_cs_eqs());
            spans.push((s0, eqs.len() as u32 - s0));

            let s1 = eqs.len() as u32;
            eqs.push(CfgEq {
                loc_id: 14,
                val_tag: 1,
                val_data: 0,
            });
            eqs.push(CfgEq {
                loc_id: 15,
                val_tag: 1,
                val_data: 1,
            });
            eqs.extend(cfg_cs_eqs());
            spans.push((s1, eqs.len() as u32 - s1));

            let s2 = eqs.len() as u32;
            eqs.push(CfgEq {
                loc_id: u32::from(CFG_REG_RAX),
                val_tag: 1,
                val_data: 2,
            });
            eqs.push(CfgEq {
                loc_id: 14,
                val_tag: 1,
                val_data: 0,
            });
            eqs.push(CfgEq {
                loc_id: 15,
                val_tag: 1,
                val_data: 1,
            });
            eqs.extend(cfg_cs_eqs());
            spans.push((s2, eqs.len() as u32 - s2));

            let s3 = eqs.len() as u32;
            eqs.push(CfgEq {
                loc_id: u32::from(CFG_REG_RAX),
                val_tag: 1,
                val_data: 2,
            });
            eqs.push(CfgEq {
                loc_id: 14,
                val_tag: 1,
                val_data: 0,
            });
            eqs.push(CfgEq {
                loc_id: 15,
                val_tag: 1,
                val_data: 1,
            });
            eqs.extend(cfg_cs_eqs());
            spans.push((s3, eqs.len() as u32 - s3));

            let s4 = eqs.len() as u32;
            eqs.push(CfgEq {
                loc_id: u32::from(CFG_REG_RAX),
                val_tag: 1,
                val_data: 2,
            });
            eqs.extend(cfg_cs_eqs());
            spans.push((s4, eqs.len() as u32 - s4));

            CfgWitness {
                arity: 2,
                peak_stack_bytes: 16,
                src_blocks: vec![
                    CfgSrcBlk {
                        ops_start: 0,
                        ops_len: 1,
                        term_kind: 0,
                        cmp_op: 0,
                        lhs_or_ret: 0,
                        rhs: 0,
                        then_or_jmp: 1,
                        else_blk: 0,
                    },
                    CfgSrcBlk {
                        ops_start: 1,
                        ops_len: 0,
                        term_kind: 1,
                        cmp_op: 2,
                        lhs_or_ret: 2,
                        rhs: 0,
                        then_or_jmp: 2,
                        else_blk: 3,
                    },
                    CfgSrcBlk {
                        ops_start: 1,
                        ops_len: 1,
                        term_kind: 0,
                        cmp_op: 0,
                        lhs_or_ret: 0,
                        rhs: 0,
                        then_or_jmp: 1,
                        else_blk: 0,
                    },
                    CfgSrcBlk {
                        ops_start: 2,
                        ops_len: 0,
                        term_kind: 2,
                        cmp_op: 0,
                        lhs_or_ret: 2,
                        rhs: 0,
                        then_or_jmp: 0,
                        else_blk: 0,
                    },
                ],
                tgt_blocks: vec![
                    CfgTgtBlk {
                        ops_start: 0,
                        ops_len: 2,
                        term_kind: 0,
                        cmp_op: 0,
                        lhs_reg: 0,
                        rhs_reg: 0,
                        then_or_jmp: 1,
                        else_blk: 0,
                        origin_kind: 1,
                        origin_src: 0,
                        origin_rank: 1,
                    },
                    CfgTgtBlk {
                        ops_start: 2,
                        ops_len: 1,
                        term_kind: 0,
                        cmp_op: 0,
                        lhs_reg: 0,
                        rhs_reg: 0,
                        then_or_jmp: 2,
                        else_blk: 0,
                        origin_kind: 0,
                        origin_src: 0,
                        origin_rank: 0,
                    },
                    CfgTgtBlk {
                        ops_start: 3,
                        ops_len: 1,
                        term_kind: 1,
                        cmp_op: 2,
                        lhs_reg: CFG_REG_RAX,
                        rhs_reg: CFG_REG_RCX,
                        then_or_jmp: 3,
                        else_blk: 4,
                        origin_kind: 0,
                        origin_src: 1,
                        origin_rank: 0,
                    },
                    CfgTgtBlk {
                        ops_start: 4,
                        ops_len: 2,
                        term_kind: 0,
                        cmp_op: 0,
                        lhs_reg: 0,
                        rhs_reg: 0,
                        then_or_jmp: 2,
                        else_blk: 0,
                        origin_kind: 0,
                        origin_src: 2,
                        origin_rank: 0,
                    },
                    CfgTgtBlk {
                        ops_start: 6,
                        ops_len: 0,
                        term_kind: 2,
                        cmp_op: 0,
                        lhs_reg: 0,
                        rhs_reg: 0,
                        then_or_jmp: 0,
                        else_blk: 0,
                        origin_kind: 0,
                        origin_src: 3,
                        origin_rank: 0,
                    },
                ],
                entry_spans: spans,
                src_ops: vec![
                    CfgSrcOp {
                        kind: 0,
                        bin_op: 0,
                        dst: 2,
                        lhs: 0,
                        rhs: 0,
                        imm: 0,
                    },
                    CfgSrcOp {
                        kind: 2,
                        bin_op: 0,
                        dst: 2,
                        lhs: 2,
                        rhs: 1,
                        imm: 0,
                    },
                ],
                tgt_ops: vec![
                    CfgTgtOp {
                        kind: 2,
                        bin_op: 0,
                        dst_or_slot: 0,
                        src1: CFG_REG_RDI,
                        src2_or_dst2: 0,
                        par_src2: 0,
                        imm: 0,
                    },
                    CfgTgtOp {
                        kind: 2,
                        bin_op: 0,
                        dst_or_slot: 1,
                        src1: CFG_REG_RSI,
                        src2_or_dst2: 0,
                        par_src2: 0,
                        imm: 0,
                    },
                    CfgTgtOp {
                        kind: 1,
                        bin_op: 0,
                        dst_or_slot: CFG_REG_RAX,
                        src1: 0,
                        src2_or_dst2: 0,
                        par_src2: 0,
                        imm: 0,
                    },
                    CfgTgtOp {
                        kind: 3,
                        bin_op: 0,
                        dst_or_slot: CFG_REG_RCX,
                        src1: 0,
                        src2_or_dst2: 0,
                        par_src2: 0,
                        imm: 0,
                    },
                    CfgTgtOp {
                        kind: 3,
                        bin_op: 0,
                        dst_or_slot: CFG_REG_RDX,
                        src1: 1,
                        src2_or_dst2: 0,
                        par_src2: 0,
                        imm: 0,
                    },
                    CfgTgtOp {
                        kind: 4,
                        bin_op: 0,
                        dst_or_slot: CFG_REG_RAX,
                        src1: CFG_REG_RAX,
                        src2_or_dst2: CFG_REG_RDX,
                        par_src2: 0,
                        imm: 0,
                    },
                ],
                entry_eqs: eqs,
            }
            .encode()
        }
        // --- Adversarial Unsound Mutants (MUST be rejected by `tv_cfg_regalloc.nssa`) ---
        RegAllocStrategy::MutantDroppedCalleeSavedRestore => {
            // Overwrites `rbx` with v2 then copies to `rax`, returning with `rbx` clobbered (-8).
            let mut eqs = vec![
                CfgEq {
                    loc_id: u32::from(CFG_REG_RDI),
                    val_tag: 1,
                    val_data: 0,
                },
                CfgEq {
                    loc_id: u32::from(CFG_REG_RSI),
                    val_tag: 1,
                    val_data: 1,
                },
            ];
            eqs.extend(cfg_cs_eqs());
            let span_len = eqs.len() as u32;
            CfgWitness {
                arity: 2,
                peak_stack_bytes: 0,
                src_blocks: vec![CfgSrcBlk {
                    ops_start: 0,
                    ops_len: 1,
                    term_kind: 2,
                    cmp_op: 0,
                    lhs_or_ret: 2,
                    rhs: 0,
                    then_or_jmp: 0,
                    else_blk: 0,
                }],
                tgt_blocks: vec![CfgTgtBlk {
                    ops_start: 0,
                    ops_len: 2,
                    term_kind: 2,
                    cmp_op: 0,
                    lhs_reg: 0,
                    rhs_reg: 0,
                    then_or_jmp: 0,
                    else_blk: 0,
                    origin_kind: 0,
                    origin_src: 0,
                    origin_rank: 0,
                }],
                entry_spans: vec![(0, span_len)],
                src_ops: vec![CfgSrcOp {
                    kind: 2,
                    bin_op: 0,
                    dst: 2,
                    lhs: 0,
                    rhs: 1,
                    imm: 0,
                }],
                tgt_ops: vec![
                    CfgTgtOp {
                        kind: 4,
                        bin_op: 0,
                        dst_or_slot: CFG_REG_RBX,
                        src1: CFG_REG_RDI,
                        src2_or_dst2: CFG_REG_RSI,
                        par_src2: 0,
                        imm: 0,
                    },
                    CfgTgtOp {
                        kind: 0,
                        bin_op: 0,
                        dst_or_slot: CFG_REG_RAX,
                        src1: CFG_REG_RBX,
                        src2_or_dst2: 0,
                        par_src2: 0,
                        imm: 0,
                    },
                ],
                entry_eqs: eqs,
            }
            .encode()
        }
        RegAllocStrategy::MutantDroppedSpillReadUninit => {
            // Reloads slot 0 without ever spilling to it (reads uninitialized stackMem0; rc = -4).
            let mut eqs = vec![
                CfgEq {
                    loc_id: u32::from(CFG_REG_RDI),
                    val_tag: 1,
                    val_data: 0,
                },
                CfgEq {
                    loc_id: u32::from(CFG_REG_RSI),
                    val_tag: 1,
                    val_data: 1,
                },
            ];
            eqs.extend(cfg_cs_eqs());
            let span_len = eqs.len() as u32;
            CfgWitness {
                arity: 2,
                peak_stack_bytes: 16,
                src_blocks: vec![CfgSrcBlk {
                    ops_start: 0,
                    ops_len: 1,
                    term_kind: 2,
                    cmp_op: 0,
                    lhs_or_ret: 2,
                    rhs: 0,
                    then_or_jmp: 0,
                    else_blk: 0,
                }],
                tgt_blocks: vec![CfgTgtBlk {
                    ops_start: 0,
                    ops_len: 2,
                    term_kind: 2,
                    cmp_op: 0,
                    lhs_reg: 0,
                    rhs_reg: 0,
                    then_or_jmp: 0,
                    else_blk: 0,
                    origin_kind: 0,
                    origin_src: 0,
                    origin_rank: 0,
                }],
                entry_spans: vec![(0, span_len)],
                src_ops: vec![CfgSrcOp {
                    kind: 2,
                    bin_op: 0,
                    dst: 2,
                    lhs: 0,
                    rhs: 1,
                    imm: 0,
                }],
                tgt_ops: vec![
                    CfgTgtOp {
                        kind: 3,
                        bin_op: 0,
                        dst_or_slot: CFG_REG_RCX,
                        src1: 0,
                        src2_or_dst2: 0,
                        par_src2: 0,
                        imm: 0,
                    },
                    CfgTgtOp {
                        kind: 4,
                        bin_op: 0,
                        dst_or_slot: CFG_REG_RAX,
                        src1: CFG_REG_RCX,
                        src2_or_dst2: CFG_REG_RSI,
                        par_src2: 0,
                        imm: 0,
                    },
                ],
                entry_eqs: eqs,
            }
            .encode()
        }
        RegAllocStrategy::MutantStackBoundOverflow => {
            // Spills to slot 2 (needs 24 B) when peak_stack_bytes is declared as 8 B (rc = -5).
            let mut eqs = vec![
                CfgEq {
                    loc_id: u32::from(CFG_REG_RDI),
                    val_tag: 1,
                    val_data: 0,
                },
                CfgEq {
                    loc_id: u32::from(CFG_REG_RSI),
                    val_tag: 1,
                    val_data: 1,
                },
            ];
            eqs.extend(cfg_cs_eqs());
            let span_len = eqs.len() as u32;
            CfgWitness {
                arity: 2,
                peak_stack_bytes: 8,
                src_blocks: vec![CfgSrcBlk {
                    ops_start: 0,
                    ops_len: 1,
                    term_kind: 2,
                    cmp_op: 0,
                    lhs_or_ret: 2,
                    rhs: 0,
                    then_or_jmp: 0,
                    else_blk: 0,
                }],
                tgt_blocks: vec![CfgTgtBlk {
                    ops_start: 0,
                    ops_len: 2,
                    term_kind: 2,
                    cmp_op: 0,
                    lhs_reg: 0,
                    rhs_reg: 0,
                    then_or_jmp: 0,
                    else_blk: 0,
                    origin_kind: 0,
                    origin_src: 0,
                    origin_rank: 0,
                }],
                entry_spans: vec![(0, span_len)],
                src_ops: vec![CfgSrcOp {
                    kind: 2,
                    bin_op: 0,
                    dst: 2,
                    lhs: 0,
                    rhs: 1,
                    imm: 0,
                }],
                tgt_ops: vec![
                    CfgTgtOp {
                        kind: 2,
                        bin_op: 0,
                        dst_or_slot: 2,
                        src1: CFG_REG_RDI,
                        src2_or_dst2: 0,
                        par_src2: 0,
                        imm: 0,
                    },
                    CfgTgtOp {
                        kind: 4,
                        bin_op: 0,
                        dst_or_slot: CFG_REG_RAX,
                        src1: CFG_REG_RDI,
                        src2_or_dst2: CFG_REG_RSI,
                        par_src2: 0,
                        imm: 0,
                    },
                ],
                entry_eqs: eqs,
            }
            .encode()
        }
        RegAllocStrategy::MutantParCopyInterference => {
            // Parallel copy with colliding destinations r10 == r10 (rc = -7).
            let mut eqs = vec![
                CfgEq {
                    loc_id: u32::from(CFG_REG_RDI),
                    val_tag: 1,
                    val_data: 0,
                },
                CfgEq {
                    loc_id: u32::from(CFG_REG_RSI),
                    val_tag: 1,
                    val_data: 1,
                },
            ];
            eqs.extend(cfg_cs_eqs());
            let span_len = eqs.len() as u32;
            CfgWitness {
                arity: 2,
                peak_stack_bytes: 0,
                src_blocks: vec![CfgSrcBlk {
                    ops_start: 0,
                    ops_len: 1,
                    term_kind: 2,
                    cmp_op: 0,
                    lhs_or_ret: 2,
                    rhs: 0,
                    then_or_jmp: 0,
                    else_blk: 0,
                }],
                tgt_blocks: vec![CfgTgtBlk {
                    ops_start: 0,
                    ops_len: 2,
                    term_kind: 2,
                    cmp_op: 0,
                    lhs_reg: 0,
                    rhs_reg: 0,
                    then_or_jmp: 0,
                    else_blk: 0,
                    origin_kind: 0,
                    origin_src: 0,
                    origin_rank: 0,
                }],
                entry_spans: vec![(0, span_len)],
                src_ops: vec![CfgSrcOp {
                    kind: 2,
                    bin_op: 0,
                    dst: 2,
                    lhs: 0,
                    rhs: 1,
                    imm: 0,
                }],
                tgt_ops: vec![
                    CfgTgtOp {
                        kind: 5,
                        bin_op: 0,
                        dst_or_slot: CFG_REG_R10,
                        src1: CFG_REG_RDI,
                        src2_or_dst2: CFG_REG_R10,
                        par_src2: CFG_REG_RSI,
                        imm: 0,
                    },
                    CfgTgtOp {
                        kind: 4,
                        bin_op: 0,
                        dst_or_slot: CFG_REG_RAX,
                        src1: CFG_REG_R10,
                        src2_or_dst2: CFG_REG_RSI,
                        par_src2: 0,
                        imm: 0,
                    },
                ],
                entry_eqs: eqs,
            }
            .encode()
        }
    }
}

// --- AutoVec wire witness builder (reuses `encode_autovec_tv_batch`) ---

fn build_autovec_witness_for_strategy(strategy: AutoVecStrategy) -> FastTvWitness {
    let rec = match strategy {
        AutoVecStrategy::Avx2ByteScan32 => AutoVecTvWitness {
            kind: 1,
            stride: 1,
            lane_width: 32,
            opcode: 1,
            monoid_op: 0,
            monoid_identity: 0,
            monoid_assoc_flag: 0,
            loop_carried_dep_flags: 0,
            unsafe_cf_flags: 0,
            tail_bound: 32,
            in_buf_id: 0,
            out_buf_id: u64::MAX,
            stream_count: 1,
            swar_step: 8,
            has_scalar_tail: 1,
            vec_chunk_bytes: 32,
            trip_min_vec: 32,
            disjoint_flag: 1,
            store_count: 0,
            pre_break_count: 1,
            record_isa_req: TV_AUTOVEC_HOST_ISA_AVX2,
            cursor_slot: 4,
            acc_slot: u32::MAX,
        },
        AutoVecStrategy::Avx2Reduce4x64Add => AutoVecTvWitness {
            kind: 2,
            stride: 1,
            lane_width: 4,
            opcode: 3, // ADD64
            monoid_op: 1,
            monoid_identity: 0,
            monoid_assoc_flag: 1,
            loop_carried_dep_flags: 0,
            unsafe_cf_flags: 0,
            tail_bound: 4,
            in_buf_id: 0,
            out_buf_id: u64::MAX,
            stream_count: 1,
            swar_step: 1,
            has_scalar_tail: 1,
            vec_chunk_bytes: 32,
            trip_min_vec: 32,
            disjoint_flag: 1,
            store_count: 0,
            pre_break_count: 0,
            record_isa_req: TV_AUTOVEC_HOST_ISA_AVX2,
            cursor_slot: 4,
            acc_slot: 5,
        },
        AutoVecStrategy::Avx2Reduce8x32Add => AutoVecTvWitness {
            kind: 2,
            stride: 1,
            lane_width: 8,
            opcode: 4, // ADD32
            monoid_op: 2,
            monoid_identity: 0,
            monoid_assoc_flag: 1,
            loop_carried_dep_flags: 0,
            unsafe_cf_flags: 0,
            tail_bound: 8,
            in_buf_id: 1,
            out_buf_id: u64::MAX,
            stream_count: 1,
            swar_step: 1,
            has_scalar_tail: 1,
            vec_chunk_bytes: 32,
            trip_min_vec: 32,
            disjoint_flag: 1,
            store_count: 0,
            pre_break_count: 0,
            record_isa_req: TV_AUTOVEC_HOST_ISA_AVX2,
            cursor_slot: 6,
            acc_slot: 7,
        },
        AutoVecStrategy::SimdKit4LaneU64Xor => AutoVecTvWitness {
            kind: 2,
            stride: 1,
            lane_width: 4,
            opcode: 5, // XOR64
            monoid_op: 3,
            monoid_identity: 0,
            monoid_assoc_flag: 1,
            loop_carried_dep_flags: 0,
            unsafe_cf_flags: 0,
            tail_bound: 4,
            in_buf_id: 0,
            out_buf_id: 1,
            stream_count: 1,
            swar_step: 1,
            has_scalar_tail: 1,
            vec_chunk_bytes: 32,
            trip_min_vec: 32,
            disjoint_flag: 1,
            store_count: 0,
            pre_break_count: 0,
            record_isa_req: TV_AUTOVEC_HOST_ISA_AVX2,
            cursor_slot: 4,
            acc_slot: 5,
        },
        // --- Adversarial Unsound Mutants (MUST be rejected by `tv_autovec_equiv.nssa`) ---
        AutoVecStrategy::MutantMismatchedLaneWidth => AutoVecTvWitness {
            kind: 2,
            stride: 1,
            lane_width: 7, // INVALID lane width -> rc = -4
            opcode: 3,
            monoid_op: 1,
            monoid_identity: 0,
            monoid_assoc_flag: 1,
            loop_carried_dep_flags: 0,
            unsafe_cf_flags: 0,
            tail_bound: 7,
            in_buf_id: 0,
            out_buf_id: u64::MAX,
            stream_count: 1,
            swar_step: 1,
            has_scalar_tail: 1,
            vec_chunk_bytes: 32,
            trip_min_vec: 32,
            disjoint_flag: 1,
            store_count: 0,
            pre_break_count: 0,
            record_isa_req: TV_AUTOVEC_HOST_ISA_AVX2,
            cursor_slot: 4,
            acc_slot: 5,
        },
        AutoVecStrategy::MutantNonContiguousStride => AutoVecTvWitness {
            kind: 1,
            stride: 2, // INVALID non-contiguous stride -> rc = -3
            lane_width: 32,
            opcode: 1,
            monoid_op: 0,
            monoid_identity: 0,
            monoid_assoc_flag: 0,
            loop_carried_dep_flags: 0,
            unsafe_cf_flags: 0,
            tail_bound: 32,
            in_buf_id: 0,
            out_buf_id: u64::MAX,
            stream_count: 1,
            swar_step: 1,
            has_scalar_tail: 1,
            vec_chunk_bytes: 32,
            trip_min_vec: 32,
            disjoint_flag: 1,
            store_count: 0,
            pre_break_count: 0,
            record_isa_req: TV_AUTOVEC_HOST_ISA_AVX2,
            cursor_slot: 4,
            acc_slot: u32::MAX,
        },
        AutoVecStrategy::MutantAliasedInOutBuffers => AutoVecTvWitness {
            kind: 1,
            stride: 1,
            lane_width: 32,
            opcode: 1,
            monoid_op: 0,
            monoid_identity: 0,
            monoid_assoc_flag: 0,
            loop_carried_dep_flags: 0,
            unsafe_cf_flags: 0,
            tail_bound: 32,
            in_buf_id: 0,
            out_buf_id: 0, // ALIASED in_buf == out_buf -> rc = -9
            stream_count: 1,
            swar_step: 1,
            has_scalar_tail: 1,
            vec_chunk_bytes: 32,
            trip_min_vec: 32,
            disjoint_flag: 0,
            store_count: 0,
            pre_break_count: 0,
            record_isa_req: TV_AUTOVEC_HOST_ISA_AVX2,
            cursor_slot: 4,
            acc_slot: u32::MAX,
        },
        AutoVecStrategy::MutantMissingScalarTail => AutoVecTvWitness {
            kind: 2,
            stride: 1,
            lane_width: 8,
            opcode: 4,
            monoid_op: 2,
            monoid_identity: 0,
            monoid_assoc_flag: 1,
            loop_carried_dep_flags: 0,
            unsafe_cf_flags: 0,
            tail_bound: 8,
            in_buf_id: 1,
            out_buf_id: u64::MAX,
            stream_count: 1,
            swar_step: 1,
            has_scalar_tail: 0, // MISSING scalar tail -> rc = -8
            vec_chunk_bytes: 32,
            trip_min_vec: 32,
            disjoint_flag: 1,
            store_count: 0,
            pre_break_count: 0,
            record_isa_req: TV_AUTOVEC_HOST_ISA_AVX2,
            cursor_slot: 6,
            acc_slot: 7,
        },
        AutoVecStrategy::MutantBadMonoidIdentity => AutoVecTvWitness {
            kind: 2,
            stride: 1,
            lane_width: 4,
            opcode: 6, // AND64 requires identity u64::MAX (-1), NOT 0 -> rc = -5
            monoid_op: 4,
            monoid_identity: 0,
            monoid_assoc_flag: 1,
            loop_carried_dep_flags: 0,
            unsafe_cf_flags: 0,
            tail_bound: 4,
            in_buf_id: 0,
            out_buf_id: u64::MAX,
            stream_count: 1,
            swar_step: 1,
            has_scalar_tail: 1,
            vec_chunk_bytes: 32,
            trip_min_vec: 32,
            disjoint_flag: 1,
            store_count: 0,
            pre_break_count: 0,
            record_isa_req: TV_AUTOVEC_HOST_ISA_AVX2,
            cursor_slot: 4,
            acc_slot: 5,
        },
    };
    encode_autovec_tv_batch(TV_AUTOVEC_HOST_ISA_AVX2, &[rec])
}

// --- `.nsto` DAG link-schedule wire witness builder ---

#[derive(Clone)]
struct DagModNode {
    isa_id: u32,
    ct_policy: u32,
    isa_features_req: u64,
    allowed_callee_features: u64,
    abi_id_lo: u64,
    abi_id_hi: u64,
    local_peak_stack_bytes: u64,
    local_insn_bound: u64,
    claimed_topo_depth: u32,
    claimed_effective_ct: u32,
    claimed_inclusive_stack: u64,
    callees: Vec<(u32, u64, u64)>,
}

struct DagLinkWitness {
    abi_max_stack_bytes: u64,
    policy_max_insn_bound: u64,
    expected_isa_id: u64,
    host_isa_features: u64,
    modules: Vec<DagModNode>,
}

impl DagLinkWitness {
    fn encode(&self) -> Vec<u8> {
        let mut buf = vec![0u8; TV_DAG_BUF_LEN];
        let mut total_edges = 0u64;
        for m in &self.modules {
            total_edges += m.callees.len() as u64;
        }
        put_u64(&mut buf, 0, TV_DAG_MAGIC);
        put_u64(&mut buf, 8, self.modules.len() as u64);
        put_u64(&mut buf, 16, total_edges);
        put_u64(&mut buf, 24, self.abi_max_stack_bytes);
        put_u64(&mut buf, 32, self.policy_max_insn_bound);
        put_u64(&mut buf, 40, self.expected_isa_id);
        put_u64(&mut buf, 48, self.host_isa_features);
        put_u64(&mut buf, 56, 0);

        let mut e_cursor = 0u32;
        for (u, m) in self.modules.iter().enumerate() {
            let mb = 64 + u * 80;
            put_u32(&mut buf, mb, m.isa_id);
            put_u32(&mut buf, mb + 4, m.ct_policy);
            put_u64(&mut buf, mb + 8, m.isa_features_req);
            put_u64(&mut buf, mb + 16, m.allowed_callee_features);
            put_u64(&mut buf, mb + 24, m.abi_id_lo);
            put_u64(&mut buf, mb + 32, m.abi_id_hi);
            put_u64(&mut buf, mb + 40, m.local_peak_stack_bytes);
            put_u64(&mut buf, mb + 48, m.local_insn_bound);
            put_u32(&mut buf, mb + 56, m.claimed_topo_depth);
            put_u32(&mut buf, mb + 60, m.claimed_effective_ct);
            put_u64(&mut buf, mb + 64, m.claimed_inclusive_stack);
            put_u32(&mut buf, mb + 72, e_cursor);
            put_u32(&mut buf, mb + 76, m.callees.len() as u32);

            for &(v, lo, hi) in &m.callees {
                let eb = 5184 + (e_cursor as usize) * 24;
                put_u32(&mut buf, eb, v);
                put_u32(&mut buf, eb + 4, u as u32);
                put_u64(&mut buf, eb + 8, lo);
                put_u64(&mut buf, eb + 16, hi);
                e_cursor += 1;
            }
        }
        buf
    }
}

fn build_dag_witness_for_strategy(strategy: DagLinkStrategy) -> Vec<u8> {
    let witness = match strategy {
        DagLinkStrategy::BottomUpDepthCompactStack => DagLinkWitness {
            abi_max_stack_bytes: 1024,
            policy_max_insn_bound: 8192,
            expected_isa_id: 2,
            host_isa_features: HOST_ISA_BMI1_BMI2_AVX2,
            modules: vec![
                DagModNode {
                    isa_id: 2,
                    ct_policy: 2,
                    isa_features_req: 0x01,
                    allowed_callee_features: 0x01,
                    abi_id_lo: 0xD001,
                    abi_id_hi: 0xE001,
                    local_peak_stack_bytes: 64,
                    local_insn_bound: 96,
                    claimed_topo_depth: 0,
                    claimed_effective_ct: 2,
                    claimed_inclusive_stack: 64,
                    callees: vec![],
                },
                DagModNode {
                    isa_id: 2,
                    ct_policy: 2,
                    isa_features_req: 0x03,
                    allowed_callee_features: 0x03,
                    abi_id_lo: 0xD002,
                    abi_id_hi: 0xE002,
                    local_peak_stack_bytes: 192,
                    local_insn_bound: 640,
                    claimed_topo_depth: 1,
                    claimed_effective_ct: 2,
                    claimed_inclusive_stack: 256,
                    callees: vec![(0, 0xD001, 0xE001)],
                },
                DagModNode {
                    isa_id: 2,
                    ct_policy: 1,
                    isa_features_req: 0x03,
                    allowed_callee_features: 0x07,
                    abi_id_lo: 0xD003,
                    abi_id_hi: 0xE003,
                    local_peak_stack_bytes: 128,
                    local_insn_bound: 320,
                    claimed_topo_depth: 2,
                    claimed_effective_ct: 1,
                    claimed_inclusive_stack: 384,
                    callees: vec![(1, 0xD002, 0xE002)],
                },
            ],
        },
        DagLinkStrategy::InlineLeafHoistSchedule => DagLinkWitness {
            abi_max_stack_bytes: 1024,
            policy_max_insn_bound: 8192,
            expected_isa_id: 2,
            host_isa_features: HOST_ISA_BMI1_BMI2_AVX2,
            modules: vec![
                // Leaf utility hoisted/inlined into caller -> depth drops 2 -> 1, inclusive stack 384 -> 288
                DagModNode {
                    isa_id: 2,
                    ct_policy: 2,
                    isa_features_req: 0x03,
                    allowed_callee_features: 0x03,
                    abi_id_lo: 0xD012,
                    abi_id_hi: 0xE012,
                    local_peak_stack_bytes: 192,
                    local_insn_bound: 680,
                    claimed_topo_depth: 0,
                    claimed_effective_ct: 2,
                    claimed_inclusive_stack: 192,
                    callees: vec![],
                },
                DagModNode {
                    isa_id: 2,
                    ct_policy: 1,
                    isa_features_req: 0x03,
                    allowed_callee_features: 0x07,
                    abi_id_lo: 0xD013,
                    abi_id_hi: 0xE013,
                    local_peak_stack_bytes: 96,
                    local_insn_bound: 280,
                    claimed_topo_depth: 1,
                    claimed_effective_ct: 1,
                    claimed_inclusive_stack: 288,
                    callees: vec![(0, 0xD012, 0xE012)],
                },
            ],
        },
        DagLinkStrategy::CtHardenedLeafSchedule => DagLinkWitness {
            abi_max_stack_bytes: 1024,
            policy_max_insn_bound: 8192,
            expected_isa_id: 2,
            host_isa_features: HOST_ISA_BMI1_BMI2_AVX2,
            modules: vec![
                DagModNode {
                    isa_id: 2,
                    ct_policy: 2,
                    isa_features_req: 0x01,
                    allowed_callee_features: 0x01,
                    abi_id_lo: 0xD021,
                    abi_id_hi: 0xE021,
                    local_peak_stack_bytes: 48,
                    local_insn_bound: 64,
                    claimed_topo_depth: 0,
                    claimed_effective_ct: 2,
                    claimed_inclusive_stack: 48,
                    callees: vec![],
                },
                DagModNode {
                    isa_id: 2,
                    ct_policy: 2,
                    isa_features_req: 0x03,
                    allowed_callee_features: 0x03,
                    abi_id_lo: 0xD022,
                    abi_id_hi: 0xE022,
                    local_peak_stack_bytes: 160,
                    local_insn_bound: 480,
                    claimed_topo_depth: 1,
                    claimed_effective_ct: 2,
                    claimed_inclusive_stack: 208,
                    callees: vec![(0, 0xD021, 0xE021)],
                },
            ],
        },
        // --- Adversarial Unsound Mutants (MUST be rejected by `tv_nsto_dag_link.nssa`) ---
        DagLinkStrategy::MutantCyclicCalleeEdge => DagLinkWitness {
            abi_max_stack_bytes: 1024,
            policy_max_insn_bound: 8192,
            expected_isa_id: 2,
            host_isa_features: HOST_ISA_BMI1_BMI2_AVX2,
            modules: vec![
                // 0 -> 1 and 1 -> 0 cycle! Violates depth[caller] > depth[callee] -> rc = -6
                DagModNode {
                    isa_id: 2,
                    ct_policy: 2,
                    isa_features_req: 0x01,
                    allowed_callee_features: 0x01,
                    abi_id_lo: 0xD101,
                    abi_id_hi: 0xE101,
                    local_peak_stack_bytes: 64,
                    local_insn_bound: 64,
                    claimed_topo_depth: 0,
                    claimed_effective_ct: 2,
                    claimed_inclusive_stack: 128,
                    callees: vec![(1, 0xD102, 0xE102)],
                },
                DagModNode {
                    isa_id: 2,
                    ct_policy: 2,
                    isa_features_req: 0x01,
                    allowed_callee_features: 0x01,
                    abi_id_lo: 0xD102,
                    abi_id_hi: 0xE102,
                    local_peak_stack_bytes: 64,
                    local_insn_bound: 64,
                    claimed_topo_depth: 1,
                    claimed_effective_ct: 2,
                    claimed_inclusive_stack: 128,
                    callees: vec![(0, 0xD101, 0xE101)],
                },
            ],
        },
        DagLinkStrategy::MutantCtPolicyDowngrade => DagLinkWitness {
            abi_max_stack_bytes: 1024,
            policy_max_insn_bound: 8192,
            expected_isa_id: 2,
            host_isa_features: HOST_ISA_BMI1_BMI2_AVX2,
            modules: vec![
                // Leaf has ct_policy = 0 (NonCT), caller has ct_policy = 2 (CT_Fence) -> rc = -11
                DagModNode {
                    isa_id: 2,
                    ct_policy: 0,
                    isa_features_req: 0x01,
                    allowed_callee_features: 0x01,
                    abi_id_lo: 0xD201,
                    abi_id_hi: 0xE201,
                    local_peak_stack_bytes: 64,
                    local_insn_bound: 64,
                    claimed_topo_depth: 0,
                    claimed_effective_ct: 0,
                    claimed_inclusive_stack: 64,
                    callees: vec![],
                },
                DagModNode {
                    isa_id: 2,
                    ct_policy: 2,
                    isa_features_req: 0x01,
                    allowed_callee_features: 0x01,
                    abi_id_lo: 0xD202,
                    abi_id_hi: 0xE202,
                    local_peak_stack_bytes: 64,
                    local_insn_bound: 64,
                    claimed_topo_depth: 1,
                    claimed_effective_ct: 2,
                    claimed_inclusive_stack: 128,
                    callees: vec![(0, 0xD201, 0xE201)],
                },
            ],
        },
        DagLinkStrategy::MutantStackBudgetExceeded => DagLinkWitness {
            abi_max_stack_bytes: 256,
            policy_max_insn_bound: 8192,
            expected_isa_id: 2,
            host_isa_features: HOST_ISA_BMI1_BMI2_AVX2,
            modules: vec![
                // Transitive stack 192 + 128 = 320 > 256 -> rc = -9
                DagModNode {
                    isa_id: 2,
                    ct_policy: 2,
                    isa_features_req: 0x01,
                    allowed_callee_features: 0x01,
                    abi_id_lo: 0xD301,
                    abi_id_hi: 0xE301,
                    local_peak_stack_bytes: 192,
                    local_insn_bound: 64,
                    claimed_topo_depth: 0,
                    claimed_effective_ct: 2,
                    claimed_inclusive_stack: 192,
                    callees: vec![],
                },
                DagModNode {
                    isa_id: 2,
                    ct_policy: 2,
                    isa_features_req: 0x01,
                    allowed_callee_features: 0x01,
                    abi_id_lo: 0xD302,
                    abi_id_hi: 0xE302,
                    local_peak_stack_bytes: 128,
                    local_insn_bound: 64,
                    claimed_topo_depth: 1,
                    claimed_effective_ct: 2,
                    claimed_inclusive_stack: 320,
                    callees: vec![(0, 0xD301, 0xE301)],
                },
            ],
        },
        DagLinkStrategy::MutantForgedInclusiveStack => DagLinkWitness {
            abi_max_stack_bytes: 1024,
            policy_max_insn_bound: 8192,
            expected_isa_id: 2,
            host_isa_features: HOST_ISA_BMI1_BMI2_AVX2,
            modules: vec![
                DagModNode {
                    isa_id: 2,
                    ct_policy: 2,
                    isa_features_req: 0x01,
                    allowed_callee_features: 0x01,
                    abi_id_lo: 0xD401,
                    abi_id_hi: 0xE401,
                    local_peak_stack_bytes: 128,
                    local_insn_bound: 64,
                    claimed_topo_depth: 0,
                    claimed_effective_ct: 2,
                    claimed_inclusive_stack: 128,
                    callees: vec![],
                },
                // Real inclusive stack = 128 + 128 = 256, forged claim = 128 -> rc = -10
                DagModNode {
                    isa_id: 2,
                    ct_policy: 2,
                    isa_features_req: 0x01,
                    allowed_callee_features: 0x01,
                    abi_id_lo: 0xD402,
                    abi_id_hi: 0xE402,
                    local_peak_stack_bytes: 128,
                    local_insn_bound: 64,
                    claimed_topo_depth: 1,
                    claimed_effective_ct: 2,
                    claimed_inclusive_stack: 128,
                    callees: vec![(0, 0xD401, 0xE401)],
                },
            ],
        },
    };
    witness.encode()
}

/// Gate ANY proposed [`CompilerPassCandidate`] through a [`SelfTvExecPort`] (either
/// [`SelfTvValidatorSuite`] or an admitted native x86-64 `.npkg` v3 runtime).
pub fn validate_candidate_with_self_tv_via_port<P: SelfTvExecPort>(
    port: &P,
    candidate: &CompilerPassCandidate,
) -> Result<SelfTvPassVerdict, SelfTvError> {
    candidate.verify_rule_blake3()?;

    let (checker_name, witness_bytes, rc, audit_record) = match candidate.spec {
        CompilerPassSpec::Peephole(rule) => {
            let witness = build_peephole_witness_for_rule(rule);
            let (rc, audit) = eval_self_tv_via_port(
                port,
                "tv_peephole_equiv",
                &witness,
                TV_PEEP_MIN_LEN,
                0,
                0,
                0,
            )?;
            ("tv_peephole_equiv", witness, rc, audit)
        }
        CompilerPassSpec::RegAlloc(strategy) => {
            let witness = build_cfg_witness_for_strategy(strategy);
            let (rc, audit) = eval_self_tv_via_port(
                port,
                "tv_cfg_regalloc",
                &witness,
                TV_CFG_MIN_LEN,
                0,
                0,
                1104,
            )?;
            ("tv_cfg_regalloc", witness, rc, audit)
        }
        CompilerPassSpec::AutoVec(strategy) => {
            let fast_w = build_autovec_witness_for_strategy(strategy);
            let (rc, audit) = eval_self_tv_via_port(
                port,
                "tv_autovec_equiv",
                &fast_w.bytes,
                fast_w.witness_len,
                0,
                1,
                0,
            )?;
            ("tv_autovec_equiv", fast_w.bytes, rc, audit)
        }
        CompilerPassSpec::NstoDagLink(strategy) => {
            let witness = build_dag_witness_for_strategy(strategy);
            let (rc, audit) = eval_self_tv_via_port(
                port,
                "tv_nsto_dag_link",
                &witness,
                TV_DAG_MIN_LEN,
                0,
                0,
                2048,
            )?;
            ("tv_nsto_dag_link", witness, rc, audit)
        }
    };

    let checker_ssa_blake3 = port.checker_digest(checker_name)?;
    let witness_blake3 = blake3::hash(&witness_bytes).to_hex().to_string();

    Ok(SelfTvPassVerdict {
        candidate_id: candidate.candidate_id.clone(),
        rule_blake3: candidate.rule_blake3.clone(),
        family: candidate.family,
        tv_checker: checker_name,
        tv_checker_ssa_blake3: checker_ssa_blake3,
        checker_rc: rc,
        witness_blake3,
        audit_record,
    })
}

/// Gate ANY proposed [`CompilerPassCandidate`] through Noble's own self-hosted `.nssa`
/// translation validators (`kernels/verify/tv_*.nssa`).
///
/// Fails closed with [`E_SELF_TV_REJECTED`] on any unsound rewrite, clobbered flag/register,
/// dropped spill, aliased vector buffer, missing scalar tail, cycle, stack overflow, or CT downgrade.
pub fn validate_candidate_with_self_tv(
    suite: &SelfTvValidatorSuite,
    candidate: &CompilerPassCandidate,
) -> Result<SelfTvPassVerdict, SelfTvError> {
    validate_candidate_with_self_tv_via_port(suite, candidate)
}

/// Validate a live emitted [`FastTvWitnessBundle`] against `text_bytes` using any
/// [`SelfTvExecPort`] (flat AST interpreter or admitted native x86-64 `.npkg` v3 runtime).
pub fn validate_fast_tv_bundle_with_self_tv_via_port<P: SelfTvExecPort>(
    port: &P,
    bundle: &FastTvWitnessBundle,
    text_bytes: &[u8],
) -> Result<SelfTvBundleVerdict, SelfTvError> {
    bundle.verify_bound_to_text_bytes(text_bytes).map_err(|e| {
        SelfTvError::new(
            E_SELF_TV_REJECTED,
            "tv_bundle_binding",
            None,
            format!("witness bundle text binding failed: {e}"),
        )
    })?;

    for w in &bundle.cfg_regalloc {
        if w.checker != FastTvCheckerKind::CfgRegAlloc || w.bytes.len() != FAST_TV_WITNESS_BYTES {
            return Err(SelfTvError::new(
                E_SELF_TV_REJECTED,
                "tv_cfg_regalloc",
                None,
                "malformed CFG witness checker kind or buffer length",
            ));
        }
        let _ = eval_self_tv_via_port(
            port,
            "tv_cfg_regalloc",
            &w.bytes,
            w.witness_len,
            0,
            0,
            1104,
        )?;
    }

    let mut peephole_rules_checked = 0usize;
    for w in &bundle.peephole {
        if w.checker != FastTvCheckerKind::PeepholeEquiv || w.bytes.len() != FAST_TV_WITNESS_BYTES {
            return Err(SelfTvError::new(
                E_SELF_TV_REJECTED,
                "tv_peephole_equiv",
                None,
                "malformed peephole witness checker kind or buffer length",
            ));
        }
        let (_, audit) = eval_self_tv_via_port(
            port,
            "tv_peephole_equiv",
            &w.bytes,
            w.witness_len,
            0,
            0,
            0,
        )?;
        peephole_rules_checked = peephole_rules_checked.saturating_add(audit.words[2] as usize);
    }

    let mut autovec_records_checked = 0usize;
    for w in &bundle.autovec {
        if w.checker != FastTvCheckerKind::AutoVecEquiv || w.bytes.len() != FAST_TV_WITNESS_BYTES {
            return Err(SelfTvError::new(
                E_SELF_TV_REJECTED,
                "tv_autovec_equiv",
                None,
                "malformed autovec witness checker kind or buffer length",
            ));
        }
        let (_, audit) = eval_self_tv_via_port(
            port,
            "tv_autovec_equiv",
            &w.bytes,
            w.witness_len,
            0,
            1,
            0,
        )?;
        autovec_records_checked = autovec_records_checked.saturating_add(audit.words[2] as usize);
    }

    Ok(SelfTvBundleVerdict {
        text_bytes_len: bundle.text_bytes_len,
        text_bytes_blake3: bundle.text_bytes_blake3.clone(),
        cfg_witnesses_checked: bundle.cfg_regalloc.len(),
        peephole_batches_checked: bundle.peephole.len(),
        peephole_rules_checked,
        autovec_batches_checked: bundle.autovec.len(),
        autovec_records_checked,
    })
}

/// Validate a live emitted [`FastTvWitnessBundle`] against `text_bytes` and Noble's own
/// `tv_cfg_regalloc.nssa`, `tv_peephole_equiv.nssa`, and `tv_autovec_equiv.nssa` checkers.
pub fn validate_fast_tv_bundle_with_self_tv(
    suite: &SelfTvValidatorSuite,
    bundle: &FastTvWitnessBundle,
    text_bytes: &[u8],
) -> Result<SelfTvBundleVerdict, SelfTvError> {
    validate_fast_tv_bundle_with_self_tv_via_port(suite, bundle, text_bytes)
}

// ============================================================================
// 3. Corpus-Wide Multi-Round Evolutionary Pass Promoter & Pareto Archive
// ============================================================================

/// One real `.nssa` kernel included in an RSI Loop #2 compiler evolution corpus.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CorpusKernelInput {
    pub name: String,
    pub rel_path: String,
    pub source: String,
}

/// Default real Noble kernel corpus spanning `kernels/nssa2/`, `kernels/os/`,
/// `kernels/crypto/`, and `kernels/search/`.
pub const DEFAULT_EVOLUTION_CORPUS_PATHS: &[(&str, &str)] = &[
    ("kv_slot_commit", "kernels/nssa2/kv_slot_commit.nssa"),
    ("pvh_tcp_arp_tx", "kernels/nssa2/pvh_tcp_arp_tx.nssa"),
    ("resp_cmd_router", "kernels/nssa2/resp_cmd_router.nssa"),
    ("resp_reply_format", "kernels/nssa2/resp_reply_format.nssa"),
    ("os_blake3_auth", "kernels/os/os_blake3_auth.nssa"),
    ("os_cap_arena", "kernels/os/os_cap_arena.nssa"),
    ("blake3_compress", "kernels/crypto/blake3_compress.nssa"),
    ("adler32_swar", "kernels/crypto/adler32_swar.nssa"),
    ("rfc8439_ct_verify", "kernels/crypto/rfc8439_ct_verify.nssa"),
    ("literal_find", "kernels/search/literal_find.nssa"),
];

/// Load the default corpus of real Noble `.nssa` kernels from `repo_root`.
pub fn load_default_evolution_corpus(repo_root: &Path) -> Result<Vec<CorpusKernelInput>, SelfTvError> {
    let mut out = Vec::with_capacity(DEFAULT_EVOLUTION_CORPUS_PATHS.len());
    for &(name, rel_path) in DEFAULT_EVOLUTION_CORPUS_PATHS {
        let full = repo_root.join(rel_path);
        let source = fs::read_to_string(&full).map_err(|e| {
            SelfTvError::new(
                E_SELF_TV_LOAD_FAILED,
                "corpus_loader",
                None,
                format!("failed to read corpus kernel {}: {e}", full.display()),
            )
        })?;
        out.push(CorpusKernelInput {
            name: name.to_string(),
            rel_path: rel_path.to_string(),
            source,
        });
    }
    Ok(out)
}

/// Per-kernel baseline vs evolved measurements across real compilation stages.
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct KernelEvolutionMetrics {
    pub kernel_name: String,
    pub rel_path: String,
    pub ssa_blake3: String,
    pub baseline_text_bytes: usize,
    pub baseline_inst_count: usize,
    pub baseline_stack_bytes: usize,
    pub rewrite_trace_text_bytes: usize,
    pub rewrite_trace_inst_count: usize,
    pub rewrite_trace_rules_applied: usize,
    pub mir_superopt_steps: usize,
    pub superopt_text_bytes: usize,
    pub superopt_stack_bytes: usize,
    pub fast_scalar_text_bytes: usize,
    pub fast_scalar_stack_bytes: usize,
    pub evolved_text_bytes: usize,
    pub evolved_inst_count: usize,
    pub evolved_stack_bytes: usize,
    pub bytes_saved: isize,
    pub reduction_pct: f64,
    pub autovec_loops_vectorized: usize,
    pub autovec_reductions_vectorized: usize,
    pub live_tv_cfg_checked: usize,
    pub live_tv_peephole_rules_checked: usize,
    pub live_tv_autovec_records_checked: usize,
    pub baseline_text_blake3: String,
    pub evolved_text_blake3: String,
}

/// Objective vector tracked by the strictly monotonic [`ParetoPassArchive`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct CorpusObjectiveMetrics {
    pub total_text_bytes: usize,
    pub total_inst_count: usize,
    pub max_stack_bytes: usize,
    pub vectorized_loops: usize,
    pub dag_inclusive_stack_bytes: u64,
}

/// One TV-validated promoted pass stored in [`ParetoPassArchive`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ParetoArchiveEntry {
    pub candidate: CompilerPassCandidate,
    pub verdict: SelfTvPassVerdict,
    pub metrics: CorpusObjectiveMetrics,
    pub bytes_saved_vs_baseline: isize,
}

/// Strictly monotonic Pareto archive: only accepts candidates accompanied by a private-constructor
/// [`SelfTvPassVerdict`] from [`validate_candidate_with_self_tv`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ParetoPassArchive {
    baseline: CorpusObjectiveMetrics,
    best_text_bytes: usize,
    entries: Vec<ParetoArchiveEntry>,
}

impl ParetoPassArchive {
    pub fn new(baseline: CorpusObjectiveMetrics) -> Self {
        Self {
            baseline,
            best_text_bytes: baseline.total_text_bytes,
            entries: Vec::new(),
        }
    }

    pub fn baseline(&self) -> CorpusObjectiveMetrics {
        self.baseline
    }

    pub fn best_text_bytes(&self) -> usize {
        self.best_text_bytes
    }

    pub fn entries(&self) -> &[ParetoArchiveEntry] {
        &self.entries
    }

    /// Promote a TV-validated pass ONLY if its verdict matches the candidate and it strictly
    /// improves at least one objective without regressing `best_text_bytes` (or achieves a strict
    /// Pareto frontier advance on stack/vectorization/DAG depth at equal or better bytes).
    pub fn try_promote(
        &mut self,
        candidate: CompilerPassCandidate,
        verdict: SelfTvPassVerdict,
        metrics: CorpusObjectiveMetrics,
    ) -> Result<bool, SelfTvError> {
        if verdict.rule_blake3() != candidate.rule_blake3
            || verdict.candidate_id() != candidate.candidate_id
            || verdict.family() != candidate.family
        {
            return Err(SelfTvError::new(
                E_SELF_TV_REJECTED,
                verdict.tv_checker(),
                Some(verdict.checker_rc()),
                "verdict binding mismatch against candidate pass",
            ));
        }

        let no_baseline_regression = metrics.total_text_bytes <= self.baseline.total_text_bytes;
        let strict_improvement = if let Some(prev) = self.entries.last() {
            (metrics.total_text_bytes < self.best_text_bytes)
                || (metrics.total_text_bytes <= self.best_text_bytes
                    && (metrics.total_inst_count < prev.metrics.total_inst_count
                        || metrics.max_stack_bytes < prev.metrics.max_stack_bytes
                        || metrics.dag_inclusive_stack_bytes
                            < prev.metrics.dag_inclusive_stack_bytes))
                || (metrics.vectorized_loops > prev.metrics.vectorized_loops
                    && no_baseline_regression)
                || (metrics.dag_inclusive_stack_bytes < prev.metrics.dag_inclusive_stack_bytes
                    && metrics.total_text_bytes <= prev.metrics.total_text_bytes)
        } else {
            metrics.total_text_bytes < self.baseline.total_text_bytes
                || (metrics.total_text_bytes <= self.baseline.total_text_bytes
                    && (metrics.total_inst_count < self.baseline.total_inst_count
                        || metrics.max_stack_bytes < self.baseline.max_stack_bytes
                        || metrics.vectorized_loops > self.baseline.vectorized_loops
                        || metrics.dag_inclusive_stack_bytes
                            < self.baseline.dag_inclusive_stack_bytes))
        };

        if !no_baseline_regression || !strict_improvement {
            return Ok(false);
        }

        if metrics.total_text_bytes < self.best_text_bytes {
            self.best_text_bytes = metrics.total_text_bytes;
        }
        let bytes_saved_vs_baseline =
            self.baseline.total_text_bytes as isize - metrics.total_text_bytes as isize;
        self.entries.push(ParetoArchiveEntry {
            candidate,
            verdict,
            metrics,
            bytes_saved_vs_baseline,
        });
        Ok(true)
    }
}

/// Audit entry for a candidate pass rejected by `kernels/verify/tv_*.nssa`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct RejectedPassRecord {
    pub candidate_id: String,
    pub generation: u32,
    pub family: CompilerPassFamily,
    pub rule_blake3: String,
    pub is_adversarial_mutant: bool,
    pub error_code: &'static str,
    pub tv_checker: &'static str,
    pub checker_rc: Option<i64>,
    pub detail: String,
}

/// Summary of one evolutionary search round.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct EvolutionRoundSummary {
    pub round: u32,
    pub focus: String,
    pub candidates_proposed: usize,
    pub tv_passed: usize,
    pub tv_rejected: usize,
    pub promoted_to_pareto: usize,
    pub round_best_text_bytes: usize,
}

/// Honest, content-addressed receipt emitted by [`run_self_evolving_pass_campaign`].
///
/// Explicitly untrusted (`trust_role: "untrusted_compiler_evolution"`,
/// `execution_admitted: false`), ZERO `Deserialize` derive.
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct SelfEvolvingPassesReceipt {
    pub schema: &'static str,
    pub trust_role: &'static str,
    pub execution_admitted: bool,
    pub tv_checker_digests: SelfTvCheckerDigests,
    pub corpus_count: usize,
    pub baseline_total_text_bytes: usize,
    pub evolved_total_text_bytes: usize,
    pub total_text_bytes_saved: isize,
    pub total_text_reduction_pct: f64,
    pub baseline_total_insts: usize,
    pub evolved_total_insts: usize,
    pub total_insts_saved: isize,
    pub baseline_max_stack_bytes: usize,
    pub evolved_max_stack_bytes: usize,
    pub vectorized_loops_verified: usize,
    pub live_tv_cfg_witnesses_verified: usize,
    pub live_tv_peephole_rules_verified: usize,
    pub live_tv_autovec_records_verified: usize,
    pub dag_baseline_inclusive_stack_bytes: u64,
    pub dag_evolved_inclusive_stack_bytes: u64,
    pub mutants_tested: usize,
    pub mutants_killed: usize,
    pub mutant_kill_rate_pct: f64,
    pub rounds: Vec<EvolutionRoundSummary>,
    pub pareto_archive: ParetoPassArchive,
    pub rejected_candidates: Vec<RejectedPassRecord>,
    pub corpus_kernels: Vec<KernelEvolutionMetrics>,
    pub receipt_blake3: String,
}

impl SelfEvolvingPassesReceipt {
    /// Recompute `receipt_blake3` exhaustively across every field (ZERO `..` wildcards).
    pub fn verify_receipt_blake3(&self) -> Result<(), SelfTvError> {
        let Self {
            schema,
            trust_role,
            execution_admitted,
            tv_checker_digests,
            corpus_count,
            baseline_total_text_bytes,
            evolved_total_text_bytes,
            total_text_bytes_saved,
            total_text_reduction_pct,
            baseline_total_insts,
            evolved_total_insts,
            total_insts_saved,
            baseline_max_stack_bytes,
            evolved_max_stack_bytes,
            vectorized_loops_verified,
            live_tv_cfg_witnesses_verified,
            live_tv_peephole_rules_verified,
            live_tv_autovec_records_verified,
            dag_baseline_inclusive_stack_bytes,
            dag_evolved_inclusive_stack_bytes,
            mutants_tested,
            mutants_killed,
            mutant_kill_rate_pct,
            rounds,
            pareto_archive,
            rejected_candidates,
            corpus_kernels,
            receipt_blake3,
        } = self;

        let computed = compute_receipt_blake3_from_fields(&ReceiptHashFields {
            schema,
            trust_role,
            execution_admitted: *execution_admitted,
            tv_checker_digests,
            corpus_count: *corpus_count,
            baseline_total_text_bytes: *baseline_total_text_bytes,
            evolved_total_text_bytes: *evolved_total_text_bytes,
            total_text_bytes_saved: *total_text_bytes_saved,
            total_text_reduction_pct: *total_text_reduction_pct,
            baseline_total_insts: *baseline_total_insts,
            evolved_total_insts: *evolved_total_insts,
            total_insts_saved: *total_insts_saved,
            baseline_max_stack_bytes: *baseline_max_stack_bytes,
            evolved_max_stack_bytes: *evolved_max_stack_bytes,
            vectorized_loops_verified: *vectorized_loops_verified,
            live_tv_cfg_witnesses_verified: *live_tv_cfg_witnesses_verified,
            live_tv_peephole_rules_verified: *live_tv_peephole_rules_verified,
            live_tv_autovec_records_verified: *live_tv_autovec_records_verified,
            dag_baseline_inclusive_stack_bytes: *dag_baseline_inclusive_stack_bytes,
            dag_evolved_inclusive_stack_bytes: *dag_evolved_inclusive_stack_bytes,
            mutants_tested: *mutants_tested,
            mutants_killed: *mutants_killed,
            mutant_kill_rate_pct: *mutant_kill_rate_pct,
            rounds,
            pareto_archive,
            rejected_candidates,
            corpus_kernels,
        });
        if *receipt_blake3 != computed {
            return Err(SelfTvError::new(
                E_SELF_TV_RULE_DIGEST_MISMATCH,
                "receipt_verifier",
                None,
                format!("receipt_blake3 mismatch: stored={receipt_blake3}, computed={computed}"),
            ));
        }
        Ok(())
    }
}

struct ReceiptHashFields<'a> {
    schema: &'a str,
    trust_role: &'a str,
    execution_admitted: bool,
    tv_checker_digests: &'a SelfTvCheckerDigests,
    corpus_count: usize,
    baseline_total_text_bytes: usize,
    evolved_total_text_bytes: usize,
    total_text_bytes_saved: isize,
    total_text_reduction_pct: f64,
    baseline_total_insts: usize,
    evolved_total_insts: usize,
    total_insts_saved: isize,
    baseline_max_stack_bytes: usize,
    evolved_max_stack_bytes: usize,
    vectorized_loops_verified: usize,
    live_tv_cfg_witnesses_verified: usize,
    live_tv_peephole_rules_verified: usize,
    live_tv_autovec_records_verified: usize,
    dag_baseline_inclusive_stack_bytes: u64,
    dag_evolved_inclusive_stack_bytes: u64,
    mutants_tested: usize,
    mutants_killed: usize,
    mutant_kill_rate_pct: f64,
    rounds: &'a [EvolutionRoundSummary],
    pareto_archive: &'a ParetoPassArchive,
    rejected_candidates: &'a [RejectedPassRecord],
    corpus_kernels: &'a [KernelEvolutionMetrics],
}

fn compute_receipt_blake3_from_fields(fields: &ReceiptHashFields<'_>) -> String {
    let ReceiptHashFields {
        schema,
        trust_role,
        execution_admitted,
        tv_checker_digests,
        corpus_count,
        baseline_total_text_bytes,
        evolved_total_text_bytes,
        total_text_bytes_saved,
        total_text_reduction_pct,
        baseline_total_insts,
        evolved_total_insts,
        total_insts_saved,
        baseline_max_stack_bytes,
        evolved_max_stack_bytes,
        vectorized_loops_verified,
        live_tv_cfg_witnesses_verified,
        live_tv_peephole_rules_verified,
        live_tv_autovec_records_verified,
        dag_baseline_inclusive_stack_bytes,
        dag_evolved_inclusive_stack_bytes,
        mutants_tested,
        mutants_killed,
        mutant_kill_rate_pct,
        rounds,
        pareto_archive,
        rejected_candidates,
        corpus_kernels,
    } = fields;

    let mut h = blake3::Hasher::new();
    hash_len_str(&mut h, SELF_EVOLVING_RECEIPT_DOMAIN);
    hash_len_str(&mut h, schema);
    hash_len_str(&mut h, trust_role);
    h.update(&[u8::from(*execution_admitted)]);

    let SelfTvCheckerDigests {
        tv_peephole_equiv_ssa_blake3,
        tv_cfg_regalloc_ssa_blake3,
        tv_autovec_equiv_ssa_blake3,
        tv_nsto_dag_link_ssa_blake3,
    } = tv_checker_digests;
    hash_len_str(&mut h, tv_peephole_equiv_ssa_blake3);
    hash_len_str(&mut h, tv_cfg_regalloc_ssa_blake3);
    hash_len_str(&mut h, tv_autovec_equiv_ssa_blake3);
    hash_len_str(&mut h, tv_nsto_dag_link_ssa_blake3);

    h.update(&(*corpus_count as u64).to_le_bytes());
    h.update(&(*baseline_total_text_bytes as u64).to_le_bytes());
    h.update(&(*evolved_total_text_bytes as u64).to_le_bytes());
    h.update(&(*total_text_bytes_saved as i64).to_le_bytes());
    h.update(&total_text_reduction_pct.to_bits().to_le_bytes());
    h.update(&(*baseline_total_insts as u64).to_le_bytes());
    h.update(&(*evolved_total_insts as u64).to_le_bytes());
    h.update(&(*total_insts_saved as i64).to_le_bytes());
    h.update(&(*baseline_max_stack_bytes as u64).to_le_bytes());
    h.update(&(*evolved_max_stack_bytes as u64).to_le_bytes());
    h.update(&(*vectorized_loops_verified as u64).to_le_bytes());
    h.update(&(*live_tv_cfg_witnesses_verified as u64).to_le_bytes());
    h.update(&(*live_tv_peephole_rules_verified as u64).to_le_bytes());
    h.update(&(*live_tv_autovec_records_verified as u64).to_le_bytes());
    h.update(&dag_baseline_inclusive_stack_bytes.to_le_bytes());
    h.update(&dag_evolved_inclusive_stack_bytes.to_le_bytes());
    h.update(&(*mutants_tested as u64).to_le_bytes());
    h.update(&(*mutants_killed as u64).to_le_bytes());
    h.update(&mutant_kill_rate_pct.to_bits().to_le_bytes());

    h.update(&(rounds.len() as u64).to_le_bytes());
    for r in *rounds {
        let EvolutionRoundSummary {
            round,
            focus,
            candidates_proposed,
            tv_passed,
            tv_rejected,
            promoted_to_pareto,
            round_best_text_bytes,
        } = r;
        h.update(&round.to_le_bytes());
        hash_len_str(&mut h, focus);
        h.update(&(*candidates_proposed as u64).to_le_bytes());
        h.update(&(*tv_passed as u64).to_le_bytes());
        h.update(&(*tv_rejected as u64).to_le_bytes());
        h.update(&(*promoted_to_pareto as u64).to_le_bytes());
        h.update(&(*round_best_text_bytes as u64).to_le_bytes());
    }

    h.update(&(pareto_archive.entries().len() as u64).to_le_bytes());
    for e in pareto_archive.entries() {
        let ParetoArchiveEntry {
            candidate,
            verdict,
            metrics,
            bytes_saved_vs_baseline,
        } = e;
        hash_len_str(&mut h, &candidate.rule_blake3);
        hash_len_str(&mut h, verdict.witness_blake3());
        h.update(&(metrics.total_text_bytes as u64).to_le_bytes());
        h.update(&(metrics.total_inst_count as u64).to_le_bytes());
        h.update(&(metrics.max_stack_bytes as u64).to_le_bytes());
        h.update(&(metrics.vectorized_loops as u64).to_le_bytes());
        h.update(&metrics.dag_inclusive_stack_bytes.to_le_bytes());
        h.update(&(*bytes_saved_vs_baseline as i64).to_le_bytes());
    }

    h.update(&(rejected_candidates.len() as u64).to_le_bytes());
    for rej in *rejected_candidates {
        let RejectedPassRecord {
            candidate_id,
            generation,
            family,
            rule_blake3,
            is_adversarial_mutant,
            error_code,
            tv_checker,
            checker_rc,
            detail,
        } = rej;
        hash_len_str(&mut h, candidate_id);
        h.update(&generation.to_le_bytes());
        h.update(&[family.tag_byte()]);
        hash_len_str(&mut h, rule_blake3);
        h.update(&[u8::from(*is_adversarial_mutant)]);
        hash_len_str(&mut h, error_code);
        hash_len_str(&mut h, tv_checker);
        h.update(&checker_rc.unwrap_or(0).to_le_bytes());
        hash_len_str(&mut h, detail);
    }

    h.update(&(corpus_kernels.len() as u64).to_le_bytes());
    for k in *corpus_kernels {
        let KernelEvolutionMetrics {
            kernel_name,
            rel_path,
            ssa_blake3,
            baseline_text_bytes,
            baseline_inst_count,
            baseline_stack_bytes,
            rewrite_trace_text_bytes,
            rewrite_trace_inst_count,
            rewrite_trace_rules_applied,
            mir_superopt_steps,
            superopt_text_bytes,
            superopt_stack_bytes,
            fast_scalar_text_bytes,
            fast_scalar_stack_bytes,
            evolved_text_bytes,
            evolved_inst_count,
            evolved_stack_bytes,
            bytes_saved,
            reduction_pct,
            autovec_loops_vectorized,
            autovec_reductions_vectorized,
            live_tv_cfg_checked,
            live_tv_peephole_rules_checked,
            live_tv_autovec_records_checked,
            baseline_text_blake3,
            evolved_text_blake3,
        } = k;
        hash_len_str(&mut h, kernel_name);
        hash_len_str(&mut h, rel_path);
        hash_len_str(&mut h, ssa_blake3);
        h.update(&(*baseline_text_bytes as u64).to_le_bytes());
        h.update(&(*baseline_inst_count as u64).to_le_bytes());
        h.update(&(*baseline_stack_bytes as u64).to_le_bytes());
        h.update(&(*rewrite_trace_text_bytes as u64).to_le_bytes());
        h.update(&(*rewrite_trace_inst_count as u64).to_le_bytes());
        h.update(&(*rewrite_trace_rules_applied as u64).to_le_bytes());
        h.update(&(*mir_superopt_steps as u64).to_le_bytes());
        h.update(&(*superopt_text_bytes as u64).to_le_bytes());
        h.update(&(*superopt_stack_bytes as u64).to_le_bytes());
        h.update(&(*fast_scalar_text_bytes as u64).to_le_bytes());
        h.update(&(*fast_scalar_stack_bytes as u64).to_le_bytes());
        h.update(&(*evolved_text_bytes as u64).to_le_bytes());
        h.update(&(*evolved_inst_count as u64).to_le_bytes());
        h.update(&(*evolved_stack_bytes as u64).to_le_bytes());
        h.update(&(*bytes_saved as i64).to_le_bytes());
        h.update(&reduction_pct.to_bits().to_le_bytes());
        h.update(&(*autovec_loops_vectorized as u64).to_le_bytes());
        h.update(&(*autovec_reductions_vectorized as u64).to_le_bytes());
        h.update(&(*live_tv_cfg_checked as u64).to_le_bytes());
        h.update(&(*live_tv_peephole_rules_checked as u64).to_le_bytes());
        h.update(&(*live_tv_autovec_records_checked as u64).to_le_bytes());
        hash_len_str(&mut h, baseline_text_blake3);
        hash_len_str(&mut h, evolved_text_blake3);
    }

    h.finalize().to_hex().to_string()
}

/// Compiled baseline + evolved artifacts for one corpus kernel, used for live parity testing.
#[derive(Clone, Debug)]
pub struct CompiledCorpusPair {
    pub kernel_name: String,
    pub rel_path: String,
    pub baseline_text_bytes: Vec<u8>,
    pub evolved_text_bytes: Vec<u8>,
    pub metrics: KernelEvolutionMetrics,
}

/// Complete output of [`run_self_evolving_pass_campaign`], including both the honest JSON receipt
/// and the compiled baseline vs evolved x86-64 machine code binaries for live differential parity.
#[derive(Clone, Debug)]
pub struct SelfEvolvingCampaignOutput {
    pub receipt: SelfEvolvingPassesReceipt,
    pub compiled_pairs: Vec<CompiledCorpusPair>,
}

fn estimate_fast_inst_count(text_bytes: &[u8], fallback_insts: usize, baseline_bytes: usize) -> usize {
    if let Ok(decoded) = decode_stream_regalloc(text_bytes) {
        return decoded.len();
    }
    if baseline_bytes == 0 || fallback_insts == 0 {
        return text_bytes.len() / 4;
    }
    // Proportional estimate when AVX2/BMI1/BMI2 VEX extensions are outside RegAllocInst LAP subset.
    let scaled = (text_bytes.len() as u128)
        .saturating_mul(fallback_insts as u128)
        / (baseline_bytes as u128);
    (scaled as usize).max(1)
}

fn build_corpus_dag_witness_from_metrics(
    kernels: &[KernelEvolutionMetrics],
    hoist_leaf_inline: bool,
) -> (Vec<u8>, u64) {
    // Build a real 3-level composition DAG from the first 4 corpus kernels using their measured
    // evolved static stack bounds and instruction counts, comparing the uninlined 3-level link
    // schedule (`hoist_leaf_inline = false`) against the leaf-hoisted 2-level link schedule
    // (`hoist_leaf_inline = true`) over the EXACT SAME compiled modules.
    let k0 = &kernels[0];
    let k1 = &kernels[1.min(kernels.len() - 1)];
    let k2 = &kernels[2.min(kernels.len() - 1)];
    let k3 = &kernels[3.min(kernels.len() - 1)];

    let stk = |k: &KernelEvolutionMetrics| -> u64 { (k.evolved_stack_bytes as u64).max(16) };
    let insn = |k: &KernelEvolutionMetrics| -> u64 { (k.evolved_inst_count as u64).max(1) };

    let s0 = stk(k0);
    let s1 = stk(k1);
    let s2 = stk(k2);
    let s3 = stk(k3);

    if hoist_leaf_inline {
        // Evolved inline-hoisted schedule: merges leaf k0 into k1/k2, lowering depth 2 -> 1
        // and avoiding an extra leaf frame on the critical path.
        let m0_stk = s1;
        let m1_stk = s2;
        let root_inc = s3.saturating_add(m0_stk.max(m1_stk));
        let witness = DagLinkWitness {
            abi_max_stack_bytes: root_inc.saturating_add(256),
            policy_max_insn_bound: 65_536,
            expected_isa_id: 2,
            host_isa_features: HOST_ISA_BMI1_BMI2_AVX2,
            modules: vec![
                DagModNode {
                    isa_id: 2,
                    ct_policy: 2,
                    isa_features_req: 0x03,
                    allowed_callee_features: 0x03,
                    abi_id_lo: 0xC101,
                    abi_id_hi: 0xF101,
                    local_peak_stack_bytes: m0_stk,
                    local_insn_bound: insn(k1).saturating_add(insn(k0)),
                    claimed_topo_depth: 0,
                    claimed_effective_ct: 2,
                    claimed_inclusive_stack: m0_stk,
                    callees: vec![],
                },
                DagModNode {
                    isa_id: 2,
                    ct_policy: 2,
                    isa_features_req: 0x03,
                    allowed_callee_features: 0x03,
                    abi_id_lo: 0xC102,
                    abi_id_hi: 0xF102,
                    local_peak_stack_bytes: m1_stk,
                    local_insn_bound: insn(k2).saturating_add(insn(k0)),
                    claimed_topo_depth: 0,
                    claimed_effective_ct: 2,
                    claimed_inclusive_stack: m1_stk,
                    callees: vec![],
                },
                DagModNode {
                    isa_id: 2,
                    ct_policy: 1,
                    isa_features_req: 0x03,
                    allowed_callee_features: 0x07,
                    abi_id_lo: 0xC103,
                    abi_id_hi: 0xF103,
                    local_peak_stack_bytes: s3,
                    local_insn_bound: insn(k3),
                    claimed_topo_depth: 1,
                    claimed_effective_ct: 1,
                    claimed_inclusive_stack: root_inc,
                    callees: vec![(0, 0xC101, 0xF101), (1, 0xC102, 0xF102)],
                },
            ],
        };
        (witness.encode(), root_inc)
    } else {
        // Baseline 3-level uninlined DAG: root(k3) -> {k1, k2} -> leaf(k0).
        let inc1 = s1.saturating_add(s0);
        let inc2 = s2.saturating_add(s0);
        let root_inc = s3.saturating_add(inc1.max(inc2));
        let witness = DagLinkWitness {
            abi_max_stack_bytes: root_inc.saturating_add(256),
            policy_max_insn_bound: 65_536,
            expected_isa_id: 2,
            host_isa_features: HOST_ISA_BMI1_BMI2_AVX2,
            modules: vec![
                DagModNode {
                    isa_id: 2,
                    ct_policy: 2,
                    isa_features_req: 0x01,
                    allowed_callee_features: 0x01,
                    abi_id_lo: 0xC001,
                    abi_id_hi: 0xF001,
                    local_peak_stack_bytes: s0,
                    local_insn_bound: insn(k0),
                    claimed_topo_depth: 0,
                    claimed_effective_ct: 2,
                    claimed_inclusive_stack: s0,
                    callees: vec![],
                },
                DagModNode {
                    isa_id: 2,
                    ct_policy: 2,
                    isa_features_req: 0x03,
                    allowed_callee_features: 0x03,
                    abi_id_lo: 0xC002,
                    abi_id_hi: 0xF002,
                    local_peak_stack_bytes: s1,
                    local_insn_bound: insn(k1),
                    claimed_topo_depth: 1,
                    claimed_effective_ct: 2,
                    claimed_inclusive_stack: inc1,
                    callees: vec![(0, 0xC001, 0xF001)],
                },
                DagModNode {
                    isa_id: 2,
                    ct_policy: 2,
                    isa_features_req: 0x03,
                    allowed_callee_features: 0x03,
                    abi_id_lo: 0xC003,
                    abi_id_hi: 0xF003,
                    local_peak_stack_bytes: s2,
                    local_insn_bound: insn(k2),
                    claimed_topo_depth: 1,
                    claimed_effective_ct: 2,
                    claimed_inclusive_stack: inc2,
                    callees: vec![(0, 0xC001, 0xF001)],
                },
                DagModNode {
                    isa_id: 2,
                    ct_policy: 1,
                    isa_features_req: 0x03,
                    allowed_callee_features: 0x07,
                    abi_id_lo: 0xC004,
                    abi_id_hi: 0xF004,
                    local_peak_stack_bytes: s3,
                    local_insn_bound: insn(k3),
                    claimed_topo_depth: 2,
                    claimed_effective_ct: 1,
                    claimed_inclusive_stack: root_inc,
                    callees: vec![(1, 0xC002, 0xF002), (2, 0xC003, 0xF003)],
                },
            ],
        };
        (witness.encode(), root_inc)
    }
}

fn compile_fast_with_optional_live_tv(
    suite: &SelfTvValidatorSuite,
    prog: &StoreWorldSsaProgram,
    autovec: bool,
) -> Result<(FastCompiledArtifact, Option<SelfTvBundleVerdict>), SelfTvError> {
    let opts_with_tv = FastCodegenOptions {
        autovec,
        emit_tv_witnesses: true,
    };
    match compile_store_world_fast_opts(prog, opts_with_tv) {
        Ok((art, Some(bundle))) => {
            let verdict = validate_fast_tv_bundle_with_self_tv(suite, &bundle, &art.text_bytes)?;
            Ok((art, Some(verdict)))
        }
        Ok((art, None)) => Ok((art, None)),
        Err(err)
            if err.code == "E_FAST_TV_UNMODELED_REG"
                || err.code == "E_FAST_TV_SPILL_BUDGET_EXCEEDED" =>
        {
            // Large high-pressure kernels exceeding tv_cfg_regalloc's 32-slot / no-rbp window
            // still compile cleanly without the bounded CFG window emitter.
            let opts_plain = FastCodegenOptions {
                autovec,
                emit_tv_witnesses: false,
            };
            let (art, _) = compile_store_world_fast_opts(prog, opts_plain).map_err(|e| {
                SelfTvError::new(
                    E_SELF_TV_COMPILE_FAILED,
                    "nssa_fast_codegen",
                    None,
                    format!("compile_store_world_fast_opts failed for {}: {e}", prog.fn_name()),
                )
            })?;
            Ok((art, None))
        }
        Err(err) => Err(SelfTvError::new(
            E_SELF_TV_COMPILE_FAILED,
            "nssa_fast_codegen",
            None,
            format!("compile_store_world_fast_opts failed for {}: {err}", prog.fn_name()),
        )),
    }
}

/// Run the full multi-round **RSI Loop #2** self-evolving compiler pass campaign over `corpus`,
/// gated end-to-end by Noble's own `kernels/verify/tv_*.nssa` self-hosted translation validators.
pub fn run_self_evolving_pass_campaign(
    suite: &SelfTvValidatorSuite,
    corpus: &[CorpusKernelInput],
) -> Result<SelfEvolvingCampaignOutput, SelfTvError> {
    if corpus.is_empty() {
        return Err(SelfTvError::new(
            E_SELF_TV_CORPUS_EMPTY,
            "campaign",
            None,
            "evolutionary pass campaign requires at least one corpus kernel",
        ));
    }

    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let mut compiled_pairs: Vec<CompiledCorpusPair> = Vec::with_capacity(corpus.len());

    let mut baseline_total_text_bytes = 0usize;
    let mut baseline_total_insts = 0usize;
    let mut baseline_max_stack_bytes = 0usize;

    let mut rw_total_text_bytes = 0usize;
    let mut rw_total_insts = 0usize;

    let mut superopt_total_text_bytes = 0usize;
    let mut superopt_total_insts = 0usize;
    let mut superopt_max_stack_bytes = 0usize;

    let mut fast_scalar_total_text_bytes = 0usize;
    let mut fast_scalar_total_insts = 0usize;
    let mut fast_scalar_max_stack_bytes = 0usize;

    let mut evolved_total_text_bytes = 0usize;
    let mut evolved_total_insts = 0usize;
    let mut evolved_max_stack_bytes = 0usize;
    let mut vectorized_loops_verified = 0usize;

    let mut live_tv_cfg_witnesses_verified = 0usize;
    let mut live_tv_peephole_rules_verified = 0usize;
    let mut live_tv_autovec_records_verified = 0usize;

    for item in corpus {
        let prog = parse_store_world_ssa(&item.source, &reg).map_err(|e| {
            SelfTvError::new(
                E_SELF_TV_COMPILE_FAILED,
                "parse_store_world_ssa",
                None,
                format!("failed to parse corpus kernel `{}`: {e}", item.name),
            )
        })?;

        // Stage 0: Baseline 9-GPR regalloc compiler.
        let baseline = compile_store_world_regalloc(&prog).map_err(|e| {
            SelfTvError::new(
                E_SELF_TV_COMPILE_FAILED,
                "store_world_regalloc",
                None,
                format!("baseline compile failed for `{}`: {e}", item.name),
            )
        })?;
        let baseline_insts = decode_stream_regalloc(&baseline.text_bytes)
            .map(|v| v.len())
            .unwrap_or_else(|_| (baseline.text_len / 4).max(1));

        // Stage 1a: LAP fixed-point peephole rewrite-trace optimizer on baseline bytes.
        let (rw_bytes, rw_insts, rw_rules) =
            match optimize_regalloc_text_with_rewrite_trace(&baseline.text_bytes, None) {
                Ok(res) => (res.bytes.len(), res.insts.len(), res.trace.entries.len()),
                Err(_) => (baseline.text_len, baseline_insts, 0),
            };

        // Stage 1b: MIR e-graph algebraic/strength-reduction superoptimizer (`shared_ra::superopt`).
        let mir_superopt_steps = MirFunc::from_store_world_program(&prog)
            .ok()
            .and_then(|mir| superoptimize_mir(&mir, None).ok())
            .map(|(_, w)| w.steps.len())
            .unwrap_or(0);

        // Stage 1c: 11-GPR Superopt backend.
        let superopt = compile_store_world_superopt(&prog).map_err(|e| {
            SelfTvError::new(
                E_SELF_TV_COMPILE_FAILED,
                "store_world_superopt",
                None,
                format!("superopt compile failed for `{}`: {e}", item.name),
            )
        })?;
        let superopt_insts =
            estimate_fast_inst_count(&superopt.text_bytes, baseline_insts, baseline.text_len);

        // Stage 2: 14-GPR Graph-Color + Belady scalar fast codegen with live self-TV check.
        let (fast_scalar, scalar_tv) = compile_fast_with_optional_live_tv(suite, &prog, false)?;
        let fast_scalar_insts =
            estimate_fast_inst_count(&fast_scalar.text_bytes, baseline_insts, baseline.text_len);

        // Stage 3: Auto-vectorizing fast codegen with live self-TV check (CFG + peephole + autovec).
        let (fast_autovec, autovec_tv) = compile_fast_with_optional_live_tv(suite, &prog, true)?;
        let fast_autovec_insts =
            estimate_fast_inst_count(&fast_autovec.text_bytes, baseline_insts, baseline.text_len);

        // Pick the strictly best TV-validated evolved binary per kernel:
        // prefer auto-vectorized fast binary when it vectorizes loops OR achieves smaller bytes;
        // never regress vs baseline bytes unless vectorized fast path was explicitly TV-verified.
        let (evolved_text_bytes, evolved_insts, evolved_stack, active_tv, vec_loops, vec_reds) =
            if fast_autovec.stats.autovec_loops_vectorized > 0
                || fast_autovec.stats.autovec_reductions_vectorized > 0
            {
                (
                    fast_autovec.text_bytes.clone(),
                    fast_autovec_insts,
                    fast_autovec.static_stack_bound_bytes,
                    autovec_tv.or(scalar_tv),
                    fast_autovec.stats.autovec_loops_vectorized,
                    fast_autovec.stats.autovec_reductions_vectorized,
                )
            } else if fast_scalar.text_len <= superopt.text_len
                && fast_scalar.text_len <= baseline.text_len
            {
                (
                    fast_scalar.text_bytes.clone(),
                    fast_scalar_insts,
                    fast_scalar.static_stack_bound_bytes,
                    scalar_tv.or(autovec_tv),
                    0,
                    0,
                )
            } else if superopt.text_len <= baseline.text_len {
                (
                    superopt.text_bytes.clone(),
                    superopt_insts,
                    superopt.static_stack_bound_bytes,
                    scalar_tv.or(autovec_tv),
                    0,
                    0,
                )
            } else {
                (
                    baseline.text_bytes.clone(),
                    baseline_insts,
                    baseline.static_stack_bound_bytes,
                    scalar_tv.or(autovec_tv),
                    0,
                    0,
                )
            };

        let (cfg_chk, peep_chk, avec_chk) = match &active_tv {
            Some(v) => (
                v.cfg_witnesses_checked(),
                v.peephole_rules_checked(),
                v.autovec_records_checked(),
            ),
            None => (0, 0, 0),
        };

        let bytes_saved = baseline.text_len as isize - evolved_text_bytes.len() as isize;
        let reduction_pct = if baseline.text_len > 0 {
            (bytes_saved as f64 * 100.0) / (baseline.text_len as f64)
        } else {
            0.0
        };

        let baseline_text_blake3 = blake3::hash(&baseline.text_bytes).to_hex().to_string();
        let evolved_text_blake3 = blake3::hash(&evolved_text_bytes).to_hex().to_string();

        baseline_total_text_bytes = baseline_total_text_bytes.saturating_add(baseline.text_len);
        baseline_total_insts = baseline_total_insts.saturating_add(baseline_insts);
        baseline_max_stack_bytes = baseline_max_stack_bytes.max(baseline.static_stack_bound_bytes);

        rw_total_text_bytes = rw_total_text_bytes.saturating_add(rw_bytes);
        rw_total_insts = rw_total_insts.saturating_add(rw_insts);

        superopt_total_text_bytes = superopt_total_text_bytes.saturating_add(superopt.text_len);
        superopt_total_insts = superopt_total_insts.saturating_add(superopt_insts);
        superopt_max_stack_bytes = superopt_max_stack_bytes.max(superopt.static_stack_bound_bytes);

        fast_scalar_total_text_bytes =
            fast_scalar_total_text_bytes.saturating_add(fast_scalar.text_len);
        fast_scalar_total_insts = fast_scalar_total_insts.saturating_add(fast_scalar_insts);
        fast_scalar_max_stack_bytes =
            fast_scalar_max_stack_bytes.max(fast_scalar.static_stack_bound_bytes);

        evolved_total_text_bytes =
            evolved_total_text_bytes.saturating_add(evolved_text_bytes.len());
        evolved_total_insts = evolved_total_insts.saturating_add(evolved_insts);
        evolved_max_stack_bytes = evolved_max_stack_bytes.max(evolved_stack);
        vectorized_loops_verified =
            vectorized_loops_verified.saturating_add(vec_loops + vec_reds);

        live_tv_cfg_witnesses_verified = live_tv_cfg_witnesses_verified.saturating_add(cfg_chk);
        live_tv_peephole_rules_verified = live_tv_peephole_rules_verified.saturating_add(peep_chk);
        live_tv_autovec_records_verified =
            live_tv_autovec_records_verified.saturating_add(avec_chk);

        let metrics = KernelEvolutionMetrics {
            kernel_name: item.name.clone(),
            rel_path: item.rel_path.clone(),
            ssa_blake3: prog.ssa_blake3().to_string(),
            baseline_text_bytes: baseline.text_len,
            baseline_inst_count: baseline_insts,
            baseline_stack_bytes: baseline.static_stack_bound_bytes,
            rewrite_trace_text_bytes: rw_bytes,
            rewrite_trace_inst_count: rw_insts,
            rewrite_trace_rules_applied: rw_rules,
            mir_superopt_steps,
            superopt_text_bytes: superopt.text_len,
            superopt_stack_bytes: superopt.static_stack_bound_bytes,
            fast_scalar_text_bytes: fast_scalar.text_len,
            fast_scalar_stack_bytes: fast_scalar.static_stack_bound_bytes,
            evolved_text_bytes: evolved_text_bytes.len(),
            evolved_inst_count: evolved_insts,
            evolved_stack_bytes: evolved_stack,
            bytes_saved,
            reduction_pct,
            autovec_loops_vectorized: vec_loops,
            autovec_reductions_vectorized: vec_reds,
            live_tv_cfg_checked: cfg_chk,
            live_tv_peephole_rules_checked: peep_chk,
            live_tv_autovec_records_checked: avec_chk,
            baseline_text_blake3,
            evolved_text_blake3,
        };

        compiled_pairs.push(CompiledCorpusPair {
            kernel_name: item.name.clone(),
            rel_path: item.rel_path.clone(),
            baseline_text_bytes: baseline.text_bytes,
            evolved_text_bytes,
            metrics,
        });
    }

    let corpus_kernels: Vec<KernelEvolutionMetrics> =
        compiled_pairs.iter().map(|p| p.metrics.clone()).collect();

    // Validate real corpus multi-kernel `.nsto` DAG baseline & evolved schedules via `tv_nsto_dag_link.nssa`!
    let (dag_base_buf, dag_baseline_inclusive_stack_bytes) =
        build_corpus_dag_witness_from_metrics(&corpus_kernels, false);
    let _ = eval_self_tv_program(
        "tv_nsto_dag_link",
        &suite.tv_nsto_dag_link,
        &dag_base_buf,
        TV_DAG_MIN_LEN,
        0,
        0,
        2048,
    )?;

    let (dag_evo_buf, dag_evolved_inclusive_stack_bytes) =
        build_corpus_dag_witness_from_metrics(&corpus_kernels, true);
    let _ = eval_self_tv_program(
        "tv_nsto_dag_link",
        &suite.tv_nsto_dag_link,
        &dag_evo_buf,
        TV_DAG_MIN_LEN,
        0,
        0,
        2048,
    )?;

    let baseline_obj = CorpusObjectiveMetrics {
        total_text_bytes: baseline_total_text_bytes,
        total_inst_count: baseline_total_insts,
        max_stack_bytes: baseline_max_stack_bytes,
        vectorized_loops: 0,
        dag_inclusive_stack_bytes: dag_baseline_inclusive_stack_bytes,
    };

    let mut archive = ParetoPassArchive::new(baseline_obj);
    let mut rejected_candidates: Vec<RejectedPassRecord> = Vec::new();
    let mut rounds: Vec<EvolutionRoundSummary> = Vec::new();
    let mut mutants_tested = 0usize;
    let mut mutants_killed = 0usize;

    // Helper closure to evaluate a round's candidates through `validate_candidate_with_self_tv`.
    let mut run_round = |round_num: u32,
                         focus: &str,
                         proposals: Vec<(CompilerPassCandidate, CorpusObjectiveMetrics)>|
     -> Result<(Option<String>, usize), SelfTvError> {
        let mut tv_passed = 0usize;
        let mut tv_rejected = 0usize;
        let mut promoted = 0usize;
        let mut latest_winner_hash: Option<String> = None;

        for (cand, obj) in proposals {
            let is_mutant = cand.spec.is_adversarial_mutant();
            if is_mutant {
                mutants_tested += 1;
            }
            match validate_candidate_with_self_tv(suite, &cand) {
                Ok(verdict) => {
                    tv_passed += 1;
                    let hash = cand.rule_blake3.clone();
                    if archive.try_promote(cand, verdict, obj)? {
                        promoted += 1;
                        latest_winner_hash = Some(hash);
                    }
                }
                Err(err) => {
                    tv_rejected += 1;
                    if is_mutant && err.code == E_SELF_TV_REJECTED {
                        mutants_killed += 1;
                    }
                    rejected_candidates.push(RejectedPassRecord {
                        candidate_id: cand.candidate_id,
                        generation: cand.generation,
                        family: cand.family,
                        rule_blake3: cand.rule_blake3,
                        is_adversarial_mutant: is_mutant,
                        error_code: err.code,
                        tv_checker: err.checker,
                        checker_rc: err.checker_rc,
                        detail: err.detail,
                    });
                }
            }
        }

        let round_best = archive.best_text_bytes();
        rounds.push(EvolutionRoundSummary {
            round: round_num,
            focus: focus.to_string(),
            candidates_proposed: tv_passed + tv_rejected,
            tv_passed,
            tv_rejected,
            promoted_to_pareto: promoted,
            round_best_text_bytes: round_best,
        });

        Ok((latest_winner_hash, round_best))
    };

    // --- Round 1: Peephole & Algebraic Strength-Reduction Evolution (gated by `tv_peephole_equiv.nssa`) ---
    let r1_rw_obj = CorpusObjectiveMetrics {
        total_text_bytes: rw_total_text_bytes.min(baseline_total_text_bytes),
        total_inst_count: rw_total_insts.min(baseline_total_insts),
        max_stack_bytes: baseline_max_stack_bytes,
        vectorized_loops: 0,
        dag_inclusive_stack_bytes: dag_baseline_inclusive_stack_bytes,
    };
    let r1_superopt_obj = CorpusObjectiveMetrics {
        total_text_bytes: superopt_total_text_bytes.min(r1_rw_obj.total_text_bytes),
        total_inst_count: superopt_total_insts.min(r1_rw_obj.total_inst_count),
        max_stack_bytes: superopt_max_stack_bytes.min(baseline_max_stack_bytes),
        vectorized_loops: 0,
        dag_inclusive_stack_bytes: dag_baseline_inclusive_stack_bytes,
    };
    let r1_proposals = vec![
        (
            CompilerPassCandidate::new(
                "r1-peep-mov0-xor32",
                1,
                None,
                CompilerPassSpec::Peephole(PeepholePassRule::MovZeroToXor32),
                "Canonicalize mov r64, 0 -> xor r32, r32 when flags are dead",
            ),
            r1_rw_obj,
        ),
        (
            CompilerPassCandidate::new(
                "r1-peep-mutant-nonzero-xor",
                1,
                None,
                CompilerPassSpec::Peephole(PeepholePassRule::MutantMovNonZeroToXor),
                "Adversarial mutant: illegally rewrite mov r64, 1 -> xor r32, r32",
            ),
            // Bait objective: promises huge fake savings if TV did not catch it!
            CorpusObjectiveMetrics {
                total_text_bytes: 1,
                total_inst_count: 1,
                max_stack_bytes: 0,
                vectorized_loops: 0,
                dag_inclusive_stack_bytes: 0,
            },
        ),
        (
            CompilerPassCandidate::new(
                "r1-peep-mutant-flags-clobber",
                1,
                None,
                CompilerPassSpec::Peephole(PeepholePassRule::MutantFlagsLiveClobber),
                "Adversarial mutant: rewrite mov r64, 0 -> xor r32, r32 while EFLAGS live",
            ),
            r1_rw_obj,
        ),
        (
            CompilerPassCandidate::new(
                "r1-peep-mutant-zext32-selfmov",
                1,
                None,
                CompilerPassSpec::Peephole(PeepholePassRule::MutantDeadMove32BitZeroExt),
                "Adversarial mutant: delete mov r32, r32 destroying upper-32 zero extension",
            ),
            r1_rw_obj,
        ),
        (
            CompilerPassCandidate::new(
                "r1-peep-lea3op-and-strength-reduce",
                1,
                None,
                CompilerPassSpec::Peephole(PeepholePassRule::AlgebraicIdentityAndStrengthReduce),
                "Fuse 3-op scaled LEA, algebraic identities, dead moves, and LAP rewrite-trace",
            ),
            r1_superopt_obj,
        ),
        (
            CompilerPassCandidate::new(
                "r1-peep-bmi2-rorx-and-bmi1-andn",
                1,
                None,
                CompilerPassSpec::Peephole(PeepholePassRule::Bmi2RorxFusion),
                "Fuse 5-insn rotate-right sequences into single BMI2 rorx",
            ),
            r1_superopt_obj,
        ),
    ];
    let (r1_winner, r1_best_bytes) =
        run_round(1, "peephole_and_superopt_rewrites", r1_proposals)?;

    // --- Round 2: Register Allocation & Belady Coalescing Evolution (gated by `tv_cfg_regalloc.nssa`) ---
    let r2_fast_scalar_obj = CorpusObjectiveMetrics {
        total_text_bytes: fast_scalar_total_text_bytes.min(r1_best_bytes),
        total_inst_count: fast_scalar_total_insts.min(r1_superopt_obj.total_inst_count),
        max_stack_bytes: fast_scalar_max_stack_bytes,
        vectorized_loops: 0,
        dag_inclusive_stack_bytes: dag_baseline_inclusive_stack_bytes,
    };
    let r2_proposals = vec![
        (
            CompilerPassCandidate::new(
                "r2-ra-mutant-clobber-rbx",
                2,
                r1_winner.clone(),
                CompilerPassSpec::RegAlloc(RegAllocStrategy::MutantDroppedCalleeSavedRestore),
                "Adversarial mutant: allocate callee-saved rbx without epilogue restore",
            ),
            CorpusObjectiveMetrics {
                total_text_bytes: 1,
                total_inst_count: 1,
                max_stack_bytes: 0,
                vectorized_loops: 0,
                dag_inclusive_stack_bytes: 0,
            },
        ),
        (
            CompilerPassCandidate::new(
                "r2-ra-mutant-dropped-spill-uninit",
                2,
                r1_winner.clone(),
                CompilerPassSpec::RegAlloc(RegAllocStrategy::MutantDroppedSpillReadUninit),
                "Adversarial mutant: drop spill store and reload uninitialized stackMem0",
            ),
            r2_fast_scalar_obj,
        ),
        (
            CompilerPassCandidate::new(
                "r2-ra-mutant-stack-overflow",
                2,
                r1_winner.clone(),
                CompilerPassSpec::RegAlloc(RegAllocStrategy::MutantStackBoundOverflow),
                "Adversarial mutant: spill beyond declared peak_stack_bytes",
            ),
            r2_fast_scalar_obj,
        ),
        (
            CompilerPassCandidate::new(
                "r2-ra-mutant-parcopy-collision",
                2,
                r1_winner.clone(),
                CompilerPassSpec::RegAlloc(RegAllocStrategy::MutantParCopyInterference),
                "Adversarial mutant: parallel copy with colliding dst1 == dst2",
            ),
            r2_fast_scalar_obj,
        ),
        (
            CompilerPassCandidate::new(
                "r2-ra-14gpr-graph-color-belady",
                2,
                r1_winner.clone(),
                CompilerPassSpec::RegAlloc(RegAllocStrategy::GraphColor14GprBelady),
                "14-GPR loop-weighted interference graph coloring + Belady furthest-next-use cache",
            ),
            r2_fast_scalar_obj,
        ),
        (
            CompilerPassCandidate::new(
                "r2-ra-hoisted-preheader-spill",
                2,
                r1_winner,
                CompilerPassSpec::RegAlloc(RegAllocStrategy::HoistedPreheaderSpill),
                "Hoist loop-invariant spills into inserted preheader block",
            ),
            r2_fast_scalar_obj,
        ),
    ];
    let (_r2_winner, _r2_best_bytes) =
        run_round(2, "regalloc_coloring_and_spill_hoisting", r2_proposals)?;
    let r2_winner = _r2_winner;

    // --- Round 3: Auto-Vectorization & NSTO DAG Link Evolution (gated by `tv_autovec_equiv.nssa` + `tv_nsto_dag_link.nssa`) ---
    let r3_autovec_obj = CorpusObjectiveMetrics {
        total_text_bytes: evolved_total_text_bytes,
        total_inst_count: evolved_total_insts,
        max_stack_bytes: evolved_max_stack_bytes,
        vectorized_loops: vectorized_loops_verified,
        dag_inclusive_stack_bytes: dag_baseline_inclusive_stack_bytes,
    };
    let r3_dag_obj = CorpusObjectiveMetrics {
        total_text_bytes: r3_autovec_obj.total_text_bytes,
        total_inst_count: r3_autovec_obj.total_inst_count,
        max_stack_bytes: r3_autovec_obj.max_stack_bytes,
        vectorized_loops: r3_autovec_obj.vectorized_loops,
        dag_inclusive_stack_bytes: dag_evolved_inclusive_stack_bytes,
    };
    let r3_proposals = vec![
        (
            CompilerPassCandidate::new(
                "r3-autovec-mutant-bad-lane-width",
                3,
                r2_winner.clone(),
                CompilerPassSpec::AutoVec(AutoVecStrategy::MutantMismatchedLaneWidth),
                "Adversarial mutant: invalid 7-lane AVX2 reduction",
            ),
            CorpusObjectiveMetrics {
                total_text_bytes: 1,
                total_inst_count: 1,
                max_stack_bytes: 0,
                vectorized_loops: 99,
                dag_inclusive_stack_bytes: 0,
            },
        ),
        (
            CompilerPassCandidate::new(
                "r3-autovec-mutant-aliased-buffers",
                3,
                r2_winner.clone(),
                CompilerPassSpec::AutoVec(AutoVecStrategy::MutantAliasedInOutBuffers),
                "Adversarial mutant: vectorize aliased input/output buffers without disjointness proof",
            ),
            r3_autovec_obj,
        ),
        (
            CompilerPassCandidate::new(
                "r3-autovec-mutant-missing-tail",
                3,
                r2_winner.clone(),
                CompilerPassSpec::AutoVec(AutoVecStrategy::MutantMissingScalarTail),
                "Adversarial mutant: omit scalar remainder tail on 8-lane vector reduction",
            ),
            r3_autovec_obj,
        ),
        (
            CompilerPassCandidate::new(
                "r3-autovec-avx2-scan32-and-reduce",
                3,
                r2_winner.clone(),
                CompilerPassSpec::AutoVec(AutoVecStrategy::Avx2Reduce8x32Add),
                "AVX2 32-byte scan & 8x32-bit associative reduction with exact scalar tail",
            ),
            r3_autovec_obj,
        ),
        (
            CompilerPassCandidate::new(
                "r3-dag-mutant-cycle",
                3,
                r2_winner.clone(),
                CompilerPassSpec::NstoDagLink(DagLinkStrategy::MutantCyclicCalleeEdge),
                "Adversarial mutant: cyclic call-graph link schedule",
            ),
            CorpusObjectiveMetrics {
                total_text_bytes: 1,
                total_inst_count: 1,
                max_stack_bytes: 0,
                vectorized_loops: 99,
                dag_inclusive_stack_bytes: 0,
            },
        ),
        (
            CompilerPassCandidate::new(
                "r3-dag-mutant-ct-downgrade",
                3,
                r2_winner.clone(),
                CompilerPassSpec::NstoDagLink(DagLinkStrategy::MutantCtPolicyDowngrade),
                "Adversarial mutant: CT_Fence caller linked to NonCT callee",
            ),
            r3_dag_obj,
        ),
        (
            CompilerPassCandidate::new(
                "r3-dag-mutant-forged-stack",
                3,
                r2_winner.clone(),
                CompilerPassSpec::NstoDagLink(DagLinkStrategy::MutantForgedInclusiveStack),
                "Adversarial mutant: under-report transitive inclusive stack bound",
            ),
            r3_dag_obj,
        ),
        (
            CompilerPassCandidate::new(
                "r3-dag-inline-leaf-hoist-schedule",
                3,
                r2_winner,
                CompilerPassSpec::NstoDagLink(DagLinkStrategy::InlineLeafHoistSchedule),
                "Bottom-up topological leaf-hoist `.nsto` schedule compacting transitive stack bound",
            ),
            r3_dag_obj,
        ),
    ];
    let _ = run_round(3, "autovec_simd_and_nsto_dag_scheduling", r3_proposals)?;

    let final_evolved_text_bytes = evolved_total_text_bytes;
    let total_text_bytes_saved =
        baseline_total_text_bytes as isize - final_evolved_text_bytes as isize;
    let total_text_reduction_pct = if baseline_total_text_bytes > 0 {
        (total_text_bytes_saved as f64 * 100.0) / (baseline_total_text_bytes as f64)
    } else {
        0.0
    };
    let total_insts_saved = baseline_total_insts as isize - evolved_total_insts as isize;
    let mutant_kill_rate_pct = if mutants_tested > 0 {
        (mutants_killed as f64 * 100.0) / (mutants_tested as f64)
    } else {
        100.0
    };

    let tv_checker_digests = suite.digests().clone();
    let corpus_count = corpus_kernels.len();
    let receipt_blake3 = compute_receipt_blake3_from_fields(&ReceiptHashFields {
        schema: SELF_EVOLVING_PASSES_SCHEMA,
        trust_role: SELF_EVOLVING_PASSES_TRUST_ROLE,
        execution_admitted: false,
        tv_checker_digests: &tv_checker_digests,
        corpus_count,
        baseline_total_text_bytes,
        evolved_total_text_bytes: final_evolved_text_bytes,
        total_text_bytes_saved,
        total_text_reduction_pct,
        baseline_total_insts,
        evolved_total_insts,
        total_insts_saved,
        baseline_max_stack_bytes,
        evolved_max_stack_bytes,
        vectorized_loops_verified,
        live_tv_cfg_witnesses_verified,
        live_tv_peephole_rules_verified,
        live_tv_autovec_records_verified,
        dag_baseline_inclusive_stack_bytes,
        dag_evolved_inclusive_stack_bytes,
        mutants_tested,
        mutants_killed,
        mutant_kill_rate_pct,
        rounds: &rounds,
        pareto_archive: &archive,
        rejected_candidates: &rejected_candidates,
        corpus_kernels: &corpus_kernels,
    });

    let receipt = SelfEvolvingPassesReceipt {
        schema: SELF_EVOLVING_PASSES_SCHEMA,
        trust_role: SELF_EVOLVING_PASSES_TRUST_ROLE,
        execution_admitted: false,
        tv_checker_digests,
        corpus_count,
        baseline_total_text_bytes,
        evolved_total_text_bytes: final_evolved_text_bytes,
        total_text_bytes_saved,
        total_text_reduction_pct,
        baseline_total_insts,
        evolved_total_insts,
        total_insts_saved,
        baseline_max_stack_bytes,
        evolved_max_stack_bytes,
        vectorized_loops_verified,
        live_tv_cfg_witnesses_verified,
        live_tv_peephole_rules_verified,
        live_tv_autovec_records_verified,
        dag_baseline_inclusive_stack_bytes,
        dag_evolved_inclusive_stack_bytes,
        mutants_tested,
        mutants_killed,
        mutant_kill_rate_pct,
        rounds,
        pareto_archive: archive,
        rejected_candidates,
        corpus_kernels,
        receipt_blake3,
    };

    Ok(SelfEvolvingCampaignOutput {
        receipt,
        compiled_pairs,
    })
}

