#![forbid(unsafe_code)]
//! Proof-Carrying Fixed-Point Rewrite-Trace Optimizer & Constant-Time Structural Verifier
//! over Typed LAP x86-64 (`RegAllocInst`) and AArch64 (`A64Inst`) Streams.
//!
//! **Strict Structural & TCB Invariants:**
//! - **UNTRUSTED** optimization pass: NEVER emits Lean source, proof tactics, or
//!   `independent_kernel_verified: true`.
//! - Strictly `#![forbid(unsafe_code)]`, ZERO `#[allow(...)]` attributes, ZERO `Raw(...)`
//!   constructors, ZERO `..` struct wildcards in digest/gate logic.
//! - Every rewrite rule corresponds 1-to-1 to a theorem proved in
//!   `verification/gpu-lower/proofs/NobleRewriteTraceSem.lean` (IDs `1..=5`) or
//!   `verification/gpu-lower/proofs/NobleRewriteTraceExt.lean` (IDs `101..=124`).
//! - Runs a bounded fixed-point saturation loop with explicit step budget, preserves
//!   branch targets across length-changing rewrites, enforces `step_bound_non_increasing`
//!   and `byte_len_after <= byte_len_before`, verifies bidirectional LAP decode round-trip
//!   on every optimized stream, and provides an independent constant-time taint verifier
//!   (`verify_ct_no_secret_branch_or_addr`).

use std::fmt;

use crate::aarch64_typed::{
    decode_stream as decode_a64_stream, encode as encode_a64_inst,
    encode_stream as encode_a64_stream, A64EncodeError, A64Inst, A64Reg,
};
use crate::isa_spec::{
    a64_inst_spec, x86_inst_spec, A64Reg31Kind, ControlFlowKind, CtHazardKind, X86InstSpec,
};
use crate::x86_typed::{
    decode_stream_regalloc, encode_stream as encode_x86_stream, AluOp, Gpr, RegAllocInst, ShiftOp,
    X86EncodeError,
};

/// Default bounded saturation budget (total rewrite applications).
pub const DEFAULT_REWRITE_STEP_BUDGET: usize = 4096;

/// Target ISA tag recorded in [`RewriteTraceLog`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RewriteIsa {
    X86_64,
    Aarch64,
}

impl RewriteIsa {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::X86_64 => "x86_64",
            Self::Aarch64 => "aarch64",
        }
    }
}

/// Closed enumeration of certified algebraic, bitwise, shift, and canonical-idiom rewrite rules.
///
/// Every variant carries its exact Lean proof rule ID from `NobleRewriteTraceSem` (1–5) or
/// `NobleRewriteTraceExt` (101–124).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ProvedRewriteRuleId {
    // --- x86-64 rules ---
    X86CompactShiftOne,
    X86DeadSelfMovElim,
    X86DoubleBswap64Cancel,
    X86AddZeroElim,
    X86SubZeroElim,
    X86OrZeroElim,
    X86XorZeroElim,
    X86ShlZeroElim,
    X86ShrZeroElim,
    X86XorSelfZero,
    X86SubSelfZero,
    X86AndSelfElim,
    X86OrSelfElim,
    X86AndZeroElim,
    X86MovImmZeroCanon,
    X86ShlFuse,
    X86ShrFuse,
    X86AddImmFuse,
    X86XorImmFuse,
    // --- AArch64 rules ---
    A64NopElim,
    A64DeadSelfMovElim,
    A64AddZeroElim,
    A64SubZeroElim,
    A64LsrZeroElim,
    A64XorSelfZero,
    A64SubSelfZero,
    A64AndSelfElim,
    A64OrSelfElim,
    A64LslFuse,
    A64LsrFuse,
    A64AddImmFuse,
    A64SubImmFuse,
    A64RedundantMaskElim,
    A64AddXzrSelfElim,
    A64EorXzrSelfElim,
}

impl ProvedRewriteRuleId {
    /// Exact rule ID in `NobleRewriteTraceSem.lean` (`1..=5`) or `NobleRewriteTraceExt.lean` (`101..=124`).
    pub const fn lean_rule_id(self) -> u16 {
        match self {
            Self::X86CompactShiftOne => 1,
            Self::X86DeadSelfMovElim | Self::A64DeadSelfMovElim => 2,
            Self::X86DoubleBswap64Cancel => 3,
            Self::A64NopElim => 101,
            Self::X86AddZeroElim | Self::A64AddZeroElim | Self::A64AddXzrSelfElim => 102,
            Self::X86SubZeroElim | Self::A64SubZeroElim => 103,
            Self::X86OrZeroElim => 104,
            Self::X86XorZeroElim | Self::A64EorXzrSelfElim => 105,
            Self::X86ShlZeroElim => 106,
            Self::X86ShrZeroElim | Self::A64LsrZeroElim => 107,
            Self::X86XorSelfZero | Self::A64XorSelfZero => 108,
            Self::X86SubSelfZero | Self::A64SubSelfZero => 109,
            Self::X86AndSelfElim | Self::A64AndSelfElim | Self::A64RedundantMaskElim => 110,
            Self::X86OrSelfElim | Self::A64OrSelfElim => 111,
            Self::X86AndZeroElim => 112,
            Self::X86MovImmZeroCanon => 113,
            Self::X86ShlFuse | Self::A64LslFuse => 114,
            Self::X86ShrFuse | Self::A64LsrFuse => 115,
            Self::X86AddImmFuse | Self::A64AddImmFuse | Self::A64SubImmFuse => 118,
            Self::X86XorImmFuse => 119,
        }
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::X86CompactShiftOne => "x86_compact_shift_one",
            Self::X86DeadSelfMovElim => "x86_dead_self_mov_elim",
            Self::X86DoubleBswap64Cancel => "x86_double_bswap64_cancel",
            Self::X86AddZeroElim => "x86_add_zero_elim",
            Self::X86SubZeroElim => "x86_sub_zero_elim",
            Self::X86OrZeroElim => "x86_or_zero_elim",
            Self::X86XorZeroElim => "x86_xor_zero_elim",
            Self::X86ShlZeroElim => "x86_shl_zero_elim",
            Self::X86ShrZeroElim => "x86_shr_zero_elim",
            Self::X86XorSelfZero => "x86_xor_self_zero",
            Self::X86SubSelfZero => "x86_sub_self_zero",
            Self::X86AndSelfElim => "x86_and_self_elim",
            Self::X86OrSelfElim => "x86_or_self_elim",
            Self::X86AndZeroElim => "x86_and_zero_elim",
            Self::X86MovImmZeroCanon => "x86_mov_imm_zero_canon",
            Self::X86ShlFuse => "x86_shl_fuse",
            Self::X86ShrFuse => "x86_shr_fuse",
            Self::X86AddImmFuse => "x86_add_imm_fuse",
            Self::X86XorImmFuse => "x86_xor_imm_fuse",
            Self::A64NopElim => "a64_nop_elim",
            Self::A64DeadSelfMovElim => "a64_dead_self_mov_elim",
            Self::A64AddZeroElim => "a64_add_zero_elim",
            Self::A64SubZeroElim => "a64_sub_zero_elim",
            Self::A64LsrZeroElim => "a64_lsr_zero_elim",
            Self::A64XorSelfZero => "a64_xor_self_zero",
            Self::A64SubSelfZero => "a64_sub_self_zero",
            Self::A64AndSelfElim => "a64_and_self_elim",
            Self::A64OrSelfElim => "a64_or_self_elim",
            Self::A64LslFuse => "a64_lsl_fuse",
            Self::A64LsrFuse => "a64_lsr_fuse",
            Self::A64AddImmFuse => "a64_add_imm_fuse",
            Self::A64SubImmFuse => "a64_sub_imm_fuse",
            Self::A64RedundantMaskElim => "a64_redundant_mask_elim",
            Self::A64AddXzrSelfElim => "a64_add_xzr_self_elim",
            Self::A64EorXzrSelfElim => "a64_eor_xzr_self_elim",
        }
    }
}

/// One applied rewrite step recorded in [`RewriteTraceLog`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RewriteTraceEntry {
    pub step_index: usize,
    pub rule: ProvedRewriteRuleId,
    pub lean_rule_id: u16,
    pub site_inst_offset: usize,
    pub pat_insts: usize,
    pub rep_insts: usize,
    pub bytes_before_window: usize,
    pub bytes_after_window: usize,
}

/// Complete replayable trace log emitted by the proof-carrying rewrite optimizer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RewriteTraceLog {
    pub isa: RewriteIsa,
    pub entries: Vec<RewriteTraceEntry>,
    pub rounds_executed: usize,
    pub step_budget: usize,
    pub inst_count_before: usize,
    pub inst_count_after: usize,
    pub byte_len_before: usize,
    pub byte_len_after: usize,
    pub step_bound_non_increasing: bool,
    pub byte_len_non_increasing: bool,
    pub lap_roundtrip_verified: bool,
    pub ct_verified: Option<bool>,
}

impl RewriteTraceLog {
    pub const fn bytes_saved(&self) -> usize {
        self.byte_len_before.saturating_sub(self.byte_len_after)
    }

    pub const fn insts_saved(&self) -> usize {
        self.inst_count_before.saturating_sub(self.inst_count_after)
    }
}

/// Classification of a constant-time leakage violation detected by the structural verifier.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CtViolationKind {
    SecretDependentBranch,
    SecretDependentMemAddr,
    SecretDependentIndirectBranch,
    SecretDependentDivisor,
    AnalysisNonConvergent,
}

impl CtViolationKind {
    pub const fn code(self) -> &'static str {
        match self {
            Self::SecretDependentBranch => "E_REWRITE_OPT_CT_VIOLATION",
            Self::SecretDependentMemAddr => "E_REWRITE_OPT_CT_VIOLATION",
            Self::SecretDependentIndirectBranch => "E_REWRITE_OPT_CT_VIOLATION",
            Self::SecretDependentDivisor => "E_REWRITE_OPT_CT_VIOLATION",
            Self::AnalysisNonConvergent => "E_CT_ANALYSIS_NON_CONVERGENT",
        }
    }
}

/// Fail-closed constant-time violation record.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CtViolation {
    pub pc_index: usize,
    pub kind: CtViolationKind,
    pub detail: String,
}

impl fmt::Display for CtViolation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{} at inst #{}: {:?}: {}",
            self.kind.code(),
            self.pc_index,
            self.kind,
            self.detail
        )
    }
}

impl std::error::Error for CtViolation {}

/// Fail-closed error returned by the proof-carrying rewrite optimizer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RewriteOptError {
    X86Encode(X86EncodeError),
    A64Encode(A64EncodeError),
    LapRoundtripMismatch { isa: RewriteIsa, detail: String },
    BranchRelocOverflow { isa: RewriteIsa, inst_index: usize },
    MonotonicityViolated { isa: RewriteIsa, detail: String },
    CtFailed(CtViolation),
}

impl RewriteOptError {
    pub const fn code(&self) -> &'static str {
        match self {
            Self::X86Encode(_) => "E_REWRITE_OPT_X86_ENCODE",
            Self::A64Encode(_) => "E_REWRITE_OPT_A64_ENCODE",
            Self::LapRoundtripMismatch { .. } => "E_REWRITE_OPT_LAP_ROUNDTRIP",
            Self::BranchRelocOverflow { .. } => "E_REWRITE_OPT_BRANCH_OVERFLOW",
            Self::MonotonicityViolated { .. } => "E_REWRITE_OPT_MONOTONICITY",
            Self::CtFailed(v) => v.kind.code(),
        }
    }
}

impl fmt::Display for RewriteOptError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::X86Encode(e) => write!(f, "{}: {e}", self.code()),
            Self::A64Encode(e) => write!(f, "{}: {e}", self.code()),
            Self::LapRoundtripMismatch { isa, detail } => {
                write!(
                    f,
                    "{} ({}): LAP roundtrip failed: {detail}",
                    self.code(),
                    isa.as_str()
                )
            }
            Self::BranchRelocOverflow { isa, inst_index } => {
                write!(
                    f,
                    "{} ({}): branch relocation overflow at inst #{inst_index}",
                    self.code(),
                    isa.as_str()
                )
            }
            Self::MonotonicityViolated { isa, detail } => {
                write!(f, "{} ({}): {detail}", self.code(), isa.as_str())
            }
            Self::CtFailed(v) => write!(f, "{v}"),
        }
    }
}

impl std::error::Error for RewriteOptError {}

/// Result of optimizing a typed x86-64 [`RegAllocInst`] stream.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct X86RewriteOptResult {
    pub insts: Vec<RegAllocInst>,
    pub bytes: Vec<u8>,
    pub trace: RewriteTraceLog,
}

/// Result of optimizing a typed AArch64 [`A64Inst`] stream.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct A64RewriteOptResult {
    pub insts: Vec<A64Inst>,
    pub bytes: Vec<u8>,
    pub trace: RewriteTraceLog,
}

/// Unified stream selector for [`verify_ct_no_secret_branch_or_addr`].
#[derive(Clone, Copy, Debug)]
pub enum CtStreamRef<'a> {
    X86 {
        insts: &'a [RegAllocInst],
        secret_regs: &'a [Gpr],
    },
    Aarch64 {
        insts: &'a [A64Inst],
        secret_regs: &'a [A64Reg],
    },
}

/// Independent constant-time structural verifier over either an x86-64 or AArch64 typed LAP stream.
///
/// Proves via forward taint fixpoint that NO conditional branch, indirect branch, variable-time
/// division, or memory load/store address depends on any register in `secret_regs`.
pub fn verify_ct_no_secret_branch_or_addr(stream: CtStreamRef<'_>) -> Result<(), CtViolation> {
    match stream {
        CtStreamRef::X86 { insts, secret_regs } => {
            verify_x86_ct_no_secret_branch_or_addr(insts, secret_regs)
        }
        CtStreamRef::Aarch64 { insts, secret_regs } => {
            verify_a64_ct_no_secret_branch_or_addr(insts, secret_regs)
        }
    }
}

// ============================================================================
// x86-64 Proof-Carrying Fixed-Point Rewrite Optimizer
// ============================================================================

fn x86_inst_byte_len(inst: &RegAllocInst) -> Result<usize, RewriteOptError> {
    let mut buf = Vec::with_capacity(15);
    inst.encode(&mut buf).map_err(RewriteOptError::X86Encode)?;
    Ok(buf.len())
}

fn x86_compute_byte_offsets(insts: &[RegAllocInst]) -> Result<Vec<usize>, RewriteOptError> {
    let mut offs = Vec::with_capacity(insts.len() + 1);
    let mut cur = 0usize;
    for inst in insts {
        offs.push(cur);
        cur = cur.saturating_add(x86_inst_byte_len(inst)?);
    }
    offs.push(cur);
    Ok(offs)
}

fn x86_branch_target_index(
    insts: &[RegAllocInst],
    offs: &[usize],
    idx: usize,
) -> Option<Result<usize, ()>> {
    let rel: i64 = match insts[idx] {
        RegAllocInst::JccRel32 { cc: _, rel32 } => i64::from(rel32),
        RegAllocInst::JmpRel32 { rel32 } => i64::from(rel32),
        RegAllocInst::JccRel8 { cc: _, rel8 } => i64::from(rel8),
        RegAllocInst::JmpRel8 { rel8 } => i64::from(rel8),
        RegAllocInst::CallRel32 { rel32 } => i64::from(rel32),
        _ => return None,
    };
    let next_byte = offs[idx + 1] as i64;
    let tgt_byte = next_byte.checked_add(rel)?;
    if tgt_byte < 0 {
        return Some(Err(()));
    }
    let tgt_u = tgt_byte as usize;
    match offs.binary_search(&tgt_u) {
        Ok(tgt_idx) => Some(Ok(tgt_idx)),
        Err(_) => Some(Err(())),
    }
}

fn x86_stream_has_external_reloc(insts: &[RegAllocInst], offs: &[usize]) -> bool {
    for idx in 0..insts.len() {
        if let Some(res) = x86_branch_target_index(insts, offs, idx) {
            if res.is_err() {
                return true;
            }
        }
    }
    false
}

fn x86_has_fixed_pc_anchor(insts: &[RegAllocInst], offs: &[usize]) -> bool {
    insts
        .iter()
        .any(|ins| x86_inst_spec(ins).is_pc_relative_anchor)
        || x86_stream_has_external_reloc(insts, offs)
}

fn x86_no_interior_branch_target(
    insts: &[RegAllocInst],
    offs: &[usize],
    site: usize,
    pat_len: usize,
) -> bool {
    let end = site + pat_len;
    for idx in 0..insts.len() {
        if let Some(res) = x86_branch_target_index(insts, offs, idx) {
            match res {
                Ok(tgt) => {
                    if tgt > site && tgt < end {
                        return false;
                    }
                }
                Err(()) => return false,
            }
        }
    }
    true
}

/// Conservative forward check proving ALL architectural condition-code flags read by any
/// `CondCode` (`CF`, `ZF`, `SF`, `OF`, `PF`) are unconditionally overwritten or discarded (`Ret`)
/// from `start_idx` onward.
///
/// Derived 100% from [`crate::isa_spec::x86_inst_spec`]:
/// - Any instruction with `!spec.flags_read.is_empty()` (`Jcc`, `Setcc`) fails closed (`false`).
/// - `ControlFlowKind::Return` discards flags (`true`).
/// - Any instruction with `spec.kills_all_cond_flags()` unconditionally overwrites all condition
///   flags (`true`); partial/conditional/undefined flag modifiers (`IncReg`, `ShiftImm8{0}`,
///   `ShiftImm8{>=2}`, `ShiftCl`, `ImulRR`, `Bswap16Reg`) have `kills_all_cond_flags() == false`
///   and NEVER kill flags here.
/// - Non-linear control flow (`Jmp`, `Call`) or stream exit fails closed (`false`).
fn x86_flags_dead_from(insts: &[RegAllocInst], start_idx: usize) -> bool {
    for inst in &insts[start_idx..] {
        let spec = x86_inst_spec(inst);
        if spec.reads_cond_flags() {
            return false;
        }
        if spec.control_flow == ControlFlowKind::Return || spec.kills_all_cond_flags() {
            return true;
        }
        match spec.control_flow {
            ControlFlowKind::Fallthrough | ControlFlowKind::Trap => {}
            ControlFlowKind::ConditionalBranch
            | ControlFlowKind::UnconditionalBranch
            | ControlFlowKind::Call => return false,
            ControlFlowKind::Return => return true,
        }
    }
    false
}

struct X86RewriteCandidate {
    rule: ProvedRewriteRuleId,
    pat_len: usize,
    replacement: Vec<RegAllocInst>,
    requires_flags_dead: bool,
}

fn match_x86_rule_at(insts: &[RegAllocInst], i: usize) -> Option<X86RewriteCandidate> {
    let cur = insts[i];
    let next = insts.get(i + 1).copied();

    // 2-instruction fusion / cancellation rules first (strictly shrink instruction count)
    if let Some(nxt) = next {
        match (cur, nxt) {
            (RegAllocInst::Bswap64Reg(r1), RegAllocInst::Bswap64Reg(r2)) if r1 == r2 => {
                return Some(X86RewriteCandidate {
                    rule: ProvedRewriteRuleId::X86DoubleBswap64Cancel,
                    pat_len: 2,
                    replacement: Vec::new(),
                    requires_flags_dead: false,
                });
            }
            (
                RegAllocInst::ShiftImm8 {
                    op: ShiftOp::Shl,
                    dst: d1,
                    shamt: c1,
                },
                RegAllocInst::ShiftImm8 {
                    op: ShiftOp::Shl,
                    dst: d2,
                    shamt: c2,
                },
            ) if d1 == d2 && (u16::from(c1) + u16::from(c2)) < 64 => {
                let sum = c1 + c2;
                let rep = if sum == 0 {
                    Vec::new()
                } else if sum == 1 {
                    vec![RegAllocInst::ShiftOne {
                        op: ShiftOp::Shl,
                        dst: d1,
                    }]
                } else {
                    vec![RegAllocInst::ShiftImm8 {
                        op: ShiftOp::Shl,
                        dst: d1,
                        shamt: sum,
                    }]
                };
                return Some(X86RewriteCandidate {
                    rule: ProvedRewriteRuleId::X86ShlFuse,
                    pat_len: 2,
                    replacement: rep,
                    requires_flags_dead: true,
                });
            }
            (
                RegAllocInst::ShiftImm8 {
                    op: ShiftOp::Shr,
                    dst: d1,
                    shamt: c1,
                },
                RegAllocInst::ShiftImm8 {
                    op: ShiftOp::Shr,
                    dst: d2,
                    shamt: c2,
                },
            ) if d1 == d2 && (u16::from(c1) + u16::from(c2)) < 64 => {
                let sum = c1 + c2;
                let rep = if sum == 0 {
                    Vec::new()
                } else if sum == 1 {
                    vec![RegAllocInst::ShiftOne {
                        op: ShiftOp::Shr,
                        dst: d1,
                    }]
                } else {
                    vec![RegAllocInst::ShiftImm8 {
                        op: ShiftOp::Shr,
                        dst: d1,
                        shamt: sum,
                    }]
                };
                return Some(X86RewriteCandidate {
                    rule: ProvedRewriteRuleId::X86ShrFuse,
                    pat_len: 2,
                    replacement: rep,
                    requires_flags_dead: true,
                });
            }
            (
                RegAllocInst::AluRI8 {
                    op: AluOp::Add,
                    dst: d1,
                    imm8: c1,
                },
                RegAllocInst::AluRI8 {
                    op: AluOp::Add,
                    dst: d2,
                    imm8: c2,
                },
            ) if d1 == d2 && d1 != Gpr::Rsp => {
                let sum = i32::from(c1) + i32::from(c2);
                let rep = if sum == 0 {
                    Vec::new()
                } else if let Ok(s8) = i8::try_from(sum) {
                    vec![RegAllocInst::AluRI8 {
                        op: AluOp::Add,
                        dst: d1,
                        imm8: s8,
                    }]
                } else {
                    vec![RegAllocInst::AluRI32 {
                        op: AluOp::Add,
                        dst: d1,
                        imm32: sum,
                    }]
                };
                return Some(X86RewriteCandidate {
                    rule: ProvedRewriteRuleId::X86AddImmFuse,
                    pat_len: 2,
                    replacement: rep,
                    requires_flags_dead: true,
                });
            }
            (
                RegAllocInst::AluRI32 {
                    op: AluOp::Add,
                    dst: d1,
                    imm32: c1,
                },
                RegAllocInst::AluRI32 {
                    op: AluOp::Add,
                    dst: d2,
                    imm32: c2,
                },
            ) if d1 == d2 && d1 != Gpr::Rsp => {
                if let Some(sum) = c1.checked_add(c2) {
                    let rep = if sum == 0 {
                        Vec::new()
                    } else if let Ok(s8) = i8::try_from(sum) {
                        vec![RegAllocInst::AluRI8 {
                            op: AluOp::Add,
                            dst: d1,
                            imm8: s8,
                        }]
                    } else {
                        vec![RegAllocInst::AluRI32 {
                            op: AluOp::Add,
                            dst: d1,
                            imm32: sum,
                        }]
                    };
                    return Some(X86RewriteCandidate {
                        rule: ProvedRewriteRuleId::X86AddImmFuse,
                        pat_len: 2,
                        replacement: rep,
                        requires_flags_dead: true,
                    });
                }
            }
            (
                RegAllocInst::AluRI8 {
                    op: AluOp::Bxor,
                    dst: d1,
                    imm8: c1,
                },
                RegAllocInst::AluRI8 {
                    op: AluOp::Bxor,
                    dst: d2,
                    imm8: c2,
                },
            ) if d1 == d2 => {
                let x = c1 ^ c2;
                let rep = if x == 0 {
                    Vec::new()
                } else {
                    vec![RegAllocInst::AluRI8 {
                        op: AluOp::Bxor,
                        dst: d1,
                        imm8: x,
                    }]
                };
                return Some(X86RewriteCandidate {
                    rule: ProvedRewriteRuleId::X86XorImmFuse,
                    pat_len: 2,
                    replacement: rep,
                    requires_flags_dead: true,
                });
            }
            (
                RegAllocInst::AluRI32 {
                    op: AluOp::Bxor,
                    dst: d1,
                    imm32: c1,
                },
                RegAllocInst::AluRI32 {
                    op: AluOp::Bxor,
                    dst: d2,
                    imm32: c2,
                },
            ) if d1 == d2 => {
                let x = c1 ^ c2;
                let rep = if x == 0 {
                    Vec::new()
                } else if let Ok(x8) = i8::try_from(x) {
                    vec![RegAllocInst::AluRI8 {
                        op: AluOp::Bxor,
                        dst: d1,
                        imm8: x8,
                    }]
                } else {
                    vec![RegAllocInst::AluRI32 {
                        op: AluOp::Bxor,
                        dst: d1,
                        imm32: x,
                    }]
                };
                return Some(X86RewriteCandidate {
                    rule: ProvedRewriteRuleId::X86XorImmFuse,
                    pat_len: 2,
                    replacement: rep,
                    requires_flags_dead: true,
                });
            }
            _ => {}
        }
    }

    // 1-instruction rules
    match cur {
        RegAllocInst::MovRR { dst, src } if dst == src => Some(X86RewriteCandidate {
            rule: ProvedRewriteRuleId::X86DeadSelfMovElim,
            pat_len: 1,
            replacement: Vec::new(),
            requires_flags_dead: false,
        }),
        RegAllocInst::ShiftImm8 { op, dst, shamt: 1 } => Some(X86RewriteCandidate {
            rule: ProvedRewriteRuleId::X86CompactShiftOne,
            pat_len: 1,
            replacement: vec![RegAllocInst::ShiftOne { op, dst }],
            requires_flags_dead: false,
        }),
        RegAllocInst::ShiftImm8 {
            op: ShiftOp::Shl,
            dst: _,
            shamt: 0,
        } => Some(X86RewriteCandidate {
            rule: ProvedRewriteRuleId::X86ShlZeroElim,
            pat_len: 1,
            replacement: Vec::new(),
            requires_flags_dead: true,
        }),
        RegAllocInst::ShiftImm8 {
            op: ShiftOp::Shr,
            dst: _,
            shamt: 0,
        } => Some(X86RewriteCandidate {
            rule: ProvedRewriteRuleId::X86ShrZeroElim,
            pat_len: 1,
            replacement: Vec::new(),
            requires_flags_dead: true,
        }),
        RegAllocInst::AluRI8 {
            op: AluOp::Add,
            dst: _,
            imm8: 0,
        }
        | RegAllocInst::AluRI32 {
            op: AluOp::Add,
            dst: _,
            imm32: 0,
        } => Some(X86RewriteCandidate {
            rule: ProvedRewriteRuleId::X86AddZeroElim,
            pat_len: 1,
            replacement: Vec::new(),
            requires_flags_dead: true,
        }),
        RegAllocInst::AluRI8 {
            op: AluOp::Sub,
            dst: _,
            imm8: 0,
        }
        | RegAllocInst::AluRI32 {
            op: AluOp::Sub,
            dst: _,
            imm32: 0,
        } => Some(X86RewriteCandidate {
            rule: ProvedRewriteRuleId::X86SubZeroElim,
            pat_len: 1,
            replacement: Vec::new(),
            requires_flags_dead: true,
        }),
        RegAllocInst::AluRI8 {
            op: AluOp::Bor,
            dst: _,
            imm8: 0,
        }
        | RegAllocInst::AluRI32 {
            op: AluOp::Bor,
            dst: _,
            imm32: 0,
        } => Some(X86RewriteCandidate {
            rule: ProvedRewriteRuleId::X86OrZeroElim,
            pat_len: 1,
            replacement: Vec::new(),
            requires_flags_dead: true,
        }),
        RegAllocInst::AluRI8 {
            op: AluOp::Bxor,
            dst: _,
            imm8: 0,
        }
        | RegAllocInst::AluRI32 {
            op: AluOp::Bxor,
            dst: _,
            imm32: 0,
        } => Some(X86RewriteCandidate {
            rule: ProvedRewriteRuleId::X86XorZeroElim,
            pat_len: 1,
            replacement: Vec::new(),
            requires_flags_dead: true,
        }),
        RegAllocInst::AluRI8 {
            op: AluOp::Band,
            dst,
            imm8: 0,
        }
        | RegAllocInst::AluRI32 {
            op: AluOp::Band,
            dst,
            imm32: 0,
        } => Some(X86RewriteCandidate {
            rule: ProvedRewriteRuleId::X86AndZeroElim,
            pat_len: 1,
            replacement: vec![RegAllocInst::XorSelf32 { dst }],
            requires_flags_dead: true,
        }),
        RegAllocInst::AluRR {
            op: AluOp::Bxor,
            dst,
            src,
        } if dst == src => Some(X86RewriteCandidate {
            rule: ProvedRewriteRuleId::X86XorSelfZero,
            pat_len: 1,
            replacement: vec![RegAllocInst::XorSelf32 { dst }],
            requires_flags_dead: false,
        }),
        RegAllocInst::AluRR {
            op: AluOp::Sub,
            dst,
            src,
        } if dst == src => Some(X86RewriteCandidate {
            rule: ProvedRewriteRuleId::X86SubSelfZero,
            pat_len: 1,
            replacement: vec![RegAllocInst::XorSelf32 { dst }],
            requires_flags_dead: false,
        }),
        RegAllocInst::AluRR {
            op: AluOp::Band,
            dst,
            src,
        } if dst == src => Some(X86RewriteCandidate {
            rule: ProvedRewriteRuleId::X86AndSelfElim,
            pat_len: 1,
            replacement: Vec::new(),
            requires_flags_dead: true,
        }),
        RegAllocInst::AluRR {
            op: AluOp::Bor,
            dst,
            src,
        } if dst == src => Some(X86RewriteCandidate {
            rule: ProvedRewriteRuleId::X86OrSelfElim,
            pat_len: 1,
            replacement: Vec::new(),
            requires_flags_dead: true,
        }),
        RegAllocInst::MovImm64 { dst, imm: 0 }
        | RegAllocInst::MovImm32Z { dst, imm: 0 }
        | RegAllocInst::MovImm32S { dst, imm: 0 } => Some(X86RewriteCandidate {
            rule: ProvedRewriteRuleId::X86MovImmZeroCanon,
            pat_len: 1,
            replacement: vec![RegAllocInst::XorSelf32 { dst }],
            requires_flags_dead: true,
        }),
        _ => None,
    }
}

fn splice_x86_and_remap(
    insts: &[RegAllocInst],
    old_offs: &[usize],
    site: usize,
    pat_len: usize,
    replacement: &[RegAllocInst],
) -> Result<Vec<RegAllocInst>, RewriteOptError> {
    // Capture symbolic target instruction indices BEFORE mutating.
    let mut old_targets: Vec<Option<usize>> = Vec::with_capacity(insts.len());
    for idx in 0..insts.len() {
        let tgt = match x86_branch_target_index(insts, old_offs, idx) {
            Some(Ok(t)) => Some(t),
            Some(Err(())) => {
                return Err(RewriteOptError::BranchRelocOverflow {
                    isa: RewriteIsa::X86_64,
                    inst_index: idx,
                })
            }
            None => None,
        };
        old_targets.push(tgt);
    }

    let rep_len = replacement.len();
    let remap_idx = |tgt: usize| -> usize {
        if tgt <= site {
            tgt
        } else {
            tgt - pat_len + rep_len
        }
    };

    let mut new_insts = Vec::with_capacity(insts.len() - pat_len + rep_len);
    let mut new_targets: Vec<Option<usize>> = Vec::with_capacity(insts.len() - pat_len + rep_len);
    for idx in 0..site {
        new_insts.push(insts[idx]);
        new_targets.push(old_targets[idx].map(remap_idx));
    }
    for &r in replacement {
        new_insts.push(r);
        new_targets.push(None);
    }
    for idx in (site + pat_len)..insts.len() {
        new_insts.push(insts[idx]);
        new_targets.push(old_targets[idx].map(remap_idx));
    }

    let new_offs = x86_compute_byte_offsets(&new_insts)?;
    for (idx, maybe_tgt) in new_targets.into_iter().enumerate() {
        let Some(tgt_idx) = maybe_tgt else {
            continue;
        };
        let next_b = new_offs[idx + 1] as i64;
        let tgt_b = new_offs[tgt_idx] as i64;
        let delta = tgt_b - next_b;
        match new_insts[idx] {
            RegAllocInst::JccRel32 { cc, rel32: _ } => {
                let rel32 = i32::try_from(delta).map_err(|_| {
                    RewriteOptError::BranchRelocOverflow {
                        isa: RewriteIsa::X86_64,
                        inst_index: idx,
                    }
                })?;
                new_insts[idx] = RegAllocInst::JccRel32 { cc, rel32 };
            }
            RegAllocInst::JmpRel32 { rel32: _ } => {
                let rel32 = i32::try_from(delta).map_err(|_| {
                    RewriteOptError::BranchRelocOverflow {
                        isa: RewriteIsa::X86_64,
                        inst_index: idx,
                    }
                })?;
                new_insts[idx] = RegAllocInst::JmpRel32 { rel32 };
            }
            RegAllocInst::CallRel32 { rel32: _ } => {
                let rel32 = i32::try_from(delta).map_err(|_| {
                    RewriteOptError::BranchRelocOverflow {
                        isa: RewriteIsa::X86_64,
                        inst_index: idx,
                    }
                })?;
                new_insts[idx] = RegAllocInst::CallRel32 { rel32 };
            }
            RegAllocInst::JccRel8 { cc, rel8: _ } => {
                let rel8 = i8::try_from(delta).map_err(|_| {
                    RewriteOptError::BranchRelocOverflow {
                        isa: RewriteIsa::X86_64,
                        inst_index: idx,
                    }
                })?;
                new_insts[idx] = RegAllocInst::JccRel8 { cc, rel8 };
            }
            RegAllocInst::JmpRel8 { rel8: _ } => {
                let rel8 = i8::try_from(delta).map_err(|_| {
                    RewriteOptError::BranchRelocOverflow {
                        isa: RewriteIsa::X86_64,
                        inst_index: idx,
                    }
                })?;
                new_insts[idx] = RegAllocInst::JmpRel8 { rel8 };
            }
            _ => {}
        }
    }
    Ok(new_insts)
}

/// Optimize a typed x86-64 [`RegAllocInst`] stream in a bounded fixed-point saturation loop,
/// verifying monotonicity, bidirectional LAP round-trip parity, and optional CT non-interference.
pub fn optimize_x86_stream(
    input: &[RegAllocInst],
    step_budget: usize,
    secret_regs_for_ct: Option<&[Gpr]>,
) -> Result<X86RewriteOptResult, RewriteOptError> {
    let orig_bytes = encode_x86_stream(input).map_err(RewriteOptError::X86Encode)?;
    let inst_count_before = input.len();
    let byte_len_before = orig_bytes.len();

    let mut cur: Vec<RegAllocInst> = input.to_vec();
    let mut entries = Vec::new();
    let mut rounds_executed = 0usize;

    let initial_offs = x86_compute_byte_offsets(&cur)?;
    let has_fixed_pc_anchor = x86_has_fixed_pc_anchor(&cur, &initial_offs);

    'outer: while entries.len() < step_budget {
        rounds_executed += 1;
        let offs = x86_compute_byte_offsets(&cur)?;
        let mut applied_in_round = false;

        for i in 0..cur.len() {
            let Some(cand) = match_x86_rule_at(&cur, i) else {
                continue;
            };
            let bytes_before_win = offs[i + cand.pat_len] - offs[i];
            let mut rep_bytes = 0usize;
            for r in &cand.replacement {
                rep_bytes = rep_bytes.saturating_add(x86_inst_byte_len(r)?);
            }
            // Enforce strict non-growth and prevent oscillation (either fewer insts or fewer bytes,
            // or canonicalizing non-XorSelf32 into XorSelf32).
            if cand.replacement.len() > cand.pat_len || rep_bytes > bytes_before_win {
                continue;
            }
            if has_fixed_pc_anchor && rep_bytes != bytes_before_win {
                continue;
            }
            if !has_fixed_pc_anchor && !x86_no_interior_branch_target(&cur, &offs, i, cand.pat_len) {
                continue;
            }
            if cand.requires_flags_dead && !x86_flags_dead_from(&cur, i + cand.pat_len) {
                continue;
            }

            let next_stream = if has_fixed_pc_anchor {
                let mut v = Vec::with_capacity(cur.len() - cand.pat_len + cand.replacement.len());
                v.extend_from_slice(&cur[..i]);
                v.extend_from_slice(&cand.replacement);
                v.extend_from_slice(&cur[i + cand.pat_len..]);
                v
            } else {
                splice_x86_and_remap(&cur, &offs, i, cand.pat_len, &cand.replacement)?
            };

            let step_index = entries.len();
            entries.push(RewriteTraceEntry {
                step_index,
                rule: cand.rule,
                lean_rule_id: cand.rule.lean_rule_id(),
                site_inst_offset: i,
                pat_insts: cand.pat_len,
                rep_insts: cand.replacement.len(),
                bytes_before_window: bytes_before_win,
                bytes_after_window: rep_bytes,
            });
            cur = next_stream;
            applied_in_round = true;
            if entries.len() >= step_budget {
                break 'outer;
            }
            break;
        }

        if !applied_in_round {
            break;
        }
    }

    let opt_bytes = encode_x86_stream(&cur).map_err(RewriteOptError::X86Encode)?;
    let decoded =
        decode_stream_regalloc(&opt_bytes).map_err(|e| RewriteOptError::LapRoundtripMismatch {
            isa: RewriteIsa::X86_64,
            detail: e.to_string(),
        })?;
    let reencoded = encode_x86_stream(&decoded).map_err(RewriteOptError::X86Encode)?;
    if reencoded != opt_bytes || decoded.len() != cur.len() {
        return Err(RewriteOptError::LapRoundtripMismatch {
            isa: RewriteIsa::X86_64,
            detail: format!(
                "re-encoded {} B ({} insts) != optimized {} B ({} insts)",
                reencoded.len(),
                decoded.len(),
                opt_bytes.len(),
                cur.len()
            ),
        });
    }

    let inst_count_after = cur.len();
    let byte_len_after = opt_bytes.len();
    let step_bound_non_increasing = inst_count_after <= inst_count_before;
    let byte_len_non_increasing = byte_len_after <= byte_len_before;
    if !step_bound_non_increasing || !byte_len_non_increasing {
        return Err(RewriteOptError::MonotonicityViolated {
            isa: RewriteIsa::X86_64,
            detail: format!(
                "non-monotonic rewrite: insts {inst_count_before}->{inst_count_after}, bytes {byte_len_before}->{byte_len_after}"
            ),
        });
    }

    let ct_verified = match secret_regs_for_ct {
        Some(secrets) => {
            verify_x86_ct_no_secret_branch_or_addr(&cur, secrets)
                .map_err(RewriteOptError::CtFailed)?;
            Some(true)
        }
        None => None,
    };

    Ok(X86RewriteOptResult {
        insts: cur,
        bytes: opt_bytes,
        trace: RewriteTraceLog {
            isa: RewriteIsa::X86_64,
            entries,
            rounds_executed,
            step_budget,
            inst_count_before,
            inst_count_after,
            byte_len_before,
            byte_len_after,
            step_bound_non_increasing,
            byte_len_non_increasing,
            lap_roundtrip_verified: true,
            ct_verified,
        },
    })
}

// ============================================================================
// AArch64 Proof-Carrying Fixed-Point Rewrite Optimizer
// ============================================================================

fn a64_branch_target_index(insts: &[A64Inst], idx: usize) -> Option<Result<usize, ()>> {
    let byte_offset: i32 = match insts[idx] {
        A64Inst::B { byte_offset }
        | A64Inst::Bl { byte_offset }
        | A64Inst::BCond {
            cond: _,
            byte_offset,
        }
        | A64Inst::Cbz { rt: _, byte_offset }
        | A64Inst::Cbnz { rt: _, byte_offset } => byte_offset,
        _ => return None,
    };
    if byte_offset % 4 != 0 {
        return Some(Err(()));
    }
    let delta_insts = i64::from(byte_offset / 4);
    let tgt = (idx as i64).checked_add(delta_insts)?;
    if tgt < 0 || (tgt as usize) > insts.len() {
        Some(Err(()))
    } else {
        Some(Ok(tgt as usize))
    }
}

fn a64_has_fixed_pc_anchor(insts: &[A64Inst]) -> bool {
    insts
        .iter()
        .any(|ins| a64_inst_spec(ins).is_pc_relative_anchor)
        || a64_stream_has_external_reloc(insts)
}

fn a64_stream_has_external_reloc(insts: &[A64Inst]) -> bool {
    for idx in 0..insts.len() {
        if let Some(res) = a64_branch_target_index(insts, idx) {
            if res.is_err() {
                return true;
            }
        }
    }
    false
}

fn a64_no_interior_branch_target(insts: &[A64Inst], site: usize, pat_len: usize) -> bool {
    let end = site + pat_len;
    for idx in 0..insts.len() {
        if let Some(res) = a64_branch_target_index(insts, idx) {
            match res {
                Ok(tgt) => {
                    if tgt > site && tgt < end {
                        return false;
                    }
                }
                Err(()) => return false,
            }
        }
    }
    true
}

struct A64RewriteCandidate {
    rule: ProvedRewriteRuleId,
    pat_len: usize,
    replacement: Vec<A64Inst>,
}

fn match_a64_rule_at(insts: &[A64Inst], i: usize) -> Option<A64RewriteCandidate> {
    let cur = insts[i];
    let next = insts.get(i + 1).copied();

    // 2-instruction fusion / idempotence rules
    if let Some(nxt) = next {
        match (cur, nxt) {
            (
                A64Inst::LslImm {
                    rd: rd1,
                    rn: rn1,
                    shamt: c1,
                },
                A64Inst::LslImm {
                    rd: rd2,
                    rn: rn2,
                    shamt: c2,
                },
            ) if rd1 == rn1 && rd2 == rn2 && rd1 == rd2 && (u16::from(c1) + u16::from(c2)) < 64 => {
                let sum = c1 + c2;
                return Some(A64RewriteCandidate {
                    rule: ProvedRewriteRuleId::A64LslFuse,
                    pat_len: 2,
                    replacement: vec![A64Inst::LslImm {
                        rd: rd1,
                        rn: rn1,
                        shamt: sum,
                    }],
                });
            }
            (
                A64Inst::LsrImm {
                    rd: rd1,
                    rn: rn1,
                    shamt: c1,
                },
                A64Inst::LsrImm {
                    rd: rd2,
                    rn: rn2,
                    shamt: c2,
                },
            ) if rd1 == rn1 && rd2 == rn2 && rd1 == rd2 && (u16::from(c1) + u16::from(c2)) < 64 => {
                let sum = c1 + c2;
                let rep = if sum == 0 {
                    Vec::new()
                } else {
                    vec![A64Inst::LsrImm {
                        rd: rd1,
                        rn: rn1,
                        shamt: sum,
                    }]
                };
                return Some(A64RewriteCandidate {
                    rule: ProvedRewriteRuleId::A64LsrFuse,
                    pat_len: 2,
                    replacement: rep,
                });
            }
            (
                A64Inst::AddImm {
                    rd: rd1,
                    rn: rn1,
                    imm12: c1,
                },
                A64Inst::AddImm {
                    rd: rd2,
                    rn: rn2,
                    imm12: c2,
                },
            ) if rd1 == rn1
                && rd2 == rn2
                && rd1 == rd2
                && rd1 != A64Reg::SP
                && u32::from(c1) + u32::from(c2) <= 4095 =>
            {
                let sum = c1 + c2;
                let rep = if sum == 0 {
                    Vec::new()
                } else {
                    vec![A64Inst::AddImm {
                        rd: rd1,
                        rn: rn1,
                        imm12: sum,
                    }]
                };
                return Some(A64RewriteCandidate {
                    rule: ProvedRewriteRuleId::A64AddImmFuse,
                    pat_len: 2,
                    replacement: rep,
                });
            }
            (
                A64Inst::SubImm {
                    rd: rd1,
                    rn: rn1,
                    imm12: c1,
                },
                A64Inst::SubImm {
                    rd: rd2,
                    rn: rn2,
                    imm12: c2,
                },
            ) if rd1 == rn1
                && rd2 == rn2
                && rd1 == rd2
                && rd1 != A64Reg::SP
                && u32::from(c1) + u32::from(c2) <= 4095 =>
            {
                let sum = c1 + c2;
                let rep = if sum == 0 {
                    Vec::new()
                } else {
                    vec![A64Inst::SubImm {
                        rd: rd1,
                        rn: rn1,
                        imm12: sum,
                    }]
                };
                return Some(A64RewriteCandidate {
                    rule: ProvedRewriteRuleId::A64SubImmFuse,
                    pat_len: 2,
                    replacement: rep,
                });
            }
            (
                A64Inst::AndImm {
                    rd: rd1,
                    rn: rn1,
                    imm: m1,
                },
                A64Inst::AndImm {
                    rd: rd2,
                    rn: rn2,
                    imm: m2,
                },
            ) if rd1 == rd2 && rn2 == rd1 && m1 == m2 && rd1 != A64Reg::SP => {
                return Some(A64RewriteCandidate {
                    rule: ProvedRewriteRuleId::A64RedundantMaskElim,
                    pat_len: 2,
                    replacement: vec![A64Inst::AndImm {
                        rd: rd1,
                        rn: rn1,
                        imm: m1,
                    }],
                });
            }
            _ => {}
        }
    }

    // 1-instruction rules
    match cur {
        A64Inst::Nop => Some(A64RewriteCandidate {
            rule: ProvedRewriteRuleId::A64NopElim,
            pat_len: 1,
            replacement: Vec::new(),
        }),
        A64Inst::AddImm { rd, rn, imm12: 0 } if rd == rn && rd != A64Reg::SP => {
            Some(A64RewriteCandidate {
                rule: ProvedRewriteRuleId::A64AddZeroElim,
                pat_len: 1,
                replacement: Vec::new(),
            })
        }
        A64Inst::SubImm { rd, rn, imm12: 0 } if rd == rn && rd != A64Reg::SP => {
            Some(A64RewriteCandidate {
                rule: ProvedRewriteRuleId::A64SubZeroElim,
                pat_len: 1,
                replacement: Vec::new(),
            })
        }
        A64Inst::LsrImm { rd, rn, shamt: 0 } if rd == rn && rd != A64Reg::XZR => {
            Some(A64RewriteCandidate {
                rule: ProvedRewriteRuleId::A64LsrZeroElim,
                pat_len: 1,
                replacement: Vec::new(),
            })
        }
        A64Inst::OrrReg {
            rd,
            rn: A64Reg::SpZr,
            rm,
        } if rd == rm && rd != A64Reg::XZR => Some(A64RewriteCandidate {
            rule: ProvedRewriteRuleId::A64DeadSelfMovElim,
            pat_len: 1,
            replacement: Vec::new(),
        }),
        A64Inst::AndReg { rd, rn, rm } if rd == rn && rn == rm && rd != A64Reg::XZR => {
            Some(A64RewriteCandidate {
                rule: ProvedRewriteRuleId::A64AndSelfElim,
                pat_len: 1,
                replacement: Vec::new(),
            })
        }
        A64Inst::OrrReg { rd, rn, rm } if rd == rn && rn == rm && rd != A64Reg::XZR => {
            Some(A64RewriteCandidate {
                rule: ProvedRewriteRuleId::A64OrSelfElim,
                pat_len: 1,
                replacement: Vec::new(),
            })
        }
        A64Inst::AddReg {
            rd,
            rn,
            rm: A64Reg::SpZr,
        } if rd == rn && rd != A64Reg::XZR => Some(A64RewriteCandidate {
            rule: ProvedRewriteRuleId::A64AddXzrSelfElim,
            pat_len: 1,
            replacement: Vec::new(),
        }),
        A64Inst::EorReg {
            rd,
            rn,
            rm: A64Reg::SpZr,
        } if rd == rn && rd != A64Reg::XZR => Some(A64RewriteCandidate {
            rule: ProvedRewriteRuleId::A64EorXzrSelfElim,
            pat_len: 1,
            replacement: Vec::new(),
        }),
        A64Inst::EorReg { rd, rn, rm } if rn == rm && rd != A64Reg::XZR => {
            Some(A64RewriteCandidate {
                rule: ProvedRewriteRuleId::A64XorSelfZero,
                pat_len: 1,
                replacement: vec![A64Inst::Movz {
                    rd,
                    imm16: 0,
                    hw: 0,
                }],
            })
        }
        A64Inst::SubReg { rd, rn, rm } if rn == rm && rd != A64Reg::XZR => {
            Some(A64RewriteCandidate {
                rule: ProvedRewriteRuleId::A64SubSelfZero,
                pat_len: 1,
                replacement: vec![A64Inst::Movz {
                    rd,
                    imm16: 0,
                    hw: 0,
                }],
            })
        }
        _ => None,
    }
}

fn splice_a64_and_remap(
    insts: &[A64Inst],
    site: usize,
    pat_len: usize,
    replacement: &[A64Inst],
) -> Result<Vec<A64Inst>, RewriteOptError> {
    let mut old_targets: Vec<Option<usize>> = Vec::with_capacity(insts.len());
    for idx in 0..insts.len() {
        let tgt = match a64_branch_target_index(insts, idx) {
            Some(Ok(t)) => Some(t),
            Some(Err(())) => {
                return Err(RewriteOptError::BranchRelocOverflow {
                    isa: RewriteIsa::Aarch64,
                    inst_index: idx,
                })
            }
            None => None,
        };
        old_targets.push(tgt);
    }

    let rep_len = replacement.len();
    let remap_idx = |tgt: usize| -> usize {
        if tgt <= site {
            tgt
        } else {
            tgt - pat_len + rep_len
        }
    };

    let mut new_insts = Vec::with_capacity(insts.len() - pat_len + rep_len);
    let mut new_targets: Vec<Option<usize>> = Vec::with_capacity(insts.len() - pat_len + rep_len);
    for idx in 0..site {
        new_insts.push(insts[idx]);
        new_targets.push(old_targets[idx].map(remap_idx));
    }
    for &r in replacement {
        new_insts.push(r);
        new_targets.push(None);
    }
    for idx in (site + pat_len)..insts.len() {
        new_insts.push(insts[idx]);
        new_targets.push(old_targets[idx].map(remap_idx));
    }

    for (idx, maybe_tgt) in new_targets.into_iter().enumerate() {
        let Some(tgt_idx) = maybe_tgt else {
            continue;
        };
        let delta_bytes = (tgt_idx as i64 - idx as i64) * 4;
        let byte_offset = i32::try_from(delta_bytes).map_err(|_| {
            RewriteOptError::BranchRelocOverflow {
                isa: RewriteIsa::Aarch64,
                inst_index: idx,
            }
        })?;
        match new_insts[idx] {
            A64Inst::B { byte_offset: _ } => {
                new_insts[idx] = A64Inst::B { byte_offset };
            }
            A64Inst::Bl { byte_offset: _ } => {
                new_insts[idx] = A64Inst::Bl { byte_offset };
            }
            A64Inst::BCond {
                cond,
                byte_offset: _,
            } => {
                new_insts[idx] = A64Inst::BCond { cond, byte_offset };
            }
            A64Inst::Cbz { rt, byte_offset: _ } => {
                new_insts[idx] = A64Inst::Cbz { rt, byte_offset };
            }
            A64Inst::Cbnz { rt, byte_offset: _ } => {
                new_insts[idx] = A64Inst::Cbnz { rt, byte_offset };
            }
            _ => {}
        }
    }
    Ok(new_insts)
}

/// Optimize a typed AArch64 [`A64Inst`] stream in a bounded fixed-point saturation loop,
/// verifying monotonicity, exact bidirectional LAP round-trip parity, and optional CT checks.
pub fn optimize_a64_stream(
    input: &[A64Inst],
    step_budget: usize,
    secret_regs_for_ct: Option<&[A64Reg]>,
) -> Result<A64RewriteOptResult, RewriteOptError> {
    let orig_bytes = encode_a64_stream(input).map_err(RewriteOptError::A64Encode)?;
    let inst_count_before = input.len();
    let byte_len_before = orig_bytes.len();

    let mut cur: Vec<A64Inst> = input.to_vec();
    let mut entries = Vec::new();
    let mut rounds_executed = 0usize;

    // Fail-closed PC-relative anchor guard derived from `isa_spec::a64_inst_spec`:
    // if `ADR`/`ADRP` (`is_pc_relative_anchor`) or an external branch relocation is present,
    // NEVER apply length-changing rewrites (which would shift instruction PCs and silently
    // corrupt PC-relative offsets). Same-length (1-for-1, 4 B -> 4 B) rewrites keep every
    // instruction at its exact PC.
    let has_fixed_pc_anchor = a64_has_fixed_pc_anchor(&cur);

    'outer: while entries.len() < step_budget {
        rounds_executed += 1;
        let mut applied_in_round = false;

        for i in 0..cur.len() {
            let Some(cand) = match_a64_rule_at(&cur, i) else {
                continue;
            };
            if cand.replacement.len() > cand.pat_len {
                continue;
            }
            if has_fixed_pc_anchor && cand.replacement.len() != cand.pat_len {
                continue;
            }
            if !has_fixed_pc_anchor && !a64_no_interior_branch_target(&cur, i, cand.pat_len) {
                continue;
            }
            // Validate every replacement instruction encodes cleanly via LAP before splicing.
            for r in &cand.replacement {
                let _ = encode_a64_inst(r).map_err(RewriteOptError::A64Encode)?;
            }

            let next_stream = if has_fixed_pc_anchor {
                let mut v = Vec::with_capacity(cur.len());
                v.extend_from_slice(&cur[..i]);
                v.extend_from_slice(&cand.replacement);
                v.extend_from_slice(&cur[i + cand.pat_len..]);
                v
            } else {
                splice_a64_and_remap(&cur, i, cand.pat_len, &cand.replacement)?
            };
            let step_index = entries.len();
            entries.push(RewriteTraceEntry {
                step_index,
                rule: cand.rule,
                lean_rule_id: cand.rule.lean_rule_id(),
                site_inst_offset: i,
                pat_insts: cand.pat_len,
                rep_insts: cand.replacement.len(),
                bytes_before_window: cand.pat_len * 4,
                bytes_after_window: cand.replacement.len() * 4,
            });
            cur = next_stream;
            applied_in_round = true;
            if entries.len() >= step_budget {
                break 'outer;
            }
            break;
        }

        if !applied_in_round {
            break;
        }
    }

    let opt_bytes = encode_a64_stream(&cur).map_err(RewriteOptError::A64Encode)?;
    let decoded =
        decode_a64_stream(&opt_bytes).map_err(|e| RewriteOptError::LapRoundtripMismatch {
            isa: RewriteIsa::Aarch64,
            detail: e.to_string(),
        })?;
    if decoded != cur {
        return Err(RewriteOptError::LapRoundtripMismatch {
            isa: RewriteIsa::Aarch64,
            detail: format!(
                "decoded {} A64Insts did not match optimized {} A64Insts",
                decoded.len(),
                cur.len()
            ),
        });
    }

    let inst_count_after = cur.len();
    let byte_len_after = opt_bytes.len();
    let step_bound_non_increasing = inst_count_after <= inst_count_before;
    let byte_len_non_increasing = byte_len_after <= byte_len_before;
    if !step_bound_non_increasing || !byte_len_non_increasing {
        return Err(RewriteOptError::MonotonicityViolated {
            isa: RewriteIsa::Aarch64,
            detail: format!(
                "non-monotonic rewrite: insts {inst_count_before}->{inst_count_after}, bytes {byte_len_before}->{byte_len_after}"
            ),
        });
    }

    let ct_verified = match secret_regs_for_ct {
        Some(secrets) => {
            verify_a64_ct_no_secret_branch_or_addr(&cur, secrets)
                .map_err(RewriteOptError::CtFailed)?;
            Some(true)
        }
        None => None,
    };

    Ok(A64RewriteOptResult {
        insts: cur,
        bytes: opt_bytes,
        trace: RewriteTraceLog {
            isa: RewriteIsa::Aarch64,
            entries,
            rounds_executed,
            step_budget,
            inst_count_before,
            inst_count_after,
            byte_len_before,
            byte_len_after,
            step_bound_non_increasing,
            byte_len_non_increasing,
            lap_roundtrip_verified: true,
            ct_verified,
        },
    })
}

// ============================================================================
// Independent Constant-Time Structural Verifiers (x86-64 & AArch64)
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct X86TaintState {
    regs: [bool; 16], // true = secret
    flags: bool,
    mem: bool,
    spill: bool,
}

impl X86TaintState {
    fn from_secrets(secrets: &[Gpr]) -> Self {
        let mut regs = [false; 16];
        for &r in secrets {
            regs[r.enc() as usize] = true;
        }
        Self {
            regs,
            flags: false,
            mem: false,
            spill: false,
        }
    }

    fn join(self, other: Self) -> Self {
        let mut regs = [false; 16];
        for i in 0..16 {
            regs[i] = self.regs[i] || other.regs[i];
        }
        Self {
            regs,
            flags: self.flags || other.flags,
            mem: self.mem || other.mem,
            spill: self.spill || other.spill,
        }
    }

    fn get(&self, r: Gpr) -> bool {
        self.regs[r.enc() as usize]
    }

    fn set(&mut self, r: Gpr, sec: bool) {
        self.regs[r.enc() as usize] = sec;
    }
}

/// Independent forward-fixpoint CT verifier for x86-64 [`RegAllocInst`] streams.
pub fn verify_x86_ct_no_secret_branch_or_addr(
    insts: &[RegAllocInst],
    secret_regs: &[Gpr],
) -> Result<(), CtViolation> {
    let max_iters = insts.len().saturating_mul(2).saturating_add(32);
    verify_x86_ct_with_max_iters(insts, secret_regs, max_iters)
}

fn apply_x86_flag_taint(st: &mut X86TaintState, spec: &X86InstSpec, op_taint: bool) {
    if spec.kills_all_cond_flags() {
        st.flags = op_taint;
    } else if spec.may_modify_cond_flags() {
        st.flags = st.flags || op_taint;
    }
}

fn verify_x86_ct_with_max_iters(
    insts: &[RegAllocInst],
    secret_regs: &[Gpr],
    max_iters: usize,
) -> Result<(), CtViolation> {
    if insts.is_empty() {
        return Ok(());
    }
    let offs = match x86_compute_byte_offsets(insts) {
        Ok(v) => v,
        Err(_) => {
            return Err(CtViolation {
                pc_index: 0,
                kind: CtViolationKind::SecretDependentIndirectBranch,
                detail: "failed computing x86 byte offsets during CT check".to_string(),
            })
        }
    };

    let mut table: Vec<Option<X86TaintState>> = vec![None; insts.len()];
    table[0] = Some(X86TaintState::from_secrets(secret_regs));

    let mut converged = false;
    for _ in 0..max_iters {
        let mut changed = false;
        for pc in 0..insts.len() {
            let Some(mut st) = table[pc] else {
                continue;
            };
            let inst = insts[pc];
            let spec = x86_inst_spec(&inst);
            let mut next_pcs: Vec<usize> = Vec::with_capacity(2);
            match inst {
                RegAllocInst::PushReg(r) => {
                    st.spill = st.spill || st.get(r);
                    if pc + 1 < insts.len() {
                        next_pcs.push(pc + 1);
                    }
                }
                RegAllocInst::PopReg(r) => {
                    st.set(r, st.spill);
                    if pc + 1 < insts.len() {
                        next_pcs.push(pc + 1);
                    }
                }
                RegAllocInst::MovRR { dst, src } => {
                    let s = st.get(src);
                    st.set(dst, s);
                    if pc + 1 < insts.len() {
                        next_pcs.push(pc + 1);
                    }
                }
                RegAllocInst::MovImm64 { dst, imm: _ }
                | RegAllocInst::MovImm32Z { dst, imm: _ }
                | RegAllocInst::MovImm32S { dst, imm: _ } => {
                    st.set(dst, false);
                    if pc + 1 < insts.len() {
                        next_pcs.push(pc + 1);
                    }
                }
                RegAllocInst::XorSelf32 { dst } => {
                    st.set(dst, false);
                    apply_x86_flag_taint(&mut st, &spec, false);
                    if pc + 1 < insts.len() {
                        next_pcs.push(pc + 1);
                    }
                }
                RegAllocInst::AluRR { op: _, dst, src } | RegAllocInst::ImulRR { dst, src } => {
                    let s = st.get(dst) || st.get(src);
                    st.set(dst, s);
                    apply_x86_flag_taint(&mut st, &spec, s);
                    if pc + 1 < insts.len() {
                        next_pcs.push(pc + 1);
                    }
                }
                RegAllocInst::AluRI8 {
                    op: _,
                    dst,
                    imm8: _,
                }
                | RegAllocInst::AluRI32 {
                    op: _,
                    dst,
                    imm32: _,
                }
                | RegAllocInst::ShiftImm8 {
                    op: _,
                    dst,
                    shamt: _,
                }
                | RegAllocInst::ShiftOne { op: _, dst }
                | RegAllocInst::IncReg(dst) => {
                    let s = st.get(dst);
                    apply_x86_flag_taint(&mut st, &spec, s);
                    if pc + 1 < insts.len() {
                        next_pcs.push(pc + 1);
                    }
                }
                RegAllocInst::ShiftCl { op: _, dst } => {
                    let s = st.get(dst) || st.get(Gpr::Rcx);
                    st.set(dst, s);
                    apply_x86_flag_taint(&mut st, &spec, s);
                    if pc + 1 < insts.len() {
                        next_pcs.push(pc + 1);
                    }
                }
                RegAllocInst::Bswap16Reg(r)
                | RegAllocInst::Bswap32Reg(r)
                | RegAllocInst::Bswap64Reg(r) => {
                    let s = st.get(r);
                    apply_x86_flag_taint(&mut st, &spec, s);
                    if pc + 1 < insts.len() {
                        next_pcs.push(pc + 1);
                    }
                }
                RegAllocInst::Int3 => {
                    if pc + 1 < insts.len() {
                        next_pcs.push(pc + 1);
                    }
                }
                RegAllocInst::CmpRR { lhs, rhs } => {
                    let s = st.get(lhs) || st.get(rhs);
                    apply_x86_flag_taint(&mut st, &spec, s);
                    if pc + 1 < insts.len() {
                        next_pcs.push(pc + 1);
                    }
                }
                RegAllocInst::CmpRI8 { lhs, imm8: _ }
                | RegAllocInst::CmpRI32 { lhs, imm32: _ }
                | RegAllocInst::TestSelf(lhs) => {
                    let s = st.get(lhs);
                    apply_x86_flag_taint(&mut st, &spec, s);
                    if pc + 1 < insts.len() {
                        next_pcs.push(pc + 1);
                    }
                }
                RegAllocInst::CmpSpillImm8 { disp: _, imm8: _ }
                | RegAllocInst::CmpSpillImm32 { disp: _, imm32: _ } => {
                    let s = st.spill;
                    apply_x86_flag_taint(&mut st, &spec, s);
                    if pc + 1 < insts.len() {
                        next_pcs.push(pc + 1);
                    }
                }
                RegAllocInst::SetccAl(_) => {
                    // `SETcc AL` only writes bits 0..7 of `RAX`, preserving bits 8..63.
                    let flag_taint = spec.reads_cond_flags() && st.flags;
                    st.set(Gpr::Rax, st.get(Gpr::Rax) || flag_taint);
                    if pc + 1 < insts.len() {
                        next_pcs.push(pc + 1);
                    }
                }
                RegAllocInst::MovzxAl { dst } => {
                    let s = st.get(Gpr::Rax);
                    st.set(dst, s);
                    if pc + 1 < insts.len() {
                        next_pcs.push(pc + 1);
                    }
                }
                RegAllocInst::LoadSpill { dst, disp8: _ }
                | RegAllocInst::LoadSpillNeg128 { dst }
                | RegAllocInst::LoadSpill32 { dst, disp32: _ } => {
                    st.set(dst, st.spill);
                    if pc + 1 < insts.len() {
                        next_pcs.push(pc + 1);
                    }
                }
                RegAllocInst::StoreSpill { disp8: _, src }
                | RegAllocInst::StoreSpillNeg128 { src }
                | RegAllocInst::StoreSpill32 { disp32: _, src } => {
                    st.spill = st.spill || st.get(src);
                    if pc + 1 < insts.len() {
                        next_pcs.push(pc + 1);
                    }
                }
                RegAllocInst::LoadMemIdx { dst, base, idx }
                | RegAllocInst::LoadMemIdxSubForcedRex {
                    width: _,
                    dst,
                    base,
                    idx,
                }
                | RegAllocInst::LoadMemIdxSubCompact {
                    width: _,
                    dst,
                    base,
                    idx,
                } => {
                    if spec.is_secret_timing_hazard_op
                        && spec.ct_hazard_kind == CtHazardKind::MemAddr
                        && (st.get(base) || st.get(idx))
                    {
                        return Err(CtViolation {
                            pc_index: pc,
                            kind: CtViolationKind::SecretDependentMemAddr,
                            detail: format!(
                                "secret-dependent indexed load address [{} + {}]",
                                base.name(),
                                idx.name()
                            ),
                        });
                    }
                    st.set(dst, st.mem);
                    if pc + 1 < insts.len() {
                        next_pcs.push(pc + 1);
                    }
                }
                RegAllocInst::StoreMemIdx { base, idx, src }
                | RegAllocInst::StoreMemIdxSubForcedRex {
                    width: _,
                    base,
                    idx,
                    src,
                }
                | RegAllocInst::StoreMemIdxSubCompact {
                    width: _,
                    base,
                    idx,
                    src,
                } => {
                    if spec.is_secret_timing_hazard_op
                        && spec.ct_hazard_kind == CtHazardKind::MemAddr
                        && (st.get(base) || st.get(idx))
                    {
                        return Err(CtViolation {
                            pc_index: pc,
                            kind: CtViolationKind::SecretDependentMemAddr,
                            detail: format!(
                                "secret-dependent indexed store address [{} + {}]",
                                base.name(),
                                idx.name()
                            ),
                        });
                    }
                    st.mem = st.mem || st.get(src);
                    if pc + 1 < insts.len() {
                        next_pcs.push(pc + 1);
                    }
                }
                RegAllocInst::LoadMemDisp {
                    width: _,
                    dst,
                    base,
                    disp: _,
                } => {
                    if spec.is_secret_timing_hazard_op
                        && spec.ct_hazard_kind == CtHazardKind::MemAddr
                        && st.get(base)
                    {
                        return Err(CtViolation {
                            pc_index: pc,
                            kind: CtViolationKind::SecretDependentMemAddr,
                            detail: format!("secret-dependent load base {}", base.name()),
                        });
                    }
                    st.set(dst, st.mem);
                    if pc + 1 < insts.len() {
                        next_pcs.push(pc + 1);
                    }
                }
                RegAllocInst::StoreMemDisp {
                    width: _,
                    base,
                    disp: _,
                    src,
                } => {
                    if spec.is_secret_timing_hazard_op
                        && spec.ct_hazard_kind == CtHazardKind::MemAddr
                        && st.get(base)
                    {
                        return Err(CtViolation {
                            pc_index: pc,
                            kind: CtViolationKind::SecretDependentMemAddr,
                            detail: format!("secret-dependent store base {}", base.name()),
                        });
                    }
                    st.mem = st.mem || st.get(src);
                    if pc + 1 < insts.len() {
                        next_pcs.push(pc + 1);
                    }
                }
                RegAllocInst::JccRel32 { cc: _, rel32: _ }
                | RegAllocInst::JccRel8 { cc: _, rel8: _ } => {
                    if spec.is_secret_timing_hazard_op
                        && spec.ct_hazard_kind == CtHazardKind::BranchOnFlags
                        && spec.reads_cond_flags()
                        && st.flags
                    {
                        return Err(CtViolation {
                            pc_index: pc,
                            kind: CtViolationKind::SecretDependentBranch,
                            detail: "conditional branch depends on secret CPU flags".to_string(),
                        });
                    }
                    if pc + 1 < insts.len() {
                        next_pcs.push(pc + 1);
                    }
                    if let Some(Ok(tgt)) = x86_branch_target_index(insts, &offs, pc) {
                        if tgt < insts.len() {
                            next_pcs.push(tgt);
                        }
                    }
                }
                RegAllocInst::JmpRel32 { rel32: _ } | RegAllocInst::JmpRel8 { rel8: _ } => {
                    if let Some(Ok(tgt)) = x86_branch_target_index(insts, &offs, pc) {
                        if tgt < insts.len() {
                            next_pcs.push(tgt);
                        }
                    }
                }
                RegAllocInst::CallRel32 { rel32: _ } => {
                    // Conservative SysV AMD64 call taint summary: include ALL 6 argument
                    // registers (RDI, RSI, RDX, RCX, R8, R9), propagate taint into ALL
                    // caller-saved registers (RAX, RCX, RDX, RSI, RDI, R8..R11), memory, and
                    // CPU flags without clearing existing flag or caller-saved taint.
                    let arg_sec = st.get(Gpr::Rdi)
                        || st.get(Gpr::Rsi)
                        || st.get(Gpr::Rdx)
                        || st.get(Gpr::Rcx)
                        || st.get(Gpr::R8)
                        || st.get(Gpr::R9);
                    let call_sec = arg_sec || st.mem;
                    for caller_saved in [
                        Gpr::Rax,
                        Gpr::Rcx,
                        Gpr::Rdx,
                        Gpr::Rsi,
                        Gpr::Rdi,
                        Gpr::R8,
                        Gpr::R9,
                        Gpr::R10,
                        Gpr::R11,
                    ] {
                        let prev = st.get(caller_saved);
                        st.set(caller_saved, prev || call_sec);
                    }
                    apply_x86_flag_taint(&mut st, &spec, call_sec);
                    st.mem = st.mem || arg_sec;
                    if pc + 1 < insts.len() {
                        next_pcs.push(pc + 1);
                    }
                }
                RegAllocInst::Ret => {}
            }

            for dst_pc in next_pcs {
                let merged = match table[dst_pc] {
                    None => st,
                    Some(old) => old.join(st),
                };
                if table[dst_pc] != Some(merged) {
                    table[dst_pc] = Some(merged);
                    changed = true;
                }
            }
        }
        if !changed {
            converged = true;
            break;
        }
    }
    if !converged {
        return Err(CtViolation {
            pc_index: 0,
            kind: CtViolationKind::AnalysisNonConvergent,
            detail: format!(
                "x86-64 CT fixpoint analysis did not converge within {max_iters} iterations"
            ),
        });
    }
    Ok(())
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct A64TaintState {
    /// Taint for general-purpose registers `X0..=X30`.
    regs: [bool; 31],
    /// Taint for architectural `SP` (tracked separately from `XZR`, which is always public 0).
    sp: bool,
    flags: bool,
    mem: bool,
}

impl A64TaintState {
    fn from_secrets(secrets: &[A64Reg]) -> Self {
        let mut regs = [false; 31];
        let mut sp = false;
        for &r in secrets {
            if r == A64Reg::SpZr {
                sp = true;
            } else {
                regs[r.enc() as usize] = true;
            }
        }
        Self {
            regs,
            sp,
            flags: false,
            mem: false,
        }
    }

    fn join(self, other: Self) -> Self {
        let mut regs = [false; 31];
        for i in 0..31 {
            regs[i] = self.regs[i] || other.regs[i];
        }
        Self {
            regs,
            sp: self.sp || other.sp,
            flags: self.flags || other.flags,
            mem: self.mem || other.mem,
        }
    }

    /// Read taint in an `Xn|XZR` position (`SpZr` = `XZR` -> always public `false`).
    fn get_zr(&self, r: A64Reg) -> bool {
        if r == A64Reg::SpZr {
            false
        } else {
            self.regs[r.enc() as usize]
        }
    }

    /// Write taint in an `Xd|XZR` position (`SpZr` = `XZR` -> discard).
    fn set_zr(&mut self, r: A64Reg, sec: bool) {
        if r != A64Reg::SpZr {
            self.regs[r.enc() as usize] = sec;
        }
    }

    /// Read taint in an `Xn|SP` position (`SpZr` = `SP` -> `self.sp`).
    fn get_sp(&self, r: A64Reg) -> bool {
        if r == A64Reg::SpZr {
            self.sp
        } else {
            self.regs[r.enc() as usize]
        }
    }

    /// Write taint in an `Xd|SP` position (`SpZr` = `SP` -> `self.sp`).
    fn set_sp(&mut self, r: A64Reg, sec: bool) {
        if r == A64Reg::SpZr {
            self.sp = sec;
        } else {
            self.regs[r.enc() as usize] = sec;
        }
    }

    /// Read taint in an operand slot classified by [`A64Reg31Kind`] from `isa_spec::a64_inst_spec`.
    fn get_slot(&self, r: A64Reg, kind: A64Reg31Kind) -> bool {
        match kind {
            A64Reg31Kind::Sp => self.get_sp(r),
            A64Reg31Kind::Xzr => self.get_zr(r),
            A64Reg31Kind::Unused => false,
        }
    }

    /// Write taint in an operand slot classified by [`A64Reg31Kind`] from `isa_spec::a64_inst_spec`.
    fn set_slot(&mut self, r: A64Reg, kind: A64Reg31Kind, sec: bool) {
        match kind {
            A64Reg31Kind::Sp => self.set_sp(r, sec),
            A64Reg31Kind::Xzr => self.set_zr(r, sec),
            A64Reg31Kind::Unused => {}
        }
    }
}

fn format_a64_reg_for_slot(r: A64Reg, kind: A64Reg31Kind) -> &'static str {
    match kind {
        A64Reg31Kind::Sp => r.name_sp(),
        A64Reg31Kind::Xzr | A64Reg31Kind::Unused => r.name_zr(),
    }
}

/// Independent forward-fixpoint CT verifier for AArch64 [`A64Inst`] streams.
pub fn verify_a64_ct_no_secret_branch_or_addr(
    insts: &[A64Inst],
    secret_regs: &[A64Reg],
) -> Result<(), CtViolation> {
    let max_iters = insts.len().saturating_mul(2).saturating_add(32);
    verify_a64_ct_with_max_iters(insts, secret_regs, max_iters)
}

fn apply_a64_call_taint_summary(st: &mut A64TaintState) {
    // Conservative AAPCS64 call taint summary: include ALL 8 argument registers (`X0..X7`),
    // propagate into ALL caller-saved registers (`X0..=X18`), memory, and NZCV flags without
    // clearing prior flags or caller-saved taint.
    let arg_sec = (0..8).any(|i| st.regs[i]);
    let call_sec = arg_sec || st.mem;
    for i in 0..=18 {
        st.regs[i] = st.regs[i] || call_sec;
    }
    st.flags = st.flags || call_sec;
    st.mem = st.mem || arg_sec;
}

fn verify_a64_ct_with_max_iters(
    insts: &[A64Inst],
    secret_regs: &[A64Reg],
    max_iters: usize,
) -> Result<(), CtViolation> {
    if insts.is_empty() {
        return Ok(());
    }
    let mut table: Vec<Option<A64TaintState>> = vec![None; insts.len()];
    table[0] = Some(A64TaintState::from_secrets(secret_regs));

    let mut converged = false;
    for _ in 0..max_iters {
        let mut changed = false;
        for pc in 0..insts.len() {
            let Some(mut st) = table[pc] else {
                continue;
            };
            let inst = insts[pc];
            let spec = a64_inst_spec(&inst);
            let sp_pos = spec.sp_operand_positions;
            let mut next_pcs: Vec<usize> = Vec::with_capacity(2);
            match inst {
                A64Inst::AddReg { rd, rn, rm }
                | A64Inst::AddsReg { rd, rn, rm }
                | A64Inst::SubReg { rd, rn, rm }
                | A64Inst::SubsReg { rd, rn, rm }
                | A64Inst::AndReg { rd, rn, rm }
                | A64Inst::OrrReg { rd, rn, rm }
                | A64Inst::EorReg { rd, rn, rm }
                | A64Inst::AndsReg { rd, rn, rm }
                | A64Inst::LslReg { rd, rn, rm }
                | A64Inst::LsrReg { rd, rn, rm }
                | A64Inst::AsrReg { rd, rn, rm }
                | A64Inst::Mul { rd, rn, rm } => {
                    let s = st.get_slot(rn, sp_pos.rn) || st.get_slot(rm, sp_pos.rm);
                    st.set_slot(rd, sp_pos.rd, s);
                    if spec.sets_nzcv {
                        st.flags = s;
                    }
                    if pc + 1 < insts.len() {
                        next_pcs.push(pc + 1);
                    }
                }
                A64Inst::Udiv { rd, rn, rm } | A64Inst::Sdiv { rd, rn, rm } => {
                    let s = st.get_slot(rn, sp_pos.rn) || st.get_slot(rm, sp_pos.rm);
                    if spec.is_secret_timing_hazard_op
                        && spec.ct_hazard_kind == CtHazardKind::VariableTimeDiv
                        && s
                    {
                        return Err(CtViolation {
                            pc_index: pc,
                            kind: CtViolationKind::SecretDependentDivisor,
                            detail: format!(
                                "variable-time division on secret operand ({}, {})",
                                format_a64_reg_for_slot(rn, sp_pos.rn),
                                format_a64_reg_for_slot(rm, sp_pos.rm)
                            ),
                        });
                    }
                    st.set_slot(rd, sp_pos.rd, s);
                    if pc + 1 < insts.len() {
                        next_pcs.push(pc + 1);
                    }
                }
                A64Inst::AddImm { rd, rn, imm12: _ }
                | A64Inst::AddsImm { rd, rn, imm12: _ }
                | A64Inst::SubImm { rd, rn, imm12: _ }
                | A64Inst::SubsImm { rd, rn, imm12: _ }
                | A64Inst::AndImm { rd, rn, imm: _ }
                | A64Inst::OrrImm { rd, rn, imm: _ }
                | A64Inst::EorImm { rd, rn, imm: _ }
                | A64Inst::AndsImm { rd, rn, imm: _ }
                | A64Inst::LslImm { rd, rn, shamt: _ }
                | A64Inst::LsrImm { rd, rn, shamt: _ }
                | A64Inst::AsrImm { rd, rn, shamt: _ } => {
                    let s = st.get_slot(rn, sp_pos.rn);
                    st.set_slot(rd, sp_pos.rd, s);
                    if spec.sets_nzcv {
                        st.flags = s;
                    }
                    if pc + 1 < insts.len() {
                        next_pcs.push(pc + 1);
                    }
                }
                A64Inst::Movz {
                    rd,
                    imm16: _,
                    hw: _,
                }
                | A64Inst::Movn {
                    rd,
                    imm16: _,
                    hw: _,
                }
                | A64Inst::Adr {
                    rd,
                    byte_offset: _,
                }
                | A64Inst::Adrp {
                    rd,
                    page_offset: _,
                } => {
                    st.set_slot(rd, sp_pos.rd, false);
                    if pc + 1 < insts.len() {
                        next_pcs.push(pc + 1);
                    }
                }
                A64Inst::Movk {
                    rd: _,
                    imm16: _,
                    hw: _,
                } => {
                    // Preserves existing taint on `rd` (and discards if `rd == XZR`).
                    if pc + 1 < insts.len() {
                        next_pcs.push(pc + 1);
                    }
                }
                A64Inst::Csinc {
                    rd,
                    rn,
                    rm,
                    cond: _,
                } => {
                    let s = (spec.reads_nzcv && st.flags)
                        || st.get_slot(rn, sp_pos.rn)
                        || st.get_slot(rm, sp_pos.rm);
                    st.set_slot(rd, sp_pos.rd, s);
                    if pc + 1 < insts.len() {
                        next_pcs.push(pc + 1);
                    }
                }
                A64Inst::LdrU8 {
                    rt,
                    rn,
                    byte_offset: _,
                }
                | A64Inst::LdrU16 {
                    rt,
                    rn,
                    byte_offset: _,
                }
                | A64Inst::LdrU32 {
                    rt,
                    rn,
                    byte_offset: _,
                }
                | A64Inst::LdrU64 {
                    rt,
                    rn,
                    byte_offset: _,
                } => {
                    if spec.is_secret_timing_hazard_op
                        && spec.ct_hazard_kind == CtHazardKind::MemAddr
                        && st.get_slot(rn, sp_pos.rn)
                    {
                        return Err(CtViolation {
                            pc_index: pc,
                            kind: CtViolationKind::SecretDependentMemAddr,
                            detail: format!(
                                "secret-dependent load address register {}",
                                format_a64_reg_for_slot(rn, sp_pos.rn)
                            ),
                        });
                    }
                    st.set_slot(rt, sp_pos.rd, st.mem);
                    if pc + 1 < insts.len() {
                        next_pcs.push(pc + 1);
                    }
                }
                A64Inst::StrU8 {
                    rt,
                    rn,
                    byte_offset: _,
                }
                | A64Inst::StrU16 {
                    rt,
                    rn,
                    byte_offset: _,
                }
                | A64Inst::StrU32 {
                    rt,
                    rn,
                    byte_offset: _,
                }
                | A64Inst::StrU64 {
                    rt,
                    rn,
                    byte_offset: _,
                } => {
                    if spec.is_secret_timing_hazard_op
                        && spec.ct_hazard_kind == CtHazardKind::MemAddr
                        && st.get_slot(rn, sp_pos.rn)
                    {
                        return Err(CtViolation {
                            pc_index: pc,
                            kind: CtViolationKind::SecretDependentMemAddr,
                            detail: format!(
                                "secret-dependent store address register {}",
                                format_a64_reg_for_slot(rn, sp_pos.rn)
                            ),
                        });
                    }
                    st.mem = st.mem || st.get_slot(rt, sp_pos.rd);
                    if pc + 1 < insts.len() {
                        next_pcs.push(pc + 1);
                    }
                }
                A64Inst::Ldp {
                    rt1,
                    rt2,
                    rn,
                    byte_offset: _,
                    mode: _,
                } => {
                    if spec.is_secret_timing_hazard_op
                        && spec.ct_hazard_kind == CtHazardKind::MemAddr
                        && st.get_slot(rn, sp_pos.rn)
                    {
                        return Err(CtViolation {
                            pc_index: pc,
                            kind: CtViolationKind::SecretDependentMemAddr,
                            detail: format!(
                                "secret-dependent LDP base {}",
                                format_a64_reg_for_slot(rn, sp_pos.rn)
                            ),
                        });
                    }
                    st.set_slot(rt1, sp_pos.rd, st.mem);
                    st.set_slot(rt2, sp_pos.rm, st.mem);
                    if pc + 1 < insts.len() {
                        next_pcs.push(pc + 1);
                    }
                }
                A64Inst::Stp {
                    rt1,
                    rt2,
                    rn,
                    byte_offset: _,
                    mode: _,
                } => {
                    if spec.is_secret_timing_hazard_op
                        && spec.ct_hazard_kind == CtHazardKind::MemAddr
                        && st.get_slot(rn, sp_pos.rn)
                    {
                        return Err(CtViolation {
                            pc_index: pc,
                            kind: CtViolationKind::SecretDependentMemAddr,
                            detail: format!(
                                "secret-dependent STP base {}",
                                format_a64_reg_for_slot(rn, sp_pos.rn)
                            ),
                        });
                    }
                    st.mem = st.mem
                        || st.get_slot(rt1, sp_pos.rd)
                        || st.get_slot(rt2, sp_pos.rm);
                    if pc + 1 < insts.len() {
                        next_pcs.push(pc + 1);
                    }
                }
                A64Inst::BCond {
                    cond: _,
                    byte_offset: _,
                } => {
                    if spec.is_secret_timing_hazard_op
                        && spec.ct_hazard_kind == CtHazardKind::BranchOnFlags
                        && spec.reads_nzcv
                        && st.flags
                    {
                        return Err(CtViolation {
                            pc_index: pc,
                            kind: CtViolationKind::SecretDependentBranch,
                            detail: "B.cond depends on secret NZCV flags".to_string(),
                        });
                    }
                    if pc + 1 < insts.len() {
                        next_pcs.push(pc + 1);
                    }
                    if let Some(Ok(tgt)) = a64_branch_target_index(insts, pc) {
                        if tgt < insts.len() {
                            next_pcs.push(tgt);
                        }
                    }
                }
                A64Inst::Cbz { rt, byte_offset: _ } | A64Inst::Cbnz { rt, byte_offset: _ } => {
                    if spec.is_secret_timing_hazard_op
                        && spec.ct_hazard_kind == CtHazardKind::BranchOnReg
                        && st.get_slot(rt, sp_pos.rd)
                    {
                        return Err(CtViolation {
                            pc_index: pc,
                            kind: CtViolationKind::SecretDependentBranch,
                            detail: format!(
                                "CBZ/CBNZ depends on secret register {}",
                                format_a64_reg_for_slot(rt, sp_pos.rd)
                            ),
                        });
                    }
                    if pc + 1 < insts.len() {
                        next_pcs.push(pc + 1);
                    }
                    if let Some(Ok(tgt)) = a64_branch_target_index(insts, pc) {
                        if tgt < insts.len() {
                            next_pcs.push(tgt);
                        }
                    }
                }
                A64Inst::B { byte_offset: _ } => {
                    if let Some(Ok(tgt)) = a64_branch_target_index(insts, pc) {
                        if tgt < insts.len() {
                            next_pcs.push(tgt);
                        }
                    }
                }
                A64Inst::Br { rn } | A64Inst::Blr { rn } | A64Inst::Ret { rn } => {
                    if spec.is_secret_timing_hazard_op
                        && spec.ct_hazard_kind == CtHazardKind::IndirectBranchReg
                        && st.get_slot(rn, sp_pos.rn)
                    {
                        let kind_label = match spec.control_flow {
                            ControlFlowKind::Call => "indirect call",
                            ControlFlowKind::Return => "RET target",
                            ControlFlowKind::Fallthrough
                            | ControlFlowKind::ConditionalBranch
                            | ControlFlowKind::UnconditionalBranch
                            | ControlFlowKind::Trap => "indirect branch",
                        };
                        return Err(CtViolation {
                            pc_index: pc,
                            kind: CtViolationKind::SecretDependentIndirectBranch,
                            detail: format!(
                                "{kind_label} depends on secret register {}",
                                format_a64_reg_for_slot(rn, sp_pos.rn)
                            ),
                        });
                    }
                    if spec.control_flow == ControlFlowKind::Call {
                        apply_a64_call_taint_summary(&mut st);
                        if pc + 1 < insts.len() {
                            next_pcs.push(pc + 1);
                        }
                    }
                }
                A64Inst::Bl { byte_offset: _ } => {
                    apply_a64_call_taint_summary(&mut st);
                    if pc + 1 < insts.len() {
                        next_pcs.push(pc + 1);
                    }
                }
                A64Inst::Nop
                | A64Inst::Wfe
                | A64Inst::Wfi
                | A64Inst::Svc { imm16: _ }
                | A64Inst::Hvc { imm16: _ }
                | A64Inst::Brk { imm16: _ }
                | A64Inst::Dmb(_)
                | A64Inst::Dsb(_)
                | A64Inst::Isb(_) => {
                    if pc + 1 < insts.len() {
                        next_pcs.push(pc + 1);
                    }
                }
            }

            for dst_pc in next_pcs {
                let merged = match table[dst_pc] {
                    None => st,
                    Some(old) => old.join(st),
                };
                if table[dst_pc] != Some(merged) {
                    table[dst_pc] = Some(merged);
                    changed = true;
                }
            }
        }
        if !changed {
            converged = true;
            break;
        }
    }
    if !converged {
        return Err(CtViolation {
            pc_index: 0,
            kind: CtViolationKind::AnalysisNonConvergent,
            detail: format!(
                "AArch64 CT fixpoint analysis did not converge within {max_iters} iterations"
            ),
        });
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::aarch64_typed::A64Cond;
    use crate::x86_typed::CondCode;

    #[test]
    fn x86_rewrite_opt_shrinks_algebraic_shift_and_bswap_patterns_with_roundtrip() {
        let prog = vec![
            RegAllocInst::MovRR {
                dst: Gpr::Rdi,
                src: Gpr::Rdi,
            },
            RegAllocInst::AluRI8 {
                op: AluOp::Add,
                dst: Gpr::Rdi,
                imm8: 0,
            },
            RegAllocInst::ShiftImm8 {
                op: ShiftOp::Shl,
                dst: Gpr::Rdi,
                shamt: 3,
            },
            RegAllocInst::ShiftImm8 {
                op: ShiftOp::Shl,
                dst: Gpr::Rdi,
                shamt: 4,
            },
            RegAllocInst::ShiftImm8 {
                op: ShiftOp::Shr,
                dst: Gpr::Rdi,
                shamt: 1,
            },
            RegAllocInst::Bswap64Reg(Gpr::Rdi),
            RegAllocInst::Bswap64Reg(Gpr::Rdi),
            RegAllocInst::AluRR {
                op: AluOp::Band,
                dst: Gpr::Rdi,
                src: Gpr::Rdi,
            },
            RegAllocInst::AluRR {
                op: AluOp::Bxor,
                dst: Gpr::R8,
                src: Gpr::R8,
            },
            RegAllocInst::AluRI8 {
                op: AluOp::Bxor,
                dst: Gpr::Rdi,
                imm8: 0x15,
            },
            RegAllocInst::AluRI8 {
                op: AluOp::Bxor,
                dst: Gpr::Rdi,
                imm8: 0x2a,
            },
            RegAllocInst::MovRR {
                dst: Gpr::Rax,
                src: Gpr::Rdi,
            },
            RegAllocInst::Ret,
        ];
        let res = optimize_x86_stream(&prog, DEFAULT_REWRITE_STEP_BUDGET, Some(&[Gpr::Rdi]))
            .expect("x86 rewrite_opt must succeed");
        assert!(res.trace.lap_roundtrip_verified);
        assert!(res.trace.step_bound_non_increasing);
        assert!(res.trace.byte_len_non_increasing);
        assert_eq!(res.trace.ct_verified, Some(true));
        assert!(res.trace.bytes_saved() > 20);
        assert!(res.trace.insts_saved() >= 6);
    }

    #[test]
    fn a64_rewrite_opt_shrinks_and_remaps_branches_cleanly() {
        let prog = vec![
            A64Inst::Nop,
            A64Inst::AndReg {
                rd: A64Reg::X0,
                rn: A64Reg::X0,
                rm: A64Reg::X0,
            },
            A64Inst::LslImm {
                rd: A64Reg::X0,
                rn: A64Reg::X0,
                shamt: 2,
            },
            A64Inst::LslImm {
                rd: A64Reg::X0,
                rn: A64Reg::X0,
                shamt: 3,
            },
            A64Inst::AddImm {
                rd: A64Reg::X0,
                rn: A64Reg::X0,
                imm12: 5,
            },
            A64Inst::AddImm {
                rd: A64Reg::X0,
                rn: A64Reg::X0,
                imm12: 7,
            },
            A64Inst::Cbz {
                rt: A64Reg::X1,
                byte_offset: 12,
            },
            A64Inst::Nop,
            A64Inst::OrrReg {
                rd: A64Reg::X0,
                rn: A64Reg::X0,
                rm: A64Reg::X0,
            },
            A64Inst::ret_lr(),
        ];
        // X0 is secret; X1 is public (branch on X1 is CT-legal).
        let res = optimize_a64_stream(&prog, DEFAULT_REWRITE_STEP_BUDGET, Some(&[A64Reg::X0]))
            .expect("a64 rewrite_opt must succeed");
        assert!(res.trace.lap_roundtrip_verified);
        assert_eq!(res.trace.ct_verified, Some(true));
        assert_eq!(res.trace.inst_count_before, 10);
        assert_eq!(res.trace.inst_count_after, 4);
        assert_eq!(res.trace.bytes_saved(), 24);
        // CBZ target must have been remapped to point directly at `ret` (offset +4).
        assert_eq!(
            res.insts[2],
            A64Inst::Cbz {
                rt: A64Reg::X1,
                byte_offset: 4,
            }
        );
    }

    #[test]
    fn ct_verifier_rejects_secret_branch_and_secret_mem_addr_fail_closed() {
        let bad_x86_branch = [
            RegAllocInst::CmpRR {
                lhs: Gpr::Rdi,
                rhs: Gpr::Rsi,
            },
            RegAllocInst::JccRel32 {
                cc: CondCode::Eq,
                rel32: 0,
            },
            RegAllocInst::Ret,
        ];
        let err = verify_ct_no_secret_branch_or_addr(CtStreamRef::X86 {
            insts: &bad_x86_branch,
            secret_regs: &[Gpr::Rdi],
        })
        .expect_err("secret branch must be rejected");
        assert_eq!(err.kind, CtViolationKind::SecretDependentBranch);

        let bad_x86_mem = [
            RegAllocInst::LoadMemIdx {
                dst: Gpr::Rax,
                base: Gpr::Rdx,
                idx: Gpr::Rdi,
            },
            RegAllocInst::Ret,
        ];
        let err2 = verify_ct_no_secret_branch_or_addr(CtStreamRef::X86 {
            insts: &bad_x86_mem,
            secret_regs: &[Gpr::Rdi],
        })
        .expect_err("secret load index must be rejected");
        assert_eq!(err2.kind, CtViolationKind::SecretDependentMemAddr);

        let bad_a64_branch = [
            A64Inst::SubsReg {
                rd: A64Reg::XZR,
                rn: A64Reg::X0,
                rm: A64Reg::X1,
            },
            A64Inst::BCond {
                cond: A64Cond::Eq,
                byte_offset: 4,
            },
            A64Inst::ret_lr(),
        ];
        let err3 = verify_ct_no_secret_branch_or_addr(CtStreamRef::Aarch64 {
            insts: &bad_a64_branch,
            secret_regs: &[A64Reg::X0],
        })
        .expect_err("secret AArch64 B.cond must be rejected");
        assert_eq!(err3.kind, CtViolationKind::SecretDependentBranch);

        let bad_a64_addr = [
            A64Inst::LdrU64 {
                rt: A64Reg::X2,
                rn: A64Reg::X0,
                byte_offset: 0,
            },
            A64Inst::ret_lr(),
        ];
        let err4 = verify_ct_no_secret_branch_or_addr(CtStreamRef::Aarch64 {
            insts: &bad_a64_addr,
            secret_regs: &[A64Reg::X0],
        })
        .expect_err("secret AArch64 load addr must be rejected");
        assert_eq!(err4.kind, CtViolationKind::SecretDependentMemAddr);
    }

    #[test]
    fn x86_flags_dead_blocks_mov_zero_canon_before_partial_flag_ops_and_jcc() {
        let partial_ops = [
            RegAllocInst::IncReg(Gpr::Rsi),
            RegAllocInst::ShiftCl {
                op: ShiftOp::Shl,
                dst: Gpr::Rsi,
            },
            RegAllocInst::ShiftImm8 {
                op: ShiftOp::Shl,
                dst: Gpr::Rsi,
                shamt: 0,
            },
            RegAllocInst::ImulRR {
                dst: Gpr::Rsi,
                src: Gpr::Rdx,
            },
        ];
        for mid in partial_ops {
            let prog = vec![
                RegAllocInst::CmpRR {
                    lhs: Gpr::Rdi,
                    rhs: Gpr::Rdx,
                },
                RegAllocInst::MovImm64 {
                    dst: Gpr::Rax,
                    imm: 0,
                },
                mid,
                RegAllocInst::JccRel32 {
                    cc: CondCode::Ult,
                    rel32: 0,
                },
                RegAllocInst::Ret,
            ];
            let res = optimize_x86_stream(&prog, DEFAULT_REWRITE_STEP_BUDGET, None)
                .expect("optimize_x86_stream must succeed");
            assert_eq!(
                res.insts[1],
                RegAllocInst::MovImm64 {
                    dst: Gpr::Rax,
                    imm: 0,
                },
                "MovImm64(0) before {:?} + Jcc(Ult) must NOT be rewritten to XorSelf32",
                mid
            );
            assert!(
                !res.insts
                    .iter()
                    .any(|ins| matches!(ins, RegAllocInst::XorSelf32 { .. })),
                "XorSelf32 would clobber live flags across {:?}",
                mid
            );
        }

        // Positive control: when a full flag-defining `CmpRR` precedes `Jcc(Ult)`,
        // `MovImm64{0}` IS safely canonicalized to `XorSelf32`.
        let safe_prog = vec![
            RegAllocInst::MovImm64 {
                dst: Gpr::Rax,
                imm: 0,
            },
            RegAllocInst::CmpRR {
                lhs: Gpr::Rdi,
                rhs: Gpr::Rdx,
            },
            RegAllocInst::JccRel32 {
                cc: CondCode::Ult,
                rel32: 0,
            },
            RegAllocInst::Ret,
        ];
        let safe_res = optimize_x86_stream(&safe_prog, DEFAULT_REWRITE_STEP_BUDGET, None)
            .expect("safe MovImm64(0) before CmpRR must optimize");
        assert_eq!(safe_res.insts[0], RegAllocInst::XorSelf32 { dst: Gpr::Rax });
    }

    #[test]
    fn ct_verifiers_fail_closed_on_non_convergence() {
        let x86_prog = [
            RegAllocInst::MovRR {
                dst: Gpr::Rax,
                src: Gpr::Rdi,
            },
            RegAllocInst::MovRR {
                dst: Gpr::Rbx,
                src: Gpr::Rax,
            },
            RegAllocInst::Ret,
        ];
        let x86_err = verify_x86_ct_with_max_iters(&x86_prog, &[Gpr::Rdi], 1)
            .expect_err("non-convergent x86 CT fixpoint must fail closed");
        assert_eq!(x86_err.kind, CtViolationKind::AnalysisNonConvergent);
        assert!(x86_err.to_string().contains("E_CT_ANALYSIS_NON_CONVERGENT"));

        let a64_prog = [
            A64Inst::AddReg {
                rd: A64Reg::X1,
                rn: A64Reg::X0,
                rm: A64Reg::XZR,
            },
            A64Inst::AddReg {
                rd: A64Reg::X2,
                rn: A64Reg::X1,
                rm: A64Reg::XZR,
            },
            A64Inst::ret_lr(),
        ];
        let a64_err = verify_a64_ct_with_max_iters(&a64_prog, &[A64Reg::X0], 1)
            .expect_err("non-convergent AArch64 CT fixpoint must fail closed");
        assert_eq!(a64_err.kind, CtViolationKind::AnalysisNonConvergent);
        assert!(a64_err.to_string().contains("E_CT_ANALYSIS_NON_CONVERGENT"));
    }

    #[test]
    fn ct_verifier_preserves_secret_flags_across_partial_flag_ops_and_calls() {
        // 1) Partial-flag x86 instructions must NOT clear secret flags.
        let partial_ops = [
            RegAllocInst::IncReg(Gpr::R8),
            RegAllocInst::ShiftImm8 {
                op: ShiftOp::Shl,
                dst: Gpr::R8,
                shamt: 0,
            },
            RegAllocInst::ShiftCl {
                op: ShiftOp::Shl,
                dst: Gpr::R8,
            },
            RegAllocInst::ImulRR {
                dst: Gpr::R8,
                src: Gpr::R9,
            },
        ];
        for mid in partial_ops {
            let prog = [
                RegAllocInst::CmpRR {
                    lhs: Gpr::Rdi,
                    rhs: Gpr::Rsi,
                },
                mid,
                RegAllocInst::JccRel32 {
                    cc: CondCode::Ult,
                    rel32: 0,
                },
                RegAllocInst::Ret,
            ];
            let err = verify_x86_ct_no_secret_branch_or_addr(&prog, &[Gpr::Rdi])
                .expect_err("secret flags surviving partial-flag instruction must be rejected");
            assert_eq!(err.kind, CtViolationKind::SecretDependentBranch);
        }

        // 2) x86 CallRel32 includes SysV R8/R9 and propagates into caller-saved regs & flags.
        let x86_r8_call_addr = [
            RegAllocInst::CallRel32 { rel32: 0 },
            RegAllocInst::LoadMemDisp {
                width: crate::x86_typed::MemWidth::U64,
                dst: Gpr::Rax,
                base: Gpr::R10,
                disp: crate::x86_typed::DispKind::Disp8(0),
            },
            RegAllocInst::Ret,
        ];
        let err_r8 = verify_x86_ct_no_secret_branch_or_addr(&x86_r8_call_addr, &[Gpr::R8])
            .expect_err("secret SysV arg R8 across CallRel32 must taint caller-saved R10");
        assert_eq!(err_r8.kind, CtViolationKind::SecretDependentMemAddr);

        let x86_r9_call_flags = [
            RegAllocInst::CallRel32 { rel32: 0 },
            RegAllocInst::JccRel32 {
                cc: CondCode::Eq,
                rel32: 0,
            },
            RegAllocInst::Ret,
        ];
        let err_r9 = verify_x86_ct_no_secret_branch_or_addr(&x86_r9_call_flags, &[Gpr::R9])
            .expect_err("secret SysV arg R9 across CallRel32 must taint flags");
        assert_eq!(err_r9.kind, CtViolationKind::SecretDependentBranch);

        // Prior secret flags must NOT be cleared across a call with public args.
        let x86_prior_flags_call = [
            RegAllocInst::CmpRR {
                lhs: Gpr::Rdi,
                rhs: Gpr::Rsi,
            },
            RegAllocInst::MovImm64 {
                dst: Gpr::Rdi,
                imm: 0,
            },
            RegAllocInst::CallRel32 { rel32: 0 },
            RegAllocInst::JccRel32 {
                cc: CondCode::Eq,
                rel32: 0,
            },
            RegAllocInst::Ret,
        ];
        let err_pf = verify_x86_ct_no_secret_branch_or_addr(&x86_prior_flags_call, &[Gpr::Rdi])
            .expect_err("CallRel32 must not clear pre-existing secret flags");
        assert_eq!(err_pf.kind, CtViolationKind::SecretDependentBranch);

        // 3) AArch64 Bl includes AAPCS64 X0..X7, taints caller-saved X0..=X18, and preserves flags.
        let a64_x7_call_addr = [
            A64Inst::Bl { byte_offset: 8 },
            A64Inst::LdrU64 {
                rt: A64Reg::X0,
                rn: A64Reg::X11,
                byte_offset: 0,
            },
            A64Inst::ret_lr(),
        ];
        let err_x7 = verify_a64_ct_no_secret_branch_or_addr(&a64_x7_call_addr, &[A64Reg::X7])
            .expect_err("secret AAPCS64 arg X7 across Bl must taint caller-saved X11");
        assert_eq!(err_x7.kind, CtViolationKind::SecretDependentMemAddr);

        let a64_prior_flags_call = [
            A64Inst::SubsReg {
                rd: A64Reg::XZR,
                rn: A64Reg::X0,
                rm: A64Reg::X1,
            },
            A64Inst::Movz {
                rd: A64Reg::X0,
                imm16: 0,
                hw: 0,
            },
            A64Inst::Bl { byte_offset: 8 },
            A64Inst::BCond {
                cond: A64Cond::Eq,
                byte_offset: 4,
            },
            A64Inst::ret_lr(),
        ];
        let err_a64_pf =
            verify_a64_ct_no_secret_branch_or_addr(&a64_prior_flags_call, &[A64Reg::X0])
                .expect_err("Bl must not clear pre-existing secret NZCV flags");
        assert_eq!(err_a64_pf.kind, CtViolationKind::SecretDependentBranch);
    }

    #[test]
    fn a64_ct_verifier_distinguishes_sp_position_from_xzr_position() {
        // Copying secret X0 into SP via `AddImm` and loading from [SP] MUST be rejected!
        let bad_sp_load = [
            A64Inst::AddImm {
                rd: A64Reg::SP,
                rn: A64Reg::X0,
                imm12: 0,
            },
            A64Inst::LdrU64 {
                rt: A64Reg::X2,
                rn: A64Reg::SP,
                byte_offset: 0,
            },
            A64Inst::ret_lr(),
        ];
        let err_sp_load = verify_a64_ct_no_secret_branch_or_addr(&bad_sp_load, &[A64Reg::X0])
            .expect_err("load via secret-tainted SP must be rejected");
        assert_eq!(err_sp_load.kind, CtViolationKind::SecretDependentMemAddr);

        // Comparing secret-tainted SP via `SubsImm { rd: XZR, rn: SP, .. }` and branching MUST fail!
        let bad_sp_branch = [
            A64Inst::SubImm {
                rd: A64Reg::SP,
                rn: A64Reg::X0,
                imm12: 16,
            },
            A64Inst::SubsImm {
                rd: A64Reg::XZR,
                rn: A64Reg::SP,
                imm12: 0,
            },
            A64Inst::BCond {
                cond: A64Cond::Eq,
                byte_offset: 4,
            },
            A64Inst::ret_lr(),
        ];
        let err_sp_br = verify_a64_ct_no_secret_branch_or_addr(&bad_sp_branch, &[A64Reg::X0])
            .expect_err("branch on secret-tainted SP via SubsImm must be rejected");
        assert_eq!(err_sp_br.kind, CtViolationKind::SecretDependentBranch);

        // Positive control: reading `XZR` in a zero-register position (`AddReg`) stays public 0
        // even when `SP` is marked secret.
        let safe_xzr_read = [
            A64Inst::AddReg {
                rd: A64Reg::X2,
                rn: A64Reg::XZR,
                rm: A64Reg::XZR,
            },
            A64Inst::Cbz {
                rt: A64Reg::X2,
                byte_offset: 4,
            },
            A64Inst::ret_lr(),
        ];
        verify_a64_ct_no_secret_branch_or_addr(&safe_xzr_read, &[A64Reg::SP])
            .expect("XZR in zero-register position must remain public 0 distinct from SP");
    }

    #[test]
    fn optimize_a64_stream_preserves_pc_relative_adr_and_adrp_offsets() {
        let prog_adr = vec![
            A64Inst::Nop,
            A64Inst::Adr {
                rd: A64Reg::X0,
                byte_offset: 8,
            },
            A64Inst::AddImm {
                rd: A64Reg::X1,
                rn: A64Reg::X1,
                imm12: 0,
            },
            A64Inst::ret_lr(),
        ];
        let res_adr = optimize_a64_stream(&prog_adr, DEFAULT_REWRITE_STEP_BUDGET, None)
            .expect("optimize_a64_stream with Adr must succeed without shifting PCs");
        assert_eq!(res_adr.insts, prog_adr);
        assert_eq!(res_adr.trace.insts_saved(), 0);
        assert_eq!(res_adr.trace.bytes_saved(), 0);

        let prog_adrp = vec![
            A64Inst::Nop,
            A64Inst::Adrp {
                rd: A64Reg::X0,
                page_offset: 1,
            },
            A64Inst::Nop,
            A64Inst::ret_lr(),
        ];
        let res_adrp = optimize_a64_stream(&prog_adrp, DEFAULT_REWRITE_STEP_BUDGET, None)
            .expect("optimize_a64_stream with Adrp must succeed without shifting PCs");
        assert_eq!(res_adrp.insts, prog_adrp);
        assert_eq!(res_adrp.trace.insts_saved(), 0);
        assert_eq!(res_adrp.trace.bytes_saved(), 0);
    }
}
