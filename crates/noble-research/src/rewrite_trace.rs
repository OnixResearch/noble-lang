//! Content-addressed peephole rewrite rule store, deterministic trace replay,
//! layout/resource checking, and separate sound constant-time validation.
//!
//! Strictly out of the TCB (`noble-research`):
//! - Zero e-graphs inside `noble-pcc` (and zero e-graphs in trace replay itself).
//! - Each proved `RewriteRule` is stored with its Lean theorem export digest under
//!   a BLAKE3 content-addressed `RuleId = BLAKE3("noble-rewrite-rule/v1", ...)`.
//! - Traces are pure sequences of `(offset, rule_id)` steps replayed deterministically
//!   with explicit side-condition verification (`noInternalJumpTarget`, `flagsDeadAfter`,
//!   `scratchRegDead`), jump-target relocation, resource non-regression, layout validation,
//!   and separate 2-run constant-time validation over the final optimized instruction stream.
//! - Mirrors `verification/gpu-lower/proofs/NobleRewriteTrace.lean` 1-to-1.

use std::collections::BTreeMap;
use std::fmt;

use serde::{Deserialize, Serialize};

/// Domain separation prefix for content-addressed rewrite rules (`noble-rewrite-rule/v1`).
pub const REWRITE_RULE_DOMAIN: &str = "noble-rewrite-rule/v1";

/// All 16 System V AMD64 general-purpose registers (hardware encoding order `0..15`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum Gpr {
    Rax,
    Rcx,
    Rdx,
    Rbx,
    Rsp,
    Rbp,
    Rsi,
    Rdi,
    R8,
    R9,
    R10,
    R11,
    R12,
    R13,
    R14,
    R15,
}

impl Gpr {
    pub const ALL: [Gpr; 16] = [
        Gpr::Rax,
        Gpr::Rcx,
        Gpr::Rdx,
        Gpr::Rbx,
        Gpr::Rsp,
        Gpr::Rbp,
        Gpr::Rsi,
        Gpr::Rdi,
        Gpr::R8,
        Gpr::R9,
        Gpr::R10,
        Gpr::R11,
        Gpr::R12,
        Gpr::R13,
        Gpr::R14,
        Gpr::R15,
    ];

    pub const fn enc(self) -> u8 {
        match self {
            Gpr::Rax => 0,
            Gpr::Rcx => 1,
            Gpr::Rdx => 2,
            Gpr::Rbx => 3,
            Gpr::Rsp => 4,
            Gpr::Rbp => 5,
            Gpr::Rsi => 6,
            Gpr::Rdi => 7,
            Gpr::R8 => 8,
            Gpr::R9 => 9,
            Gpr::R10 => 10,
            Gpr::R11 => 11,
            Gpr::R12 => 12,
            Gpr::R13 => 13,
            Gpr::R14 => 14,
            Gpr::R15 => 15,
        }
    }

    pub const fn low3(self) -> u8 {
        self.enc() & 7
    }

    pub const fn is_ext(self) -> bool {
        self.enc() >= 8
    }

    /// System V AMD64 preserved registers (`rbx, rbp, r12..r15, rsp`).
    pub const fn is_sysv_preserved(self) -> bool {
        matches!(
            self,
            Gpr::Rbx | Gpr::Rbp | Gpr::R12 | Gpr::R13 | Gpr::R14 | Gpr::R15 | Gpr::Rsp
        )
    }
}

/// x86-64 condition codes matching `X86_64RegAllocSem.CondCode`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum CondCode {
    Eq,
    Ne,
    Ult,
    Uge,
    Ule,
    Ugt,
    Slt,
    Sge,
    Sle,
    Sgt,
}

impl CondCode {
    pub const fn tag(self) -> u8 {
        match self {
            CondCode::Eq => 0,
            CondCode::Ne => 1,
            CondCode::Ult => 2,
            CondCode::Uge => 3,
            CondCode::Ule => 4,
            CondCode::Ugt => 5,
            CondCode::Slt => 6,
            CondCode::Sge => 7,
            CondCode::Sle => 8,
            CondCode::Sgt => 9,
        }
    }
}

/// Core x86-64 instruction subset matching `NobleRewriteTrace.CoreInsn` 1-to-1.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum CoreInsn {
    MovRR { dst: Gpr, src: Gpr },
    MovImm { dst: Gpr, imm: u64 },
    AddRR { dst: Gpr, src: Gpr },
    AddImm { dst: Gpr, imm: u64 },
    XorRR { dst: Gpr, src: Gpr },
    OrRR { dst: Gpr, src: Gpr },
    AndRR { dst: Gpr, src: Gpr },
    ShlImm { dst: Gpr, shamt: u8 },
    ShrImm { dst: Gpr, shamt: u8 },
    ShlOneCompact { dst: Gpr },
    RolImm { dst: Gpr, shamt: u8 },
    CmpRR { lhs: Gpr, rhs: Gpr },
    CmpImm { lhs: Gpr, imm: u64 },
    TestSelf { reg: Gpr },
    Cmov { cc: CondCode, dst: Gpr, src: Gpr },
    Jcc { cc: CondCode, target_idx: usize },
    Jmp { target_idx: usize },
    Load64 { dst: Gpr, addr_reg: Gpr },
    Store64 { addr_reg: Gpr, val_reg: Gpr },
    PushReg { reg: Gpr },
    PopReg { reg: Gpr },
    Ret,
}

impl CoreInsn {
    /// Exact x86-64 encoded byte length matching `NobleRewriteTrace.insnByteLen`.
    pub const fn byte_len(self) -> usize {
        match self {
            CoreInsn::MovRR { .. }
            | CoreInsn::AddRR { .. }
            | CoreInsn::XorRR { .. }
            | CoreInsn::OrRR { .. }
            | CoreInsn::AndRR { .. }
            | CoreInsn::ShlOneCompact { .. }
            | CoreInsn::CmpRR { .. }
            | CoreInsn::TestSelf { .. } => 3,
            CoreInsn::MovImm { .. } => 10,
            CoreInsn::AddImm { imm, .. } | CoreInsn::CmpImm { imm, .. } => {
                if imm == 0 {
                    4
                } else {
                    7
                }
            }
            CoreInsn::ShlImm { .. } | CoreInsn::ShrImm { .. } | CoreInsn::Cmov { .. } => 4,
            CoreInsn::RolImm { shamt, .. } => {
                if shamt == 1 {
                    3
                } else {
                    4
                }
            }
            CoreInsn::Jcc { .. } => 6,
            CoreInsn::Jmp { .. } => 5,
            CoreInsn::Load64 { addr_reg, .. } | CoreInsn::Store64 { addr_reg, .. } => {
                if addr_reg.low3() == 4 || addr_reg.low3() == 5 {
                    4
                } else {
                    3
                }
            }
            CoreInsn::PushReg { reg } | CoreInsn::PopReg { reg } => {
                if reg.is_ext() {
                    2
                } else {
                    1
                }
            }
            CoreInsn::Ret => 1,
        }
    }

    /// Straight-line pure register instruction (eligible inside a peephole window).
    pub const fn is_straight_line_pure(self) -> bool {
        matches!(
            self,
            CoreInsn::MovRR { .. }
                | CoreInsn::MovImm { .. }
                | CoreInsn::AddRR { .. }
                | CoreInsn::AddImm { .. }
                | CoreInsn::XorRR { .. }
                | CoreInsn::OrRR { .. }
                | CoreInsn::AndRR { .. }
                | CoreInsn::ShlImm { .. }
                | CoreInsn::ShrImm { .. }
                | CoreInsn::ShlOneCompact { .. }
                | CoreInsn::RolImm { .. }
        )
    }

    pub const fn reads_flags(self) -> bool {
        matches!(self, CoreInsn::Cmov { .. } | CoreInsn::Jcc { .. })
    }

    pub const fn writes_or_clobbers_flags(self) -> bool {
        matches!(
            self,
            CoreInsn::AddRR { .. }
                | CoreInsn::AddImm { .. }
                | CoreInsn::XorRR { .. }
                | CoreInsn::OrRR { .. }
                | CoreInsn::AndRR { .. }
                | CoreInsn::ShlImm { .. }
                | CoreInsn::ShrImm { .. }
                | CoreInsn::ShlOneCompact { .. }
                | CoreInsn::RolImm { .. }
                | CoreInsn::CmpRR { .. }
                | CoreInsn::CmpImm { .. }
                | CoreInsn::TestSelf { .. }
        )
    }

    pub const fn reads_reg(self, r: Gpr) -> bool {
        match self {
            CoreInsn::MovRR { src, .. } => src.enc() == r.enc(),
            CoreInsn::MovImm { .. } | CoreInsn::Jcc { .. } | CoreInsn::Jmp { .. } => false,
            CoreInsn::AddRR { dst, src }
            | CoreInsn::XorRR { dst, src }
            | CoreInsn::OrRR { dst, src }
            | CoreInsn::AndRR { dst, src }
            | CoreInsn::Cmov { dst, src, .. } => dst.enc() == r.enc() || src.enc() == r.enc(),
            CoreInsn::AddImm { dst, .. }
            | CoreInsn::ShlImm { dst, .. }
            | CoreInsn::ShrImm { dst, .. }
            | CoreInsn::ShlOneCompact { dst }
            | CoreInsn::RolImm { dst, .. } => dst.enc() == r.enc(),
            CoreInsn::CmpRR { lhs, rhs } => lhs.enc() == r.enc() || rhs.enc() == r.enc(),
            CoreInsn::CmpImm { lhs, .. } => lhs.enc() == r.enc(),
            CoreInsn::TestSelf { reg } => reg.enc() == r.enc(),
            CoreInsn::Load64 { addr_reg, .. } => addr_reg.enc() == r.enc(),
            CoreInsn::Store64 { addr_reg, val_reg } => {
                addr_reg.enc() == r.enc() || val_reg.enc() == r.enc()
            }
            CoreInsn::PushReg { reg } => reg.enc() == r.enc() || r.enc() == Gpr::Rsp.enc(),
            CoreInsn::PopReg { .. } => r.enc() == Gpr::Rsp.enc(),
            CoreInsn::Ret => r.enc() == Gpr::Rax.enc() || r.is_sysv_preserved(),
        }
    }

    pub const fn kills_reg(self, r: Gpr) -> bool {
        match self {
            CoreInsn::MovRR { dst, src } => dst.enc() == r.enc() && src.enc() != r.enc(),
            CoreInsn::MovImm { dst, .. } => dst.enc() == r.enc(),
            CoreInsn::Load64 { dst, addr_reg } => dst.enc() == r.enc() && addr_reg.enc() != r.enc(),
            CoreInsn::PopReg { reg } => reg.enc() == r.enc() && r.enc() != Gpr::Rsp.enc(),
            _ => false,
        }
    }

    fn hash_into(&self, hasher: &mut blake3::Hasher) {
        match *self {
            CoreInsn::MovRR { dst, src } => {
                hasher.update(&[0, dst.enc(), src.enc()]);
            }
            CoreInsn::MovImm { dst, imm } => {
                hasher.update(&[1, dst.enc()]);
                hasher.update(&imm.to_le_bytes());
            }
            CoreInsn::AddRR { dst, src } => {
                hasher.update(&[2, dst.enc(), src.enc()]);
            }
            CoreInsn::AddImm { dst, imm } => {
                hasher.update(&[3, dst.enc()]);
                hasher.update(&imm.to_le_bytes());
            }
            CoreInsn::XorRR { dst, src } => {
                hasher.update(&[4, dst.enc(), src.enc()]);
            }
            CoreInsn::OrRR { dst, src } => {
                hasher.update(&[5, dst.enc(), src.enc()]);
            }
            CoreInsn::AndRR { dst, src } => {
                hasher.update(&[6, dst.enc(), src.enc()]);
            }
            CoreInsn::ShlImm { dst, shamt } => {
                hasher.update(&[7, dst.enc(), shamt]);
            }
            CoreInsn::ShrImm { dst, shamt } => {
                hasher.update(&[8, dst.enc(), shamt]);
            }
            CoreInsn::ShlOneCompact { dst } => {
                hasher.update(&[9, dst.enc()]);
            }
            CoreInsn::RolImm { dst, shamt } => {
                hasher.update(&[10, dst.enc(), shamt]);
            }
            CoreInsn::CmpRR { lhs, rhs } => {
                hasher.update(&[11, lhs.enc(), rhs.enc()]);
            }
            CoreInsn::CmpImm { lhs, imm } => {
                hasher.update(&[12, lhs.enc()]);
                hasher.update(&imm.to_le_bytes());
            }
            CoreInsn::TestSelf { reg } => {
                hasher.update(&[13, reg.enc()]);
            }
            CoreInsn::Cmov { cc, dst, src } => {
                hasher.update(&[14, cc.tag(), dst.enc(), src.enc()]);
            }
            CoreInsn::Jcc { cc, target_idx } => {
                hasher.update(&[15, cc.tag()]);
                hasher.update(&(target_idx as u64).to_le_bytes());
            }
            CoreInsn::Jmp { target_idx } => {
                hasher.update(&[16]);
                hasher.update(&(target_idx as u64).to_le_bytes());
            }
            CoreInsn::Load64 { dst, addr_reg } => {
                hasher.update(&[17, dst.enc(), addr_reg.enc()]);
            }
            CoreInsn::Store64 { addr_reg, val_reg } => {
                hasher.update(&[18, addr_reg.enc(), val_reg.enc()]);
            }
            CoreInsn::PushReg { reg } => {
                hasher.update(&[19, reg.enc()]);
            }
            CoreInsn::PopReg { reg } => {
                hasher.update(&[20, reg.enc()]);
            }
            CoreInsn::Ret => {
                hasher.update(&[21]);
            }
        }
    }
}

/// Total encoded byte length of a program.
pub fn program_byte_len(prog: &[CoreInsn]) -> usize {
    prog.iter().map(|ins| ins.byte_len()).sum()
}

/// Byte offset (fetch PC) of instruction index `pc` in `prog`.
pub fn byte_offset(prog: &[CoreInsn], pc: usize) -> usize {
    prog.iter().take(pc).map(|ins| ins.byte_len()).sum()
}

/// Secrecy taint label (`Pub` = public, `Sec` = secret).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum SecrecyLabel {
    Pub,
    Sec,
}

impl SecrecyLabel {
    pub const fn join(self, other: Self) -> Self {
        match (self, other) {
            (SecrecyLabel::Pub, SecrecyLabel::Pub) => SecrecyLabel::Pub,
            _ => SecrecyLabel::Sec,
        }
    }

    pub const fn le(self, other: Self) -> bool {
        match (self, other) {
            (SecrecyLabel::Pub, _) | (SecrecyLabel::Sec, SecrecyLabel::Sec) => true,
            (SecrecyLabel::Sec, SecrecyLabel::Pub) => false,
        }
    }
}

/// Explicit checkable side conditions on a peephole rewrite rule.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct RewriteSideCond {
    pub no_internal_jump_target: bool,
    pub flags_dead_after: bool,
    pub scratch_reg_dead: Option<Gpr>,
}

/// Content-addressed BLAKE3 rule identifier (`BLAKE3("noble-rewrite-rule/v1", ...)`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct RuleId([u8; 32]);

impl RuleId {
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }

    pub fn to_hex(&self) -> String {
        let mut s = String::with_capacity(64);
        for b in self.0 {
            use std::fmt::Write as _;
            let _ = write!(&mut s, "{b:02x}");
        }
        s
    }

    pub fn from_bytes(bytes: [u8; 32]) -> Self {
        Self(bytes)
    }
}

impl fmt::Debug for RuleId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "RuleId({})", self.to_hex())
    }
}

impl fmt::Display for RuleId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.to_hex())
    }
}

/// Fail-closed error codes for rule-store validation, trace replay, layout/resource checks,
/// and separate constant-time validation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RewriteError {
    UnknownRuleId {
        rule_id: RuleId,
    },
    RuleDigestMismatch {
        expected: RuleId,
        actual: RuleId,
    },
    EmptyPattern {
        rule_name: String,
    },
    NonStraightLineRule {
        rule_name: String,
    },
    OutOfBounds {
        offset: usize,
        pat_len: usize,
        prog_len: usize,
    },
    PatternMismatch {
        offset: usize,
        rule_name: String,
    },
    InteriorJumpTarget {
        jump_pc: usize,
        target: usize,
        window_start: usize,
        window_end: usize,
    },
    FlagsLive {
        after_pc: usize,
    },
    ScratchRegLive {
        reg: Gpr,
        after_pc: usize,
    },
    ResourceRegression {
        orig_insns: usize,
        opt_insns: usize,
        orig_bytes: usize,
        opt_bytes: usize,
    },
    LayoutInvalid {
        reason: String,
    },
    CtSecretBranch {
        pc: usize,
        byte_pc: usize,
    },
    CtSecretMemAddr {
        pc: usize,
        byte_pc: usize,
        reg: Gpr,
    },
}

impl RewriteError {
    /// Stable machine-checkable error code string.
    pub const fn code(&self) -> &'static str {
        match self {
            RewriteError::UnknownRuleId { .. } => "E_REWRITE_UNKNOWN_RULE_ID",
            RewriteError::RuleDigestMismatch { .. } => "E_REWRITE_RULE_DIGEST_MISMATCH",
            RewriteError::EmptyPattern { .. } => "E_REWRITE_EMPTY_PATTERN",
            RewriteError::NonStraightLineRule { .. } => "E_REWRITE_NON_STRAIGHTLINE_RULE",
            RewriteError::OutOfBounds { .. } => "E_REWRITE_OUT_OF_BOUNDS",
            RewriteError::PatternMismatch { .. } => "E_REWRITE_PATTERN_MISMATCH",
            RewriteError::InteriorJumpTarget { .. } => "E_REWRITE_INTERIOR_JUMP_TARGET",
            RewriteError::FlagsLive { .. } => "E_REWRITE_FLAGS_LIVE",
            RewriteError::ScratchRegLive { .. } => "E_REWRITE_SCRATCH_REG_LIVE",
            RewriteError::ResourceRegression { .. } => "E_REWRITE_RESOURCE_REGRESSION",
            RewriteError::LayoutInvalid { .. } => "E_REWRITE_LAYOUT_INVALID",
            RewriteError::CtSecretBranch { .. } => "E_REWRITE_CT_SECRET_BRANCH",
            RewriteError::CtSecretMemAddr { .. } => "E_REWRITE_CT_SECRET_MEM_ADDR",
        }
    }
}

impl fmt::Display for RewriteError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {:?}", self.code(), self)
    }
}

impl std::error::Error for RewriteError {}

/// A proved peephole rewrite rule stored with its Lean theorem export digest and
/// content-addressed `RuleId`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct RewriteRuleEntry {
    pub name: String,
    pub pattern: Vec<CoreInsn>,
    pub replacement: Vec<CoreInsn>,
    pub side_cond: RewriteSideCond,
    pub lean_module: String,
    pub lean_theorem: String,
    pub theorem_export_digest: String,
    pub rule_id: RuleId,
}

impl RewriteRuleEntry {
    /// Compute canonical domain-separated BLAKE3 rule ID (`noble-rewrite-rule/v1`).
    /// Uses exhaustive destructuring with zero `..` wildcards so adding any field is
    /// a compile-time error unless included in the digest.
    pub fn compute_rule_id(&self) -> RuleId {
        let Self {
            name,
            pattern,
            replacement,
            side_cond:
                RewriteSideCond {
                    no_internal_jump_target,
                    flags_dead_after,
                    scratch_reg_dead,
                },
            lean_module,
            lean_theorem,
            theorem_export_digest,
            rule_id: _,
        } = self;

        let mut hasher = blake3::Hasher::new();
        hasher.update(REWRITE_RULE_DOMAIN.as_bytes());
        hasher.update(&[0u8]);

        hash_str(&mut hasher, name);
        hasher.update(&(pattern.len() as u64).to_le_bytes());
        for ins in pattern {
            ins.hash_into(&mut hasher);
        }
        hasher.update(&(replacement.len() as u64).to_le_bytes());
        for ins in replacement {
            ins.hash_into(&mut hasher);
        }
        hasher.update(&[u8::from(*no_internal_jump_target), u8::from(*flags_dead_after)]);
        match scratch_reg_dead {
            None => {
                hasher.update(&[0u8]);
            }
            Some(g) => {
                hasher.update(&[1u8, g.enc()]);
            }
        }
        hash_str(&mut hasher, lean_module);
        hash_str(&mut hasher, lean_theorem);
        hash_str(&mut hasher, theorem_export_digest);

        RuleId(*hasher.finalize().as_bytes())
    }

    /// Construct a canonical `RewriteRuleEntry` with its computed `RuleId`.
    pub fn new(
        name: impl Into<String>,
        pattern: Vec<CoreInsn>,
        replacement: Vec<CoreInsn>,
        side_cond: RewriteSideCond,
        lean_module: impl Into<String>,
        lean_theorem: impl Into<String>,
        theorem_export_digest: impl Into<String>,
    ) -> Self {
        let mut entry = Self {
            name: name.into(),
            pattern,
            replacement,
            side_cond,
            lean_module: lean_module.into(),
            lean_theorem: lean_theorem.into(),
            theorem_export_digest: theorem_export_digest.into(),
            rule_id: RuleId([0u8; 32]),
        };
        entry.rule_id = entry.compute_rule_id();
        entry
    }

    /// Proved Rule 1 (`FusedPeephole::Rol64Imm`):
    /// `(mov tmp, r; shl r, k; shr tmp, 64-k; or r, tmp) -> rol r, k`.
    pub fn rule_shift_or_to_rol(
        r: Gpr,
        tmp: Gpr,
        k: u8,
        theorem_export_digest: impl Into<String>,
    ) -> Self {
        Self::new(
            "ruleShiftOrToRol",
            vec![
                CoreInsn::MovRR { dst: tmp, src: r },
                CoreInsn::ShlImm { dst: r, shamt: k },
                CoreInsn::ShrImm {
                    dst: tmp,
                    shamt: 64u8.wrapping_sub(k),
                },
                CoreInsn::OrRR { dst: r, src: tmp },
            ],
            vec![CoreInsn::RolImm { dst: r, shamt: k }],
            RewriteSideCond {
                no_internal_jump_target: true,
                flags_dead_after: false,
                scratch_reg_dead: Some(tmp),
            },
            "NobleRewriteTrace",
            "NobleRewriteTrace.ruleShiftOrToRol_sound",
            theorem_export_digest,
        )
    }

    /// Proved Rule 2 (compact shift-by-1 encoding):
    /// `shl r, 1` (4-byte `REX.W C1 /4 01`) -> `shlOneCompact r` (3-byte `REX.W D1 /4`).
    pub fn rule_shift_by_one_compact(
        r: Gpr,
        theorem_export_digest: impl Into<String>,
    ) -> Self {
        Self::new(
            "ruleShiftByOneCompact",
            vec![CoreInsn::ShlImm { dst: r, shamt: 1 }],
            vec![CoreInsn::ShlOneCompact { dst: r }],
            RewriteSideCond {
                no_internal_jump_target: true,
                flags_dead_after: false,
                scratch_reg_dead: None,
            },
            "NobleRewriteTrace",
            "NobleRewriteTrace.ruleShiftByOneCompact_sound",
            theorem_export_digest,
        )
    }

    /// Proved Rule 3 (dead-flag identity elimination):
    /// `add r, 0` (when `flagsDeadAfter`) -> `[]`.
    pub fn rule_add_zero_elim(r: Gpr, theorem_export_digest: impl Into<String>) -> Self {
        Self::new(
            "ruleAddZeroElim",
            vec![CoreInsn::AddImm { dst: r, imm: 0 }],
            vec![],
            RewriteSideCond {
                no_internal_jump_target: true,
                flags_dead_after: true,
                scratch_reg_dead: None,
            },
            "NobleRewriteTrace",
            "NobleRewriteTrace.ruleAddZeroElim_sound",
            theorem_export_digest,
        )
    }
}

fn hash_str(hasher: &mut blake3::Hasher, s: &str) {
    hasher.update(&(s.len() as u64).to_le_bytes());
    hasher.update(s.as_bytes());
}

/// Content-addressed store of proved peephole rewrite rules indexed by `RuleId`.
#[derive(Clone, Debug, Default)]
pub struct RewriteRuleStore {
    entries: BTreeMap<RuleId, RewriteRuleEntry>,
}

impl RewriteRuleStore {
    pub fn new() -> Self {
        Self {
            entries: BTreeMap::new(),
        }
    }

    /// Insert a rule entry after verifying its `rule_id` digest matches its canonical contents.
    pub fn insert(&mut self, entry: RewriteRuleEntry) -> Result<RuleId, RewriteError> {
        let computed = entry.compute_rule_id();
        if computed != entry.rule_id {
            return Err(RewriteError::RuleDigestMismatch {
                expected: computed,
                actual: entry.rule_id,
            });
        }
        if entry.pattern.is_empty() {
            return Err(RewriteError::EmptyPattern {
                rule_name: entry.name,
            });
        }
        let id = entry.rule_id;
        self.entries.insert(id, entry);
        Ok(id)
    }

    /// Look up a rule by `RuleId`, re-verifying content-addressed digest integrity.
    pub fn get(&self, id: &RuleId) -> Result<&RewriteRuleEntry, RewriteError> {
        let entry = self
            .entries
            .get(id)
            .ok_or(RewriteError::UnknownRuleId { rule_id: *id })?;
        let computed = entry.compute_rule_id();
        if computed != *id || computed != entry.rule_id {
            return Err(RewriteError::RuleDigestMismatch {
                expected: computed,
                actual: *id,
            });
        }
        Ok(entry)
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }
}

/// Single deterministic rewrite trace step referencing a proved rule by content-addressed `RuleId`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct RewriteStep {
    pub offset: usize,
    pub rule_id: RuleId,
}

/// Outcome of a full trace replay + resource + layout + constant-time gate run.
/// Intentionally does NOT derive `Deserialize` (constructible only via `replay_and_validate_trace`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReplayOutcome {
    opt_prog: Vec<CoreInsn>,
    orig_insns: usize,
    opt_insns: usize,
    orig_bytes: usize,
    opt_bytes: usize,
    applied_rules: Vec<RuleId>,
}

impl ReplayOutcome {
    pub fn opt_prog(&self) -> &[CoreInsn] {
        &self.opt_prog
    }

    pub const fn orig_insns(&self) -> usize {
        self.orig_insns
    }

    pub const fn opt_insns(&self) -> usize {
        self.opt_insns
    }

    pub const fn orig_bytes(&self) -> usize {
        self.orig_bytes
    }

    pub const fn opt_bytes(&self) -> usize {
        self.opt_bytes
    }

    pub fn applied_rules(&self) -> &[RuleId] {
        &self.applied_rules
    }
}

/// Relocate an instruction index after replacing `[off, off + pat_len)` with `repl_len` insns.
pub const fn relocate_index(off: usize, pat_len: usize, repl_len: usize, idx: usize) -> usize {
    if idx <= off {
        idx
    } else {
        idx - pat_len + repl_len
    }
}

/// Relocate embedded jump targets inside an instruction.
pub const fn relocate_insn(
    off: usize,
    pat_len: usize,
    repl_len: usize,
    ins: CoreInsn,
) -> CoreInsn {
    match ins {
        CoreInsn::Jcc { cc, target_idx } => CoreInsn::Jcc {
            cc,
            target_idx: relocate_index(off, pat_len, repl_len, target_idx),
        },
        CoreInsn::Jmp { target_idx } => CoreInsn::Jmp {
            target_idx: relocate_index(off, pat_len, repl_len, target_idx),
        },
        other => other,
    }
}

fn flag_dead_step_ok(prog: &[CoreInsn], inv: &[bool], pc: usize) -> bool {
    let Some(&ins) = prog.get(pc) else {
        return false;
    };
    if ins.reads_flags() {
        return false;
    }
    if ins == CoreInsn::Ret || ins.writes_or_clobbers_flags() {
        return true;
    }
    match ins {
        CoreInsn::Jmp { target_idx } => inv.get(target_idx).copied().unwrap_or(false),
        _ => inv.get(pc + 1).copied().unwrap_or(false),
    }
}

fn check_flags_dead_inv(prog: &[CoreInsn], inv: &[bool]) -> bool {
    if inv.len() != prog.len() {
        return false;
    }
    (0..prog.len()).all(|pc| !inv[pc] || flag_dead_step_ok(prog, inv, pc))
}

/// Greatest-fixpoint backward flag-deadness check matching `NobleRewriteTrace.flagsDeadAfter`.
pub fn flags_dead_after(prog: &[CoreInsn], after_pc: usize) -> bool {
    let mut inv = vec![true; prog.len()];
    for _ in 0..=prog.len() {
        let next: Vec<bool> = (0..prog.len())
            .map(|pc| inv[pc] && flag_dead_step_ok(prog, &inv, pc))
            .collect();
        if next == inv {
            break;
        }
        inv = next;
    }
    check_flags_dead_inv(prog, &inv) && inv.get(after_pc).copied().unwrap_or(false)
}

fn reg_dead_step_ok(prog: &[CoreInsn], r: Gpr, inv: &[bool], pc: usize) -> bool {
    let Some(&ins) = prog.get(pc) else {
        return false;
    };
    if ins.reads_reg(r) {
        return false;
    }
    if ins == CoreInsn::Ret || ins.kills_reg(r) {
        return true;
    }
    match ins {
        CoreInsn::Jmp { target_idx } => inv.get(target_idx).copied().unwrap_or(false),
        CoreInsn::Jcc { target_idx, .. } => {
            inv.get(target_idx).copied().unwrap_or(false)
                && inv.get(pc + 1).copied().unwrap_or(false)
        }
        _ => inv.get(pc + 1).copied().unwrap_or(false),
    }
}

fn check_reg_dead_inv(prog: &[CoreInsn], r: Gpr, inv: &[bool]) -> bool {
    if r == Gpr::Rax || r.is_sysv_preserved() || inv.len() != prog.len() {
        return false;
    }
    (0..prog.len()).all(|pc| !inv[pc] || reg_dead_step_ok(prog, r, inv, pc))
}

/// Greatest-fixpoint backward scratch-register deadness check matching
/// `NobleRewriteTrace.scratchRegDead`.
pub fn scratch_reg_dead(prog: &[CoreInsn], r: Gpr, after_pc: usize) -> bool {
    let mut inv = vec![true; prog.len()];
    for _ in 0..=prog.len() {
        let next: Vec<bool> = (0..prog.len())
            .map(|pc| inv[pc] && reg_dead_step_ok(prog, r, &inv, pc))
            .collect();
        if next == inv {
            break;
        }
        inv = next;
    }
    check_reg_dead_inv(prog, r, &inv) && inv.get(after_pc).copied().unwrap_or(false)
}

/// Apply one rewrite rule at `offset`, checking window match, interior jump targets,
/// flag deadness, scratch-register deadness, and relocating all jump targets.
pub fn apply_rule_entry(
    prog: &[CoreInsn],
    offset: usize,
    entry: &RewriteRuleEntry,
) -> Result<Vec<CoreInsn>, RewriteError> {
    let pat_len = entry.pattern.len();
    if pat_len == 0 {
        return Err(RewriteError::EmptyPattern {
            rule_name: entry.name.clone(),
        });
    }
    let Some(after_pc) = offset.checked_add(pat_len) else {
        return Err(RewriteError::OutOfBounds {
            offset,
            pat_len,
            prog_len: prog.len(),
        });
    };
    if after_pc > prog.len() {
        return Err(RewriteError::OutOfBounds {
            offset,
            pat_len,
            prog_len: prog.len(),
        });
    }
    if !entry.pattern.iter().all(|i| i.is_straight_line_pure())
        || !entry.replacement.iter().all(|i| i.is_straight_line_pure())
    {
        return Err(RewriteError::NonStraightLineRule {
            rule_name: entry.name.clone(),
        });
    }
    if prog[offset..after_pc] != entry.pattern[..] {
        return Err(RewriteError::PatternMismatch {
            offset,
            rule_name: entry.name.clone(),
        });
    }

    // Side condition 1: no jump may land strictly inside `[offset, offset + pat_len)`.
    if entry.side_cond.no_internal_jump_target {
        for (pc, ins) in prog.iter().enumerate() {
            let tgt_opt = match *ins {
                CoreInsn::Jcc { target_idx, .. } | CoreInsn::Jmp { target_idx } => Some(target_idx),
                _ => None,
            };
            if let Some(target) = tgt_opt {
                if offset < target && target < after_pc {
                    return Err(RewriteError::InteriorJumpTarget {
                        jump_pc: pc,
                        target,
                        window_start: offset,
                        window_end: after_pc,
                    });
                }
            }
        }
    }

    // Side condition 2: flags dead after window when required.
    if entry.side_cond.flags_dead_after && !flags_dead_after(prog, after_pc) {
        return Err(RewriteError::FlagsLive { after_pc });
    }

    // Side condition 3: scratch register dead after window when required.
    if let Some(tmp) = entry.side_cond.scratch_reg_dead {
        if !scratch_reg_dead(prog, tmp, after_pc) {
            return Err(RewriteError::ScratchRegLive {
                reg: tmp,
                after_pc,
            });
        }
    }

    let repl_len = entry.replacement.len();
    let mut out = Vec::with_capacity(prog.len() - pat_len + repl_len);
    for &ins in &prog[..offset] {
        out.push(relocate_insn(offset, pat_len, repl_len, ins));
    }
    out.extend_from_slice(&entry.replacement);
    for &ins in &prog[after_pc..] {
        out.push(relocate_insn(offset, pat_len, repl_len, ins));
    }
    Ok(out)
}

/// Validate final program layout and jump-target relocation matching
/// `NobleRewriteTrace.validateLayout`.
pub fn validate_layout(prog: &[CoreInsn]) -> Result<(), RewriteError> {
    if prog.is_empty() {
        return Err(RewriteError::LayoutInvalid {
            reason: "program is empty".to_string(),
        });
    }
    if prog.last() != Some(&CoreInsn::Ret) {
        return Err(RewriteError::LayoutInvalid {
            reason: "program must terminate with ret".to_string(),
        });
    }
    let total_bytes = program_byte_len(prog);
    if total_bytes >= (1usize << 31) {
        return Err(RewriteError::LayoutInvalid {
            reason: format!("program byte length {total_bytes} exceeds signed rel32 range"),
        });
    }
    for (pc, ins) in prog.iter().enumerate() {
        match *ins {
            CoreInsn::Jcc { target_idx, .. } | CoreInsn::Jmp { target_idx } => {
                if target_idx >= prog.len() {
                    return Err(RewriteError::LayoutInvalid {
                        reason: format!(
                            "jump at pc {pc} targets out-of-bounds index {target_idx} (len={})",
                            prog.len()
                        ),
                    });
                }
                let next_byte = byte_offset(prog, pc + 1);
                let tgt_byte = byte_offset(prog, target_idx);
                let delta = (tgt_byte as i128) - (next_byte as i128);
                if delta < i128::from(i32::MIN) || delta > i128::from(i32::MAX) {
                    return Err(RewriteError::LayoutInvalid {
                        reason: format!("rel32 displacement {delta} out of range at pc {pc}"),
                    });
                }
            }
            CoreInsn::ShlImm { shamt, .. }
            | CoreInsn::ShrImm { shamt, .. }
            | CoreInsn::RolImm { shamt, .. }
                if shamt >= 64 =>
            {
                return Err(RewriteError::LayoutInvalid {
                    reason: format!("shift/rotate immediate {shamt} >= 64 at pc {pc}"),
                });
            }
            _ => {}
        }
    }
    Ok(())
}

/// Abstract taint state for forward CFG constant-time validation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct CtAbstractState {
    regs: [SecrecyLabel; 16],
    flags: SecrecyLabel,
}

impl CtAbstractState {
    fn init(pub_labels: &[SecrecyLabel]) -> Self {
        let mut regs = [SecrecyLabel::Sec; 16];
        for (i, slot) in regs.iter_mut().enumerate() {
            *slot = pub_labels.get(i).copied().unwrap_or(SecrecyLabel::Sec);
        }
        Self {
            regs,
            flags: SecrecyLabel::Sec,
        }
    }

    const fn get_reg(self, r: Gpr) -> SecrecyLabel {
        self.regs[r.enc() as usize]
    }

    fn set_reg(mut self, r: Gpr, lbl: SecrecyLabel) -> Self {
        self.regs[r.enc() as usize] = lbl;
        self
    }

    fn join(self, other: Self) -> Self {
        let mut regs = [SecrecyLabel::Pub; 16];
        for (i, slot) in regs.iter_mut().enumerate() {
            *slot = self.regs[i].join(other.regs[i]);
        }
        Self {
            regs,
            flags: self.flags.join(other.flags),
        }
    }

    fn le(self, other: Self) -> bool {
        self.flags.le(other.flags)
            && (0..16).all(|i| self.regs[i].le(other.regs[i]))
    }
}

fn ct_step_abstract(abs: CtAbstractState, ins: CoreInsn) -> CtAbstractState {
    match ins {
        CoreInsn::MovRR { dst, src } => abs.set_reg(dst, abs.get_reg(src)),
        CoreInsn::MovImm { dst, .. } => abs.set_reg(dst, SecrecyLabel::Pub),
        CoreInsn::AddRR { dst, src }
        | CoreInsn::XorRR { dst, src }
        | CoreInsn::OrRR { dst, src }
        | CoreInsn::AndRR { dst, src } => {
            let mut next = abs.set_reg(dst, abs.get_reg(dst).join(abs.get_reg(src)));
            next.flags = SecrecyLabel::Sec;
            next
        }
        CoreInsn::AddImm { dst, .. }
        | CoreInsn::ShlImm { dst, .. }
        | CoreInsn::ShrImm { dst, .. }
        | CoreInsn::ShlOneCompact { dst }
        | CoreInsn::RolImm { dst, .. } => {
            let mut next = abs.set_reg(dst, abs.get_reg(dst));
            next.flags = SecrecyLabel::Sec;
            next
        }
        CoreInsn::CmpRR { lhs, rhs } => CtAbstractState {
            flags: abs.get_reg(lhs).join(abs.get_reg(rhs)),
            ..abs
        },
        CoreInsn::CmpImm { lhs, .. } => CtAbstractState {
            flags: abs.get_reg(lhs),
            ..abs
        },
        CoreInsn::TestSelf { reg } => CtAbstractState {
            flags: abs.get_reg(reg),
            ..abs
        },
        CoreInsn::Cmov { dst, src, .. } => abs.set_reg(
            dst,
            abs.flags.join(abs.get_reg(dst).join(abs.get_reg(src))),
        ),
        CoreInsn::Jcc { .. }
        | CoreInsn::Jmp { .. }
        | CoreInsn::Store64 { .. }
        | CoreInsn::Ret => abs,
        CoreInsn::Load64 { dst, .. } => abs.set_reg(dst, SecrecyLabel::Sec),
        CoreInsn::PushReg { .. } => abs.set_reg(Gpr::Rsp, abs.get_reg(Gpr::Rsp)),
        CoreInsn::PopReg { reg } => abs
            .set_reg(Gpr::Rsp, abs.get_reg(Gpr::Rsp))
            .set_reg(reg, SecrecyLabel::Sec),
    }
}

fn insn_succs(pc: usize, ins: CoreInsn) -> Vec<usize> {
    match ins {
        CoreInsn::Ret => vec![],
        CoreInsn::Jmp { target_idx } => vec![target_idx],
        CoreInsn::Jcc { target_idx, .. } => vec![target_idx, pc + 1],
        _ => vec![pc + 1],
    }
}

/// Separate sound constant-time validator over the final optimized program,
/// matching `NobleRewriteTrace.validateOptimizedCt` 1-to-1.
///
/// Rejects:
/// - Any secret-dependent conditional branch (`E_REWRITE_CT_SECRET_BRANCH`)
/// - Any secret-dependent memory address (`E_REWRITE_CT_SECRET_MEM_ADDR`).
pub fn validate_optimized_ct(
    prog: &[CoreInsn],
    pub_labels: &[SecrecyLabel],
) -> Result<(), RewriteError> {
    if prog.is_empty() {
        return Err(RewriteError::LayoutInvalid {
            reason: "empty program cannot pass CT validation".to_string(),
        });
    }
    let init = CtAbstractState::init(pub_labels);
    let mut table: Vec<Option<CtAbstractState>> = vec![None; prog.len()];
    table[0] = Some(init);

    let max_iters = 18 * prog.len() + 1;
    for _ in 0..max_iters {
        let mut changed = false;
        for pc in 0..prog.len() {
            let Some(abs) = table[pc] else {
                continue;
            };
            let post = ct_step_abstract(abs, prog[pc]);
            for succ in insn_succs(pc, prog[pc]) {
                if let Some(slot) = table.get_mut(succ) {
                    let merged = match *slot {
                        None => post,
                        Some(old) => old.join(post),
                    };
                    if *slot != Some(merged) {
                        *slot = Some(merged);
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }

    // Single-pass verification matching `checkCtTable`
    let Some(abs0) = table[0] else {
        return Err(RewriteError::LayoutInvalid {
            reason: "entry pc 0 missing CT invariant".to_string(),
        });
    };
    if !init.le(abs0) {
        return Err(RewriteError::LayoutInvalid {
            reason: "entry CT invariant weaker than pub_labels".to_string(),
        });
    }

    for (pc, &ins) in prog.iter().enumerate() {
        let Some(abs) = table[pc] else {
            continue;
        };
        let bpc = byte_offset(prog, pc);
        match ins {
            CoreInsn::Jcc { .. } if abs.flags != SecrecyLabel::Pub => {
                return Err(RewriteError::CtSecretBranch { pc, byte_pc: bpc });
            }
            CoreInsn::Load64 { addr_reg, .. } | CoreInsn::Store64 { addr_reg, .. }
                if abs.get_reg(addr_reg) != SecrecyLabel::Pub =>
            {
                return Err(RewriteError::CtSecretMemAddr {
                    pc,
                    byte_pc: bpc,
                    reg: addr_reg,
                });
            }
            CoreInsn::PushReg { .. } | CoreInsn::PopReg { .. }
                if abs.get_reg(Gpr::Rsp) != SecrecyLabel::Pub =>
            {
                return Err(RewriteError::CtSecretMemAddr {
                    pc,
                    byte_pc: bpc,
                    reg: Gpr::Rsp,
                });
            }
            _ => {}
        }
        let post = ct_step_abstract(abs, ins);
        for succ in insn_succs(pc, ins) {
            let Some(abs_succ) = table.get(succ).copied().flatten() else {
                return Err(RewriteError::LayoutInvalid {
                    reason: format!("CT successor {succ} from pc {pc} is out of bounds"),
                });
            };
            if !post.le(abs_succ) {
                return Err(RewriteError::LayoutInvalid {
                    reason: format!("CT fixpoint failed monotonicity at edge {pc} -> {succ}"),
                });
            }
        }
    }

    Ok(())
}

/// Deterministic trace replay + side-condition checks + resource non-regression +
/// layout validation + separate sound constant-time validation.
///
/// Zero e-graph search occurs here: steps are replayed deterministically in order
/// strictly against the content-addressed `RewriteRuleStore`.
pub fn replay_and_validate_trace(
    orig_prog: &[CoreInsn],
    trace: &[RewriteStep],
    store: &RewriteRuleStore,
    pub_labels: &[SecrecyLabel],
) -> Result<ReplayOutcome, RewriteError> {
    let orig_insns = orig_prog.len();
    let orig_bytes = program_byte_len(orig_prog);

    let mut cur = orig_prog.to_vec();
    let mut applied_rules = Vec::with_capacity(trace.len());

    for step in trace {
        let entry = store.get(&step.rule_id)?;
        cur = apply_rule_entry(&cur, step.offset, entry)?;
        applied_rules.push(step.rule_id);
    }

    let opt_insns = cur.len();
    let opt_bytes = program_byte_len(&cur);
    if opt_insns > orig_insns || opt_bytes > orig_bytes {
        return Err(RewriteError::ResourceRegression {
            orig_insns,
            opt_insns,
            orig_bytes,
            opt_bytes,
        });
    }

    validate_layout(&cur)?;
    validate_optimized_ct(&cur, pub_labels)?;

    Ok(ReplayOutcome {
        opt_prog: cur,
        orig_insns,
        opt_insns,
        orig_bytes,
        opt_bytes,
        applied_rules,
    })
}

// ============================================================================
// Concrete Logged Execution Simulator (1-to-1 parity with NobleRewriteTrace)
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct X86Flags {
    pub zf: bool,
    pub cf: bool,
    pub sf: bool,
    pub of: bool,
}

fn flags_of_sub(a: u64, b: u64) -> X86Flags {
    let diff = a.wrapping_sub(b);
    let a_sign = (a >> 63) != 0;
    let b_sign = (b >> 63) != 0;
    let d_sign = (diff >> 63) != 0;
    X86Flags {
        zf: diff == 0,
        cf: a < b,
        sf: d_sign,
        of: (a_sign != b_sign) && (d_sign != a_sign),
    }
}

fn flags_of_test(a: u64) -> X86Flags {
    X86Flags {
        zf: a == 0,
        cf: false,
        sf: (a >> 63) != 0,
        of: false,
    }
}

fn eval_cond(cc: CondCode, f: X86Flags) -> bool {
    match cc {
        CondCode::Eq => f.zf,
        CondCode::Ne => !f.zf,
        CondCode::Ult => f.cf,
        CondCode::Uge => !f.cf,
        CondCode::Ule => f.cf || f.zf,
        CondCode::Ugt => !f.cf && !f.zf,
        CondCode::Slt => f.sf != f.of,
        CondCode::Sge => f.sf == f.of,
        CondCode::Sle => f.zf || (f.sf != f.of),
        CondCode::Sgt => !f.zf && (f.sf == f.of),
    }
}

/// Observable hardware side-channel event matching `NobleRewriteTrace.RtLeakEvent`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RtLeakEvent {
    Fetch { byte_pc: usize },
    Branch { byte_pc: usize, taken: bool },
    MemRead { byte_pc: usize, addr: u64 },
    MemWrite { byte_pc: usize, addr: u64 },
}

/// Concrete machine state matching `NobleRewriteTrace.RtState`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RtState {
    pub pc: usize,
    pub regs: [u64; 16],
    pub flags: Option<X86Flags>,
    pub mem: BTreeMap<u64, u8>,
    pub stack: BTreeMap<u64, u8>,
    pub halted: bool,
    pub fault: bool,
}

impl RtState {
    pub fn new(regs: [u64; 16]) -> Self {
        Self {
            pc: 0,
            regs,
            flags: None,
            mem: BTreeMap::new(),
            stack: BTreeMap::new(),
            halted: false,
            fault: false,
        }
    }

    pub const fn reg(&self, r: Gpr) -> u64 {
        self.regs[r.enc() as usize]
    }

    pub fn set_reg(&mut self, r: Gpr, val: u64) {
        self.regs[r.enc() as usize] = val;
    }

    pub fn write_mem_u64(&mut self, addr: u64, val: u64) {
        write_le64(&mut self.mem, addr, val);
    }

    pub fn read_mem_u64(&self, addr: u64) -> u64 {
        read_le64(&self.mem, addr)
    }
}

fn read_le64(mem: &BTreeMap<u64, u8>, addr: u64) -> u64 {
    let mut bytes = [0u8; 8];
    for (i, slot) in bytes.iter_mut().enumerate() {
        *slot = mem.get(&addr.wrapping_add(i as u64)).copied().unwrap_or(0);
    }
    u64::from_le_bytes(bytes)
}

fn write_le64(mem: &mut BTreeMap<u64, u8>, addr: u64, val: u64) {
    for (i, b) in val.to_le_bytes().into_iter().enumerate() {
        mem.insert(addr.wrapping_add(i as u64), b);
    }
}

/// Execute `prog` for at most `fuel` steps, returning `(final_state, leak_trace)` on clean `ret`.
pub fn exec_logged(
    prog: &[CoreInsn],
    fuel: usize,
    mut s: RtState,
) -> Option<(RtState, Vec<RtLeakEvent>)> {
    let mut trace = Vec::new();
    for _ in 0..=fuel {
        if s.fault {
            return None;
        }
        if s.halted {
            return Some((s, trace));
        }
        let &ins = prog.get(s.pc)?;
        let bpc = byte_offset(prog, s.pc);
        trace.push(RtLeakEvent::Fetch { byte_pc: bpc });
        match ins {
            CoreInsn::MovRR { dst, src } => {
                let v = s.reg(src);
                s.set_reg(dst, v);
                s.pc += 1;
            }
            CoreInsn::MovImm { dst, imm } => {
                s.set_reg(dst, imm);
                s.pc += 1;
            }
            CoreInsn::AddRR { dst, src } => {
                let v = s.reg(dst).wrapping_add(s.reg(src));
                s.set_reg(dst, v);
                s.flags = None;
                s.pc += 1;
            }
            CoreInsn::AddImm { dst, imm } => {
                let v = s.reg(dst).wrapping_add(imm);
                s.set_reg(dst, v);
                s.flags = None;
                s.pc += 1;
            }
            CoreInsn::XorRR { dst, src } => {
                let v = s.reg(dst) ^ s.reg(src);
                s.set_reg(dst, v);
                s.flags = None;
                s.pc += 1;
            }
            CoreInsn::OrRR { dst, src } => {
                let v = s.reg(dst) | s.reg(src);
                s.set_reg(dst, v);
                s.flags = None;
                s.pc += 1;
            }
            CoreInsn::AndRR { dst, src } => {
                let v = s.reg(dst) & s.reg(src);
                s.set_reg(dst, v);
                s.flags = None;
                s.pc += 1;
            }
            CoreInsn::ShlImm { dst, shamt } => {
                let v = s.reg(dst) << u32::from(shamt % 64);
                s.set_reg(dst, v);
                s.flags = None;
                s.pc += 1;
            }
            CoreInsn::ShrImm { dst, shamt } => {
                let v = s.reg(dst) >> u32::from(shamt % 64);
                s.set_reg(dst, v);
                s.flags = None;
                s.pc += 1;
            }
            CoreInsn::ShlOneCompact { dst } => {
                let v = s.reg(dst) << 1;
                s.set_reg(dst, v);
                s.flags = None;
                s.pc += 1;
            }
            CoreInsn::RolImm { dst, shamt } => {
                let v = s.reg(dst).rotate_left(u32::from(shamt % 64));
                s.set_reg(dst, v);
                s.flags = None;
                s.pc += 1;
            }
            CoreInsn::CmpRR { lhs, rhs } => {
                s.flags = Some(flags_of_sub(s.reg(lhs), s.reg(rhs)));
                s.pc += 1;
            }
            CoreInsn::CmpImm { lhs, imm } => {
                s.flags = Some(flags_of_sub(s.reg(lhs), imm));
                s.pc += 1;
            }
            CoreInsn::TestSelf { reg } => {
                s.flags = Some(flags_of_test(s.reg(reg)));
                s.pc += 1;
            }
            CoreInsn::Cmov { cc, dst, src } => {
                let Some(fl) = s.flags else {
                    s.fault = true;
                    return None;
                };
                if eval_cond(cc, fl) {
                    let v = s.reg(src);
                    s.set_reg(dst, v);
                }
                s.pc += 1;
            }
            CoreInsn::Jcc { cc, target_idx } => {
                let Some(fl) = s.flags else {
                    s.fault = true;
                    return None;
                };
                let taken = eval_cond(cc, fl);
                trace.push(RtLeakEvent::Branch {
                    byte_pc: bpc,
                    taken,
                });
                s.pc = if taken { target_idx } else { s.pc + 1 };
            }
            CoreInsn::Jmp { target_idx } => {
                s.pc = target_idx;
            }
            CoreInsn::Load64 { dst, addr_reg } => {
                let addr = s.reg(addr_reg);
                trace.push(RtLeakEvent::MemRead { byte_pc: bpc, addr });
                let val = read_le64(&s.mem, addr);
                s.set_reg(dst, val);
                s.pc += 1;
            }
            CoreInsn::Store64 { addr_reg, val_reg } => {
                let addr = s.reg(addr_reg);
                trace.push(RtLeakEvent::MemWrite { byte_pc: bpc, addr });
                let val = s.reg(val_reg);
                write_le64(&mut s.mem, addr, val);
                s.pc += 1;
            }
            CoreInsn::PushReg { reg } => {
                let new_sp = s.reg(Gpr::Rsp).wrapping_sub(8);
                let val = s.reg(reg);
                trace.push(RtLeakEvent::MemWrite {
                    byte_pc: bpc,
                    addr: new_sp,
                });
                s.set_reg(Gpr::Rsp, new_sp);
                write_le64(&mut s.stack, new_sp, val);
                s.pc += 1;
            }
            CoreInsn::PopReg { reg } => {
                let sp = s.reg(Gpr::Rsp);
                trace.push(RtLeakEvent::MemRead {
                    byte_pc: bpc,
                    addr: sp,
                });
                let val = read_le64(&s.stack, sp);
                s.set_reg(Gpr::Rsp, sp.wrapping_add(8));
                s.set_reg(reg, val);
                s.pc += 1;
            }
            CoreInsn::Ret => {
                s.halted = true;
            }
        }
    }
    if s.halted && !s.fault {
        Some((s, trace))
    } else {
        None
    }
}
