#![forbid(unsafe_code)]
//! General-Purpose Optimizing Compiler for `StoreWorldSsaProgram` (`.nssa` -> Fast x86-64+BMI1/BMI2).
//!
//! **Strict TCB Boundary (`AGENTS.md §3`):**
//! - This module is 100% **UNTRUSTED** (`noble-lower`) and emits **ZERO** Lean source code,
//!   **ZERO** proof tactics, **ZERO** theorem statements, and **ZERO** `independent_kernel_verified`
//!   flags.
//! - **100% General-Purpose (Zero Kernel-Name Dispatch / Zero Templates):** Every optimization
//!   pass operates purely on the canonical `StoreWorldStmt` AST structure of any arbitrary leaf
//!   `StoreWorldSsaProgram`. `prog.fn_name()` is used exclusively for ELF symbol export and
//!   metadata reporting.
//!
//! ## Compiler Pipeline
//! 1. **AST Flattening & Validation**: Flattens `Pair` trees into structured `FastStmt` IR.
//! 2. **Constant-Trip `ForLoop` Unrolling**: Unrolls bounded constant-trip loops (`count <= 16`,
//!    no `BreakIf` targeting the loop) with exact `iter_slot` substitution.
//! 3. **Constant Propagation, Copy Propagation & Algebraic Folding**: Propagates constants and
//!    copies while keeping non-`i32` 64-bit constants in loop-pinned registers instead of
//!    re-materializing `movabs` inside hot loops.
//! 4. **General Bitwise, Rotate, 32-Bit Width-Narrowing & Carry Idiom Recognition**:
//!    - Upper-32-zero tracking -> 32-bit `Alu32` narrowing and redundant `& 0xffffffff` elision.
//!    - `(x >> k | x << (32 - k)) & 0xffffffff` -> BMI2 `rorx r32, r32, k` (and 64-bit `rorx`).
//!    - `x ^ (x & m)`, `(~a) & b`, De Morgan `~(a | C)` and `(~a & C) & (~b & C)` -> BMI1 `andn`.
//!    - `base + idx * scale + disp` -> native x86-64 `[base + idx*scale + disp]` & 3-op `lea`.
//!    - `u = a + b; cy = (u <u a)` -> fused carry-flag `add` + `setc`.
//! 5. **Loop-Invariant Code Motion (LICM) & Associative Reassociation**: Hoists pure invariant
//!    arithmetic and reassociates `(v + inv1) + inv2` / `[base + (v + inv)]` out of loops.
//! 6. **Read-Only Load-to-Memory-Operand Folding**: In store-free straight-line regions, folds
//!    read-only `[base + disp]` loads directly into x86-64 ALU memory operands (`add r32, [r64+disp]`).
//! 7. **Branch-Condition Fusion, Cold-Branch Outlining & Backward-Liveness DCE**: Fuses
//!    comparisons and `a | b` disjunctions directly into `cmp`/`test` + `jcc`, converts unused
//!    loop induction variables to countdown loops (`dec; jnz`), and outlines rare inner loops.
//! 8. **14-GPR Loop-Weighted Interference Graph Coloring + Block-Local Belady Register Cache**:
//!    Allocates across all 14 GPRs (`rdi, rsi, rdx, rcx, rax, r8..r10` + callee-saved
//!    `rbx, rbp, r12..r15`, reserving `r11` strictly as cycle-breaker/scratch) using RSP-relative
//!    framing, loop-depth spill weights (`10^depth`), copy/2-operand coalescing, and optimal
//!    Belady furthest-next-use caching inside high-pressure straight-line blocks.
//! 9. **2-Pass Branch-Relaxed x86-64 + BMI1/BMI2 Emitter + PIC ELF64 `.so` Packager**.

use std::collections::{BTreeMap, BTreeSet};

use serde::{Deserialize, Serialize};

use noble_ssa::nssa_call_ir::{CallError, CalleeRegistry, LoadWidth, ScalarBinOp};
use noble_ssa::nssa_store_world_ir::{
    eval_store_world_ssa, parse_store_world_ssa, MemRegionClass, StoreWidth, StoreWorldEntryPre,
    StoreWorldSsaProgram, StoreWorldStmt,
};
use noble_ssa::pcc_ssa::hash_pcc_text_bytes;

use crate::nssa_call_emit::package_linked_pic_elf64_so;

/// Data-only statistics collected by the general-purpose optimizing compiler.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct FastCodegenStats {
    pub loops_unrolled: usize,
    pub constants_folded: usize,
    pub copies_propagated: usize,
    pub dead_stmts_eliminated: usize,
    pub ror32_fusions: usize,
    pub ror64_fusions: usize,
    pub andn_fusions: usize,
    pub demorgan_fusions: usize,
    pub alu32_narrowings: usize,
    pub lea_fusions: usize,
    pub addr_modes_folded: usize,
    pub licm_hoisted: usize,
    pub readonly_mem_folds: usize,
    pub carry_fusions: usize,
    pub branches_fused: usize,
    pub countdown_loops: usize,
    pub cold_branches_outlined: usize,
    pub reg_allocated_slots: usize,
    pub spilled_slots: usize,
    pub belady_cache_hits: usize,
    pub belady_evictions: usize,
    /// Store-free search loops lowered with an AVX2 event-free skip-ahead fast path.
    pub autovec_loops_vectorized: usize,
    /// Byte-accumulation loops lowered with an AVX2 `vpsadbw` reduction fast path.
    pub autovec_reductions_vectorized: usize,
}

/// Compile-time options for [`compile_store_world_fast_opts`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FastCodegenOptions {
    /// Enable general structural AVX2 auto-vectorization of search/reduction loops.
    pub autovec: bool,
    /// Emit self-hosted translation-validation witnesses (`tv_cfg_regalloc` / `tv_peephole_equiv`).
    pub emit_tv_witnesses: bool,
}

impl FastCodegenOptions {
    /// Default production configuration: auto-vectorization on, witnesses off.
    pub const PRODUCTION: Self = Self {
        autovec: true,
        emit_tv_witnesses: false,
    };
    /// Scalar baseline: auto-vectorization off, witnesses off.
    pub const SCALAR: Self = Self {
        autovec: false,
        emit_tv_witnesses: false,
    };
    /// Auto-vectorization on and witness emission on.
    pub const WITH_TV: Self = Self {
        autovec: true,
        emit_tv_witnesses: true,
    };
}

/// Strictly data-only compiled artifact emitted by [`compile_store_world_fast`].
/// Contains ZERO Lean proofs, ZERO theorem statements, and ZERO verification claims.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct FastCompiledArtifact {
    pub schema: String,
    pub trust_role: String,
    pub fn_name: String,
    pub ssa_blake3: String,
    pub isa_required: String,
    pub text_len: usize,
    pub frame_bytes: usize,
    pub static_stack_bound_bytes: usize,
    pub saved_callee_regs: Vec<String>,
    pub text_blake3: String,
    pub raw_text_blake3: String,
    pub elf_blake3: String,
    pub stats: FastCodegenStats,
    #[serde(skip)]
    pub text_bytes: Vec<u8>,
    #[serde(skip)]
    pub elf_bytes: Vec<u8>,
}

/// Fixed wire size of every self-hosted TV witness buffer (all checkers read `[0, 32768)`).
pub const FAST_TV_WITNESS_BYTES: usize = 32_768;

/// Magic word (`"AVECTV01"`) for `kernels/verify/tv_autovec_equiv.nssa` witness buffers.
pub const TV_AUTOVEC_MAGIC: u64 = 0x4156_4543_5456_3031;
/// Wire format version for `kernels/verify/tv_autovec_equiv.nssa`.
pub const TV_AUTOVEC_VERSION: u64 = 1;
/// Header byte size for `tv_autovec_equiv.nssa` witness buffers.
pub const TV_AUTOVEC_HEADER_BYTES: usize = 64;
/// Fixed per-record byte size for `tv_autovec_equiv.nssa` witness buffers.
pub const TV_AUTOVEC_RECORD_BYTES: usize = 128;
/// Maximum number of auto-vec witness records per 32,768-byte batch (`64 + 255 * 128 = 32704`).
pub const TV_AUTOVEC_MAX_RECORDS_PER_BATCH: usize = 255;
/// Host ISA mask with BMI1 (bit 0) | BMI2 (bit 1) | AVX2 (bit 2).
pub const TV_AUTOVEC_HOST_ISA_AVX2: u64 = 0x7;

/// Which self-hosted `.nssa` checker a witness targets.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum FastTvCheckerKind {
    /// `kernels/verify/tv_cfg_regalloc.nssa`
    CfgRegAlloc,
    /// `kernels/verify/tv_peephole_equiv.nssa`
    PeepholeEquiv,
    /// `kernels/verify/tv_autovec_equiv.nssa`
    AutoVecEquiv,
}

/// Structured auto-vectorization translation-validation witness record emitted by
/// `nssa_fast_codegen`'s auto-vectorization pass and checked by `tv_autovec_equiv.nssa`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct AutoVecTvWitness {
    /// Plan kind: `1` = AVX2 byte-scan, `2` = AVX2 associative vector reduction.
    pub kind: u64,
    /// Element byte stride (`1` for contiguous byte scan/reduction).
    pub stride: u64,
    /// Vector lane width (`32` for AVX2 byte-scan; `4` for u64 or `8` for u32 vector reductions).
    pub lane_width: u64,
    /// Legal vector opcode identifier (`1..=2` scan, `3..=7` reduction).
    pub opcode: u64,
    /// Reduction monoid op (`0` = none, `1` = ADD64, `2` = ADD32, `3` = XOR64, `4` = AND64, `5` = OR64).
    pub monoid_op: u64,
    /// Monoid identity element (`0` for ADD/XOR/OR; `u64::MAX` for AND64).
    pub monoid_identity: u64,
    /// Associativity proof bit (`0` for scan; `1` for associative reductions).
    pub monoid_assoc_flag: u64,
    /// Loop-carried dependency violation bitmask (must be `0`).
    pub loop_carried_dep_flags: u64,
    /// Unsafe pre-break / control-flow violation bitmask (must be `0`).
    pub unsafe_cf_flags: u64,
    /// Scalar-tail upper bound (must equal `lane_width`).
    pub tail_bound: u64,
    /// Input buffer slot identifier.
    pub in_buf_id: u64,
    /// Output buffer slot identifier (`u64::MAX` for store-free read-only loops; must differ from `in_buf_id`).
    pub out_buf_id: u64,
    /// Number of byte scan streams (`1` or `2` for scan; `1` for reduction).
    pub stream_count: u8,
    /// Scalar SWAR widening step (`1` for byte loops, `8` for SWAR-widened byte scans).
    pub swar_step: u8,
    /// Whether an exact scalar tail covers remaining iterations (`1` = yes).
    pub has_scalar_tail: u8,
    /// Vector chunk width in bytes (`32` for AVX2).
    pub vec_chunk_bytes: u8,
    /// Short-trip bypass threshold before touching vector registers (`>= 32`).
    pub trip_min_vec: u8,
    /// Input/output buffer disjointness witness bit (`1` = disjoint).
    pub disjoint_flag: u8,
    /// Store/volatile count inside loop body (`0` = store-free).
    pub store_count: u8,
    /// Count of verified loop-invariant pre-breaks (`<= 4` for scan; `0` for reduction).
    pub pre_break_count: u8,
    /// Required ISA feature mask (must include AVX2 bit 2 = `0x4`).
    pub record_isa_req: u64,
    /// Loop cursor slot ID.
    pub cursor_slot: u32,
    /// Accumulator slot ID (`u32::MAX` for scan; must differ from `cursor_slot` and `in_buf_id` for reduction).
    pub acc_slot: u32,
}

/// One untrusted, data-only witness buffer for a self-hosted `.nssa` checker.
///
/// The checker ABI is `(witness: *const u8 [32768], work: *mut u8 [4096], witness_len, flags = 0)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FastTvWitness {
    pub checker: FastTvCheckerKind,
    /// Exactly [`FAST_TV_WITNESS_BYTES`] bytes.
    pub bytes: Vec<u8>,
    /// Value to pass as the checker's `%witness_len` argument.
    pub witness_len: u64,
    /// `true` for CFG witnesses whose final block is the real function epilogue (`ret`), which
    /// makes the checker enforce System V callee-saved preservation and `rax` equivalence.
    pub ends_in_ret: bool,
}

/// Aggregate counters describing what the emitted witnesses cover.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct FastTvWitnessStats {
    pub cfg_windows: usize,
    pub cfg_ret_windows: usize,
    pub cfg_src_ops: usize,
    pub cfg_tgt_ops: usize,
    pub cfg_blocks: usize,
    pub cfg_covered_stmts: usize,
    pub cfg_total_stmts: usize,
    pub peephole_batches: usize,
    pub peephole_rules: usize,
    pub peephole_mov0: usize,
    pub peephole_lea: usize,
    pub peephole_rot: usize,
    pub peephole_andn: usize,
    pub peephole_deadmov: usize,
    pub autovec_batches: usize,
    pub autovec_records: usize,
    pub autovec_byte_scans: usize,
    pub autovec_vec_reductions: usize,
}

/// Witness bundle produced by [`compile_store_world_fast_with_tv`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FastTvWitnessBundle {
    pub cfg_regalloc: Vec<FastTvWitness>,
    pub peephole: Vec<FastTvWitness>,
    pub autovec: Vec<FastTvWitness>,
    pub autovec_records: Vec<AutoVecTvWitness>,
    pub stats: FastTvWitnessStats,
    /// Exact byte length of the emitted `.text` section bound to this witness bundle.
    pub text_bytes_len: usize,
    /// Raw BLAKE3 digest of the emitted `.text` machine code bytes bound to this bundle.
    pub text_bytes_blake3: String,
    /// Domain-separated PCC BLAKE3 digest (`hash_pcc_text_bytes`) of the emitted `.text` bytes.
    pub pcc_text_blake3: String,
}

impl FastTvWitnessBundle {
    /// Fail-closed check verifying this witness bundle is cryptographically bound to `text_bytes`.
    pub fn verify_bound_to_text_bytes(&self, text_bytes: &[u8]) -> Result<(), CallError> {
        if text_bytes.is_empty() {
            return Err(CallError::new(
                "E_FAST_TV_EMPTY_TEXT",
                "TV witness bundle cannot bind to empty machine code bytes",
            ));
        }
        let raw_hash = blake3::hash(text_bytes).to_hex().to_string();
        let pcc_hash = hash_pcc_text_bytes(text_bytes);
        if self.text_bytes_len != text_bytes.len()
            || self.text_bytes_blake3 != raw_hash
            || self.pcc_text_blake3 != pcc_hash
        {
            return Err(CallError::new(
                "E_FAST_TV_TEXT_BINDING_MISMATCH",
                format!(
                    "TV witness bundle text binding mismatch (bundle len={} blake3={}, actual len={} blake3={})",
                    self.text_bytes_len,
                    self.text_bytes_blake3,
                    text_bytes.len(),
                    raw_hash,
                ),
            ));
        }
        Ok(())
    }
}

// ============================================================================
// Internal IR (`FastStmt`)
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Alu32Op {
    Add,
    Sub,
    Band,
    Bor,
    Bxor,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum CmpOp {
    Eq,
    Ne,
    Ult,
    Ule,
    Ugt,
    Uge,
    Slt,
    Sle,
    Sgt,
    Sge,
}

impl CmpOp {
    fn from_scalar(op: ScalarBinOp) -> Option<Self> {
        match op {
            ScalarBinOp::Eq => Some(Self::Eq),
            ScalarBinOp::Ne => Some(Self::Ne),
            ScalarBinOp::Ult => Some(Self::Ult),
            ScalarBinOp::Ule => Some(Self::Ule),
            ScalarBinOp::Slt => Some(Self::Slt),
            ScalarBinOp::Sle => Some(Self::Sle),
            ScalarBinOp::Add
            | ScalarBinOp::Sub
            | ScalarBinOp::Mul
            | ScalarBinOp::Band
            | ScalarBinOp::Bor
            | ScalarBinOp::Bxor
            | ScalarBinOp::Shl
            | ScalarBinOp::Shr => None,
        }
    }

    fn invert(self) -> Self {
        match self {
            Self::Eq => Self::Ne,
            Self::Ne => Self::Eq,
            Self::Ult => Self::Uge,
            Self::Ule => Self::Ugt,
            Self::Ugt => Self::Ule,
            Self::Uge => Self::Ult,
            Self::Slt => Self::Sge,
            Self::Sle => Self::Sgt,
            Self::Sgt => Self::Sle,
            Self::Sge => Self::Slt,
        }
    }

    fn flip_operands(self) -> Self {
        match self {
            Self::Eq => Self::Eq,
            Self::Ne => Self::Ne,
            Self::Ult => Self::Ugt,
            Self::Ule => Self::Uge,
            Self::Ugt => Self::Ult,
            Self::Uge => Self::Ule,
            Self::Slt => Self::Sgt,
            Self::Sle => Self::Sge,
            Self::Sgt => Self::Slt,
            Self::Sge => Self::Sle,
        }
    }

    fn jcc_code(self) -> Jcc {
        match self {
            Self::Eq => Jcc::E,
            Self::Ne => Jcc::Ne,
            Self::Ult => Jcc::B,
            Self::Ule => Jcc::Be,
            Self::Ugt => Jcc::A,
            Self::Uge => Jcc::Ae,
            Self::Slt => Jcc::L,
            Self::Sle => Jcc::Le,
            Self::Sgt => Jcc::G,
            Self::Sge => Jcc::Ge,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum CondExpr {
    NonZero(usize),
    CmpReg { op: CmpOp, lhs: usize, rhs: usize },
    CmpImm { op: CmpOp, lhs: usize, imm: i32 },
    TestImm { lhs: usize, imm: u32, nonzero: bool },
    SignNonNeg(usize),
    SignNeg(usize),
}

impl CondExpr {
    fn uses(&self, out: &mut Vec<usize>) {
        match *self {
            Self::NonZero(s) | Self::SignNonNeg(s) | Self::SignNeg(s) => out.push(s),
            Self::CmpReg { lhs, rhs, .. } => {
                out.push(lhs);
                out.push(rhs);
            }
            Self::CmpImm { lhs, .. } | Self::TestImm { lhs, .. } => out.push(lhs),
        }
    }

    fn rewrite_uses<F: FnMut(usize) -> usize>(&mut self, mut f: F) {
        match self {
            Self::NonZero(s) | Self::SignNonNeg(s) | Self::SignNeg(s) => *s = f(*s),
            Self::CmpReg { lhs, rhs, .. } => {
                *lhs = f(*lhs);
                *rhs = f(*rhs);
            }
            Self::CmpImm { lhs, .. } | Self::TestImm { lhs, .. } => *lhs = f(*lhs),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum AutoVecTarget {
    /// Compare loaded bytes against `slot`'s low 8 bits (broadcast via `vpbroadcastb`).
    SlotByte(usize),
    /// Compare loaded bytes against an immediate byte constant.
    ConstByte(u8),
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct AutoVecScanStream {
    base: usize,
    disp: i32,
    target: AutoVecTarget,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct AutoVecGuard {
    /// Loop breaks before loads when `len_slot <u cursor + add_slot + add_imm`.
    len_slot: usize,
    add_slot: Option<usize>,
    add_imm: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum AutoVecPlan {
    /// Contiguous store-free byte / byte-pair / SWAR zero-byte search loop.
    ByteScan {
        cursor_slot: usize,
        stride: u8,
        pre_breaks: Vec<CondExpr>,
        bounds_guard: Option<AutoVecGuard>,
        streams: Vec<AutoVecScanStream>,
    },
    /// Pure contiguous byte-accumulation reduction loop (`acc += b`, weighted, or 32-bit).
    ByteSum {
        cursor_slot: usize,
        base: usize,
        disp: i32,
        acc_slot: usize,
        is_u32: bool,
        weight_imm: u64,
        shift_imm: u8,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum FastStmt {
    SetConst {
        dst: usize,
        imm: u64,
    },
    Copy {
        dst: usize,
        src: usize,
    },
    BinOp {
        op: ScalarBinOp,
        dst: usize,
        lhs: usize,
        rhs: usize,
    },
    BinOpImm {
        op: ScalarBinOp,
        dst: usize,
        lhs: usize,
        imm: u64,
    },
    BitNot {
        dst: usize,
        src: usize,
    },
    /// `dst = (~not_lhs) & rhs` (BMI1 `andn`)
    AndNot {
        dst: usize,
        not_lhs: usize,
        rhs: usize,
    },
    /// `dst = ((src as u32).rotate_right(imm)) as u64` (BMI2 `rorx r32`)
    Ror32 {
        dst: usize,
        src: usize,
        imm: u8,
    },
    /// `dst = src.rotate_right(imm)` (BMI2 `rorx r64`)
    Ror64 {
        dst: usize,
        src: usize,
        imm: u8,
    },
    /// 32-bit zero-extending ALU op (`add/sub/and/or/xor r32, r32`)
    Alu32 {
        op: Alu32Op,
        dst: usize,
        lhs: usize,
        rhs: usize,
    },
    /// 32-bit zero-extending ALU op with memory operand (`op r32, dword ptr [base + disp]`)
    Alu32Mem {
        op: Alu32Op,
        dst: usize,
        lhs: usize,
        base: usize,
        disp: i32,
    },
    /// `dst_sum = lhs.wrapping_add(rhs); dst_carry = u64::from(dst_sum < lhs)`
    AddCarry {
        dst_sum: usize,
        dst_carry: usize,
        lhs: usize,
        rhs: usize,
    },
    /// `u = lhs + rhs; v = u + carry_in; dst_carry = (u < lhs) | (v < u)` (with `carry_in <= 1`,
    /// so `(u < lhs) + (v < u) == (u < lhs) | (v < u)` via 2-cycle `add; adc; add; adc`!).
    AddCarryChain {
        dst_sum: usize,
        dst_carry: usize,
        lhs: usize,
        rhs: usize,
        carry_in: usize,
    },
    /// `dst = base + idx * scale + disp` (`scale` in `{1, 2, 4, 8}`)
    Lea {
        dst: usize,
        base: Option<usize>,
        idx: Option<(usize, u8)>,
        disp: i32,
    },
    Load {
        width: LoadWidth,
        be: bool,
        volatile: bool,
        dst: usize,
        base: usize,
        idx: Option<(usize, u8)>,
        disp: i32,
    },
    Store {
        width: StoreWidth,
        be: bool,
        volatile: bool,
        base: usize,
        idx: Option<(usize, u8)>,
        disp: i32,
        val: usize,
    },
    IfNz {
        cond: CondExpr,
        then_body: Vec<FastStmt>,
        else_body: Vec<FastStmt>,
    },
    ForLoop {
        count_slot: usize,
        iter_slot: usize,
        /// When `Some(cnt_slot)`, `iter_slot` is dead and the loop counts down `cnt_slot` to 0.
        countdown_slot: Option<usize>,
        /// General structural AVX2 auto-vectorization plan (populated post-normalization).
        autovec: Option<AutoVecPlan>,
        body: Vec<FastStmt>,
    },
    BreakIf {
        cond: CondExpr,
    },
}

fn fits_i32(v: u64) -> Option<i32> {
    let s = v as i64;
    if s >= i64::from(i32::MIN) && s <= i64::from(i32::MAX) {
        Some(s as i32)
    } else {
        None
    }
}

fn can_encode_imm(op: ScalarBinOp, imm: u64) -> bool {
    match op {
        ScalarBinOp::Shl | ScalarBinOp::Shr => true,
        ScalarBinOp::Band => imm == 0xffff_ffff || fits_i32(imm).is_some(),
        ScalarBinOp::Add
        | ScalarBinOp::Sub
        | ScalarBinOp::Mul
        | ScalarBinOp::Bor
        | ScalarBinOp::Bxor
        | ScalarBinOp::Eq
        | ScalarBinOp::Ne
        | ScalarBinOp::Ult
        | ScalarBinOp::Ule
        | ScalarBinOp::Slt
        | ScalarBinOp::Sle => fits_i32(imm).is_some(),
    }
}

fn is_commutative(op: ScalarBinOp) -> bool {
    matches!(
        op,
        ScalarBinOp::Add
            | ScalarBinOp::Mul
            | ScalarBinOp::Band
            | ScalarBinOp::Bor
            | ScalarBinOp::Bxor
            | ScalarBinOp::Eq
            | ScalarBinOp::Ne
    )
}

fn is_pure_stmt(stmt: &FastStmt) -> bool {
    match stmt {
        FastStmt::SetConst { .. }
        | FastStmt::Copy { .. }
        | FastStmt::BinOp { .. }
        | FastStmt::BinOpImm { .. }
        | FastStmt::BitNot { .. }
        | FastStmt::AndNot { .. }
        | FastStmt::Ror32 { .. }
        | FastStmt::Ror64 { .. }
        | FastStmt::Alu32 { .. }
        | FastStmt::AddCarry { .. }
        | FastStmt::AddCarryChain { .. }
        | FastStmt::Lea { .. } => true,
        FastStmt::Alu32Mem { .. }
        | FastStmt::Load { .. }
        | FastStmt::Store { .. }
        | FastStmt::IfNz { .. }
        | FastStmt::ForLoop { .. }
        | FastStmt::BreakIf { .. } => false,
    }
}

fn stmt_count_fast(stmts: &[FastStmt]) -> usize {
    let mut n = 0usize;
    for s in stmts {
        n = n.saturating_add(1);
        match s {
            FastStmt::IfNz {
                then_body,
                else_body,
                ..
            } => {
                n = n
                    .saturating_add(stmt_count_fast(then_body))
                    .saturating_add(stmt_count_fast(else_body));
            }
            FastStmt::ForLoop { body, .. } => {
                n = n.saturating_add(stmt_count_fast(body));
            }
            _ => {}
        }
    }
    n
}

fn has_top_level_break(stmts: &[FastStmt]) -> bool {
    for s in stmts {
        match s {
            FastStmt::BreakIf { .. } => return true,
            FastStmt::IfNz {
                then_body,
                else_body,
                ..
            } => {
                if has_top_level_break(then_body) || has_top_level_break(else_body) {
                    return true;
                }
            }
            FastStmt::ForLoop { .. } => {
                // Breaks inside an inner loop target the inner loop, not the outer loop.
            }
            _ => {}
        }
    }
    false
}

fn has_any_loop(stmts: &[FastStmt]) -> bool {
    for s in stmts {
        match s {
            FastStmt::ForLoop { .. } => return true,
            FastStmt::IfNz {
                then_body,
                else_body,
                ..
            } => {
                if has_any_loop(then_body) || has_any_loop(else_body) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

fn collect_modified_slots(stmts: &[FastStmt], out: &mut BTreeSet<usize>) {
    for s in stmts {
        match s {
            FastStmt::SetConst { dst, .. }
            | FastStmt::Copy { dst, .. }
            | FastStmt::BinOp { dst, .. }
            | FastStmt::BinOpImm { dst, .. }
            | FastStmt::BitNot { dst, .. }
            | FastStmt::AndNot { dst, .. }
            | FastStmt::Ror32 { dst, .. }
            | FastStmt::Ror64 { dst, .. }
            | FastStmt::Alu32 { dst, .. }
            | FastStmt::Alu32Mem { dst, .. }
            | FastStmt::Lea { dst, .. }
            | FastStmt::Load { dst, .. } => {
                out.insert(*dst);
            }
            FastStmt::AddCarry {
                dst_sum, dst_carry, ..
            }
            | FastStmt::AddCarryChain {
                dst_sum, dst_carry, ..
            } => {
                out.insert(*dst_sum);
                out.insert(*dst_carry);
            }
            FastStmt::Store { .. } | FastStmt::BreakIf { .. } => {}
            FastStmt::IfNz {
                then_body,
                else_body,
                ..
            } => {
                collect_modified_slots(then_body, out);
                collect_modified_slots(else_body, out);
            }
            FastStmt::ForLoop {
                iter_slot,
                countdown_slot,
                body,
                ..
            } => {
                out.insert(*iter_slot);
                if let Some(cs) = countdown_slot {
                    out.insert(*cs);
                }
                collect_modified_slots(body, out);
            }
        }
    }
}

fn collect_autovec_uses(plan: &AutoVecPlan, out: &mut Vec<usize>) {
    match plan {
        AutoVecPlan::ByteScan {
            cursor_slot,
            pre_breaks,
            bounds_guard,
            streams,
            ..
        } => {
            out.push(*cursor_slot);
            for cond in pre_breaks {
                cond.uses(out);
            }
            if let Some(g) = bounds_guard {
                out.push(g.len_slot);
                if let Some(add_s) = g.add_slot {
                    out.push(add_s);
                }
            }
            for st in streams {
                out.push(st.base);
                if let AutoVecTarget::SlotByte(s) = st.target {
                    out.push(s);
                }
            }
        }
        AutoVecPlan::ByteSum {
            cursor_slot,
            base,
            acc_slot,
            ..
        } => {
            out.push(*cursor_slot);
            out.push(*base);
            out.push(*acc_slot);
        }
    }
}

fn collect_stmt_uses(stmt: &FastStmt, out: &mut Vec<usize>) {
    match stmt {
        FastStmt::SetConst { .. } => {}
        FastStmt::Copy { src, .. }
        | FastStmt::BitNot { src, .. }
        | FastStmt::Ror32 { src, .. }
        | FastStmt::Ror64 { src, .. } => out.push(*src),
        FastStmt::BinOp { lhs, rhs, .. }
        | FastStmt::Alu32 { lhs, rhs, .. }
        | FastStmt::AddCarry { lhs, rhs, .. } => {
            out.push(*lhs);
            out.push(*rhs);
        }
        FastStmt::AddCarryChain {
            lhs, rhs, carry_in, ..
        } => {
            out.push(*lhs);
            out.push(*rhs);
            out.push(*carry_in);
        }
        FastStmt::AndNot { not_lhs, rhs, .. } => {
            out.push(*not_lhs);
            out.push(*rhs);
        }
        FastStmt::BinOpImm { lhs, .. } => out.push(*lhs),
        FastStmt::Alu32Mem { lhs, base, .. } => {
            out.push(*lhs);
            out.push(*base);
        }
        FastStmt::Lea { base, idx, .. } => {
            if let Some(b) = base {
                out.push(*b);
            }
            if let Some((i, _)) = idx {
                out.push(*i);
            }
        }
        FastStmt::Load { base, idx, .. } => {
            out.push(*base);
            if let Some((i, _)) = idx {
                out.push(*i);
            }
        }
        FastStmt::Store { base, idx, val, .. } => {
            out.push(*base);
            if let Some((i, _)) = idx {
                out.push(*i);
            }
            out.push(*val);
        }
        FastStmt::IfNz { cond, .. } | FastStmt::BreakIf { cond } => cond.uses(out),
        FastStmt::ForLoop {
            count_slot,
            autovec,
            ..
        } => {
            out.push(*count_slot);
            if let Some(plan) = autovec {
                collect_autovec_uses(plan, out);
            }
        }
    }
}

fn collect_stmt_defs(stmt: &FastStmt, out: &mut Vec<usize>) {
    match stmt {
        FastStmt::SetConst { dst, .. }
        | FastStmt::Copy { dst, .. }
        | FastStmt::BinOp { dst, .. }
        | FastStmt::BinOpImm { dst, .. }
        | FastStmt::BitNot { dst, .. }
        | FastStmt::AndNot { dst, .. }
        | FastStmt::Ror32 { dst, .. }
        | FastStmt::Ror64 { dst, .. }
        | FastStmt::Alu32 { dst, .. }
        | FastStmt::Alu32Mem { dst, .. }
        | FastStmt::Lea { dst, .. }
        | FastStmt::Load { dst, .. } => out.push(*dst),
        FastStmt::AddCarry {
            dst_sum, dst_carry, ..
        }
        | FastStmt::AddCarryChain {
            dst_sum, dst_carry, ..
        } => {
            out.push(*dst_sum);
            out.push(*dst_carry);
        }
        FastStmt::Store { .. }
        | FastStmt::IfNz { .. }
        | FastStmt::ForLoop { .. }
        | FastStmt::BreakIf { .. } => {}
    }
}

fn collect_all_uses_recursive(stmts: &[FastStmt], out: &mut BTreeSet<usize>) {
    let mut tmp = Vec::new();
    for s in stmts {
        tmp.clear();
        collect_stmt_uses(s, &mut tmp);
        for u in &tmp {
            out.insert(*u);
        }
        match s {
            FastStmt::IfNz {
                then_body,
                else_body,
                ..
            } => {
                collect_all_uses_recursive(then_body, out);
                collect_all_uses_recursive(else_body, out);
            }
            FastStmt::ForLoop { body, .. } => {
                collect_all_uses_recursive(body, out);
            }
            _ => {}
        }
    }
}

fn flatten_store_world_stmt(
    stmt: &StoreWorldStmt,
    out: &mut Vec<FastStmt>,
) -> Result<(), CallError> {
    match stmt {
        StoreWorldStmt::Nop => Ok(()),
        StoreWorldStmt::SetConst { dst, imm } => {
            out.push(FastStmt::SetConst {
                dst: *dst,
                imm: *imm,
            });
            Ok(())
        }
        StoreWorldStmt::Copy { dst, src } => {
            if dst != src {
                out.push(FastStmt::Copy {
                    dst: *dst,
                    src: *src,
                });
            }
            Ok(())
        }
        StoreWorldStmt::BinOp { op, dst, lhs, rhs } => {
            out.push(FastStmt::BinOp {
                op: *op,
                dst: *dst,
                lhs: *lhs,
                rhs: *rhs,
            });
            Ok(())
        }
        StoreWorldStmt::Load {
            rc,
            width,
            dst,
            base,
            idx,
        } => {
            out.push(FastStmt::Load {
                width: *width,
                be: false,
                volatile: *rc == MemRegionClass::MmioVolatile,
                dst: *dst,
                base: *base,
                idx: Some((*idx, 1)),
                disp: 0,
            });
            Ok(())
        }
        StoreWorldStmt::LoadBE {
            rc,
            width,
            dst,
            base,
            idx,
        } => {
            out.push(FastStmt::Load {
                width: *width,
                be: true,
                volatile: *rc == MemRegionClass::MmioVolatile,
                dst: *dst,
                base: *base,
                idx: Some((*idx, 1)),
                disp: 0,
            });
            Ok(())
        }
        StoreWorldStmt::Store {
            rc,
            width,
            base,
            idx,
            val,
        } => {
            out.push(FastStmt::Store {
                width: *width,
                be: false,
                volatile: *rc == MemRegionClass::MmioVolatile,
                base: *base,
                idx: Some((*idx, 1)),
                disp: 0,
                val: *val,
            });
            Ok(())
        }
        StoreWorldStmt::StoreBE {
            rc,
            width,
            base,
            idx,
            val,
        } => {
            out.push(FastStmt::Store {
                width: *width,
                be: true,
                volatile: *rc == MemRegionClass::MmioVolatile,
                base: *base,
                idx: Some((*idx, 1)),
                disp: 0,
                val: *val,
            });
            Ok(())
        }
        StoreWorldStmt::Call { .. } | StoreWorldStmt::CallSW { .. } => Err(CallError::new(
            "E_FAST_UNSUPPORTED_CALL",
            "nssa_fast_codegen supports leaf StoreWorldSsaProgram without Call/CallSW",
        )),
        StoreWorldStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => {
            let mut tb = Vec::new();
            let mut eb = Vec::new();
            flatten_store_world_stmt(then_body, &mut tb)?;
            flatten_store_world_stmt(else_body, &mut eb)?;
            out.push(FastStmt::IfNz {
                cond: CondExpr::NonZero(*cond),
                then_body: tb,
                else_body: eb,
            });
            Ok(())
        }
        StoreWorldStmt::ForLoop {
            count_slot,
            iter_slot,
            body,
        } => {
            let mut fb = Vec::new();
            flatten_store_world_stmt(body, &mut fb)?;
            out.push(FastStmt::ForLoop {
                count_slot: *count_slot,
                iter_slot: *iter_slot,
                countdown_slot: None,
                autovec: None,
                body: fb,
            });
            Ok(())
        }
        StoreWorldStmt::BreakIf { cond_slot } => {
            out.push(FastStmt::BreakIf {
                cond: CondExpr::NonZero(*cond_slot),
            });
            Ok(())
        }
        StoreWorldStmt::Pair(a, b) => {
            flatten_store_world_stmt(a, out)?;
            flatten_store_world_stmt(b, out)
        }
    }
}

// ============================================================================
// Stage 2: General-Purpose Optimization Pipeline
// ============================================================================

struct OptCtx {
    next_slot: usize,
    stats: FastCodegenStats,
}

impl OptCtx {
    fn alloc_slot(&mut self) -> usize {
        let s = self.next_slot;
        self.next_slot = self.next_slot.saturating_add(1);
        s
    }
}

/// Pass 2.1: General constant-trip `ForLoop` unrolling (`count <= 16`, no `BreakIf` at loop level).
fn unroll_constant_loops(
    stmts: Vec<FastStmt>,
    consts: &mut BTreeMap<usize, u64>,
    ctx: &mut OptCtx,
) -> Vec<FastStmt> {
    let mut out = Vec::with_capacity(stmts.len());
    for stmt in stmts {
        match stmt {
            FastStmt::SetConst { dst, imm } => {
                consts.insert(dst, imm);
                out.push(FastStmt::SetConst { dst, imm });
            }
            FastStmt::Copy { dst, src } => {
                if let Some(&v) = consts.get(&src) {
                    consts.insert(dst, v);
                } else {
                    consts.remove(&dst);
                }
                out.push(FastStmt::Copy { dst, src });
            }
            FastStmt::ForLoop {
                count_slot,
                iter_slot,
                countdown_slot,
                autovec,
                body,
            } => {
                let maybe_trip = consts.get(&count_slot).copied();
                let body_n = stmt_count_fast(&body);
                if let Some(trip) = maybe_trip {
                    let can_unroll = trip <= 16
                        && !has_top_level_break(&body)
                        && (trip as usize).saturating_mul(body_n) <= 2500;
                    if can_unroll {
                        ctx.stats.loops_unrolled = ctx.stats.loops_unrolled.saturating_add(1);
                        let mut modified = BTreeSet::new();
                        collect_modified_slots(&body, &mut modified);
                        for m in &modified {
                            consts.remove(m);
                        }
                        for iter in 0..trip {
                            out.push(FastStmt::SetConst {
                                dst: iter_slot,
                                imm: iter,
                            });
                            let mut inner_consts = consts.clone();
                            inner_consts.insert(iter_slot, iter);
                            let unrolled_iter =
                                unroll_constant_loops(body.clone(), &mut inner_consts, ctx);
                            out.extend(unrolled_iter);
                            for m in &modified {
                                consts.remove(m);
                            }
                        }
                        out.push(FastStmt::SetConst {
                            dst: iter_slot,
                            imm: trip,
                        });
                        consts.insert(iter_slot, trip);
                        continue;
                    }
                    // General 2x unrolling for constant even-trip inner loops (>= 32 iters,
                    // no nested loops, no top-level BreakIf, iter_slot unused in body)!
                    let mut body_uses = BTreeSet::new();
                    collect_all_uses_recursive(&body, &mut body_uses);
                    let can_unroll_2x = trip >= 32
                        && (trip & 1) == 0
                        && body_n <= 75
                        && !has_top_level_break(&body)
                        && !has_any_loop(&body)
                        && !body_uses.contains(&iter_slot);
                    if can_unroll_2x {
                        ctx.stats.loops_unrolled = ctx.stats.loops_unrolled.saturating_add(1);
                        let half_slot = ctx.alloc_slot();
                        out.push(FastStmt::SetConst {
                            dst: half_slot,
                            imm: trip / 2,
                        });
                        consts.insert(half_slot, trip / 2);
                        let mut modified = BTreeSet::new();
                        collect_modified_slots(&body, &mut modified);
                        modified.insert(iter_slot);
                        for m in &modified {
                            consts.remove(m);
                        }
                        let mut unrolled_body = Vec::with_capacity(body.len() * 2);
                        unrolled_body.extend(body.iter().cloned());
                        unrolled_body.extend(body);
                        out.push(FastStmt::ForLoop {
                            count_slot: half_slot,
                            iter_slot,
                            countdown_slot,
                            autovec,
                            body: unrolled_body,
                        });
                        continue;
                    }
                }
                let mut modified = BTreeSet::new();
                collect_modified_slots(&body, &mut modified);
                modified.insert(iter_slot);
                if let Some(cs) = countdown_slot {
                    modified.insert(cs);
                }
                for m in &modified {
                    consts.remove(m);
                }
                let mut inner_consts = consts.clone();
                let new_body = unroll_constant_loops(body, &mut inner_consts, ctx);
                out.push(FastStmt::ForLoop {
                    count_slot,
                    iter_slot,
                    countdown_slot,
                    autovec,
                    body: new_body,
                });
            }
            FastStmt::IfNz {
                cond,
                then_body,
                else_body,
            } => {
                let mut tc = consts.clone();
                let mut ec = consts.clone();
                let tb = unroll_constant_loops(then_body, &mut tc, ctx);
                let eb = unroll_constant_loops(else_body, &mut ec, ctx);
                let mut modified = BTreeSet::new();
                collect_modified_slots(&tb, &mut modified);
                collect_modified_slots(&eb, &mut modified);
                for m in &modified {
                    consts.remove(m);
                }
                out.push(FastStmt::IfNz {
                    cond,
                    then_body: tb,
                    else_body: eb,
                });
            }
            other => {
                let mut defs = Vec::new();
                collect_stmt_defs(&other, &mut defs);
                for d in defs {
                    consts.remove(&d);
                }
                out.push(other);
            }
        }
    }
    out
}

/// Forward constant propagation, copy propagation, and algebraic folding.
#[derive(Clone, Default)]
struct PropEnv {
    consts: BTreeMap<usize, u64>,
    copies: BTreeMap<usize, usize>,
    /// Deduplication map for large (non-i32) 64-bit constants: `imm -> canonical_slot`.
    large_const_slot: BTreeMap<u64, usize>,
}

impl PropEnv {
    fn resolve_copy(&self, mut s: usize) -> usize {
        let mut hops = 0usize;
        while let Some(&src) = self.copies.get(&s) {
            if src == s || hops >= 16 {
                break;
            }
            s = src;
            hops += 1;
        }
        s
    }

    fn invalidate(&mut self, slot: usize) {
        self.consts.remove(&slot);
        self.copies.remove(&slot);
        self.large_const_slot.retain(|_, &mut s| s != slot);
        let to_remove: Vec<usize> = self
            .copies
            .iter()
            .filter_map(|(&k, &v)| if v == slot { Some(k) } else { None })
            .collect();
        for k in to_remove {
            self.copies.remove(&k);
        }
    }

    fn set_const(&mut self, dst: usize, imm: u64) {
        self.invalidate(dst);
        self.consts.insert(dst, imm);
        if fits_i32(imm).is_none() && imm > 0xffff_ffff {
            self.large_const_slot.entry(imm).or_insert(dst);
        }
    }

    fn set_copy(&mut self, dst: usize, src: usize) {
        let root = self.resolve_copy(src);
        let c = self.consts.get(&root).copied();
        self.invalidate(dst);
        if let Some(imm) = c {
            self.consts.insert(dst, imm);
        } else if root != dst {
            self.copies.insert(dst, root);
        }
    }
}

fn propagate_and_fold(stmts: Vec<FastStmt>, env: &mut PropEnv, ctx: &mut OptCtx) -> Vec<FastStmt> {
    let mut out = Vec::with_capacity(stmts.len());
    for stmt in stmts {
        match stmt {
            FastStmt::SetConst { dst, imm } => {
                // Deduplicate identical large 64-bit constants so they share ONE register!
                if fits_i32(imm).is_none() && imm > 0xffff_ffff {
                    if let Some(&existing) = env.large_const_slot.get(&imm) {
                        if existing != dst {
                            env.invalidate(dst);
                            env.consts.insert(dst, imm);
                            env.copies.insert(dst, existing);
                            ctx.stats.constants_folded =
                                ctx.stats.constants_folded.saturating_add(1);
                            out.push(FastStmt::Copy { dst, src: existing });
                            continue;
                        }
                    }
                }
                env.set_const(dst, imm);
                out.push(FastStmt::SetConst { dst, imm });
            }
            FastStmt::Copy { dst, src } => {
                let r = env.resolve_copy(src);
                if r != src {
                    ctx.stats.copies_propagated = ctx.stats.copies_propagated.saturating_add(1);
                }
                if let Some(&imm) = env.consts.get(&r) {
                    if fits_i32(imm).is_some() || imm <= 0xffff_ffff {
                        env.set_const(dst, imm);
                        out.push(FastStmt::SetConst { dst, imm });
                        ctx.stats.constants_folded = ctx.stats.constants_folded.saturating_add(1);
                        continue;
                    }
                }
                if dst != r {
                    env.set_copy(dst, r);
                    out.push(FastStmt::Copy { dst, src: r });
                }
            }
            FastStmt::BitNot { dst, src } => {
                let r = env.resolve_copy(src);
                if let Some(&v) = env.consts.get(&r) {
                    let res = !v;
                    env.set_const(dst, res);
                    out.push(FastStmt::SetConst { dst, imm: res });
                    ctx.stats.constants_folded = ctx.stats.constants_folded.saturating_add(1);
                } else {
                    env.invalidate(dst);
                    out.push(FastStmt::BitNot { dst, src: r });
                }
            }
            FastStmt::AndNot { dst, not_lhs, rhs } => {
                let a = env.resolve_copy(not_lhs);
                let b = env.resolve_copy(rhs);
                if let (Some(&va), Some(&vb)) = (env.consts.get(&a), env.consts.get(&b)) {
                    let res = (!va) & vb;
                    env.set_const(dst, res);
                    out.push(FastStmt::SetConst { dst, imm: res });
                    ctx.stats.constants_folded = ctx.stats.constants_folded.saturating_add(1);
                } else {
                    env.invalidate(dst);
                    out.push(FastStmt::AndNot {
                        dst,
                        not_lhs: a,
                        rhs: b,
                    });
                }
            }
            FastStmt::Ror32 { dst, src, imm } => {
                let r = env.resolve_copy(src);
                if let Some(&v) = env.consts.get(&r) {
                    let res = u64::from((v as u32).rotate_right(u32::from(imm)));
                    env.set_const(dst, res);
                    out.push(FastStmt::SetConst { dst, imm: res });
                    ctx.stats.constants_folded = ctx.stats.constants_folded.saturating_add(1);
                } else {
                    env.invalidate(dst);
                    out.push(FastStmt::Ror32 { dst, src: r, imm });
                }
            }
            FastStmt::Ror64 { dst, src, imm } => {
                let r = env.resolve_copy(src);
                if let Some(&v) = env.consts.get(&r) {
                    let res = v.rotate_right(u32::from(imm));
                    env.set_const(dst, res);
                    out.push(FastStmt::SetConst { dst, imm: res });
                    ctx.stats.constants_folded = ctx.stats.constants_folded.saturating_add(1);
                } else {
                    env.invalidate(dst);
                    out.push(FastStmt::Ror64 { dst, src: r, imm });
                }
            }
            FastStmt::Alu32 { op, dst, lhs, rhs } => {
                let a = env.resolve_copy(lhs);
                let b = env.resolve_copy(rhs);
                if let (Some(&va), Some(&vb)) = (env.consts.get(&a), env.consts.get(&b)) {
                    let a32 = va as u32;
                    let b32 = vb as u32;
                    let res = u64::from(match op {
                        Alu32Op::Add => a32.wrapping_add(b32),
                        Alu32Op::Sub => a32.wrapping_sub(b32),
                        Alu32Op::Band => a32 & b32,
                        Alu32Op::Bor => a32 | b32,
                        Alu32Op::Bxor => a32 ^ b32,
                    });
                    env.set_const(dst, res);
                    out.push(FastStmt::SetConst { dst, imm: res });
                    ctx.stats.constants_folded = ctx.stats.constants_folded.saturating_add(1);
                } else {
                    env.invalidate(dst);
                    out.push(FastStmt::Alu32 {
                        op,
                        dst,
                        lhs: a,
                        rhs: b,
                    });
                }
            }
            FastStmt::Alu32Mem {
                op,
                dst,
                lhs,
                base,
                disp,
            } => {
                let a = env.resolve_copy(lhs);
                let b = env.resolve_copy(base);
                env.invalidate(dst);
                out.push(FastStmt::Alu32Mem {
                    op,
                    dst,
                    lhs: a,
                    base: b,
                    disp,
                });
            }
            FastStmt::AddCarry {
                dst_sum,
                dst_carry,
                lhs,
                rhs,
            } => {
                let a = env.resolve_copy(lhs);
                let b = env.resolve_copy(rhs);
                env.invalidate(dst_sum);
                env.invalidate(dst_carry);
                out.push(FastStmt::AddCarry {
                    dst_sum,
                    dst_carry,
                    lhs: a,
                    rhs: b,
                });
            }
            FastStmt::AddCarryChain {
                dst_sum,
                dst_carry,
                lhs,
                rhs,
                carry_in,
            } => {
                let a = env.resolve_copy(lhs);
                let b = env.resolve_copy(rhs);
                let c = env.resolve_copy(carry_in);
                env.invalidate(dst_sum);
                env.invalidate(dst_carry);
                out.push(FastStmt::AddCarryChain {
                    dst_sum,
                    dst_carry,
                    lhs: a,
                    rhs: b,
                    carry_in: c,
                });
            }
            FastStmt::Lea {
                dst,
                base,
                idx,
                disp,
            } => {
                let nb = base.map(|b| env.resolve_copy(b));
                let ni = idx.map(|(i, sc)| (env.resolve_copy(i), sc));
                env.invalidate(dst);
                out.push(FastStmt::Lea {
                    dst,
                    base: nb,
                    idx: ni,
                    disp,
                });
            }
            FastStmt::BinOp { op, dst, lhs, rhs } => {
                let a = env.resolve_copy(lhs);
                let b = env.resolve_copy(rhs);
                if a != lhs || b != rhs {
                    ctx.stats.copies_propagated = ctx.stats.copies_propagated.saturating_add(1);
                }
                let ca = env.consts.get(&a).copied();
                let cb = env.consts.get(&b).copied();
                if let (Some(va), Some(vb)) = (ca, cb) {
                    let res = op.eval(va, vb);
                    env.set_const(dst, res);
                    out.push(FastStmt::SetConst { dst, imm: res });
                    ctx.stats.constants_folded = ctx.stats.constants_folded.saturating_add(1);
                    continue;
                }
                // Same-operand algebraic simplifications
                if a == b {
                    match op {
                        ScalarBinOp::Sub | ScalarBinOp::Bxor | ScalarBinOp::Ne | ScalarBinOp::Ult | ScalarBinOp::Slt => {
                            env.set_const(dst, 0);
                            out.push(FastStmt::SetConst { dst, imm: 0 });
                            ctx.stats.constants_folded = ctx.stats.constants_folded.saturating_add(1);
                            continue;
                        }
                        ScalarBinOp::Eq | ScalarBinOp::Ule | ScalarBinOp::Sle => {
                            env.set_const(dst, 1);
                            out.push(FastStmt::SetConst { dst, imm: 1 });
                            ctx.stats.constants_folded = ctx.stats.constants_folded.saturating_add(1);
                            continue;
                        }
                        ScalarBinOp::Band | ScalarBinOp::Bor => {
                            if dst != a {
                                env.set_copy(dst, a);
                                out.push(FastStmt::Copy { dst, src: a });
                            }
                            continue;
                        }
                        _ => {}
                    }
                }
                // Canonicalize commutative op with constant on LHS -> RHS
                let (eff_op, eff_lhs, eff_rhs_const) = if let Some(vb) = cb {
                    (op, a, Some(vb))
                } else if let Some(va) = ca {
                    if is_commutative(op) {
                        (op, b, Some(va))
                    } else {
                        (op, a, None)
                    }
                } else {
                    (op, a, None)
                };

                if let Some(imm) = eff_rhs_const {
                    if let Some(simplified) = simplify_binop_imm(eff_op, dst, eff_lhs, imm, env, ctx)
                    {
                        if let Some(s) = simplified {
                            out.push(s);
                        }
                        continue;
                    }
                    if can_encode_imm(eff_op, imm) {
                        let norm_imm = match eff_op {
                            ScalarBinOp::Shl | ScalarBinOp::Shr => imm & 63,
                            _ => imm,
                        };
                        env.invalidate(dst);
                        out.push(FastStmt::BinOpImm {
                            op: eff_op,
                            dst,
                            lhs: eff_lhs,
                            imm: norm_imm,
                        });
                        ctx.stats.constants_folded = ctx.stats.constants_folded.saturating_add(1);
                        continue;
                    }
                }
                env.invalidate(dst);
                out.push(FastStmt::BinOp {
                    op,
                    dst,
                    lhs: a,
                    rhs: b,
                });
            }
            FastStmt::BinOpImm { op, dst, lhs, imm } => {
                let a = env.resolve_copy(lhs);
                if a != lhs {
                    ctx.stats.copies_propagated = ctx.stats.copies_propagated.saturating_add(1);
                }
                if let Some(&va) = env.consts.get(&a) {
                    let res = op.eval(va, imm);
                    env.set_const(dst, res);
                    out.push(FastStmt::SetConst { dst, imm: res });
                    ctx.stats.constants_folded = ctx.stats.constants_folded.saturating_add(1);
                    continue;
                }
                if let Some(simplified) = simplify_binop_imm(op, dst, a, imm, env, ctx) {
                    if let Some(s) = simplified {
                        out.push(s);
                    }
                    continue;
                }
                // Fold `AddImm` chains in straight-line code (e.g. from 2x unrolling:
                // `ptr = ptr + 32; ...; ptr = ptr + 32` -> folds `[ptr + 32 + 0..24]`!)
                if let Some(FastStmt::BinOpImm {
                    op: ScalarBinOp::Add,
                    dst: pd,
                    lhs: pl,
                    imm: pimm,
                }) = out.last().cloned()
                {
                    if op == ScalarBinOp::Add && pd == a && dst == a {
                        if let (Some(i1), Some(i2)) = (fits_i32(pimm), fits_i32(imm)) {
                            if let Some(sum) = i1.checked_add(i2) {
                                out.pop();
                                env.invalidate(dst);
                                out.push(FastStmt::BinOpImm {
                                    op: ScalarBinOp::Add,
                                    dst,
                                    lhs: pl,
                                    imm: sum as i64 as u64,
                                });
                                ctx.stats.constants_folded =
                                    ctx.stats.constants_folded.saturating_add(1);
                                continue;
                            }
                        }
                    }
                }
                env.invalidate(dst);
                out.push(FastStmt::BinOpImm {
                    op,
                    dst,
                    lhs: a,
                    imm,
                });
            }
            FastStmt::Load {
                width,
                be,
                volatile,
                dst,
                base,
                idx,
                disp,
            } => {
                let nb = env.resolve_copy(base);
                let mut ndisp = disp;
                let mut nidx = idx.map(|(i, sc)| (env.resolve_copy(i), sc));
                if let Some((i_slot, scale)) = nidx {
                    if let Some(&iv) = env.consts.get(&i_slot) {
                        let scaled = iv.wrapping_mul(u64::from(scale));
                        if let Some(add_d) = fits_i32(scaled) {
                            if let Some(sum) = ndisp.checked_add(add_d) {
                                ndisp = sum;
                                nidx = None;
                                ctx.stats.addr_modes_folded =
                                    ctx.stats.addr_modes_folded.saturating_add(1);
                            }
                        }
                    }
                }
                env.invalidate(dst);
                out.push(FastStmt::Load {
                    width,
                    be,
                    volatile,
                    dst,
                    base: nb,
                    idx: nidx,
                    disp: ndisp,
                });
            }
            FastStmt::Store {
                width,
                be,
                volatile,
                base,
                idx,
                disp,
                val,
            } => {
                let nb = env.resolve_copy(base);
                let nv = env.resolve_copy(val);
                let mut ndisp = disp;
                let mut nidx = idx.map(|(i, sc)| (env.resolve_copy(i), sc));
                if let Some((i_slot, scale)) = nidx {
                    if let Some(&iv) = env.consts.get(&i_slot) {
                        let scaled = iv.wrapping_mul(u64::from(scale));
                        if let Some(add_d) = fits_i32(scaled) {
                            if let Some(sum) = ndisp.checked_add(add_d) {
                                ndisp = sum;
                                nidx = None;
                                ctx.stats.addr_modes_folded =
                                    ctx.stats.addr_modes_folded.saturating_add(1);
                            }
                        }
                    }
                }
                out.push(FastStmt::Store {
                    width,
                    be,
                    volatile,
                    base: nb,
                    idx: nidx,
                    disp: ndisp,
                    val: nv,
                });
            }
            FastStmt::IfNz {
                mut cond,
                then_body,
                else_body,
            } => {
                cond.rewrite_uses(|s| env.resolve_copy(s));
                if let CondExpr::NonZero(cslot) = cond {
                    if let Some(&cv) = env.consts.get(&cslot) {
                        ctx.stats.constants_folded = ctx.stats.constants_folded.saturating_add(1);
                        let chosen = if cv != 0 { then_body } else { else_body };
                        let simplified = propagate_and_fold(chosen, env, ctx);
                        out.extend(simplified);
                        continue;
                    }
                }
                let mut tenv = env.clone();
                let mut eenv = env.clone();
                let tb = propagate_and_fold(then_body, &mut tenv, ctx);
                let eb = propagate_and_fold(else_body, &mut eenv, ctx);
                let mut modified = BTreeSet::new();
                collect_modified_slots(&tb, &mut modified);
                collect_modified_slots(&eb, &mut modified);
                for m in &modified {
                    env.invalidate(*m);
                }
                out.push(FastStmt::IfNz {
                    cond,
                    then_body: tb,
                    else_body: eb,
                });
            }
            FastStmt::ForLoop {
                count_slot,
                iter_slot,
                countdown_slot,
                autovec,
                body,
            } => {
                let nc = env.resolve_copy(count_slot);
                let mut modified = BTreeSet::new();
                collect_modified_slots(&body, &mut modified);
                modified.insert(iter_slot);
                if let Some(cs) = countdown_slot {
                    modified.insert(cs);
                }
                for m in &modified {
                    env.invalidate(*m);
                }
                let mut inner_env = env.clone();
                let nb = propagate_and_fold(body, &mut inner_env, ctx);
                out.push(FastStmt::ForLoop {
                    count_slot: nc,
                    iter_slot,
                    countdown_slot,
                    autovec,
                    body: nb,
                });
            }
            FastStmt::BreakIf { mut cond } => {
                cond.rewrite_uses(|s| env.resolve_copy(s));
                out.push(FastStmt::BreakIf { cond });
            }
        }
    }
    out
}

/// Returns `Some(None)` if eliminated completely (identity self-copy), `Some(Some(stmt))` if replaced.
fn simplify_binop_imm(
    op: ScalarBinOp,
    dst: usize,
    lhs: usize,
    imm: u64,
    env: &mut PropEnv,
    ctx: &mut OptCtx,
) -> Option<Option<FastStmt>> {
    match (op, imm) {
        (
            ScalarBinOp::Add
            | ScalarBinOp::Sub
            | ScalarBinOp::Bor
            | ScalarBinOp::Bxor
            | ScalarBinOp::Shl
            | ScalarBinOp::Shr,
            0,
        )
        | (ScalarBinOp::Mul, 1)
        | (ScalarBinOp::Band, u64::MAX) => {
            ctx.stats.constants_folded = ctx.stats.constants_folded.saturating_add(1);
            if dst == lhs {
                Some(None)
            } else {
                env.set_copy(dst, lhs);
                Some(Some(FastStmt::Copy { dst, src: lhs }))
            }
        }
        (ScalarBinOp::Band | ScalarBinOp::Mul, 0) => {
            ctx.stats.constants_folded = ctx.stats.constants_folded.saturating_add(1);
            env.set_const(dst, 0);
            Some(Some(FastStmt::SetConst { dst, imm: 0 }))
        }
        (ScalarBinOp::Bxor, u64::MAX) => {
            ctx.stats.constants_folded = ctx.stats.constants_folded.saturating_add(1);
            env.invalidate(dst);
            Some(Some(FastStmt::BitNot { dst, src: lhs }))
        }
        (ScalarBinOp::Mul, p) if p.is_power_of_two() && p > 1 => {
            ctx.stats.constants_folded = ctx.stats.constants_folded.saturating_add(1);
            env.invalidate(dst);
            Some(Some(FastStmt::BinOpImm {
                op: ScalarBinOp::Shl,
                dst,
                lhs,
                imm: u64::from(p.trailing_zeros()),
            }))
        }
        _ => None,
    }
}

/// Count how many times each slot is read in a straight-line slice (conservatively counting
/// nested control flow uses as >= 2 so we never fold across control-flow boundaries unsafely).
fn count_local_uses(stmts: &[FastStmt]) -> BTreeMap<usize, usize> {
    let mut counts = BTreeMap::new();
    let mut tmp = Vec::new();
    for s in stmts {
        tmp.clear();
        collect_stmt_uses(s, &mut tmp);
        for u in &tmp {
            *counts.entry(*u).or_insert(0) += 1;
        }
        match s {
            FastStmt::IfNz {
                then_body,
                else_body,
                ..
            } => {
                let mut nested = BTreeSet::new();
                collect_all_uses_recursive(then_body, &mut nested);
                collect_all_uses_recursive(else_body, &mut nested);
                for u in nested {
                    *counts.entry(u).or_insert(0) += 2;
                }
            }
            FastStmt::ForLoop { body, .. } => {
                let mut nested = BTreeSet::new();
                collect_all_uses_recursive(body, &mut nested);
                for u in nested {
                    *counts.entry(u).or_insert(0) += 2;
                }
            }
            _ => {}
        }
    }
    counts
}

/// Infer which slots that are `{0, 1}` on loop entry remain `{0, 1}` across every write inside `body`.
fn infer_loop_preserved_bools(
    body: &[FastStmt],
    entry_bools: &BTreeSet<usize>,
) -> BTreeSet<usize> {
    let mut bools = entry_bools.clone();
    // Run simple optimistic propagation inside `body` to see which slots remain `{0,1}` at every def
    for _ in 0..8 {
        let mut bad = BTreeSet::new();
        let mut local = bools.clone();
        check_bool_writes(body, &mut local, &mut bad);
        if bad.is_empty() {
            break;
        }
        for b in bad {
            bools.remove(&b);
        }
    }
    bools
}

fn check_bool_writes(
    stmts: &[FastStmt],
    known_bool: &mut BTreeSet<usize>,
    bad: &mut BTreeSet<usize>,
) {
    for s in stmts {
        match s {
            FastStmt::SetConst { dst, imm } => {
                if *imm <= 1 {
                    known_bool.insert(*dst);
                } else {
                    known_bool.remove(dst);
                    bad.insert(*dst);
                }
            }
            FastStmt::Copy { dst, src } => {
                if known_bool.contains(src) {
                    known_bool.insert(*dst);
                } else {
                    known_bool.remove(dst);
                    bad.insert(*dst);
                }
            }
            FastStmt::BinOp { op, dst, lhs, rhs } => {
                let res_bool = matches!(
                    op,
                    ScalarBinOp::Eq
                        | ScalarBinOp::Ne
                        | ScalarBinOp::Ult
                        | ScalarBinOp::Ule
                        | ScalarBinOp::Slt
                        | ScalarBinOp::Sle
                ) || (matches!(op, ScalarBinOp::Bor | ScalarBinOp::Bxor)
                    && known_bool.contains(lhs)
                    && known_bool.contains(rhs))
                    || (*op == ScalarBinOp::Band
                        && (known_bool.contains(lhs) || known_bool.contains(rhs)));
                if res_bool {
                    known_bool.insert(*dst);
                } else {
                    known_bool.remove(dst);
                    bad.insert(*dst);
                }
            }
            FastStmt::BinOpImm { op, dst, imm, .. } => {
                let res_bool = matches!(
                    op,
                    ScalarBinOp::Eq
                        | ScalarBinOp::Ne
                        | ScalarBinOp::Ult
                        | ScalarBinOp::Ule
                        | ScalarBinOp::Slt
                        | ScalarBinOp::Sle
                ) || (*op == ScalarBinOp::Band && *imm <= 1)
                    || (*op == ScalarBinOp::Shr && (*imm & 63) == 63);
                if res_bool {
                    known_bool.insert(*dst);
                } else {
                    known_bool.remove(dst);
                    bad.insert(*dst);
                }
            }
            FastStmt::AddCarry {
                dst_sum, dst_carry, ..
            }
            | FastStmt::AddCarryChain {
                dst_sum, dst_carry, ..
            } => {
                known_bool.remove(dst_sum);
                bad.insert(*dst_sum);
                known_bool.insert(*dst_carry);
            }
            FastStmt::IfNz {
                then_body,
                else_body,
                ..
            } => {
                let mut t = known_bool.clone();
                let mut e = known_bool.clone();
                check_bool_writes(then_body, &mut t, bad);
                check_bool_writes(else_body, &mut e, bad);
                let mut mods = BTreeSet::new();
                collect_modified_slots(then_body, &mut mods);
                collect_modified_slots(else_body, &mut mods);
                for m in mods {
                    if !t.contains(&m) || !e.contains(&m) {
                        known_bool.remove(&m);
                    }
                }
            }
            FastStmt::ForLoop { body, iter_slot, countdown_slot, .. } => {
                known_bool.remove(iter_slot);
                bad.insert(*iter_slot);
                if let Some(cs) = countdown_slot {
                    known_bool.remove(cs);
                    bad.insert(*cs);
                }
                check_bool_writes(body, known_bool, bad);
            }
            other => {
                let mut defs = Vec::new();
                collect_stmt_defs(other, &mut defs);
                for d in defs {
                    known_bool.remove(&d);
                    bad.insert(d);
                }
            }
        }
    }
}

/// Pass 2.3: General Bitwise, Rotate, 32-bit Width-Narrowing, `ANDN`, De Morgan, `LEA`,
/// Addressing-Mode Folding, and Carry-Out Fusion!
fn recognize_idioms(
    stmts: Vec<FastStmt>,
    is_u32_in: &BTreeSet<usize>,
    is_bool_in: &BTreeSet<usize>,
    consts_in: &BTreeMap<usize, u64>,
    live_out_after: &BTreeSet<usize>,
    break_live: Option<&BTreeSet<usize>>,
    ctx: &mut OptCtx,
) -> Vec<FastStmt> {
    // First compute exact live-after per statement!
    let live_after_vec = compute_live_after_vec(&stmts, live_out_after, break_live);
    let mut work = Vec::with_capacity(stmts.len());
    let mut is_u32 = is_u32_in.clone();
    let mut is_bool = is_bool_in.clone();
    let mut consts = consts_in.clone();

    // Track defining statement index in `work` for each slot (valid until overwritten)
    #[derive(Clone, Debug)]
    enum DefInfo {
        ShrImm { src: usize, k: u8 },
        ShlImm { src: usize, k: u8 },
        AddReg { lhs: usize, rhs: usize },
        AddImm { lhs: usize, imm: i32 },
        SubReg { lhs: usize, rhs: usize },
        BandReg { lhs: usize, rhs: usize },
        BorReg { lhs: usize, rhs: usize },
        BxorReg { lhs: usize, rhs: usize },
        BitNot { src: usize },
        AndNot { not_lhs: usize, rhs: usize },
    }

    let local_uses = count_local_uses(&stmts);
    let is_single_use = |slot: usize| -> bool {
        local_uses.get(&slot).copied().unwrap_or(0) == 1 && !live_out_after.contains(&slot)
    };

    let mut defs: BTreeMap<usize, DefInfo> = BTreeMap::new();
    let mut def_ver: BTreeMap<usize, usize> = BTreeMap::new();
    let mut op_ver: BTreeMap<usize, (usize, usize)> = BTreeMap::new(); // slot -> (lhs_ver, rhs_ver)
    let bump_ver = |slot: usize, ver: &mut BTreeMap<usize, usize>| -> usize {
        let e = ver.entry(slot).or_insert(0);
        *e = e.saturating_add(1);
        *e
    };
    let get_ver = |slot: usize, ver: &BTreeMap<usize, usize>| -> usize {
        ver.get(&slot).copied().unwrap_or(0)
    };

    for (stmt_idx, stmt) in stmts.into_iter().enumerate() {
        let stmt_live_after = &live_after_vec[stmt_idx];
        match stmt {
            FastStmt::IfNz {
                cond,
                then_body,
                else_body,
            } => {
                let mut mod_set = BTreeSet::new();
                collect_modified_slots(&then_body, &mut mod_set);
                collect_modified_slots(&else_body, &mut mod_set);
                let tb = recognize_idioms(
                    then_body,
                    &is_u32,
                    &is_bool,
                    &consts,
                    stmt_live_after,
                    break_live,
                    ctx,
                );
                let eb = recognize_idioms(
                    else_body,
                    &is_u32,
                    &is_bool,
                    &consts,
                    stmt_live_after,
                    break_live,
                    ctx,
                );
                for m in &mod_set {
                    is_u32.remove(m);
                    is_bool.remove(m);
                    consts.remove(m);
                    defs.remove(m);
                    bump_ver(*m, &mut def_ver);
                }
                work.push(FastStmt::IfNz {
                    cond,
                    then_body: tb,
                    else_body: eb,
                });
            }
            FastStmt::ForLoop {
                count_slot,
                iter_slot,
                countdown_slot,
                autovec,
                body,
            } => {
                let mut mod_set = BTreeSet::new();
                collect_modified_slots(&body, &mut mod_set);
                mod_set.insert(iter_slot);
                if let Some(cs) = countdown_slot {
                    mod_set.insert(cs);
                }
                // Check which modified slots remain provably boolean `{0, 1}` across the loop!
                let preserved_bools = infer_loop_preserved_bools(&body, &is_bool);
                for m in &mod_set {
                    is_u32.remove(m);
                    if !preserved_bools.contains(m) {
                        is_bool.remove(m);
                    }
                    consts.remove(m);
                    defs.remove(m);
                    bump_ver(*m, &mut def_ver);
                }
                let mut back_live = stmt_live_after.clone();
                for _ in 0..16 {
                    let mut b = back_live.clone();
                    if let Some(cs) = countdown_slot {
                        b.insert(cs);
                    } else {
                        b.insert(iter_slot);
                        b.insert(count_slot);
                    }
                    let bin = compute_live_in(&body, &b, Some(stmt_live_after));
                    let mut next = stmt_live_after.clone();
                    next.extend(bin);
                    if next == back_live {
                        break;
                    }
                    back_live = next;
                }
                let nb = recognize_idioms(
                    body,
                    &is_u32,
                    &is_bool,
                    &consts,
                    &back_live,
                    Some(stmt_live_after),
                    ctx,
                );
                work.push(FastStmt::ForLoop {
                    count_slot,
                    iter_slot,
                    countdown_slot,
                    autovec,
                    body: nb,
                });
            }
            FastStmt::SetConst { dst, imm } => {
                defs.remove(&dst);
                consts.insert(dst, imm);
                if imm <= 0xffff_ffff {
                    is_u32.insert(dst);
                } else {
                    is_u32.remove(&dst);
                }
                if imm <= 1 {
                    is_bool.insert(dst);
                } else {
                    is_bool.remove(&dst);
                }
                bump_ver(dst, &mut def_ver);
                work.push(FastStmt::SetConst { dst, imm });
            }
            FastStmt::Copy { dst, src } => {
                defs.remove(&dst);
                if let Some(&c) = consts.get(&src) {
                    consts.insert(dst, c);
                } else {
                    consts.remove(&dst);
                }
                if is_u32.contains(&src) {
                    is_u32.insert(dst);
                } else {
                    is_u32.remove(&dst);
                }
                if is_bool.contains(&src) {
                    is_bool.insert(dst);
                } else {
                    is_bool.remove(&dst);
                }
                bump_ver(dst, &mut def_ver);
                work.push(FastStmt::Copy { dst, src });
            }
            FastStmt::Load {
                width,
                be,
                volatile,
                dst,
                base,
                mut idx,
                mut disp,
            } => {
                // Addressing-mode folding on `idx`:
                if let Some((i_slot, 1)) = idx {
                    if let Some(DefInfo::ShlImm { src, k }) = defs.get(&i_slot).cloned() {
                        if matches!(k, 1 | 2 | 3)
                            && op_ver.get(&i_slot).map(|&(lv, _)| lv)
                                == Some(get_ver(src, &def_ver))
                        {
                            idx = Some((src, 1u8 << k));
                            ctx.stats.addr_modes_folded =
                                ctx.stats.addr_modes_folded.saturating_add(1);
                        }
                    } else if let Some(DefInfo::AddImm { lhs, imm }) = defs.get(&i_slot).cloned() {
                        if op_ver.get(&i_slot).map(|&(lv, _)| lv) == Some(get_ver(lhs, &def_ver)) {
                            if let Some(new_d) = disp.checked_add(imm) {
                                idx = Some((lhs, 1));
                                disp = new_d;
                                ctx.stats.addr_modes_folded =
                                    ctx.stats.addr_modes_folded.saturating_add(1);
                            }
                        }
                    }
                }
                defs.remove(&dst);
                consts.remove(&dst);
                is_bool.remove(&dst);
                if matches!(width, LoadWidth::U8 | LoadWidth::U16 | LoadWidth::U32) {
                    is_u32.insert(dst);
                } else {
                    is_u32.remove(&dst);
                }
                bump_ver(dst, &mut def_ver);
                work.push(FastStmt::Load {
                    width,
                    be,
                    volatile,
                    dst,
                    base,
                    idx,
                    disp,
                });
            }
            FastStmt::Store {
                width,
                be,
                volatile,
                base,
                mut idx,
                mut disp,
                val,
            } => {
                if let Some((i_slot, 1)) = idx {
                    if let Some(DefInfo::ShlImm { src, k }) = defs.get(&i_slot).cloned() {
                        if matches!(k, 1 | 2 | 3)
                            && op_ver.get(&i_slot).map(|&(lv, _)| lv)
                                == Some(get_ver(src, &def_ver))
                        {
                            idx = Some((src, 1u8 << k));
                            ctx.stats.addr_modes_folded =
                                ctx.stats.addr_modes_folded.saturating_add(1);
                        }
                    } else if let Some(DefInfo::AddImm { lhs, imm }) = defs.get(&i_slot).cloned() {
                        if op_ver.get(&i_slot).map(|&(lv, _)| lv) == Some(get_ver(lhs, &def_ver)) {
                            if let Some(new_d) = disp.checked_add(imm) {
                                idx = Some((lhs, 1));
                                disp = new_d;
                                ctx.stats.addr_modes_folded =
                                    ctx.stats.addr_modes_folded.saturating_add(1);
                            }
                        }
                    }
                }
                work.push(FastStmt::Store {
                    width,
                    be,
                    volatile,
                    base,
                    idx,
                    disp,
                    val,
                });
            }
            FastStmt::BitNot { dst, src } => {
                // De Morgan: `!(a | C)` where C is a constant slot -> `AndNot(a, !C)`!
                let mut replaced = None;
                if let Some(DefInfo::BorReg { lhs, rhs }) = defs.get(&src).cloned() {
                    if let Some(&(lv, rv)) = op_ver.get(&src) {
                        if lv == get_ver(lhs, &def_ver) && rv == get_ver(rhs, &def_ver) {
                            let c_pair = if let Some(&c) = consts.get(&rhs) {
                                Some((lhs, c))
                            } else if let Some(&c) = consts.get(&lhs) {
                                Some((rhs, c))
                            } else {
                                None
                            };
                            if let Some((var_a, cval)) = c_pair {
                                let inv_c = !cval;
                                let cslot = ctx.alloc_slot();
                                work.push(FastStmt::SetConst {
                                    dst: cslot,
                                    imm: inv_c,
                                });
                                consts.insert(cslot, inv_c);
                                bump_ver(cslot, &mut def_ver);
                                replaced = Some(FastStmt::AndNot {
                                    dst,
                                    not_lhs: var_a,
                                    rhs: cslot,
                                });
                                ctx.stats.andn_fusions = ctx.stats.andn_fusions.saturating_add(1);
                                ctx.stats.demorgan_fusions =
                                    ctx.stats.demorgan_fusions.saturating_add(1);
                            }
                        }
                    }
                }
                consts.remove(&dst);
                is_u32.remove(&dst);
                is_bool.remove(&dst);
                if let Some(FastStmt::AndNot {
                    dst: d,
                    not_lhs,
                    rhs,
                }) = replaced
                {
                    let lv = get_ver(not_lhs, &def_ver);
                    let rv = get_ver(rhs, &def_ver);
                    defs.insert(d, DefInfo::AndNot { not_lhs, rhs });
                    op_ver.insert(d, (lv, rv));
                    bump_ver(d, &mut def_ver);
                    work.push(FastStmt::AndNot {
                        dst: d,
                        not_lhs,
                        rhs,
                    });
                } else {
                    let sv = get_ver(src, &def_ver);
                    defs.insert(dst, DefInfo::BitNot { src });
                    op_ver.insert(dst, (sv, 0));
                    bump_ver(dst, &mut def_ver);
                    work.push(FastStmt::BitNot { dst, src });
                }
            }
            FastStmt::BinOpImm { op, dst, lhs, imm } => {
                // Pattern 1: `& 0xffffffff` -> 32-bit narrowing or 32-bit rotate or no-op!
                if op == ScalarBinOp::Band && imm == 0xffff_ffff {
                    // 1a: Already u32 -> Copy!
                    if is_u32.contains(&lhs) {
                        ctx.stats.alu32_narrowings = ctx.stats.alu32_narrowings.saturating_add(1);
                        defs.remove(&dst);
                        consts.remove(&dst);
                        is_u32.insert(dst);
                        bump_ver(dst, &mut def_ver);
                        if dst != lhs {
                            work.push(FastStmt::Copy { dst, src: lhs });
                        }
                        continue;
                    }
                    // 1b: 32-bit rotate: `((x >> k) | (x << (32 - k))) & 0xffffffff` with `is_u32[x]`!
                    if let Some(DefInfo::BorReg {
                        lhs: or_l,
                        rhs: or_r,
                    }) = defs.get(&lhs).cloned()
                    {
                        if let Some(&(lv, rv)) = op_ver.get(&lhs) {
                            if lv == get_ver(or_l, &def_ver) && rv == get_ver(or_r, &def_ver) {
                                let pair = (defs.get(&or_l).cloned(), defs.get(&or_r).cloned());
                                let rot = match pair {
                                    (
                                        Some(DefInfo::ShrImm { src: s1, k: kr }),
                                        Some(DefInfo::ShlImm { src: s2, k: kl }),
                                    )
                                    | (
                                        Some(DefInfo::ShlImm { src: s2, k: kl }),
                                        Some(DefInfo::ShrImm { src: s1, k: kr }),
                                    ) if s1 == s2
                                        && kr >= 1
                                        && kr <= 31
                                        && kr.saturating_add(kl) == 32
                                        && is_u32.contains(&s1)
                                        && op_ver.get(&or_l).map(|&(v, _)| v)
                                            == Some(get_ver(s1, &def_ver))
                                        && op_ver.get(&or_r).map(|&(v, _)| v)
                                            == Some(get_ver(s1, &def_ver)) =>
                                    {
                                        Some((s1, kr))
                                    }
                                    _ => None,
                                };
                                if let Some((x_src, kr)) = rot {
                                    ctx.stats.ror32_fusions =
                                        ctx.stats.ror32_fusions.saturating_add(1);
                                    defs.remove(&dst);
                                    consts.remove(&dst);
                                    is_u32.insert(dst);
                                    bump_ver(dst, &mut def_ver);
                                    work.push(FastStmt::Ror32 {
                                        dst,
                                        src: x_src,
                                        imm: kr,
                                    });
                                    continue;
                                }
                            }
                        }
                    }
                    // 1c: `(a + b) & 0xffffffff` (and chained `((a + b) + c) & 0xffffffff`), Sub, Bxor, Band, Bor!
                    if let Some(def_lhs) = defs.get(&lhs).cloned() {
                        let valid_ver = |a: usize, b: usize| -> bool {
                            op_ver.get(&lhs) == Some(&(get_ver(a, &def_ver), get_ver(b, &def_ver)))
                        };
                        match def_lhs {
                            DefInfo::AddReg { lhs: a, rhs: b } if valid_ver(a, b) => {
                                // Check if `a` itself is a single-use `AddReg(a0, a1)` whose result is only used here!
                                // Rewrite `t1 = a0 + a1; t2 = t1 + b; dst = t2 & 0xffffffff` ->
                                // `Alu32(Add, t1, a0, a1); Alu32(Add, dst, t1, b)`!
                                if is_single_use(a) {
                                    if let Some(DefInfo::AddReg { lhs: a0, rhs: a1 }) =
                                        defs.get(&a).cloned()
                                    {
                                        if op_ver.get(&a)
                                            == Some(&(
                                                get_ver(a0, &def_ver),
                                                get_ver(a1, &def_ver),
                                            ))
                                        {
                                            // Narrow the earlier Add(a0, a1) -> Alu32(Add, a, a0, a1) in place!
                                            for prev in work.iter_mut().rev() {
                                                if let FastStmt::BinOp {
                                                    op: ScalarBinOp::Add,
                                                    dst: pd,
                                                    lhs: pl,
                                                    rhs: pr,
                                                } = *prev
                                                {
                                                    if pd == a && pl == a0 && pr == a1 {
                                                        *prev = FastStmt::Alu32 {
                                                            op: Alu32Op::Add,
                                                            dst: a,
                                                            lhs: a0,
                                                            rhs: a1,
                                                        };
                                                        is_u32.insert(a);
                                                        ctx.stats.alu32_narrowings = ctx
                                                            .stats
                                                            .alu32_narrowings
                                                            .saturating_add(1);
                                                        break;
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                                ctx.stats.alu32_narrowings =
                                    ctx.stats.alu32_narrowings.saturating_add(1);
                                defs.remove(&dst);
                                consts.remove(&dst);
                                is_u32.insert(dst);
                                bump_ver(dst, &mut def_ver);
                                work.push(FastStmt::Alu32 {
                                    op: Alu32Op::Add,
                                    dst,
                                    lhs: a,
                                    rhs: b,
                                });
                                continue;
                            }
                            DefInfo::SubReg { lhs: a, rhs: b } if valid_ver(a, b) => {
                                ctx.stats.alu32_narrowings =
                                    ctx.stats.alu32_narrowings.saturating_add(1);
                                defs.remove(&dst);
                                consts.remove(&dst);
                                is_u32.insert(dst);
                                bump_ver(dst, &mut def_ver);
                                work.push(FastStmt::Alu32 {
                                    op: Alu32Op::Sub,
                                    dst,
                                    lhs: a,
                                    rhs: b,
                                });
                                continue;
                            }
                            DefInfo::BxorReg { lhs: a, rhs: b } if valid_ver(a, b) => {
                                ctx.stats.alu32_narrowings =
                                    ctx.stats.alu32_narrowings.saturating_add(1);
                                defs.remove(&dst);
                                consts.remove(&dst);
                                is_u32.insert(dst);
                                bump_ver(dst, &mut def_ver);
                                work.push(FastStmt::Alu32 {
                                    op: Alu32Op::Bxor,
                                    dst,
                                    lhs: a,
                                    rhs: b,
                                });
                                continue;
                            }
                            _ => {}
                        }
                    }
                }

                // Pattern 2: `Lea` for `(x << k) + imm32` (`k in 1..=3`)!
                if op == ScalarBinOp::Add {
                    if let Some(imm32) = fits_i32(imm) {
                        if let Some(DefInfo::ShlImm { src, k }) = defs.get(&lhs).cloned() {
                            if matches!(k, 1 | 2 | 3)
                                && op_ver.get(&lhs).map(|&(v, _)| v) == Some(get_ver(src, &def_ver))
                            {
                                ctx.stats.lea_fusions = ctx.stats.lea_fusions.saturating_add(1);
                                defs.remove(&dst);
                                consts.remove(&dst);
                                is_u32.remove(&dst);
                                bump_ver(dst, &mut def_ver);
                                work.push(FastStmt::Lea {
                                    dst,
                                    base: None,
                                    idx: Some((src, 1u8 << k)),
                                    disp: imm32,
                                });
                                continue;
                            }
                        }
                    }
                }

                // Record DefInfo for downstream patterns
                let lv = get_ver(lhs, &def_ver);
                consts.remove(&dst);
                let mut dst_u32 = false;
                let mut dst_bool = false;
                match op {
                    ScalarBinOp::Shr => {
                        defs.insert(
                            dst,
                            DefInfo::ShrImm {
                                src: lhs,
                                k: (imm & 63) as u8,
                            },
                        );
                        op_ver.insert(dst, (lv, 0));
                        if is_u32.contains(&lhs) || (imm & 63) >= 32 {
                            dst_u32 = true;
                        }
                        if (imm & 63) == 63 {
                            dst_bool = true;
                        }
                    }
                    ScalarBinOp::Shl => {
                        defs.insert(
                            dst,
                            DefInfo::ShlImm {
                                src: lhs,
                                k: (imm & 63) as u8,
                            },
                        );
                        op_ver.insert(dst, (lv, 0));
                    }
                    ScalarBinOp::Add => {
                        if let Some(imm32) = fits_i32(imm) {
                            defs.insert(dst, DefInfo::AddImm { lhs, imm: imm32 });
                            op_ver.insert(dst, (lv, 0));
                        } else {
                            defs.remove(&dst);
                        }
                    }
                    ScalarBinOp::Band => {
                        defs.remove(&dst);
                        if imm <= 0xffff_ffff || is_u32.contains(&lhs) {
                            dst_u32 = true;
                        }
                        if imm <= 1 || is_bool.contains(&lhs) {
                            dst_bool = true;
                        }
                    }
                    ScalarBinOp::Eq
                    | ScalarBinOp::Ne
                    | ScalarBinOp::Ult
                    | ScalarBinOp::Ule
                    | ScalarBinOp::Slt
                    | ScalarBinOp::Sle => {
                        defs.remove(&dst);
                        dst_u32 = true;
                        dst_bool = true;
                    }
                    _ => {
                        defs.remove(&dst);
                    }
                }
                if dst_u32 {
                    is_u32.insert(dst);
                } else {
                    is_u32.remove(&dst);
                }
                if dst_bool {
                    is_bool.insert(dst);
                } else {
                    is_bool.remove(&dst);
                }
                bump_ver(dst, &mut def_ver);
                work.push(FastStmt::BinOpImm { op, dst, lhs, imm });
            }
            FastStmt::BinOp { op, dst, lhs, rhs } => {
                // Pattern A: 32-bit XOR/AND/OR when BOTH operands are already known `is_u32`!
                if matches!(op, ScalarBinOp::Bxor | ScalarBinOp::Band | ScalarBinOp::Bor)
                    && is_u32.contains(&lhs)
                    && is_u32.contains(&rhs)
                {
                    let alu_op = match op {
                        ScalarBinOp::Bxor => Alu32Op::Bxor,
                        ScalarBinOp::Band => Alu32Op::Band,
                        _ => Alu32Op::Bor,
                    };
                    // Wait: still check Pattern B/C/D below for Bxor/Band/Bor first if applicable!
                    // Actually for u32 XOR in BLAKE3, Alu32(Bxor) is strictly better (shorter encoding, zero-ext).
                    if op == ScalarBinOp::Bxor {
                        // Make sure it's not `x ^ (x & m)` (check below only if not u32? Wait: u32 `x ^ (x & m)` is fine as `andn` too!).
                        let is_andn_cand = matches!(defs.get(&rhs), Some(DefInfo::BandReg { .. }))
                            || matches!(defs.get(&lhs), Some(DefInfo::BandReg { .. }));
                        if !is_andn_cand {
                            ctx.stats.alu32_narrowings =
                                ctx.stats.alu32_narrowings.saturating_add(1);
                            let lv = get_ver(lhs, &def_ver);
                            let rv = get_ver(rhs, &def_ver);
                            defs.insert(dst, DefInfo::BxorReg { lhs, rhs });
                            op_ver.insert(dst, (lv, rv));
                            consts.remove(&dst);
                            is_u32.insert(dst);
                            bump_ver(dst, &mut def_ver);
                            work.push(FastStmt::Alu32 {
                                op: alu_op,
                                dst,
                                lhs,
                                rhs,
                            });
                            continue;
                        }
                    }
                }

                // Pattern B: BMI1 `andn` from `x ^ (x & m)` (or `(x & m) ^ x`)!
                if op == ScalarBinOp::Bxor {
                    let try_andn = |and_slot: usize, other_slot: usize| -> Option<(usize, usize)> {
                        if let Some(DefInfo::BandReg { lhs: a, rhs: b }) = defs.get(&and_slot) {
                            if op_ver.get(&and_slot)
                                == Some(&(get_ver(*a, &def_ver), get_ver(*b, &def_ver)))
                            {
                                if *a == other_slot {
                                    return Some((*b, other_slot));
                                } else if *b == other_slot {
                                    return Some((*a, other_slot));
                                }
                            }
                        }
                        None
                    };
                    if let Some((mask_slot, x_slot)) =
                        try_andn(rhs, lhs).or_else(|| try_andn(lhs, rhs))
                    {
                        ctx.stats.andn_fusions = ctx.stats.andn_fusions.saturating_add(1);
                        let lv = get_ver(mask_slot, &def_ver);
                        let rv = get_ver(x_slot, &def_ver);
                        defs.insert(
                            dst,
                            DefInfo::AndNot {
                                not_lhs: mask_slot,
                                rhs: x_slot,
                            },
                        );
                        op_ver.insert(dst, (lv, rv));
                        consts.remove(&dst);
                        if is_u32.contains(&x_slot) {
                            is_u32.insert(dst);
                        } else {
                            is_u32.remove(&dst);
                        }
                        bump_ver(dst, &mut def_ver);
                        work.push(FastStmt::AndNot {
                            dst,
                            not_lhs: mask_slot,
                            rhs: x_slot,
                        });
                        continue;
                    }
                }

                // Pattern C: BMI1 `andn` from `(!a) & b` and De Morgan `((!a) & c) & ((!b) & c)` -> `(!(a | b)) & c`!
                if op == ScalarBinOp::Band {
                    // C1: De Morgan combine two `AndNot` with identical `rhs`!
                    if let (
                        Some(DefInfo::AndNot {
                            not_lhs: a1,
                            rhs: c1,
                        }),
                        Some(DefInfo::AndNot {
                            not_lhs: a2,
                            rhs: c2,
                        }),
                    ) = (defs.get(&lhs).cloned(), defs.get(&rhs).cloned())
                    {
                        let same_c = c1 == c2
                            || (consts.get(&c1).is_some() && consts.get(&c1) == consts.get(&c2));
                        let dead_after =
                            !stmt_live_after.contains(&lhs) && !stmt_live_after.contains(&rhs);
                        if same_c
                            && dead_after
                            && op_ver.get(&lhs)
                                == Some(&(get_ver(a1, &def_ver), get_ver(c1, &def_ver)))
                            && op_ver.get(&rhs)
                                == Some(&(get_ver(a2, &def_ver), get_ver(c2, &def_ver)))
                        {
                            let or_tmp = ctx.alloc_slot();
                            work.push(FastStmt::BinOp {
                                op: ScalarBinOp::Bor,
                                dst: or_tmp,
                                lhs: a1,
                                rhs: a2,
                            });
                            bump_ver(or_tmp, &mut def_ver);
                            ctx.stats.demorgan_fusions =
                                ctx.stats.demorgan_fusions.saturating_add(1);
                            let lv = get_ver(or_tmp, &def_ver);
                            let rv = get_ver(c1, &def_ver);
                            defs.insert(
                                dst,
                                DefInfo::AndNot {
                                    not_lhs: or_tmp,
                                    rhs: c1,
                                },
                            );
                            op_ver.insert(dst, (lv, rv));
                            consts.remove(&dst);
                            is_u32.remove(&dst);
                            bump_ver(dst, &mut def_ver);
                            work.push(FastStmt::AndNot {
                                dst,
                                not_lhs: or_tmp,
                                rhs: c1,
                            });
                            continue;
                        }
                    }
                    // C2: `(!a) & b` or `b & (!a)`
                    let not_pair = if let Some(DefInfo::BitNot { src: a }) = defs.get(&lhs).cloned()
                    {
                        if op_ver.get(&lhs).map(|&(v, _)| v) == Some(get_ver(a, &def_ver)) {
                            Some((a, rhs))
                        } else {
                            None
                        }
                    } else if let Some(DefInfo::BitNot { src: a }) = defs.get(&rhs).cloned() {
                        if op_ver.get(&rhs).map(|&(v, _)| v) == Some(get_ver(a, &def_ver)) {
                            Some((a, lhs))
                        } else {
                            None
                        }
                    } else {
                        None
                    };
                    if let Some((a, b)) = not_pair {
                        ctx.stats.andn_fusions = ctx.stats.andn_fusions.saturating_add(1);
                        let lv = get_ver(a, &def_ver);
                        let rv = get_ver(b, &def_ver);
                        defs.insert(dst, DefInfo::AndNot { not_lhs: a, rhs: b });
                        op_ver.insert(dst, (lv, rv));
                        consts.remove(&dst);
                        if is_u32.contains(&b) {
                            is_u32.insert(dst);
                        } else {
                            is_u32.remove(&dst);
                        }
                        bump_ver(dst, &mut def_ver);
                        work.push(FastStmt::AndNot {
                            dst,
                            not_lhs: a,
                            rhs: b,
                        });
                        continue;
                    }
                }

                // Pattern D0: Carry-Chain Fusion:
                //   `AddCarry { dst_sum: u, dst_carry: cy1, lhs: a, rhs: b }`
                //   `AddCarry { dst_sum: v, dst_carry: cy2, lhs: u, rhs: c }`  (with `is_bool[c]`!)
                //   `dst = cy1 | cy2`  (with `u, cy1, cy2` dead after!)
                // -> `AddCarryChain { dst_sum: v, dst_carry: dst, lhs: a, rhs: b, carry_in: c }`!
                if op == ScalarBinOp::Bor && work.len() >= 2 {
                    let chain_match = match (&work[work.len() - 2], &work[work.len() - 1]) {
                        (
                            FastStmt::AddCarry {
                                dst_sum: u,
                                dst_carry: cy1,
                                lhs: a,
                                rhs: b,
                            },
                            FastStmt::AddCarry {
                                dst_sum: v,
                                dst_carry: cy2,
                                lhs: u2,
                                rhs: c,
                            },
                        ) => {
                            let carries_match =
                                (lhs == *cy1 && rhs == *cy2) || (lhs == *cy2 && rhs == *cy1);
                            let (u_ok, c_slot) = if u2 == u {
                                (true, *c)
                            } else if c == u {
                                (true, *u2)
                            } else {
                                (false, *c)
                            };
                            let intermediates_dead = !stmt_live_after.contains(u)
                                && (*cy1 == dst || !stmt_live_after.contains(cy1))
                                && (*cy2 == dst || !stmt_live_after.contains(cy2));
                            if carries_match
                                && u_ok
                                && intermediates_dead
                                && is_bool.contains(&c_slot)
                                && *v != dst
                                && *a != *u
                                && *b != *u
                            {
                                Some((*v, *a, *b, c_slot))
                            } else {
                                None
                            }
                        }
                        _ => None,
                    };
                    if let Some((v_dst, a, b, c_slot)) = chain_match {
                        work.pop();
                        work.pop();
                        ctx.stats.carry_fusions = ctx.stats.carry_fusions.saturating_add(1);
                        defs.remove(&dst);
                        consts.remove(&dst);
                        is_u32.insert(dst);
                        is_bool.insert(dst);
                        bump_ver(dst, &mut def_ver);
                        work.push(FastStmt::AddCarryChain {
                            dst_sum: v_dst,
                            dst_carry: dst,
                            lhs: a,
                            rhs: b,
                            carry_in: c_slot,
                        });
                        continue;
                    }
                }

                // Pattern D: 64-bit Rotate Right `(x >> k) | (x << (64 - k))`!
                if op == ScalarBinOp::Bor {
                    let pair = (defs.get(&lhs).cloned(), defs.get(&rhs).cloned());
                    let rot64 = match pair {
                        (
                            Some(DefInfo::ShrImm { src: s1, k: kr }),
                            Some(DefInfo::ShlImm { src: s2, k: kl }),
                        )
                        | (
                            Some(DefInfo::ShlImm { src: s2, k: kl }),
                            Some(DefInfo::ShrImm { src: s1, k: kr }),
                        ) if s1 == s2
                            && kr >= 1
                            && kr <= 63
                            && kr.saturating_add(kl) == 64
                            && op_ver.get(&lhs).map(|&(v, _)| v) == Some(get_ver(s1, &def_ver))
                            && op_ver.get(&rhs).map(|&(v, _)| v) == Some(get_ver(s1, &def_ver)) =>
                        {
                            Some((s1, kr))
                        }
                        _ => None,
                    };
                    if let Some((x_src, kr)) = rot64 {
                        ctx.stats.ror64_fusions = ctx.stats.ror64_fusions.saturating_add(1);
                        defs.remove(&dst);
                        consts.remove(&dst);
                        is_u32.remove(&dst);
                        bump_ver(dst, &mut def_ver);
                        work.push(FastStmt::Ror64 {
                            dst,
                            src: x_src,
                            imm: kr,
                        });
                        continue;
                    }
                }

                // Pattern E: `Lea` for `base + (idx << k)` (`k in 1..=3`)!
                if op == ScalarBinOp::Add {
                    let lea_match =
                        if let Some(DefInfo::ShlImm { src, k }) = defs.get(&rhs).cloned() {
                            if matches!(k, 1 | 2 | 3)
                                && op_ver.get(&rhs).map(|&(v, _)| v) == Some(get_ver(src, &def_ver))
                            {
                                Some((lhs, src, 1u8 << k))
                            } else {
                                None
                            }
                        } else if let Some(DefInfo::ShlImm { src, k }) = defs.get(&lhs).cloned() {
                            if matches!(k, 1 | 2 | 3)
                                && op_ver.get(&lhs).map(|&(v, _)| v) == Some(get_ver(src, &def_ver))
                            {
                                Some((rhs, src, 1u8 << k))
                            } else {
                                None
                            }
                        } else {
                            None
                        };
                    if let Some((b_slot, i_slot, sc)) = lea_match {
                        ctx.stats.lea_fusions = ctx.stats.lea_fusions.saturating_add(1);
                        defs.remove(&dst);
                        consts.remove(&dst);
                        is_u32.remove(&dst);
                        bump_ver(dst, &mut def_ver);
                        work.push(FastStmt::Lea {
                            dst,
                            base: Some(b_slot),
                            idx: Some((i_slot, sc)),
                            disp: 0,
                        });
                        continue;
                    }
                }

                // Pattern F: Carry-flag fusion `u = a + b; cy = (u <u a)` (or `u <u b`)!
                if op == ScalarBinOp::Ult {
                    let fuse_carry = match work.last() {
                        Some(FastStmt::BinOp {
                            op: ScalarBinOp::Add,
                            dst: prev_dst,
                            lhs: a,
                            rhs: b,
                        }) if *prev_dst == lhs
                            && (*a == rhs || *b == rhs)
                            && *prev_dst != dst
                            && *a != *prev_dst
                            && *b != *prev_dst =>
                        {
                            Some((*prev_dst, *a, *b))
                        }
                        _ => None,
                    };
                    if let Some((sum_dst, a, b)) = fuse_carry {
                        work.pop();
                        ctx.stats.carry_fusions = ctx.stats.carry_fusions.saturating_add(1);
                        defs.remove(&dst);
                        consts.remove(&dst);
                        is_u32.insert(dst);
                        is_bool.insert(dst);
                        bump_ver(dst, &mut def_ver);
                        work.push(FastStmt::AddCarry {
                            dst_sum: sum_dst,
                            dst_carry: dst,
                            lhs: a,
                            rhs: b,
                        });
                        continue;
                    }
                }

                // Default: record DefInfo and push BinOp
                let lv = get_ver(lhs, &def_ver);
                let rv = get_ver(rhs, &def_ver);
                consts.remove(&dst);
                match op {
                    ScalarBinOp::Add => {
                        defs.insert(dst, DefInfo::AddReg { lhs, rhs });
                        op_ver.insert(dst, (lv, rv));
                        is_u32.remove(&dst);
                        is_bool.remove(&dst);
                    }
                    ScalarBinOp::Sub => {
                        defs.insert(dst, DefInfo::SubReg { lhs, rhs });
                        op_ver.insert(dst, (lv, rv));
                        is_u32.remove(&dst);
                        is_bool.remove(&dst);
                    }
                    ScalarBinOp::Band => {
                        defs.insert(dst, DefInfo::BandReg { lhs, rhs });
                        op_ver.insert(dst, (lv, rv));
                        if is_u32.contains(&lhs) || is_u32.contains(&rhs) {
                            is_u32.insert(dst);
                        } else {
                            is_u32.remove(&dst);
                        }
                        if is_bool.contains(&lhs) || is_bool.contains(&rhs) {
                            is_bool.insert(dst);
                        } else {
                            is_bool.remove(&dst);
                        }
                    }
                    ScalarBinOp::Bor => {
                        defs.insert(dst, DefInfo::BorReg { lhs, rhs });
                        op_ver.insert(dst, (lv, rv));
                        if is_u32.contains(&lhs) && is_u32.contains(&rhs) {
                            is_u32.insert(dst);
                        } else {
                            is_u32.remove(&dst);
                        }
                        if is_bool.contains(&lhs) && is_bool.contains(&rhs) {
                            is_bool.insert(dst);
                        } else {
                            is_bool.remove(&dst);
                        }
                    }
                    ScalarBinOp::Bxor => {
                        defs.insert(dst, DefInfo::BxorReg { lhs, rhs });
                        op_ver.insert(dst, (lv, rv));
                        if is_u32.contains(&lhs) && is_u32.contains(&rhs) {
                            is_u32.insert(dst);
                        } else {
                            is_u32.remove(&dst);
                        }
                        if is_bool.contains(&lhs) && is_bool.contains(&rhs) {
                            is_bool.insert(dst);
                        } else {
                            is_bool.remove(&dst);
                        }
                    }
                    ScalarBinOp::Eq
                    | ScalarBinOp::Ne
                    | ScalarBinOp::Ult
                    | ScalarBinOp::Ule
                    | ScalarBinOp::Slt
                    | ScalarBinOp::Sle => {
                        defs.remove(&dst);
                        is_u32.insert(dst);
                        is_bool.insert(dst);
                    }
                    _ => {
                        defs.remove(&dst);
                        is_u32.remove(&dst);
                        is_bool.remove(&dst);
                    }
                }
                bump_ver(dst, &mut def_ver);
                work.push(FastStmt::BinOp { op, dst, lhs, rhs });
            }
            other => {
                let mut dvec = Vec::new();
                collect_stmt_defs(&other, &mut dvec);
                for d in dvec {
                    defs.remove(&d);
                    consts.remove(&d);
                    match &other {
                        FastStmt::Alu32 { .. }
                        | FastStmt::Alu32Mem { .. }
                        | FastStmt::Ror32 { .. } => {
                            is_u32.insert(d);
                            is_bool.remove(&d);
                        }
                        FastStmt::AddCarry { dst_carry, .. }
                        | FastStmt::AddCarryChain { dst_carry, .. }
                            if d == *dst_carry =>
                        {
                            is_u32.insert(d);
                            is_bool.insert(d);
                        }
                        _ => {
                            is_u32.remove(&d);
                            is_bool.remove(&d);
                        }
                    }
                    bump_ver(d, &mut def_ver);
                }
                work.push(other);
            }
        }
    }
    work
}

/// Pass 2.4: General Loop-Invariant Code Motion (LICM) + Associative Reassociation!
///
/// Soundness invariants:
/// - A pure single-def statement `d = f(inv...)` is hoisted before a `ForLoop` ONLY when:
///   1. `d` is written exactly once in the entire loop body (`write_counts[d] == 1`),
///   2. every input `u` of `s` is loop-invariant (`!modified.contains(u)`),
///   3. `d` is NOT live-out of the loop (`!exit_live.contains(&d)`, safe on 0-trip and `break_if`),
///   4. `d` is NOT live-in at loop entry / backedge (`!loop_head_live.contains(&d)`), AND
///   5. `d` was never read earlier in the loop body (`!seen_reads.contains(&d)`).
/// - Associative reassociation (`t = v + inv`) requires `t != v && t != inv` and invalidates
///   EVERY entry `(k -> (v, inv))` whenever ANY statement (including nested `IfNz`/`ForLoop`)
///   modifies `k`, `v`, or `inv`.
fn licm_pass(
    stmts: Vec<FastStmt>,
    live_out: &BTreeSet<usize>,
    break_live: Option<&BTreeSet<usize>>,
    ctx: &mut OptCtx,
) -> Vec<FastStmt> {
    let live_after = compute_live_after_vec(&stmts, live_out, break_live);
    let mut out = Vec::with_capacity(stmts.len());
    for (stmt_idx, stmt) in stmts.into_iter().enumerate() {
        let la = &live_after[stmt_idx];
        match stmt {
            FastStmt::IfNz {
                cond,
                then_body,
                else_body,
            } => {
                out.push(FastStmt::IfNz {
                    cond,
                    then_body: licm_pass(then_body, la, break_live, ctx),
                    else_body: licm_pass(else_body, la, break_live, ctx),
                });
            }
            FastStmt::ForLoop {
                count_slot,
                iter_slot,
                countdown_slot,
                autovec,
                body,
            } => {
                // Compute converged loop-head live-in set BEFORE modifying body
                let exit_live = la;
                let mut head_live = exit_live.clone();
                for _ in 0..32 {
                    let mut back = head_live.clone();
                    if let Some(cs) = countdown_slot {
                        back.insert(cs);
                    } else {
                        back.insert(iter_slot);
                        back.insert(count_slot);
                    }
                    let bin = compute_live_in(&body, &back, Some(exit_live));
                    let mut next = exit_live.clone();
                    next.extend(bin);
                    if next == head_live {
                        break;
                    }
                    head_live = next;
                }
                let mut loop_back = head_live.clone();
                if let Some(cs) = countdown_slot {
                    loop_back.insert(cs);
                } else {
                    loop_back.insert(iter_slot);
                    loop_back.insert(count_slot);
                }

                // First optimize inner loops with exact backedge/break liveness
                let inner_opt = licm_pass(body, &loop_back, Some(exit_live), ctx);

                // Recompute loop-head live-in on `inner_opt`
                let mut loop_head_live = exit_live.clone();
                for _ in 0..32 {
                    let mut back = loop_head_live.clone();
                    if let Some(cs) = countdown_slot {
                        back.insert(cs);
                    } else {
                        back.insert(iter_slot);
                        back.insert(count_slot);
                    }
                    let bin = compute_live_in(&inner_opt, &back, Some(exit_live));
                    let mut next = exit_live.clone();
                    next.extend(bin);
                    if next == loop_head_live {
                        break;
                    }
                    loop_head_live = next;
                }

                let mut modified = BTreeSet::new();
                collect_modified_slots(&inner_opt, &mut modified);
                modified.insert(iter_slot);
                if let Some(cs) = countdown_slot {
                    modified.insert(cs);
                }

                // Count how many times each slot is written in the loop body (at top level or nested)
                let mut write_counts: BTreeMap<usize, usize> = BTreeMap::new();
                count_writes_recursive(&inner_opt, &mut write_counts);

                // Count top-level uses for single-use reassociation checks
                let local_uses = count_local_uses(&inner_opt);

                let mut hoisted = Vec::new();
                let mut new_body = Vec::with_capacity(inner_opt.len());

                // Track simple top-level defs `t = v + inv` (`t != v && t != inv`) for associative reassociation!
                let mut add_defs: BTreeMap<usize, (usize, usize)> = BTreeMap::new();
                let mut seen_reads: BTreeSet<usize> = BTreeSet::new();

                for s in inner_opt {
                    let mut defs = Vec::new();
                    collect_stmt_defs(&s, &mut defs);
                    let mut uses = Vec::new();
                    collect_stmt_uses(&s, &mut uses);

                    let mut s_mods = BTreeSet::new();
                    collect_modified_slots(std::slice::from_ref(&s), &mut s_mods);

                    // 1) Pure loop-invariant statement written once at top level, strictly loop-local
                    //    (not live-in at loop head, not live-out of loop, never read earlier in body):
                    let single_def_hoistable = is_pure_stmt(&s)
                        && defs.len() == 1
                        && write_counts.get(&defs[0]).copied().unwrap_or(0) == 1
                        && uses.iter().all(|u| !modified.contains(u))
                        && defs[0] != iter_slot
                        && Some(defs[0]) != countdown_slot
                        && !exit_live.contains(&defs[0])
                        && !loop_head_live.contains(&defs[0])
                        && !seen_reads.contains(&defs[0]);

                    if single_def_hoistable {
                        let d = defs[0];
                        modified.remove(&d);
                        add_defs.retain(|&k, &mut (v, inv)| k != d && v != d && inv != d);
                        for u in &uses {
                            seen_reads.insert(*u);
                        }
                        hoisted.push(s);
                        ctx.stats.licm_hoisted = ctx.stats.licm_hoisted.saturating_add(1);
                        continue;
                    }

                    // 2) Associative reassociation: `t1 = v + inv1; t2 = t1 + imm` -> hoist `inv1 + imm`, emit `t2 = v + inv_sum`!
                    if let FastStmt::BinOpImm {
                        op: ScalarBinOp::Add,
                        dst,
                        lhs,
                        imm,
                    } = s
                    {
                        let rewritten = if local_uses.get(&lhs).copied().unwrap_or(0) == 1 {
                            if let Some(&(v, inv1)) = add_defs.get(&lhs) {
                                if !modified.contains(&inv1) {
                                    let inv_sum = ctx.alloc_slot();
                                    hoisted.push(FastStmt::BinOpImm {
                                        op: ScalarBinOp::Add,
                                        dst: inv_sum,
                                        lhs: inv1,
                                        imm,
                                    });
                                    ctx.stats.licm_hoisted =
                                        ctx.stats.licm_hoisted.saturating_add(1);
                                    Some(FastStmt::BinOp {
                                        op: ScalarBinOp::Add,
                                        dst,
                                        lhs: v,
                                        rhs: inv_sum,
                                    })
                                } else {
                                    None
                                }
                            } else {
                                None
                            }
                        } else {
                            None
                        };
                        add_defs.retain(|&k, &mut (v, inv)| {
                            !s_mods.contains(&k) && !s_mods.contains(&v) && !s_mods.contains(&inv)
                        });
                        for u in &uses {
                            seen_reads.insert(*u);
                        }
                        new_body.push(rewritten.unwrap_or(FastStmt::BinOpImm {
                            op: ScalarBinOp::Add,
                            dst,
                            lhs,
                            imm,
                        }));
                        continue;
                    }

                    // 3) Associative load address hoisting:
                    //    `t = v + inv; Load { base, idx: Some((t, 1)), disp }` where `base` and `inv` are loop-invariant!
                    //    -> hoist `base2 = base + inv`, emit `Load { base: base2, idx: Some((v, 1)), disp }`!
                    if let FastStmt::Load {
                        width,
                        be,
                        volatile,
                        dst,
                        base,
                        idx: Some((i_slot, 1)),
                        disp,
                    } = s
                    {
                        let rewritten = if !modified.contains(&base) {
                            if let Some(&(v, inv)) = add_defs.get(&i_slot) {
                                if !modified.contains(&inv) {
                                    let base2 = ctx.alloc_slot();
                                    hoisted.push(FastStmt::BinOp {
                                        op: ScalarBinOp::Add,
                                        dst: base2,
                                        lhs: base,
                                        rhs: inv,
                                    });
                                    ctx.stats.licm_hoisted =
                                        ctx.stats.licm_hoisted.saturating_add(1);
                                    Some(FastStmt::Load {
                                        width,
                                        be,
                                        volatile,
                                        dst,
                                        base: base2,
                                        idx: Some((v, 1)),
                                        disp,
                                    })
                                } else {
                                    None
                                }
                            } else {
                                None
                            }
                        } else {
                            None
                        };
                        add_defs.retain(|&k, &mut (v, inv)| {
                            !s_mods.contains(&k) && !s_mods.contains(&v) && !s_mods.contains(&inv)
                        });
                        for u in &uses {
                            seen_reads.insert(*u);
                        }
                        new_body.push(rewritten.unwrap_or(FastStmt::Load {
                            width,
                            be,
                            volatile,
                            dst,
                            base,
                            idx: Some((i_slot, 1)),
                            disp,
                        }));
                        continue;
                    }

                    // Invalidate ANY `add_defs` entry whose key, `v`, or `inv` is modified by `s`
                    // (including recursively inside nested `IfNz` or `ForLoop`!)
                    add_defs.retain(|&k, &mut (v, inv)| {
                        !s_mods.contains(&k) && !s_mods.contains(&v) && !s_mods.contains(&inv)
                    });

                    // Track `dst = var + inv` (or `inv + var`) ONLY when `dst != var && dst != inv`!
                    if let FastStmt::BinOp {
                        op: ScalarBinOp::Add,
                        dst,
                        lhs,
                        rhs,
                    } = s
                    {
                        if dst != lhs && dst != rhs {
                            if modified.contains(&lhs) && !modified.contains(&rhs) {
                                add_defs.insert(dst, (lhs, rhs));
                            } else if !modified.contains(&lhs) && modified.contains(&rhs) {
                                add_defs.insert(dst, (rhs, lhs));
                            }
                        }
                    }

                    collect_all_uses_recursive(std::slice::from_ref(&s), &mut seen_reads);
                    new_body.push(s);
                }

                out.extend(hoisted);
                out.push(FastStmt::ForLoop {
                    count_slot,
                    iter_slot,
                    countdown_slot,
                    autovec,
                    body: new_body,
                });
            }
            other => out.push(other),
        }
    }
    out
}

fn count_writes_recursive(stmts: &[FastStmt], counts: &mut BTreeMap<usize, usize>) {
    let mut defs = Vec::new();
    for s in stmts {
        defs.clear();
        collect_stmt_defs(s, &mut defs);
        for d in &defs {
            *counts.entry(*d).or_insert(0) += 1;
        }
        match s {
            FastStmt::IfNz {
                then_body,
                else_body,
                ..
            } => {
                count_writes_recursive(then_body, counts);
                count_writes_recursive(else_body, counts);
            }
            FastStmt::ForLoop {
                iter_slot,
                countdown_slot,
                body,
                ..
            } => {
                *counts.entry(*iter_slot).or_insert(0) += 1;
                if let Some(cs) = countdown_slot {
                    *counts.entry(*cs).or_insert(0) += 1;
                }
                count_writes_recursive(body, counts);
            }
            _ => {}
        }
    }
}

/// Pass 2.5: General Read-Only Load-to-Memory-Operand Folding in store-free straight-line regions!
///
/// Whenever `s = Load(U32, ram, LE, base, None, disp)` is executed and before ANY `Store`
/// (and while `s` and `base` are unmodified), any `Alu32 { op: Add|Band|Bor|Bxor, dst, lhs, rhs }`
/// consuming `s` can directly fold `s` into `Alu32Mem { op, dst, lhs: other, base, disp }`!
/// This frees up registers and eliminates stack spills on high-pressure straight-line code!
fn fold_readonly_loads(stmts: Vec<FastStmt>, ctx: &mut OptCtx) -> Vec<FastStmt> {
    let mut out = Vec::with_capacity(stmts.len());
    // Active non-volatile u32 loads valid since last store: slot -> (base, disp)
    let mut active_u32_loads: BTreeMap<usize, (usize, i32)> = BTreeMap::new();

    for stmt in stmts {
        match stmt {
            FastStmt::Load {
                width: LoadWidth::U32,
                be: false,
                volatile: false,
                dst,
                base,
                idx: None,
                disp,
            } => {
                // Invalidate any load whose base is `dst`
                active_u32_loads.retain(|&k, &mut (b, _)| k != dst && b != dst);
                if dst != base {
                    active_u32_loads.insert(dst, (base, disp));
                }
                out.push(FastStmt::Load {
                    width: LoadWidth::U32,
                    be: false,
                    volatile: false,
                    dst,
                    base,
                    idx: None,
                    disp,
                });
            }
            FastStmt::Copy { dst, src } => {
                let propagated = active_u32_loads.get(&src).copied();
                active_u32_loads.retain(|&k, &mut (b, _)| k != dst && b != dst);
                if let Some((base, disp)) = propagated {
                    if dst != base {
                        active_u32_loads.insert(dst, (base, disp));
                    }
                }
                out.push(FastStmt::Copy { dst, src });
            }
            FastStmt::Alu32 { op, dst, lhs, rhs } => {
                let folded = match op {
                    Alu32Op::Add | Alu32Op::Band | Alu32Op::Bor | Alu32Op::Bxor => {
                        if let Some(&(base, disp)) = active_u32_loads.get(&rhs) {
                            Some((lhs, base, disp))
                        } else if let Some(&(base, disp)) = active_u32_loads.get(&lhs) {
                            Some((rhs, base, disp))
                        } else {
                            None
                        }
                    }
                    Alu32Op::Sub => active_u32_loads
                        .get(&rhs)
                        .copied()
                        .map(|(base, disp)| (lhs, base, disp)),
                };
                active_u32_loads.retain(|&k, &mut (b, _)| k != dst && b != dst);
                if let Some((reg_lhs, base, disp)) = folded {
                    ctx.stats.readonly_mem_folds = ctx.stats.readonly_mem_folds.saturating_add(1);
                    out.push(FastStmt::Alu32Mem {
                        op,
                        dst,
                        lhs: reg_lhs,
                        base,
                        disp,
                    });
                } else {
                    out.push(FastStmt::Alu32 { op, dst, lhs, rhs });
                }
            }
            FastStmt::Store { .. } => {
                // Any store invalidates all tracked read-only loads (100% sound under arbitrary aliasing!)
                active_u32_loads.clear();
                out.push(stmt);
            }
            FastStmt::IfNz {
                cond,
                then_body,
                else_body,
            } => {
                active_u32_loads.clear();
                out.push(FastStmt::IfNz {
                    cond,
                    then_body: fold_readonly_loads(then_body, ctx),
                    else_body: fold_readonly_loads(else_body, ctx),
                });
            }
            FastStmt::ForLoop {
                count_slot,
                iter_slot,
                countdown_slot,
                autovec,
                body,
            } => {
                active_u32_loads.clear();
                out.push(FastStmt::ForLoop {
                    count_slot,
                    iter_slot,
                    countdown_slot,
                    autovec,
                    body: fold_readonly_loads(body, ctx),
                });
            }
            other => {
                let mut defs = Vec::new();
                collect_stmt_defs(&other, &mut defs);
                for d in defs {
                    active_u32_loads.retain(|&k, &mut (b, _)| k != d && b != d);
                }
                out.push(other);
            }
        }
    }
    out
}

/// Pass 2.6: Branch-Condition Fusion (`BreakIf` disjunction splitting & comparison fusion)
/// propagating known outer constants into `IfNz` and `ForLoop` bodies!
fn fuse_branches(
    stmts: Vec<FastStmt>,
    consts_in: &BTreeMap<usize, u64>,
    ctx: &mut OptCtx,
) -> Vec<FastStmt> {
    let mut out = Vec::with_capacity(stmts.len());

    #[derive(Clone)]
    enum CondDef {
        CmpReg { op: CmpOp, lhs: usize, rhs: usize },
        CmpImm { op: CmpOp, lhs: usize, imm: i32 },
        Or { lhs: usize, rhs: usize },
        BandImm { lhs: usize, imm: u32 },
        Const(u64),
    }

    let mut cdefs: BTreeMap<usize, CondDef> = BTreeMap::new();
    let mut consts: BTreeMap<usize, u64> = consts_in.clone();
    let mut ver: BTreeMap<usize, usize> = BTreeMap::new();
    let mut cver: BTreeMap<usize, (usize, usize)> = BTreeMap::new();
    for (&k, &v) in consts_in {
        cdefs.insert(k, CondDef::Const(v));
        cver.insert(k, (0, 0));
    }

    let get_v = |s: usize, v: &BTreeMap<usize, usize>| v.get(&s).copied().unwrap_or(0);
    let bump_v = |s: usize, v: &mut BTreeMap<usize, usize>| {
        let e = v.entry(s).or_insert(0);
        *e = e.saturating_add(1);
    };

    let resolve_cond = |slot: usize,
                        cdefs: &BTreeMap<usize, CondDef>,
                        ver: &BTreeMap<usize, usize>,
                        cver: &BTreeMap<usize, (usize, usize)>|
     -> Option<CondExpr> {
        let def = cdefs.get(&slot)?;
        let (lv, rv) = cver.get(&slot).copied()?;
        match *def {
            CondDef::CmpReg { op, lhs, rhs } => {
                if lv != get_v(lhs, ver) || rv != get_v(rhs, ver) {
                    return None;
                }
                // Check if `lhs` is constant 0 (e.g., `0 <= x` signed -> `SignNonNeg(x)`!)
                if let Some(CondDef::Const(0)) = cdefs.get(&lhs) {
                    match op {
                        CmpOp::Sle => return Some(CondExpr::SignNonNeg(rhs)),
                        CmpOp::Sgt => return Some(CondExpr::SignNeg(rhs)),
                        _ => {}
                    }
                }
                if let Some(CondDef::Const(0)) = cdefs.get(&rhs) {
                    match op {
                        CmpOp::Sge => return Some(CondExpr::SignNonNeg(lhs)),
                        CmpOp::Slt => return Some(CondExpr::SignNeg(lhs)),
                        _ => {}
                    }
                }
                Some(CondExpr::CmpReg { op, lhs, rhs })
            }
            CondDef::CmpImm { op, lhs, imm } => {
                if lv != get_v(lhs, ver) {
                    return None;
                }
                if imm == 0 {
                    match op {
                        CmpOp::Sge => return Some(CondExpr::SignNonNeg(lhs)),
                        CmpOp::Slt => return Some(CondExpr::SignNeg(lhs)),
                        CmpOp::Ne => return Some(CondExpr::NonZero(lhs)),
                        _ => {}
                    }
                }
                // Check if `lhs = x & mask` and `op == Eq/Ne` with `imm == 0` or (`imm == 1` and `mask == 1`)!
                if let Some(CondDef::BandImm {
                    lhs: inner_x,
                    imm: mask,
                }) = cdefs.get(&lhs)
                {
                    if let Some(&(ilv, _)) = cver.get(&lhs) {
                        if ilv == get_v(*inner_x, ver) {
                            if imm == 0 && matches!(op, CmpOp::Eq | CmpOp::Ne) {
                                return Some(CondExpr::TestImm {
                                    lhs: *inner_x,
                                    imm: *mask,
                                    nonzero: op == CmpOp::Ne,
                                });
                            }
                            if imm == 1 && *mask == 1 && matches!(op, CmpOp::Eq | CmpOp::Ne) {
                                return Some(CondExpr::TestImm {
                                    lhs: *inner_x,
                                    imm: 1,
                                    nonzero: op == CmpOp::Eq,
                                });
                            }
                        }
                    }
                }
                Some(CondExpr::CmpImm { op, lhs, imm })
            }
            CondDef::BandImm { lhs, imm } => {
                if lv != get_v(lhs, ver) {
                    return None;
                }
                Some(CondExpr::TestImm {
                    lhs,
                    imm,
                    nonzero: true,
                })
            }
            CondDef::Or { .. } | CondDef::Const(_) => None,
        }
    };

    for stmt in stmts {
        match stmt {
            FastStmt::BreakIf {
                cond: CondExpr::NonZero(slot),
            } => {
                // Split `break_if (a | b)` into `break_if a; break_if b`!
                if let Some(CondDef::Or { lhs, rhs }) = cdefs.get(&slot).cloned() {
                    if cver.get(&slot) == Some(&(get_v(lhs, &ver), get_v(rhs, &ver))) {
                        let ca = resolve_cond(lhs, &cdefs, &ver, &cver)
                            .unwrap_or(CondExpr::NonZero(lhs));
                        let cb = resolve_cond(rhs, &cdefs, &ver, &cver)
                            .unwrap_or(CondExpr::NonZero(rhs));
                        ctx.stats.branches_fused = ctx.stats.branches_fused.saturating_add(1);
                        out.push(FastStmt::BreakIf { cond: ca });
                        out.push(FastStmt::BreakIf { cond: cb });
                        continue;
                    }
                }
                if let Some(fused) = resolve_cond(slot, &cdefs, &ver, &cver) {
                    ctx.stats.branches_fused = ctx.stats.branches_fused.saturating_add(1);
                    out.push(FastStmt::BreakIf { cond: fused });
                } else {
                    out.push(FastStmt::BreakIf {
                        cond: CondExpr::NonZero(slot),
                    });
                }
            }
            FastStmt::IfNz {
                cond,
                then_body,
                else_body,
            } => {
                let new_cond = match cond {
                    CondExpr::NonZero(slot) => {
                        if let Some(fused) = resolve_cond(slot, &cdefs, &ver, &cver) {
                            ctx.stats.branches_fused = ctx.stats.branches_fused.saturating_add(1);
                            fused
                        } else {
                            CondExpr::NonZero(slot)
                        }
                    }
                    other => other,
                };
                let tb = fuse_branches(then_body, &consts, ctx);
                let eb = fuse_branches(else_body, &consts, ctx);
                let mut modified = BTreeSet::new();
                collect_modified_slots(&tb, &mut modified);
                collect_modified_slots(&eb, &mut modified);
                for m in modified {
                    cdefs.remove(&m);
                    consts.remove(&m);
                    bump_v(m, &mut ver);
                }
                out.push(FastStmt::IfNz {
                    cond: new_cond,
                    then_body: tb,
                    else_body: eb,
                });
            }
            FastStmt::ForLoop {
                count_slot,
                iter_slot,
                countdown_slot,
                autovec,
                body,
            } => {
                let mut modified = BTreeSet::new();
                collect_modified_slots(&body, &mut modified);
                modified.insert(iter_slot);
                if let Some(cs) = countdown_slot {
                    modified.insert(cs);
                }
                for m in &modified {
                    cdefs.remove(m);
                    consts.remove(m);
                    bump_v(*m, &mut ver);
                }
                let nb = fuse_branches(body, &consts, ctx);
                out.push(FastStmt::ForLoop {
                    count_slot,
                    iter_slot,
                    countdown_slot,
                    autovec,
                    body: nb,
                });
            }
            FastStmt::SetConst { dst, imm } => {
                cdefs.insert(dst, CondDef::Const(imm));
                consts.insert(dst, imm);
                cver.insert(dst, (0, 0));
                bump_v(dst, &mut ver);
                out.push(FastStmt::SetConst { dst, imm });
            }
            FastStmt::BinOp { op, dst, lhs, rhs } => {
                let lv = get_v(lhs, &ver);
                let rv = get_v(rhs, &ver);
                consts.remove(&dst);
                if let Some(cmp) = CmpOp::from_scalar(op) {
                    // Check if lhs is a small constant (e.g. `0 <= x` -> `x >= 0`!)
                    if let Some(&c) = consts.get(&lhs) {
                        if let Some(imm32) = fits_i32(c) {
                            cdefs.insert(
                                dst,
                                CondDef::CmpImm {
                                    op: cmp.flip_operands(),
                                    lhs: rhs,
                                    imm: imm32,
                                },
                            );
                            cver.insert(dst, (rv, 0));
                        } else {
                            cdefs.insert(dst, CondDef::CmpReg { op: cmp, lhs, rhs });
                            cver.insert(dst, (lv, rv));
                        }
                    } else if let Some(&c) = consts.get(&rhs) {
                        if let Some(imm32) = fits_i32(c) {
                            cdefs.insert(
                                dst,
                                CondDef::CmpImm {
                                    op: cmp,
                                    lhs,
                                    imm: imm32,
                                },
                            );
                            cver.insert(dst, (lv, 0));
                        } else {
                            cdefs.insert(dst, CondDef::CmpReg { op: cmp, lhs, rhs });
                            cver.insert(dst, (lv, rv));
                        }
                    } else {
                        cdefs.insert(dst, CondDef::CmpReg { op: cmp, lhs, rhs });
                        cver.insert(dst, (lv, rv));
                    }
                } else if op == ScalarBinOp::Bor {
                    cdefs.insert(dst, CondDef::Or { lhs, rhs });
                    cver.insert(dst, (lv, rv));
                } else {
                    cdefs.remove(&dst);
                }
                bump_v(dst, &mut ver);
                out.push(FastStmt::BinOp { op, dst, lhs, rhs });
            }
            FastStmt::BinOpImm { op, dst, lhs, imm } => {
                let lv = get_v(lhs, &ver);
                consts.remove(&dst);
                if let Some(cmp) = CmpOp::from_scalar(op) {
                    if let Some(imm32) = fits_i32(imm) {
                        cdefs.insert(
                            dst,
                            CondDef::CmpImm {
                                op: cmp,
                                lhs,
                                imm: imm32,
                            },
                        );
                        cver.insert(dst, (lv, 0));
                    } else {
                        cdefs.remove(&dst);
                    }
                } else if op == ScalarBinOp::Band && imm <= u64::from(u32::MAX) {
                    cdefs.insert(
                        dst,
                        CondDef::BandImm {
                            lhs,
                            imm: imm as u32,
                        },
                    );
                    cver.insert(dst, (lv, 0));
                } else {
                    cdefs.remove(&dst);
                }
                bump_v(dst, &mut ver);
                out.push(FastStmt::BinOpImm { op, dst, lhs, imm });
            }
            other => {
                let mut defs = Vec::new();
                collect_stmt_defs(&other, &mut defs);
                for d in defs {
                    cdefs.remove(&d);
                    consts.remove(&d);
                    bump_v(d, &mut ver);
                }
                out.push(other);
            }
        }
    }
    out
}

/// Backward liveness + Dead Code Elimination!
/// Returns the live-in set at the start of `stmts`.
fn dce_block(
    stmts: Vec<FastStmt>,
    live_out: &BTreeSet<usize>,
    break_live: Option<&BTreeSet<usize>>,
    ctx: &mut OptCtx,
) -> (Vec<FastStmt>, BTreeSet<usize>) {
    let mut live = live_out.clone();
    let mut rev_out = Vec::with_capacity(stmts.len());
    let mut uses = Vec::new();
    let mut defs = Vec::new();

    for stmt in stmts.into_iter().rev() {
        match stmt {
            FastStmt::IfNz {
                cond,
                then_body,
                else_body,
            } => {
                let (tb, live_t) = dce_block(then_body, &live, break_live, ctx);
                let (eb, live_e) = dce_block(else_body, &live, break_live, ctx);
                if tb.is_empty() && eb.is_empty() {
                    ctx.stats.dead_stmts_eliminated =
                        ctx.stats.dead_stmts_eliminated.saturating_add(1);
                    continue;
                }
                live = live_t;
                live.extend(live_e);
                uses.clear();
                cond.uses(&mut uses);
                for u in &uses {
                    live.insert(*u);
                }
                rev_out.push(FastStmt::IfNz {
                    cond,
                    then_body: tb,
                    else_body: eb,
                });
            }
            FastStmt::ForLoop {
                count_slot,
                iter_slot,
                countdown_slot,
                autovec,
                body,
            } => {
                let loop_exit_live = live.clone();
                // Compute converged loop-head liveness FIRST without deleting body statements!
                let mut head_live = loop_exit_live.clone();
                for _ in 0..32 {
                    let mut back_live = head_live.clone();
                    if let Some(cs) = countdown_slot {
                        back_live.insert(cs);
                    } else {
                        back_live.insert(iter_slot);
                        back_live.insert(count_slot);
                    }
                    let body_in = compute_live_in(&body, &back_live, Some(&loop_exit_live));
                    let mut next_head = loop_exit_live.clone();
                    next_head.extend(body_in);
                    if next_head == head_live {
                        break;
                    }
                    head_live = next_head;
                }
                let mut final_back = head_live.clone();
                if let Some(cs) = countdown_slot {
                    final_back.insert(cs);
                } else {
                    final_back.insert(iter_slot);
                    final_back.insert(count_slot);
                }
                let (new_body, body_in) = dce_block(body, &final_back, Some(&loop_exit_live), ctx);
                live = loop_exit_live;
                live.extend(body_in);
                if let Some(cs) = countdown_slot {
                    live.remove(&cs);
                } else {
                    live.remove(&iter_slot);
                }
                live.insert(count_slot);
                rev_out.push(FastStmt::ForLoop {
                    count_slot,
                    iter_slot,
                    countdown_slot,
                    autovec,
                    body: new_body,
                });
            }
            FastStmt::BreakIf { cond } => {
                if let Some(bl) = break_live {
                    live.extend(bl.iter().copied());
                }
                uses.clear();
                cond.uses(&mut uses);
                for u in &uses {
                    live.insert(*u);
                }
                rev_out.push(FastStmt::BreakIf { cond });
            }
            other => {
                defs.clear();
                collect_stmt_defs(&other, &mut defs);
                let removable = match &other {
                    FastStmt::Load { volatile, .. } => !volatile,
                    _ => is_pure_stmt(&other),
                };
                if removable && !defs.is_empty() && defs.iter().all(|d| !live.contains(d)) {
                    ctx.stats.dead_stmts_eliminated =
                        ctx.stats.dead_stmts_eliminated.saturating_add(1);
                    continue;
                }
                for d in &defs {
                    live.remove(d);
                }
                uses.clear();
                collect_stmt_uses(&other, &mut uses);
                for u in &uses {
                    live.insert(*u);
                }
                rev_out.push(other);
            }
        }
    }

    rev_out.reverse();
    (rev_out, live)
}

/// Normalize `ForLoop`s after DCE:
/// 1. If `iter_slot` is never used inside `body` AND never live after the loop, convert to a
///    1-register countdown loop (`countdown_slot = Some(fresh_slot)`), saving a register and
///    enabling `dec; jnz`!
/// 2. If `iter_slot` IS used and `count_slot` is modified inside `body` (or `count_slot == iter_slot`),
///    insert `Copy { dst: snap, src: count_slot }` right before the loop to match `eval_sw_stmt`!
fn normalize_loops(
    stmts: Vec<FastStmt>,
    live_out: &BTreeSet<usize>,
    break_live: Option<&BTreeSet<usize>>,
    ctx: &mut OptCtx,
) -> Vec<FastStmt> {
    // Compute exact live-after set for each statement in `stmts`
    let live_after = compute_live_after_vec(&stmts, live_out, break_live);
    let mut out = Vec::with_capacity(stmts.len());
    for (idx, stmt) in stmts.into_iter().enumerate() {
        let after_i = &live_after[idx];
        match stmt {
            FastStmt::IfNz {
                cond,
                then_body,
                else_body,
            } => {
                out.push(FastStmt::IfNz {
                    cond,
                    then_body: normalize_loops(then_body, after_i, break_live, ctx),
                    else_body: normalize_loops(else_body, after_i, break_live, ctx),
                });
            }
            FastStmt::ForLoop {
                count_slot,
                iter_slot,
                countdown_slot,
                autovec,
                body,
            } => {
                let mut body_uses = BTreeSet::new();
                collect_all_uses_recursive(&body, &mut body_uses);
                let mut body_mods = BTreeSet::new();
                collect_modified_slots(&body, &mut body_mods);

                let iter_needed = body_uses.contains(&iter_slot) || after_i.contains(&iter_slot);
                let (eff_count, eff_countdown) = if !iter_needed && countdown_slot.is_none() {
                    ctx.stats.countdown_loops = ctx.stats.countdown_loops.saturating_add(1);
                    (count_slot, Some(ctx.alloc_slot()))
                } else if iter_needed && (body_mods.contains(&count_slot) || count_slot == iter_slot)
                {
                    let snap = ctx.alloc_slot();
                    out.push(FastStmt::Copy {
                        dst: snap,
                        src: count_slot,
                    });
                    (snap, None)
                } else {
                    (count_slot, countdown_slot)
                };

                let mut body_live_out = after_i.clone();
                body_live_out.extend(body_uses.iter().copied());
                if let Some(cs) = eff_countdown {
                    body_live_out.insert(cs);
                } else {
                    body_live_out.insert(iter_slot);
                    body_live_out.insert(eff_count);
                }
                let nb = normalize_loops(body, &body_live_out, Some(after_i), ctx);
                out.push(FastStmt::ForLoop {
                    count_slot: eff_count,
                    iter_slot,
                    countdown_slot: eff_countdown,
                    autovec,
                    body: nb,
                });
            }
            other => out.push(other),
        }
    }
    out
}

// ============================================================================
// Stage 2.9: General Structural AVX2 Auto-Vectorization (Zero Kernel Names)
// ============================================================================

#[derive(Clone, Default)]
struct AutoVecFacts {
    const_vals: BTreeMap<usize, u64>,
    is_u8_val: BTreeSet<usize>,
    byte_broadcast: BTreeMap<usize, AutoVecTarget>,
}

impl AutoVecFacts {
    fn invalidate(&mut self, slot: usize) {
        self.const_vals.remove(&slot);
        self.is_u8_val.remove(&slot);
        self.byte_broadcast.remove(&slot);
    }

    fn invalidate_set(&mut self, slots: &BTreeSet<usize>) {
        for &s in slots {
            self.invalidate(s);
        }
    }

    fn step_stmt(&mut self, stmt: &FastStmt) {
        match stmt {
            FastStmt::SetConst { dst, imm } => {
                self.invalidate(*dst);
                self.const_vals.insert(*dst, *imm);
                if *imm <= 255 {
                    self.is_u8_val.insert(*dst);
                }
                let b = (*imm & 0xFF) as u8;
                if *imm == u64::from(b).wrapping_mul(0x0101_0101_0101_0101) {
                    self.byte_broadcast.insert(*dst, AutoVecTarget::ConstByte(b));
                }
            }
            FastStmt::Copy { dst, src } => {
                let c = self.const_vals.get(src).copied();
                let u8f = self.is_u8_val.contains(src);
                let bb = self.byte_broadcast.get(src).cloned();
                self.invalidate(*dst);
                if let Some(v) = c {
                    self.const_vals.insert(*dst, v);
                }
                if u8f {
                    self.is_u8_val.insert(*dst);
                }
                if let Some(t) = bb {
                    self.byte_broadcast.insert(*dst, t);
                }
            }
            FastStmt::Load {
                width: LoadWidth::U8,
                dst,
                ..
            } => {
                self.invalidate(*dst);
                self.is_u8_val.insert(*dst);
            }
            FastStmt::BinOpImm {
                op: ScalarBinOp::Band,
                dst,
                imm,
                ..
            } if *imm <= 255 => {
                self.invalidate(*dst);
                self.is_u8_val.insert(*dst);
            }
            FastStmt::BinOp {
                op: ScalarBinOp::Mul,
                dst,
                lhs,
                rhs,
            } => {
                let is_bcast = (self.const_vals.get(rhs) == Some(&0x0101_0101_0101_0101)
                    && self.is_u8_val.contains(lhs))
                    || (self.const_vals.get(lhs) == Some(&0x0101_0101_0101_0101)
                        && self.is_u8_val.contains(rhs));
                self.invalidate(*dst);
                if is_bcast {
                    // `dst` itself holds the exact broadcast byte in its low 8 bits and is live in the loop.
                    self.byte_broadcast.insert(*dst, AutoVecTarget::SlotByte(*dst));
                }
            }
            FastStmt::IfNz {
                then_body,
                else_body,
                ..
            } => {
                let mut mods = BTreeSet::new();
                collect_modified_slots(then_body, &mut mods);
                collect_modified_slots(else_body, &mut mods);
                self.invalidate_set(&mods);
            }
            FastStmt::ForLoop {
                iter_slot,
                countdown_slot,
                body,
                ..
            } => {
                let mut mods = BTreeSet::new();
                mods.insert(*iter_slot);
                if let Some(cs) = countdown_slot {
                    mods.insert(*cs);
                }
                collect_modified_slots(body, &mut mods);
                self.invalidate_set(&mods);
            }
            other => {
                let mut defs = Vec::new();
                collect_stmt_defs(other, &mut defs);
                for d in defs {
                    self.invalidate(d);
                }
            }
        }
    }
}

fn has_store_or_volatile(stmts: &[FastStmt]) -> bool {
    for s in stmts {
        match s {
            FastStmt::Store { .. } => return true,
            FastStmt::Load { volatile: true, .. } => return true,
            FastStmt::IfNz {
                then_body,
                else_body,
                ..
            } => {
                if has_store_or_volatile(then_body) || has_store_or_volatile(else_body) {
                    return true;
                }
            }
            FastStmt::ForLoop { body, .. } => {
                if has_store_or_volatile(body) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

fn has_any_if_or_loop(stmts: &[FastStmt]) -> bool {
    stmts
        .iter()
        .any(|s| matches!(s, FastStmt::IfNz { .. } | FastStmt::ForLoop { .. }))
}

fn extract_bounds_guard(
    stmts: &[FastStmt],
    idx: usize,
    cursor_slot: usize,
    body_mods: &BTreeSet<usize>,
    loop_facts: &AutoVecFacts,
) -> Option<(AutoVecGuard, usize, usize)> {
    // Pattern: `pe = cursor + add_slot` (or `+ imm`) followed by `BreakIf(len <u pe | pe >u len)`
    if idx + 1 >= stmts.len() {
        return None;
    }
    let (pe_slot, add_slot, add_imm) = match &stmts[idx] {
        FastStmt::BinOp {
            op: ScalarBinOp::Add,
            dst,
            lhs,
            rhs,
        } => {
            if *lhs == cursor_slot && !body_mods.contains(rhs) {
                (*dst, Some(*rhs), 0u64)
            } else if *rhs == cursor_slot && !body_mods.contains(lhs) {
                (*dst, Some(*lhs), 0u64)
            } else {
                return None;
            }
        }
        FastStmt::BinOpImm {
            op: ScalarBinOp::Add,
            dst,
            lhs,
            imm,
        } if *lhs == cursor_slot && fits_i32(*imm).is_some() => (*dst, None, *imm),
        FastStmt::Lea {
            dst,
            base: Some(b),
            idx: None,
            disp,
        } if *b == cursor_slot && *disp >= 0 => (*dst, None, *disp as u64),
        _ => return None,
    };
    let len_slot = match &stmts[idx + 1] {
        FastStmt::BreakIf {
            cond:
                CondExpr::CmpReg {
                    op: CmpOp::Ult,
                    lhs,
                    rhs,
                },
        } if *rhs == pe_slot && !body_mods.contains(lhs) => *lhs,
        FastStmt::BreakIf {
            cond:
                CondExpr::CmpReg {
                    op: CmpOp::Ugt,
                    lhs,
                    rhs,
                },
        } if *lhs == pe_slot && !body_mods.contains(rhs) => *rhs,
        _ => return None,
    };
    let (eff_add_slot, eff_add_imm) = match add_slot {
        Some(s) => {
            if let Some(&c) = loop_facts.const_vals.get(&s) {
                if fits_i32(c).is_some() {
                    (None, c)
                } else {
                    (Some(s), add_imm)
                }
            } else {
                (Some(s), add_imm)
            }
        }
        None => (None, add_imm),
    };
    Some((
        AutoVecGuard {
            len_slot,
            add_slot: eff_add_slot,
            add_imm: eff_add_imm,
        },
        pe_slot,
        2,
    ))
}

fn recognize_byte_sum(
    count_slot: usize,
    iter_slot: usize,
    countdown_slot: Option<usize>,
    body: &[FastStmt],
    body_mods: &BTreeSet<usize>,
    after_loop_live: &BTreeSet<usize>,
    loop_facts: &AutoVecFacts,
) -> Option<AutoVecPlan> {
    if has_store_or_volatile(body) || has_top_level_break(body) || has_any_if_or_loop(body) {
        return None;
    }
    let (cursor_slot, work): (usize, &[FastStmt]) = if countdown_slot.is_none() {
        if body_mods.contains(&iter_slot) {
            return None;
        }
        (iter_slot, body)
    } else {
        match body.last()? {
            FastStmt::BinOpImm {
                op: ScalarBinOp::Add,
                dst,
                lhs,
                imm: 1,
            } if dst == lhs => {
                let p = *dst;
                let rest = &body[..body.len() - 1];
                let mut rest_mods = BTreeSet::new();
                collect_modified_slots(rest, &mut rest_mods);
                if rest_mods.contains(&p) {
                    return None;
                }
                (p, rest)
            }
            _ => return None,
        }
    };
    if work.len() < 2 || work.len() > 3 {
        return None;
    }
    let (b_slot, base, disp) = match &work[0] {
        FastStmt::Load {
            width: LoadWidth::U8,
            be: false,
            volatile: false,
            dst,
            base,
            idx: Some((ix, 1)),
            disp,
        } if *ix == cursor_slot
            && !body_mods.contains(base)
            && !after_loop_live.contains(dst)
            && disp.checked_add(32).is_some() =>
        {
            (*dst, *base, *disp)
        }
        _ => return None,
    };

    let (term_slot, weight_imm, shift_imm, acc_idx) = if work.len() == 2 {
        (b_slot, 1u64, 0u8, 1usize)
    } else {
        match &work[1] {
            FastStmt::BinOpImm {
                op: ScalarBinOp::Mul,
                dst,
                lhs,
                imm,
            } if *lhs == b_slot && !after_loop_live.contains(dst) => (*dst, *imm, 0u8, 2usize),
            FastStmt::BinOp {
                op: ScalarBinOp::Mul,
                dst,
                lhs,
                rhs,
            } if !after_loop_live.contains(dst) => {
                if *lhs == b_slot {
                    let k = *loop_facts.const_vals.get(rhs)?;
                    (*dst, k, 0u8, 2usize)
                } else if *rhs == b_slot {
                    let k = *loop_facts.const_vals.get(lhs)?;
                    (*dst, k, 0u8, 2usize)
                } else {
                    return None;
                }
            }
            FastStmt::BinOpImm {
                op: ScalarBinOp::Shl,
                dst,
                lhs,
                imm,
            } if *lhs == b_slot && *imm < 64 && !after_loop_live.contains(dst) => {
                (*dst, 1u64, *imm as u8, 2usize)
            }
            _ => return None,
        }
    };

    let (acc_slot, is_u32) = match &work[acc_idx] {
        FastStmt::BinOp {
            op: ScalarBinOp::Add,
            dst,
            lhs,
            rhs,
        } if (*lhs == *dst && *rhs == term_slot) || (*rhs == *dst && *lhs == term_slot) => {
            (*dst, false)
        }
        FastStmt::Alu32 {
            op: Alu32Op::Add,
            dst,
            lhs,
            rhs,
        } if (*lhs == *dst && *rhs == term_slot) || (*rhs == *dst && *lhs == term_slot) => {
            (*dst, true)
        }
        _ => return None,
    };

    if acc_slot == cursor_slot
        || acc_slot == count_slot
        || acc_slot == base
        || acc_slot == b_slot
        || acc_slot == term_slot
        || Some(acc_slot) == countdown_slot
    {
        return None;
    }

    Some(AutoVecPlan::ByteSum {
        cursor_slot,
        base,
        disp,
        acc_slot,
        is_u32,
        weight_imm,
        shift_imm,
    })
}

/// Synthesize a sound `AutoVecGuard` from function `@pre readable_slice` preconditions ONLY
/// when every stream reads at a non-negative displacement from the SAME unmodified entry-argument
/// buffer slot whose paired length argument slot is also unmodified across the entire function.
fn synthesize_entry_pre_guard(
    streams: &[AutoVecScanStream],
    entry_pre: &StoreWorldEntryPre,
    fn_mods: &BTreeSet<usize>,
) -> Option<AutoVecGuard> {
    let first_base = streams.first()?.base;
    if fn_mods.contains(&first_base) {
        return None;
    }
    if streams
        .iter()
        .any(|s| s.base != first_base || s.disp < 0)
    {
        return None;
    }
    for &(buf_slot, len_slot, _cap) in &entry_pre.readable_slices {
        if buf_slot == first_base && !fn_mods.contains(&len_slot) {
            return Some(AutoVecGuard {
                len_slot,
                add_slot: None,
                add_imm: 0,
            });
        }
    }
    None
}

fn recognize_swar_scan(
    count_slot: usize,
    iter_slot: usize,
    countdown_slot: Option<usize>,
    body: &[FastStmt],
    body_mods: &BTreeSet<usize>,
    loop_head_live: &BTreeSet<usize>,
    after_loop_live: &BTreeSet<usize>,
    loop_facts: &AutoVecFacts,
    entry_pre: &StoreWorldEntryPre,
    fn_mods: &BTreeSet<usize>,
) -> Option<AutoVecPlan> {
    if body.len() < 4 || has_store_or_volatile(body) {
        return None;
    }
    // Last statement must be `p = p + 8`
    let p_slot = match body.last()? {
        FastStmt::BinOpImm {
            op: ScalarBinOp::Add,
            dst,
            lhs,
            imm: 8,
        } if dst == lhs => *dst,
        _ => return None,
    };
    if p_slot == count_slot || p_slot == iter_slot || Some(p_slot) == countdown_slot {
        return None;
    }
    let prefix = &body[..body.len() - 1];
    let mut prefix_mods = BTreeSet::new();
    collect_modified_slots(prefix, &mut prefix_mods);
    if prefix_mods.contains(&p_slot) {
        return None;
    }

    // Penultimate statement must be `IfNz { cond: NonZero(z) | CmpImm(Ne, z, 0), else_body: [] }`
    let z_slot = match prefix.last()? {
        FastStmt::IfNz {
            cond: CondExpr::NonZero(z),
            else_body,
            ..
        } if else_body.is_empty() => *z,
        FastStmt::IfNz {
            cond:
                CondExpr::CmpImm {
                    op: CmpOp::Ne,
                    lhs,
                    imm: 0,
                },
            else_body,
            ..
        } if else_body.is_empty() => *lhs,
        _ => return None,
    };

    let pre = &prefix[..prefix.len() - 1];
    if has_any_if_or_loop(pre) {
        return None;
    }
    let mut pre_mods = BTreeSet::new();
    collect_modified_slots(pre, &mut pre_mods);
    // Skipping 4 no-match iterations is sound iff nothing defined in `pre` is live at loop head or exit.
    for &d in &pre_mods {
        if loop_head_live.contains(&d) || after_loop_live.contains(&d) {
            return None;
        }
    }

    let mut bounds_guard: Option<AutoVecGuard> = None;
    let mut pre_breaks: Vec<CondExpr> = Vec::new();
    let mut u64_loads: BTreeMap<usize, (usize, i32)> = BTreeMap::new();
    let mut xor_stream: BTreeMap<usize, AutoVecScanStream> = BTreeMap::new();
    let mut and_7f: BTreeMap<usize, usize> = BTreeMap::new();
    let mut add_7f: BTreeMap<usize, usize> = BTreeMap::new();
    let mut or_hi: BTreeMap<usize, Vec<AutoVecScanStream>> = BTreeMap::new();
    let mut or_hi_lo7: BTreeMap<usize, Vec<AutoVecScanStream>> = BTreeMap::new();
    let mut zero_mask: BTreeMap<usize, Vec<AutoVecScanStream>> = BTreeMap::new();

    const LO7: u64 = 0x7F7F_7F7F_7F7F_7F7F;
    const HI8: u64 = 0x8080_8080_8080_8080;

    let mut idx = 0usize;
    while idx < pre.len() {
        if bounds_guard.is_none() {
            if let Some((g, _pe, step)) =
                extract_bounds_guard(pre, idx, p_slot, body_mods, loop_facts)
            {
                bounds_guard = Some(g);
                idx += step;
                continue;
            }
        }
        match &pre[idx] {
            FastStmt::BreakIf { cond } => {
                let mut cu = Vec::new();
                cond.uses(&mut cu);
                if cu.iter().any(|u| {
                    pre_mods.contains(u)
                        || *u == p_slot
                        || *u == iter_slot
                        || Some(*u) == countdown_slot
                }) {
                    return None;
                }
                pre_breaks.push(*cond);
            }
            FastStmt::Load {
                width: LoadWidth::U64,
                be: false,
                volatile: false,
                dst,
                base,
                idx: Some((ix, 1)),
                disp,
            } if *ix == p_slot
                && !body_mods.contains(base)
                && *disp >= 0
                && disp.checked_add(32).is_some() =>
            {
                u64_loads.insert(*dst, (*base, *disp));
            }
            FastStmt::BinOp {
                op: ScalarBinOp::Bxor,
                dst,
                lhs,
                rhs,
            } => {
                if let (Some(&(base, disp)), Some(tgt)) =
                    (u64_loads.get(lhs), loop_facts.byte_broadcast.get(rhs))
                {
                    xor_stream.insert(
                        *dst,
                        AutoVecScanStream {
                            base,
                            disp,
                            target: tgt.clone(),
                        },
                    );
                } else if let (Some(&(base, disp)), Some(tgt)) =
                    (u64_loads.get(rhs), loop_facts.byte_broadcast.get(lhs))
                {
                    xor_stream.insert(
                        *dst,
                        AutoVecScanStream {
                            base,
                            disp,
                            target: tgt.clone(),
                        },
                    );
                } else if loop_facts.const_vals.get(rhs) == Some(&u64::MAX) {
                    let st = or_hi_lo7.get(lhs)?.clone();
                    zero_mask.insert(*dst, st);
                } else if loop_facts.const_vals.get(lhs) == Some(&u64::MAX) {
                    let st = or_hi_lo7.get(rhs)?.clone();
                    zero_mask.insert(*dst, st);
                } else {
                    return None;
                }
            }
            FastStmt::BinOp {
                op: ScalarBinOp::Band,
                dst,
                lhs,
                rhs,
            } => {
                if xor_stream.contains_key(lhs) && loop_facts.const_vals.get(rhs) == Some(&LO7) {
                    and_7f.insert(*dst, *lhs);
                } else if xor_stream.contains_key(rhs)
                    && loop_facts.const_vals.get(lhs) == Some(&LO7)
                {
                    and_7f.insert(*dst, *rhs);
                } else if let (Some(a), Some(b)) = (zero_mask.get(lhs), zero_mask.get(rhs)) {
                    let mut comb = a.clone();
                    comb.extend(b.iter().cloned());
                    zero_mask.insert(*dst, comb);
                } else {
                    return None;
                }
            }
            FastStmt::BinOp {
                op: ScalarBinOp::Add,
                dst,
                lhs,
                rhs,
            } => {
                if let Some(&x) = and_7f.get(lhs) {
                    if loop_facts.const_vals.get(rhs) == Some(&LO7) {
                        add_7f.insert(*dst, x);
                    } else {
                        return None;
                    }
                } else if let Some(&x) = and_7f.get(rhs) {
                    if loop_facts.const_vals.get(lhs) == Some(&LO7) {
                        add_7f.insert(*dst, x);
                    } else {
                        return None;
                    }
                } else {
                    return None;
                }
            }
            FastStmt::BinOp {
                op: ScalarBinOp::Bor,
                dst,
                lhs,
                rhs,
            } => {
                if add_7f.get(lhs) == Some(rhs) {
                    let st = xor_stream.get(rhs)?.clone();
                    or_hi.insert(*dst, vec![st]);
                } else if add_7f.get(rhs) == Some(lhs) {
                    let st = xor_stream.get(lhs)?.clone();
                    or_hi.insert(*dst, vec![st]);
                } else if let (Some(a), Some(b)) = (or_hi_lo7.get(lhs), or_hi_lo7.get(rhs)) {
                    let mut comb = a.clone();
                    comb.extend(b.iter().cloned());
                    or_hi_lo7.insert(*dst, comb);
                } else if let (Some(a), Some(b)) = (or_hi_lo7.get(lhs), or_hi.get(rhs)) {
                    let mut comb = a.clone();
                    comb.extend(b.iter().cloned());
                    or_hi_lo7.insert(*dst, comb);
                } else if let (Some(a), Some(b)) = (or_hi.get(lhs), or_hi_lo7.get(rhs)) {
                    let mut comb = a.clone();
                    comb.extend(b.iter().cloned());
                    or_hi_lo7.insert(*dst, comb);
                } else if let (Some(a), Some(b)) = (or_hi.get(lhs), or_hi.get(rhs)) {
                    let mut comb = a.clone();
                    comb.extend(b.iter().cloned());
                    or_hi.insert(*dst, comb);
                } else if loop_facts.const_vals.get(rhs) == Some(&LO7) {
                    let st = or_hi
                        .get(lhs)
                        .or_else(|| or_hi_lo7.get(lhs))?
                        .clone();
                    or_hi_lo7.insert(*dst, st);
                } else if loop_facts.const_vals.get(lhs) == Some(&LO7) {
                    let st = or_hi
                        .get(rhs)
                        .or_else(|| or_hi_lo7.get(rhs))?
                        .clone();
                    or_hi_lo7.insert(*dst, st);
                } else {
                    return None;
                }
            }
            FastStmt::AndNot { dst, not_lhs, rhs } => {
                if loop_facts.const_vals.get(rhs) == Some(&HI8) {
                    let st = or_hi
                        .get(not_lhs)
                        .or_else(|| or_hi_lo7.get(not_lhs))?
                        .clone();
                    zero_mask.insert(*dst, st);
                } else {
                    return None;
                }
            }
            _ => return None,
        }
        idx += 1;
    }

    let streams = zero_mask.get(&z_slot)?.clone();
    if streams.is_empty() || streams.len() > 2 || streams.iter().any(|s| s.disp < 0) {
        return None;
    }
    if bounds_guard.is_none() {
        bounds_guard = synthesize_entry_pre_guard(&streams, entry_pre, fn_mods);
    }
    // Fail closed: refuse speculative 32B/64B AVX2 over-reads without a proven buffer-length guard!
    bounds_guard.as_ref()?;
    Some(AutoVecPlan::ByteScan {
        cursor_slot: p_slot,
        stride: 8,
        pre_breaks,
        bounds_guard,
        streams,
    })
}

fn match_byte_cond(
    cond: &CondExpr,
    u8_loads: &BTreeMap<usize, (usize, i32)>,
    eq_preds: &BTreeMap<usize, Vec<AutoVecScanStream>>,
    body_mods: &BTreeSet<usize>,
    loop_facts: &AutoVecFacts,
) -> Option<(Vec<AutoVecScanStream>, Option<usize>)> {
    match *cond {
        CondExpr::NonZero(s) => eq_preds.get(&s).cloned().map(|v| (v, Some(s))),
        CondExpr::CmpImm {
            op: CmpOp::Ne,
            lhs,
            imm: 0,
        } => eq_preds.get(&lhs).cloned().map(|v| (v, Some(lhs))),
        CondExpr::CmpImm {
            op: CmpOp::Eq,
            lhs,
            imm,
        } if (0..=255).contains(&imm) => {
            let &(base, disp) = u8_loads.get(&lhs)?;
            Some((
                vec![AutoVecScanStream {
                    base,
                    disp,
                    target: AutoVecTarget::ConstByte(imm as u8),
                }],
                None,
            ))
        }
        CondExpr::CmpReg {
            op: CmpOp::Eq,
            lhs,
            rhs,
        } => {
            if let Some(&(base, disp)) = u8_loads.get(&lhs) {
                if !body_mods.contains(&rhs) {
                    let target = match loop_facts.const_vals.get(&rhs).copied() {
                        Some(v) if v <= 255 => AutoVecTarget::ConstByte(v as u8),
                        _ => AutoVecTarget::SlotByte(rhs),
                    };
                    return Some((vec![AutoVecScanStream { base, disp, target }], None));
                }
            }
            if let Some(&(base, disp)) = u8_loads.get(&rhs) {
                if !body_mods.contains(&lhs) {
                    let target = match loop_facts.const_vals.get(&lhs).copied() {
                        Some(v) if v <= 255 => AutoVecTarget::ConstByte(v as u8),
                        _ => AutoVecTarget::SlotByte(lhs),
                    };
                    return Some((vec![AutoVecScanStream { base, disp, target }], None));
                }
            }
            None
        }
        _ => None,
    }
}

fn recognize_byte_scan(
    count_slot: usize,
    iter_slot: usize,
    countdown_slot: Option<usize>,
    body: &[FastStmt],
    body_mods: &BTreeSet<usize>,
    loop_head_live: &BTreeSet<usize>,
    after_loop_live: &BTreeSet<usize>,
    loop_facts: &AutoVecFacts,
    entry_pre: &StoreWorldEntryPre,
    fn_mods: &BTreeSet<usize>,
) -> Option<AutoVecPlan> {
    if body.len() < 2 || has_store_or_volatile(body) {
        return None;
    }
    let (cursor_slot, work): (usize, &[FastStmt]) = if countdown_slot.is_none() {
        if body_mods.contains(&iter_slot) {
            return None;
        }
        (iter_slot, body)
    } else {
        match body.last()? {
            FastStmt::BinOpImm {
                op: ScalarBinOp::Add,
                dst,
                lhs,
                imm: 1,
            } if dst == lhs && *dst != count_slot && Some(*dst) != countdown_slot => {
                let p = *dst;
                let rest = &body[..body.len() - 1];
                let mut rest_mods = BTreeSet::new();
                collect_modified_slots(rest, &mut rest_mods);
                if rest_mods.contains(&p) {
                    return None;
                }
                (p, rest)
            }
            _ => return None,
        }
    };

    let mut bounds_guard: Option<AutoVecGuard> = None;
    let mut pre_breaks: Vec<CondExpr> = Vec::new();
    let mut u8_loads: BTreeMap<usize, (usize, i32)> = BTreeMap::new();
    let mut eq_preds: BTreeMap<usize, Vec<AutoVecScanStream>> = BTreeMap::new();
    let mut nomatch_defs: BTreeSet<usize> = BTreeSet::new();
    let mut matched_streams: Option<Vec<AutoVecScanStream>> = None;
    let mut matched_pred_slot: Option<usize> = None;

    let mut idx = 0usize;
    while idx < work.len() {
        if matched_streams.is_none() && bounds_guard.is_none() {
            if let Some((g, pe, step)) =
                extract_bounds_guard(work, idx, cursor_slot, body_mods, loop_facts)
            {
                nomatch_defs.insert(pe);
                bounds_guard = Some(g);
                idx += step;
                continue;
            }
        }
        match &work[idx] {
            FastStmt::Load {
                width: LoadWidth::U8,
                be: false,
                volatile: false,
                dst,
                base,
                idx: Some((ix, 1)),
                disp,
            } if matched_streams.is_none()
                && *ix == cursor_slot
                && !body_mods.contains(base)
                && *disp >= 0
                && disp.checked_add(32).is_some() =>
            {
                nomatch_defs.insert(*dst);
                u8_loads.insert(*dst, (*base, *disp));
            }
            FastStmt::BinOp {
                op: ScalarBinOp::Eq,
                dst,
                lhs,
                rhs,
            } if matched_streams.is_none() => {
                let cond = CondExpr::CmpReg {
                    op: CmpOp::Eq,
                    lhs: *lhs,
                    rhs: *rhs,
                };
                let (st, _) = match_byte_cond(&cond, &u8_loads, &eq_preds, body_mods, loop_facts)?;
                nomatch_defs.insert(*dst);
                eq_preds.insert(*dst, st);
            }
            FastStmt::BinOpImm {
                op: ScalarBinOp::Eq,
                dst,
                lhs,
                imm,
            } if matched_streams.is_none() && *imm <= 255 => {
                let &(base, disp) = u8_loads.get(lhs)?;
                nomatch_defs.insert(*dst);
                eq_preds.insert(
                    *dst,
                    vec![AutoVecScanStream {
                        base,
                        disp,
                        target: AutoVecTarget::ConstByte(*imm as u8),
                    }],
                );
            }
            FastStmt::BinOp {
                op: ScalarBinOp::Band,
                dst,
                lhs,
                rhs,
            } if matched_streams.is_none() => {
                let a = eq_preds.get(lhs)?;
                let b = eq_preds.get(rhs)?;
                let mut comb = a.clone();
                comb.extend(b.iter().cloned());
                nomatch_defs.insert(*dst);
                eq_preds.insert(*dst, comb);
            }
            FastStmt::IfNz {
                cond,
                then_body,
                else_body,
            } if matched_streams.is_none() && else_body.is_empty() => {
                let (mut st, mut pslot) =
                    match_byte_cond(cond, &u8_loads, &eq_preds, body_mods, loop_facts)?;
                // Also recognize nested `if (b1 == n1) { if (b2 == n2) { ... } }`
                if st.len() == 1 && then_body.len() == 1 {
                    if let FastStmt::IfNz {
                        cond: inner_cond,
                        else_body: inner_else,
                        ..
                    } = &then_body[0]
                    {
                        if inner_else.is_empty() {
                            if let Some((st2, _)) = match_byte_cond(
                                inner_cond,
                                &u8_loads,
                                &eq_preds,
                                body_mods,
                                loop_facts,
                            ) {
                                st.extend(st2);
                                // Outer `pslot` is strictly weaker than the widened 2-stream predicate!
                                pslot = None;
                            }
                        }
                    }
                }
                matched_streams = Some(st);
                matched_pred_slot = pslot;
            }
            FastStmt::BreakIf { cond } => {
                if matched_streams.is_none() {
                    if let Some((st, pslot)) =
                        match_byte_cond(cond, &u8_loads, &eq_preds, body_mods, loop_facts)
                    {
                        matched_streams = Some(st);
                        matched_pred_slot = pslot;
                    } else {
                        let mut cu = Vec::new();
                        cond.uses(&mut cu);
                        if cu.iter().any(|u| {
                            nomatch_defs.contains(u)
                                || *u == cursor_slot
                                || *u == iter_slot
                                || Some(*u) == countdown_slot
                        }) {
                            return None;
                        }
                        pre_breaks.push(*cond);
                    }
                } else {
                    // Trailing break after match `IfNz`: either `break_if %match_pred` (false when no match)
                    // or a break depending only on slots unchanged on the no-match path (e.g., `found >= 0`).
                    let is_same_match_pred = match (*cond, matched_pred_slot) {
                        (CondExpr::NonZero(s), Some(ms)) => s == ms,
                        (
                            CondExpr::CmpImm {
                                op: CmpOp::Ne,
                                lhs,
                                imm: 0,
                            },
                            Some(ms),
                        ) => lhs == ms,
                        _ => match_byte_cond(cond, &u8_loads, &eq_preds, body_mods, loop_facts)
                            .is_some_and(|(st2, _)| Some(&st2) == matched_streams.as_ref()),
                    };
                    if !is_same_match_pred {
                        let mut cu = Vec::new();
                        cond.uses(&mut cu);
                        if cu.iter().any(|u| {
                            nomatch_defs.contains(u)
                                || *u == cursor_slot
                                || *u == iter_slot
                                || Some(*u) == countdown_slot
                        }) {
                            return None;
                        }
                        pre_breaks.push(*cond);
                    }
                }
            }
            _ => return None,
        }
        idx += 1;
    }

    for &d in &nomatch_defs {
        if loop_head_live.contains(&d) || after_loop_live.contains(&d) {
            return None;
        }
    }
    let streams = matched_streams?;
    if streams.is_empty() || streams.len() > 2 || streams.iter().any(|s| s.disp < 0) {
        return None;
    }
    if bounds_guard.is_none() {
        bounds_guard = synthesize_entry_pre_guard(&streams, entry_pre, fn_mods);
    }
    // Fail closed: refuse speculative 32B/64B AVX2 over-reads without a proven buffer-length guard!
    bounds_guard.as_ref()?;
    Some(AutoVecPlan::ByteScan {
        cursor_slot,
        stride: 1,
        pre_breaks,
        bounds_guard,
        streams,
    })
}

fn analyze_autovec_loops(
    stmts: Vec<FastStmt>,
    live_out: &BTreeSet<usize>,
    break_live: Option<&BTreeSet<usize>>,
    facts: &mut AutoVecFacts,
    entry_pre: &StoreWorldEntryPre,
    fn_mods: &BTreeSet<usize>,
    ctx: &mut OptCtx,
) -> Vec<FastStmt> {
    let live_after = compute_live_after_vec(&stmts, live_out, break_live);
    let mut out = Vec::with_capacity(stmts.len());
    for (idx, stmt) in stmts.into_iter().enumerate() {
        let after_i = &live_after[idx];
        match stmt {
            FastStmt::IfNz {
                cond,
                then_body,
                else_body,
            } => {
                let mut tf = facts.clone();
                let mut ef = facts.clone();
                let nb_then = analyze_autovec_loops(
                    then_body,
                    after_i,
                    break_live,
                    &mut tf,
                    entry_pre,
                    fn_mods,
                    ctx,
                );
                let nb_else = analyze_autovec_loops(
                    else_body,
                    after_i,
                    break_live,
                    &mut ef,
                    entry_pre,
                    fn_mods,
                    ctx,
                );
                let mut mods = BTreeSet::new();
                collect_modified_slots(&nb_then, &mut mods);
                collect_modified_slots(&nb_else, &mut mods);
                facts.invalidate_set(&mods);
                out.push(FastStmt::IfNz {
                    cond,
                    then_body: nb_then,
                    else_body: nb_else,
                });
            }
            FastStmt::ForLoop {
                count_slot,
                iter_slot,
                countdown_slot,
                autovec: _,
                body,
            } => {
                let mut body_mods = BTreeSet::new();
                collect_modified_slots(&body, &mut body_mods);
                let mut loop_facts = facts.clone();
                loop_facts.invalidate(iter_slot);
                if let Some(cs) = countdown_slot {
                    loop_facts.invalidate(cs);
                }
                loop_facts.invalidate_set(&body_mods);

                // Compute exact loop-head live-in set
                let mut head_live = after_i.clone();
                for _ in 0..32 {
                    let mut back = head_live.clone();
                    if let Some(cs) = countdown_slot {
                        back.insert(cs);
                    } else {
                        back.insert(iter_slot);
                        back.insert(count_slot);
                    }
                    let bin = compute_live_in(&body, &back, Some(after_i));
                    let mut next = after_i.clone();
                    next.extend(bin);
                    if next == head_live {
                        break;
                    }
                    head_live = next;
                }

                let plan = if let Some(p) = recognize_byte_sum(
                    count_slot,
                    iter_slot,
                    countdown_slot,
                    &body,
                    &body_mods,
                    after_i,
                    &loop_facts,
                ) {
                    ctx.stats.autovec_reductions_vectorized =
                        ctx.stats.autovec_reductions_vectorized.saturating_add(1);
                    ctx.stats.autovec_loops_vectorized =
                        ctx.stats.autovec_loops_vectorized.saturating_add(1);
                    Some(p)
                } else if let Some(p) = recognize_swar_scan(
                    count_slot,
                    iter_slot,
                    countdown_slot,
                    &body,
                    &body_mods,
                    &head_live,
                    after_i,
                    &loop_facts,
                    entry_pre,
                    fn_mods,
                ) {
                    ctx.stats.autovec_loops_vectorized =
                        ctx.stats.autovec_loops_vectorized.saturating_add(1);
                    Some(p)
                } else if let Some(p) = recognize_byte_scan(
                    count_slot,
                    iter_slot,
                    countdown_slot,
                    &body,
                    &body_mods,
                    &head_live,
                    after_i,
                    &loop_facts,
                    entry_pre,
                    fn_mods,
                ) {
                    ctx.stats.autovec_loops_vectorized =
                        ctx.stats.autovec_loops_vectorized.saturating_add(1);
                    Some(p)
                } else {
                    None
                };

                let mut body_live_out = head_live;
                if let Some(cs) = countdown_slot {
                    body_live_out.insert(cs);
                } else {
                    body_live_out.insert(iter_slot);
                    body_live_out.insert(count_slot);
                }
                let mut inner_facts = loop_facts;
                let nb = analyze_autovec_loops(
                    body,
                    &body_live_out,
                    Some(after_i),
                    &mut inner_facts,
                    entry_pre,
                    fn_mods,
                    ctx,
                );
                facts.invalidate(iter_slot);
                if let Some(cs) = countdown_slot {
                    facts.invalidate(cs);
                }
                facts.invalidate_set(&body_mods);
                out.push(FastStmt::ForLoop {
                    count_slot,
                    iter_slot,
                    countdown_slot,
                    autovec: plan,
                    body: nb,
                });
            }
            other => {
                facts.step_stmt(&other);
                out.push(other);
            }
        }
    }
    out
}

fn compute_live_in(
    stmts: &[FastStmt],
    live_out: &BTreeSet<usize>,
    break_live: Option<&BTreeSet<usize>>,
) -> BTreeSet<usize> {
    let mut live = live_out.clone();
    let mut uses = Vec::new();
    let mut defs = Vec::new();
    for s in stmts.iter().rev() {
        match s {
            FastStmt::IfNz {
                cond,
                then_body,
                else_body,
            } => {
                let lt = compute_live_in(then_body, &live, break_live);
                let le = compute_live_in(else_body, &live, break_live);
                live = lt;
                live.extend(le);
                uses.clear();
                cond.uses(&mut uses);
                for u in &uses {
                    live.insert(*u);
                }
            }
            FastStmt::ForLoop {
                count_slot,
                iter_slot,
                countdown_slot,
                autovec,
                body,
            } => {
                let mut av_uses = Vec::new();
                if let Some(plan) = autovec {
                    collect_autovec_uses(plan, &mut av_uses);
                }
                let exit_live = live.clone();
                let mut head_live = exit_live.clone();
                for &u in &av_uses {
                    head_live.insert(u);
                }
                for _ in 0..32 {
                    let mut back = head_live.clone();
                    if let Some(cs) = countdown_slot {
                        back.insert(*cs);
                    } else {
                        back.insert(*iter_slot);
                        back.insert(*count_slot);
                    }
                    let body_in = compute_live_in(body, &back, Some(&exit_live));
                    let mut next = exit_live.clone();
                    for &u in &av_uses {
                        next.insert(u);
                    }
                    next.extend(body_in);
                    if next == head_live {
                        break;
                    }
                    head_live = next;
                }
                live = head_live;
                if let Some(cs) = countdown_slot {
                    live.remove(cs);
                } else {
                    live.remove(iter_slot);
                }
                live.insert(*count_slot);
            }
            FastStmt::BreakIf { cond } => {
                if let Some(bl) = break_live {
                    live.extend(bl.iter().copied());
                }
                uses.clear();
                cond.uses(&mut uses);
                for u in &uses {
                    live.insert(*u);
                }
            }
            other => {
                defs.clear();
                collect_stmt_defs(other, &mut defs);
                for d in &defs {
                    live.remove(d);
                }
                uses.clear();
                collect_stmt_uses(other, &mut uses);
                for u in &uses {
                    live.insert(*u);
                }
            }
        }
    }
    live
}

fn compute_live_after_vec(
    stmts: &[FastStmt],
    live_out: &BTreeSet<usize>,
    break_live: Option<&BTreeSet<usize>>,
) -> Vec<BTreeSet<usize>> {
    let mut res = vec![BTreeSet::new(); stmts.len()];
    let mut live = live_out.clone();
    let mut uses = Vec::new();
    let mut defs = Vec::new();
    for (idx, s) in stmts.iter().enumerate().rev() {
        res[idx] = live.clone();
        match s {
            FastStmt::IfNz {
                cond,
                then_body,
                else_body,
            } => {
                let lt = compute_live_in(then_body, &live, break_live);
                let le = compute_live_in(else_body, &live, break_live);
                live = lt;
                live.extend(le);
                uses.clear();
                cond.uses(&mut uses);
                for u in &uses {
                    live.insert(*u);
                }
            }
            FastStmt::ForLoop {
                count_slot,
                iter_slot,
                countdown_slot,
                autovec,
                body,
            } => {
                let mut av_uses = Vec::new();
                if let Some(plan) = autovec {
                    collect_autovec_uses(plan, &mut av_uses);
                }
                let exit_live = live.clone();
                let mut head_live = exit_live.clone();
                for &u in &av_uses {
                    head_live.insert(u);
                }
                for _ in 0..32 {
                    let mut back = head_live.clone();
                    if let Some(cs) = countdown_slot {
                        back.insert(*cs);
                    } else {
                        back.insert(*iter_slot);
                        back.insert(*count_slot);
                    }
                    let body_in = compute_live_in(body, &back, Some(&exit_live));
                    let mut next = exit_live.clone();
                    for &u in &av_uses {
                        next.insert(u);
                    }
                    next.extend(body_in);
                    if next == head_live {
                        break;
                    }
                    head_live = next;
                }
                live = head_live;
                if let Some(cs) = countdown_slot {
                    live.remove(cs);
                } else {
                    live.remove(iter_slot);
                }
                live.insert(*count_slot);
            }
            FastStmt::BreakIf { cond } => {
                if let Some(bl) = break_live {
                    live.extend(bl.iter().copied());
                }
                uses.clear();
                cond.uses(&mut uses);
                for u in &uses {
                    live.insert(*u);
                }
            }
            other => {
                defs.clear();
                collect_stmt_defs(other, &mut defs);
                for d in &defs {
                    live.remove(d);
                }
                uses.clear();
                collect_stmt_uses(other, &mut uses);
                for u in &uses {
                    live.insert(*u);
                }
            }
        }
    }
    res
}

// ============================================================================
// Stage 3: Full 14-GPR Loop-Weighted Interference Graph Coloring Allocator
// ============================================================================

/// All 16 x86-64 GPRs (hardware encoding 0..15).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
enum Reg {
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

impl Reg {
    const fn enc(self) -> u8 {
        self as u8
    }

    const fn low3(self) -> u8 {
        (self as u8) & 7
    }

    const fn hi(self) -> bool {
        (self as u8) >= 8
    }

    const fn is_callee_saved(self) -> bool {
        matches!(
            self,
            Self::Rbx | Self::Rbp | Self::R12 | Self::R13 | Self::R14 | Self::R15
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

/// 14 allocatable GPRs (caller-saved first so simple kernels push 0 callee-saved regs!).
/// `Rsp` is the stack pointer; `R11` is reserved strictly as zero-conflict scratch / cycle breaker.
const ALLOC_POOL: [Reg; 14] = [
    Reg::Rdi,
    Reg::Rsi,
    Reg::Rdx,
    Reg::Rcx,
    Reg::Rax,
    Reg::R8,
    Reg::R9,
    Reg::R10,
    Reg::Rbx,
    Reg::Rbp,
    Reg::R12,
    Reg::R13,
    Reg::R14,
    Reg::R15,
];

/// 13 allocatable GPRs strictly matching `kernels/verify/tv_cfg_regalloc.nssa`'s 14-register model
/// (`rax..r15` minus `rsp` and `rbp`, with `r11` reserved as scratch). Used whenever
/// `opts.emit_tv_witnesses` is enabled so `Reg::Rbp` is never lied about as a fake stack slot.
const TV_ALLOC_POOL: [Reg; 13] = [
    Reg::Rdi,
    Reg::Rsi,
    Reg::Rdx,
    Reg::Rcx,
    Reg::Rax,
    Reg::R8,
    Reg::R9,
    Reg::R10,
    Reg::Rbx,
    Reg::R12,
    Reg::R13,
    Reg::R14,
    Reg::R15,
];

const ENTRY_REGS: [Reg; 6] = [Reg::Rdi, Reg::Rsi, Reg::Rdx, Reg::Rcx, Reg::R8, Reg::R9];
const SCRATCH: Reg = Reg::R11;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Home {
    Reg(Reg),
    Stack(u32),
}

struct RegAllocPlan {
    homes: BTreeMap<usize, Home>,
    /// Extra spill slots reserved for Belady local eviction of `Home::Reg` slots when needed.
    belady_spill_slots: BTreeMap<usize, u32>,
    used_callee_regs: Vec<Reg>,
    frame_bytes: u32,
    allow_rbp: bool,
}

impl RegAllocPlan {
    fn alloc_pool(&self) -> &'static [Reg] {
        if self.allow_rbp {
            &ALLOC_POOL
        } else {
            &TV_ALLOC_POOL
        }
    }
}

struct InterferenceBuilder {
    adj: BTreeMap<usize, BTreeSet<usize>>,
    weight: BTreeMap<usize, u64>,
    /// Affinity pairs `(a, b) -> score` for copy coalescing and 2-operand dying-operand reuse.
    affinity: BTreeMap<(usize, usize), u64>,
    /// Fixed register preference `slot -> (reg, score)`.
    reg_pref: BTreeMap<usize, (Reg, u64)>,
}

impl InterferenceBuilder {
    fn new() -> Self {
        Self {
            adj: BTreeMap::new(),
            weight: BTreeMap::new(),
            affinity: BTreeMap::new(),
            reg_pref: BTreeMap::new(),
        }
    }

    fn ensure(&mut self, s: usize) {
        self.adj.entry(s).or_default();
        self.weight.entry(s).or_insert(0);
    }

    fn add_weight(&mut self, s: usize, w: u64) {
        self.ensure(s);
        let e = self.weight.entry(s).or_insert(0);
        *e = e.saturating_add(w);
    }

    fn add_edge(&mut self, a: usize, b: usize) {
        if a == b {
            return;
        }
        self.ensure(a);
        self.ensure(b);
        self.adj.entry(a).or_default().insert(b);
        self.adj.entry(b).or_default().insert(a);
    }

    fn add_clique(&mut self, set: &BTreeSet<usize>) {
        let items: Vec<usize> = set.iter().copied().collect();
        for (i, &a) in items.iter().enumerate() {
            self.ensure(a);
            for &b in &items[i + 1..] {
                self.add_edge(a, b);
            }
        }
    }

    fn add_def_interference(&mut self, d: usize, live_after: &BTreeSet<usize>, except: Option<usize>) {
        self.ensure(d);
        for &l in live_after {
            if l != d && Some(l) != except {
                self.add_edge(d, l);
            }
        }
    }

    fn add_affinity(&mut self, a: usize, b: usize, score: u64) {
        if a == b {
            return;
        }
        let key = if a < b { (a, b) } else { (b, a) };
        let e = self.affinity.entry(key).or_insert(0);
        *e = e.saturating_add(score);
    }

    fn walk(
        &mut self,
        stmts: &[FastStmt],
        live_out: &BTreeSet<usize>,
        break_live: Option<&BTreeSet<usize>>,
        depth: u32,
        cold: bool,
    ) {
        let w = if cold {
            1u64
        } else {
            10u64.saturating_pow(depth.min(6))
        };
        let live_after = compute_live_after_vec(stmts, live_out, break_live);
        let mut uses = Vec::new();
        let mut defs = Vec::new();

        for (i, s) in stmts.iter().enumerate() {
            let la = &live_after[i];
            uses.clear();
            defs.clear();
            collect_stmt_uses(s, &mut uses);
            collect_stmt_defs(s, &mut defs);

            for &u in &uses {
                self.add_weight(u, w);
            }
            for &d in &defs {
                self.add_weight(d, w);
            }

            match s {
                FastStmt::Copy { dst, src } => {
                    self.add_def_interference(*dst, la, Some(*src));
                    self.add_affinity(*dst, *src, w.saturating_mul(4));
                }
                FastStmt::BinOp { op, dst, lhs, rhs } => {
                    self.add_def_interference(*dst, la, None);
                    // Prefer reusing dying operand in 2-operand x86 ALU ops!
                    if !la.contains(lhs) {
                        self.add_affinity(*dst, *lhs, w.saturating_mul(3));
                    }
                    if is_commutative(*op) && !la.contains(rhs) {
                        self.add_affinity(*dst, *rhs, w.saturating_mul(3));
                    }
                }
                FastStmt::BinOpImm { dst, lhs, .. }
                | FastStmt::BitNot { dst, src: lhs }
                | FastStmt::Alu32Mem { dst, lhs, .. } => {
                    self.add_def_interference(*dst, la, None);
                    if !la.contains(lhs) {
                        self.add_affinity(*dst, *lhs, w.saturating_mul(3));
                    }
                }
                FastStmt::Alu32 { op, dst, lhs, rhs } => {
                    self.add_def_interference(*dst, la, None);
                    if !la.contains(lhs) {
                        self.add_affinity(*dst, *lhs, w.saturating_mul(3));
                    }
                    if !matches!(op, Alu32Op::Sub) && !la.contains(rhs) {
                        self.add_affinity(*dst, *rhs, w.saturating_mul(3));
                    }
                }
                FastStmt::AddCarry {
                    dst_sum,
                    dst_carry,
                    lhs,
                    rhs,
                }
                | FastStmt::AddCarryChain {
                    dst_sum,
                    dst_carry,
                    lhs,
                    rhs,
                    ..
                } => {
                    self.add_edge(*dst_sum, *dst_carry);
                    self.add_def_interference(*dst_sum, la, None);
                    self.add_def_interference(*dst_carry, la, None);
                    if !la.contains(lhs) {
                        self.add_affinity(*dst_sum, *lhs, w.saturating_mul(3));
                    }
                    if !la.contains(rhs) {
                        self.add_affinity(*dst_sum, *rhs, w.saturating_mul(3));
                    }
                }
                FastStmt::IfNz {
                    then_body,
                    else_body,
                    ..
                } => {
                    self.add_clique(la);
                    let is_cold_nested_loop =
                        depth > 0 && else_body.is_empty() && has_any_loop(then_body);
                    let then_cold = cold || is_cold_nested_loop;
                    self.walk(then_body, la, break_live, depth, then_cold);
                    self.walk(else_body, la, break_live, depth, cold);
                }
                FastStmt::ForLoop {
                    count_slot,
                    iter_slot,
                    countdown_slot,
                    autovec,
                    body,
                } => {
                    let inner_w = if cold {
                        1u64
                    } else {
                        10u64.saturating_pow(depth.saturating_add(1).min(6))
                    };
                    let mut av_uses = Vec::new();
                    if let Some(plan) = autovec {
                        collect_autovec_uses(plan, &mut av_uses);
                    }
                    let exit_live = la.clone();
                    let mut head_live = exit_live.clone();
                    for &u in &av_uses {
                        head_live.insert(u);
                    }
                    for _ in 0..32 {
                        let mut back = head_live.clone();
                        if let Some(cs) = countdown_slot {
                            back.insert(*cs);
                        } else {
                            back.insert(*iter_slot);
                            back.insert(*count_slot);
                        }
                        let body_in = compute_live_in(body, &back, Some(&exit_live));
                        let mut next = exit_live.clone();
                        for &u in &av_uses {
                            next.insert(u);
                        }
                        next.extend(body_in);
                        if next == head_live {
                            break;
                        }
                        head_live = next;
                    }
                    let mut loop_back = head_live.clone();
                    if let Some(cs) = countdown_slot {
                        loop_back.insert(*cs);
                        self.add_weight(*cs, inner_w.saturating_mul(2));
                    } else {
                        loop_back.insert(*iter_slot);
                        loop_back.insert(*count_slot);
                        self.add_weight(*iter_slot, inner_w.saturating_mul(2));
                        self.add_weight(*count_slot, inner_w);
                    }
                    for &u in &av_uses {
                        self.add_weight(u, inner_w);
                    }
                    // Everything live across the loop backedge interferes with each other!
                    self.add_clique(&loop_back);
                    self.walk(
                        body,
                        &loop_back,
                        Some(&exit_live),
                        depth.saturating_add(1),
                        cold,
                    );
                }
                FastStmt::BreakIf { .. } => {
                    if let Some(bl) = break_live {
                        self.add_clique(bl);
                    }
                }
                _ => {
                    for &d in &defs {
                        self.add_def_interference(d, la, None);
                    }
                }
            }
        }
    }
}

fn run_touches_stack(run: &[FastStmt], homes: &BTreeMap<usize, Home>) -> bool {
    let mut uses = Vec::new();
    let mut defs = Vec::new();
    for s in run {
        uses.clear();
        defs.clear();
        collect_stmt_uses(s, &mut uses);
        collect_stmt_defs(s, &mut defs);
        if uses
            .iter()
            .chain(defs.iter())
            .any(|slot| matches!(homes.get(slot), Some(Home::Stack(_))))
        {
            return true;
        }
    }
    false
}

fn collect_belady_backup_slots(
    stmts: &[FastStmt],
    live_out: &BTreeSet<usize>,
    break_live: Option<&BTreeSet<usize>>,
    homes: &BTreeMap<usize, Home>,
    out: &mut BTreeSet<usize>,
) {
    let live_after = compute_live_after_vec(stmts, live_out, break_live);
    let mut i = 0usize;
    while i < stmts.len() {
        if matches!(
            stmts[i],
            FastStmt::IfNz { .. } | FastStmt::ForLoop { .. } | FastStmt::BreakIf { .. }
        ) {
            let la = &live_after[i];
            match &stmts[i] {
                FastStmt::IfNz {
                    then_body,
                    else_body,
                    ..
                } => {
                    collect_belady_backup_slots(then_body, la, break_live, homes, out);
                    collect_belady_backup_slots(else_body, la, break_live, homes, out);
                }
                FastStmt::ForLoop {
                    count_slot,
                    iter_slot,
                    countdown_slot,
                    autovec,
                    body,
                } => {
                    let mut av_uses = Vec::new();
                    if let Some(plan) = autovec {
                        collect_autovec_uses(plan, &mut av_uses);
                    }
                    let mut head_live = la.clone();
                    for &u in &av_uses {
                        head_live.insert(u);
                    }
                    for _ in 0..32 {
                        let mut back = head_live.clone();
                        if let Some(cs) = countdown_slot {
                            back.insert(*cs);
                        } else {
                            back.insert(*iter_slot);
                            back.insert(*count_slot);
                        }
                        let bin = compute_live_in(body, &back, Some(la));
                        let mut next = la.clone();
                        for &u in &av_uses {
                            next.insert(u);
                        }
                        next.extend(bin);
                        if next == head_live {
                            break;
                        }
                        head_live = next;
                    }
                    let mut loop_back = head_live;
                    if let Some(cs) = countdown_slot {
                        loop_back.insert(*cs);
                    } else {
                        loop_back.insert(*iter_slot);
                        loop_back.insert(*count_slot);
                    }
                    collect_belady_backup_slots(body, &loop_back, Some(la), homes, out);
                }
                _ => {}
            }
            i += 1;
        } else {
            let start = i;
            while i < stmts.len()
                && !matches!(
                    stmts[i],
                    FastStmt::IfNz { .. } | FastStmt::ForLoop { .. } | FastStmt::BreakIf { .. }
                )
            {
                i += 1;
            }
            let run = &stmts[start..i];
            if run_touches_stack(run, homes) {
                let run_out = &live_after[i - 1];
                let run_in = compute_live_in(run, run_out, break_live);
                for &s in &run_in {
                    if matches!(homes.get(&s), Some(Home::Reg(_))) {
                        out.insert(s);
                    }
                }
                let mut defs = Vec::new();
                for s in run {
                    defs.clear();
                    collect_stmt_defs(s, &mut defs);
                    for &d in &defs {
                        if matches!(homes.get(&d), Some(Home::Reg(_))) {
                            out.insert(d);
                        }
                    }
                }
            }
        }
    }
}

fn build_regalloc_plan(
    stmts: &[FastStmt],
    arity: usize,
    ret_slot: usize,
    allow_rbp: bool,
    stats: &mut FastCodegenStats,
) -> RegAllocPlan {
    let pool: &[Reg] = if allow_rbp {
        &ALLOC_POOL
    } else {
        &TV_ALLOC_POOL
    };
    let mut exit_live = BTreeSet::new();
    exit_live.insert(ret_slot);

    let entry_live = compute_live_in(stmts, &exit_live, None);

    let mut ib = InterferenceBuilder::new();
    ib.add_clique(&entry_live);
    for (a, &entry_reg) in ENTRY_REGS.iter().enumerate().take(arity) {
        if entry_live.contains(&a) {
            ib.ensure(a);
            ib.reg_pref.insert(a, (entry_reg, 50));
        }
    }
    ib.ensure(ret_slot);
    ib.reg_pref.entry(ret_slot).or_insert((Reg::Rax, 20));
    ib.walk(stmts, &exit_live, None, 0, false);

    // Sort slots by descending loop-weighted priority (ties broken deterministically by slot id).
    let mut order: Vec<usize> = ib.adj.keys().copied().collect();
    order.sort_by(|a, b| {
        let wa = ib.weight.get(a).copied().unwrap_or(0);
        let wb = ib.weight.get(b).copied().unwrap_or(0);
        wb.cmp(&wa).then_with(|| a.cmp(b))
    });

    let mut color: BTreeMap<usize, Reg> = BTreeMap::new();
    let mut stack_color: BTreeMap<usize, u32> = BTreeMap::new();
    let mut homes: BTreeMap<usize, Home> = BTreeMap::new();
    let mut next_stack_off: u32 = 0;

    for slot in order {
        let mut forbidden = [false; 16];
        let mut forbidden_stack = BTreeSet::new();
        if let Some(neighbors) = ib.adj.get(&slot) {
            for &n in neighbors {
                if let Some(&r) = color.get(&n) {
                    forbidden[r.enc() as usize] = true;
                }
                if let Some(&off) = stack_color.get(&n) {
                    forbidden_stack.insert(off);
                }
            }
        }

        // Compute preference scores for each available GPR
        let mut scores = [0i64; 16];
        for (idx, &r) in pool.iter().enumerate() {
            // Slight bias toward caller-saved regs when scores tie
            scores[r.enc() as usize] = -(idx as i64);
        }
        if let Some(&(pref_r, sc)) = ib.reg_pref.get(&slot) {
            scores[pref_r.enc() as usize] += sc as i64;
        }
        // Affinity with already-colored slots
        for (&(a, b), &sc) in &ib.affinity {
            let other = if a == slot {
                Some(b)
            } else if b == slot {
                Some(a)
            } else {
                None
            };
            if let Some(o) = other {
                if let Some(&r) = color.get(&o) {
                    scores[r.enc() as usize] += (sc as i64).min(1_000_000);
                }
                // Conservatively avoid sharing stack slots across copy-affinity pairs
                // where `Copy` elided an interference edge while `src` remained live.
                if let Some(&off) = stack_color.get(&o) {
                    forbidden_stack.insert(off);
                }
            }
        }

        let best = pool
            .iter()
            .copied()
            .filter(|r| !forbidden[r.enc() as usize])
            .max_by_key(|r| scores[r.enc() as usize]);

        if let Some(r) = best {
            color.insert(slot, r);
            homes.insert(slot, Home::Reg(r));
            stats.reg_allocated_slots = stats.reg_allocated_slots.saturating_add(1);
        } else if !allow_rbp {
            // In TV witness mode (`tv_cfg_regalloc` 32-slot stack budget), apply interference-graph
            // stack-slot coloring to reuse non-interfering 8-byte stack offsets cleanly.
            let mut chosen_off = 0u32;
            while chosen_off < next_stack_off && forbidden_stack.contains(&chosen_off) {
                chosen_off = chosen_off.saturating_add(8);
            }
            if chosen_off == next_stack_off {
                next_stack_off = next_stack_off.saturating_add(8);
            }
            stack_color.insert(slot, chosen_off);
            homes.insert(slot, Home::Stack(chosen_off));
            stats.spilled_slots = stats.spilled_slots.saturating_add(1);
        } else {
            homes.insert(slot, Home::Stack(next_stack_off));
            next_stack_off = next_stack_off.saturating_add(8);
            stats.spilled_slots = stats.spilled_slots.saturating_add(1);
        }
    }

    // Reserve Belady backup spill slots ONLY for `Home::Reg` slots that are actually live
    // in a straight-line run touching at least one `Home::Stack` slot!
    let mut belady_spill_slots = BTreeMap::new();
    if stats.spilled_slots > 0 {
        let mut reg_slots_needing_backup = BTreeSet::new();
        collect_belady_backup_slots(stmts, &exit_live, None, &homes, &mut reg_slots_needing_backup);
        for slot in reg_slots_needing_backup {
            if matches!(homes.get(&slot), Some(Home::Reg(_))) {
                belady_spill_slots.insert(slot, next_stack_off);
                next_stack_off = next_stack_off.saturating_add(8);
            }
        }
    }

    let mut used_callee_set = BTreeSet::new();
    for &r in color.values() {
        if r.is_callee_saved() {
            used_callee_set.insert(r);
        }
    }
    // If Belady local cache may use all pool GPRs in spilled functions, ensure all callee-saved regs
    // in the active pool are saved if any slot spilled!
    if stats.spilled_slots > 0 {
        for &r in pool {
            if r.is_callee_saved() {
                used_callee_set.insert(r);
            }
        }
    }
    let used_callee_regs: Vec<Reg> = used_callee_set.into_iter().collect();

    // Align frame size to 16 bytes (when non-zero)
    let frame_bytes = if next_stack_off == 0 {
        0
    } else {
        (next_stack_off.saturating_add(15)) & !15u32
    };

    RegAllocPlan {
        homes,
        belady_spill_slots,
        used_callee_regs,
        frame_bytes,
        allow_rbp,
    }
}

// ============================================================================
// Stage 4: Clean x86-64 + BMI1/BMI2 Machine Code Assembler (`X64Asm`)
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
enum Jcc {
    E = 0x4,
    Ne = 0x5,
    B = 0x2,
    Ae = 0x3,
    Be = 0x6,
    A = 0x7,
    S = 0x8,
    Ns = 0x9,
    L = 0xC,
    Ge = 0xD,
    Le = 0xE,
    G = 0xF,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum MemAddr {
    BaseDisp { base: Reg, disp: i32 },
    BaseIdxDisp { base: Reg, idx: Reg, scale: u8, disp: i32 },
    IdxDisp { idx: Reg, scale: u8, disp: i32 },
}

#[derive(Clone, Debug)]
enum AsmItem {
    Bytes(Vec<u8>),
    Label(usize),
    Jmp(usize),
    Jcc(Jcc, usize),
    Align16,
}

#[derive(Clone, Copy, Debug)]
struct PeepX86InsnRec {
    opcode: u16,
    width: u8,
    dst: u8,
    src1: u8,
    src2: u8,
    scale: u8,
    pad: u8,
    imm: u64,
}

impl PeepX86InsnRec {
    const fn simple(opcode: u16, width: u8, dst: u8, src1: u8, imm: u64) -> Self {
        Self {
            opcode,
            width,
            dst,
            src1,
            src2: 0,
            scale: 0,
            pad: 0,
            imm,
        }
    }
}

#[derive(Clone, Debug)]
struct PeepRuleRec {
    rule_kind: u16,
    subform: u16,
    live_out_regs: u16,
    flags_live_out: u8,
    before: Vec<PeepX86InsnRec>,
    after: Option<PeepX86InsnRec>,
    rule_isa_req: u64,
}

struct X64Asm {
    items: Vec<AsmItem>,
    next_label: usize,
    peep_rules: Option<Vec<PeepRuleRec>>,
}

impl X64Asm {
    fn new(record_peep: bool) -> Self {
        Self {
            items: Vec::with_capacity(256),
            next_label: 0,
            peep_rules: if record_peep { Some(Vec::new()) } else { None },
        }
    }

    fn record_peep(&mut self, rule: PeepRuleRec) {
        if let Some(rules) = &mut self.peep_rules {
            rules.push(rule);
        }
    }

    fn new_label(&mut self) -> usize {
        let l = self.next_label;
        self.next_label = self.next_label.saturating_add(1);
        l
    }

    fn bind(&mut self, label: usize) {
        self.items.push(AsmItem::Label(label));
    }

    fn align16(&mut self) {
        self.items.push(AsmItem::Align16);
    }

    fn jmp(&mut self, label: usize) {
        self.items.push(AsmItem::Jmp(label));
    }

    fn jcc(&mut self, cc: Jcc, label: usize) {
        self.items.push(AsmItem::Jcc(cc, label));
    }

    fn emit(&mut self, bytes: Vec<u8>) {
        if !bytes.is_empty() {
            self.items.push(AsmItem::Bytes(bytes));
        }
    }

    fn rex(w: bool, r: bool, x: bool, b: bool) -> u8 {
        0x40 | (u8::from(w) << 3) | (u8::from(r) << 2) | (u8::from(x) << 1) | u8::from(b)
    }

    fn push_rex_if_needed(buf: &mut Vec<u8>, w: bool, r: bool, x: bool, b: bool, force: bool) {
        if w || r || x || b || force {
            buf.push(Self::rex(w, r, x, b));
        }
    }

    fn scale_bits(scale: u8) -> u8 {
        match scale {
            1 => 0,
            2 => 1,
            4 => 2,
            8 => 3,
            _ => 0,
        }
    }

    /// Encode ModRM + optional SIB + displacement for `mem`, given 3-bit `reg_field` (`0..7`).
    /// Returns `(x_bit, b_bit)` for REX prefix.
    fn encode_mem_tail(buf: &mut Vec<u8>, reg_field: u8, mem: MemAddr) {
        let rf = (reg_field & 7) << 3;
        match mem {
            MemAddr::BaseDisp { base, disp } => {
                let b_low = base.low3();
                let need_sib = b_low == 4; // rsp or r12
                if disp == 0 && b_low != 5 {
                    // mod = 00
                    buf.push(rf | b_low);
                    if need_sib {
                        buf.push(0x24); // scale=0, index=4(none), base=4
                    }
                } else if (-128..=127).contains(&disp) {
                    // mod = 01
                    buf.push(0x40 | rf | b_low);
                    if need_sib {
                        buf.push(0x24);
                    }
                    buf.push(disp as i8 as u8);
                } else {
                    // mod = 10
                    buf.push(0x80 | rf | b_low);
                    if need_sib {
                        buf.push(0x24);
                    }
                    buf.extend_from_slice(&disp.to_le_bytes());
                }
            }
            MemAddr::BaseIdxDisp {
                base,
                idx,
                scale,
                disp,
            } => {
                let b_low = base.low3();
                let i_low = idx.low3();
                let sib = (Self::scale_bits(scale) << 6) | (i_low << 3) | b_low;
                if disp == 0 && b_low != 5 {
                    buf.push(rf | 4);
                    buf.push(sib);
                } else if (-128..=127).contains(&disp) {
                    buf.push(0x40 | rf | 4);
                    buf.push(sib);
                    buf.push(disp as i8 as u8);
                } else {
                    buf.push(0x80 | rf | 4);
                    buf.push(sib);
                    buf.extend_from_slice(&disp.to_le_bytes());
                }
            }
            MemAddr::IdxDisp { idx, scale, disp } => {
                // mod=00, rm=4, SIB base=5 (no base) + disp32
                let i_low = idx.low3();
                let sib = (Self::scale_bits(scale) << 6) | (i_low << 3) | 5;
                buf.push(rf | 4);
                buf.push(sib);
                buf.extend_from_slice(&disp.to_le_bytes());
            }
        }
    }

    fn mem_xb(mem: MemAddr) -> (bool, bool) {
        match mem {
            MemAddr::BaseDisp { base, .. } => (false, base.hi()),
            MemAddr::BaseIdxDisp { base, idx, .. } => (idx.hi(), base.hi()),
            MemAddr::IdxDisp { idx, .. } => (idx.hi(), false),
        }
    }

    fn push_reg(&mut self, r: Reg) {
        let mut b = Vec::with_capacity(2);
        if r.hi() {
            b.push(Self::rex(false, false, false, true));
        }
        b.push(0x50 | r.low3());
        self.emit(b);
    }

    fn pop_reg(&mut self, r: Reg) {
        let mut b = Vec::with_capacity(2);
        if r.hi() {
            b.push(Self::rex(false, false, false, true));
        }
        b.push(0x58 | r.low3());
        self.emit(b);
    }

    fn ret(&mut self) {
        self.emit(vec![0xC3]);
    }

    fn mov_r64_r64(&mut self, dst: Reg, src: Reg) {
        if dst == src {
            if self.peep_rules.is_some() {
                let d = dst.enc();
                self.record_peep(PeepRuleRec {
                    rule_kind: 5,
                    subform: 0,
                    live_out_regs: 0xFFFF,
                    flags_live_out: 0,
                    before: vec![PeepX86InsnRec::simple(2, 64, d, d, 0)],
                    after: None,
                    rule_isa_req: 0,
                });
            }
            return;
        }
        let b = vec![
            Self::rex(true, src.hi(), false, dst.hi()),
            0x89,
            0xC0 | (src.low3() << 3) | dst.low3(),
        ];
        self.emit(b);
    }

    /// `mov dst32, src32` (zero-extends low 32 bits to 64 bits).
    fn mov_r32_r32(&mut self, dst: Reg, src: Reg) {
        let mut b = Vec::with_capacity(3);
        Self::push_rex_if_needed(&mut b, false, src.hi(), false, dst.hi(), false);
        b.push(0x89);
        b.push(0xC0 | (src.low3() << 3) | dst.low3());
        self.emit(b);
    }

    /// Materialize any 64-bit constant into `dst` using the shortest encoding!
    fn mov_r64_imm64(&mut self, dst: Reg, imm: u64) {
        if imm == 0 {
            if self.peep_rules.is_some() && dst != Reg::Rsp {
                let d = dst.enc();
                self.record_peep(PeepRuleRec {
                    rule_kind: 1,
                    subform: 0,
                    live_out_regs: 0xFFFF,
                    flags_live_out: 0,
                    before: vec![PeepX86InsnRec::simple(1, 64, d, 0, 0)],
                    after: Some(PeepX86InsnRec::simple(3, 32, d, d, 0)),
                    rule_isa_req: 0,
                });
            }
            // `xor dst32, dst32` (2-3 bytes, zero-idiom on Zen 5!)
            let mut b = Vec::with_capacity(3);
            Self::push_rex_if_needed(&mut b, false, dst.hi(), false, dst.hi(), false);
            b.push(0x31);
            b.push(0xC0 | (dst.low3() << 3) | dst.low3());
            self.emit(b);
        } else if imm <= u64::from(u32::MAX) {
            // `mov dst32, imm32` (5-6 bytes, zero-extends to 64!)
            let mut b = Vec::with_capacity(6);
            Self::push_rex_if_needed(&mut b, false, false, false, dst.hi(), false);
            b.push(0xB8 | dst.low3());
            b.extend_from_slice(&(imm as u32).to_le_bytes());
            self.emit(b);
        } else if let Some(s32) = fits_i32(imm) {
            // `mov r/m64, imm32` sign-extended (7 bytes, e.g. -1, -2, -44!)
            let mut b = Vec::with_capacity(7);
            b.push(Self::rex(true, false, false, dst.hi()));
            b.push(0xC7);
            b.push(0xC0 | dst.low3());
            b.extend_from_slice(&s32.to_le_bytes());
            self.emit(b);
        } else {
            // `movabs dst64, imm64` (10 bytes)
            let mut b = Vec::with_capacity(10);
            b.push(Self::rex(true, false, false, dst.hi()));
            b.push(0xB8 | dst.low3());
            b.extend_from_slice(&imm.to_le_bytes());
            self.emit(b);
        }
    }

    fn alu_r64_r64(&mut self, opcode: u8, dst: Reg, src: Reg) {
        let b = vec![
            Self::rex(true, src.hi(), false, dst.hi()),
            opcode,
            0xC0 | (src.low3() << 3) | dst.low3(),
        ];
        self.emit(b);
    }

    fn alu_r32_r32(&mut self, opcode: u8, dst: Reg, src: Reg) {
        let mut b = Vec::with_capacity(3);
        Self::push_rex_if_needed(&mut b, false, src.hi(), false, dst.hi(), false);
        b.push(opcode);
        b.push(0xC0 | (src.low3() << 3) | dst.low3());
        self.emit(b);
    }

    /// `op dst32, dword ptr [mem]` (opcode: 0x03 add, 0x2B sub, 0x23 and, 0x0B or, 0x33 xor)
    fn alu_r32_mem(&mut self, opcode: u8, dst: Reg, mem: MemAddr) {
        let (x, b_bit) = Self::mem_xb(mem);
        let mut buf = Vec::with_capacity(8);
        Self::push_rex_if_needed(&mut buf, false, dst.hi(), x, b_bit, false);
        buf.push(opcode);
        Self::encode_mem_tail(&mut buf, dst.low3(), mem);
        self.emit(buf);
    }

    /// `op dst64, imm32` (ext: 0=add, 1=or, 4=and, 5=sub, 6=xor, 7=cmp)
    fn alu_r64_imm(&mut self, ext: u8, dst: Reg, imm: i32) {
        let mut b = Vec::with_capacity(7);
        b.push(Self::rex(true, false, false, dst.hi()));
        if (-128..=127).contains(&imm) {
            b.push(0x83);
            b.push(0xC0 | ((ext & 7) << 3) | dst.low3());
            b.push(imm as i8 as u8);
        } else {
            b.push(0x81);
            b.push(0xC0 | ((ext & 7) << 3) | dst.low3());
            b.extend_from_slice(&imm.to_le_bytes());
        }
        self.emit(b);
    }

    fn add_r64_r64(&mut self, dst: Reg, src: Reg) {
        self.alu_r64_r64(0x01, dst, src);
    }
    fn sub_r64_r64(&mut self, dst: Reg, src: Reg) {
        self.alu_r64_r64(0x29, dst, src);
    }
    fn and_r64_r64(&mut self, dst: Reg, src: Reg) {
        self.alu_r64_r64(0x21, dst, src);
    }
    fn or_r64_r64(&mut self, dst: Reg, src: Reg) {
        self.alu_r64_r64(0x09, dst, src);
    }
    fn xor_r64_r64(&mut self, dst: Reg, src: Reg) {
        self.alu_r64_r64(0x31, dst, src);
    }
    fn cmp_r64_r64(&mut self, lhs: Reg, rhs: Reg) {
        self.alu_r64_r64(0x39, lhs, rhs);
    }
    fn cmp_r64_mem(&mut self, lhs: Reg, mem: MemAddr) {
        let (x, b_bit) = Self::mem_xb(mem);
        let mut buf = Vec::with_capacity(8);
        buf.push(Self::rex(true, lhs.hi(), x, b_bit));
        buf.push(0x3B);
        Self::encode_mem_tail(&mut buf, lhs.low3(), mem);
        self.emit(buf);
    }
    fn test_r64_r64(&mut self, lhs: Reg, rhs: Reg) {
        self.alu_r64_r64(0x85, lhs, rhs);
    }

    fn test_r32_imm32(&mut self, lhs: Reg, imm: u32) {
        let mut b = Vec::with_capacity(7);
        Self::push_rex_if_needed(&mut b, false, false, false, lhs.hi(), false);
        b.push(0xF7);
        b.push(0xC0 | lhs.low3());
        b.extend_from_slice(&imm.to_le_bytes());
        self.emit(b);
    }

    fn add_r64_imm(&mut self, dst: Reg, imm: i32) {
        if imm == 1 {
            self.inc_r64(dst);
        } else if imm == -1 {
            self.dec_r64(dst);
        } else if imm != 0 {
            self.alu_r64_imm(0, dst, imm);
        }
    }

    fn adc_r64_imm0(&mut self, dst: Reg) {
        // `adc dst64, 0` (`REX.W 83 /2 00`) — 4 bytes, 1 cycle latency, zero partial-reg merge!
        self.emit(vec![
            Self::rex(true, false, false, dst.hi()),
            0x83,
            0xD0 | dst.low3(),
            0x00,
        ]);
    }

    fn sub_r64_imm(&mut self, dst: Reg, imm: i32) {
        if imm == 1 {
            self.dec_r64(dst);
        } else if imm == -1 {
            self.inc_r64(dst);
        } else if imm != 0 {
            self.alu_r64_imm(5, dst, imm);
        }
    }

    fn inc_r64(&mut self, dst: Reg) {
        self.emit(vec![
            Self::rex(true, false, false, dst.hi()),
            0xFF,
            0xC0 | dst.low3(),
        ]);
    }

    fn dec_r64(&mut self, dst: Reg) {
        self.emit(vec![
            Self::rex(true, false, false, dst.hi()),
            0xFF,
            0xC8 | dst.low3(),
        ]);
    }

    fn not_r64(&mut self, dst: Reg) {
        self.emit(vec![
            Self::rex(true, false, false, dst.hi()),
            0xF7,
            0xD0 | dst.low3(),
        ]);
    }

    fn imul_r64_r64(&mut self, dst: Reg, src: Reg) {
        self.emit(vec![
            Self::rex(true, dst.hi(), false, src.hi()),
            0x0F,
            0xAF,
            0xC0 | (dst.low3() << 3) | src.low3(),
        ]);
    }

    fn imul_r64_r64_imm(&mut self, dst: Reg, src: Reg, imm: i32) {
        let mut b = Vec::with_capacity(8);
        b.push(Self::rex(true, dst.hi(), false, src.hi()));
        if (-128..=127).contains(&imm) {
            b.push(0x6B);
            b.push(0xC0 | (dst.low3() << 3) | src.low3());
            b.push(imm as i8 as u8);
        } else {
            b.push(0x69);
            b.push(0xC0 | (dst.low3() << 3) | src.low3());
            b.extend_from_slice(&imm.to_le_bytes());
        }
        self.emit(b);
    }

    fn shl_r64_imm(&mut self, dst: Reg, k: u8) {
        let k = k & 63;
        if k == 0 {
            return;
        }
        if k == 1 {
            self.emit(vec![
                Self::rex(true, false, false, dst.hi()),
                0xD1,
                0xE0 | dst.low3(),
            ]);
        } else {
            self.emit(vec![
                Self::rex(true, false, false, dst.hi()),
                0xC1,
                0xE0 | dst.low3(),
                k,
            ]);
        }
    }

    fn shr_r64_imm(&mut self, dst: Reg, k: u8) {
        let k = k & 63;
        if k == 0 {
            return;
        }
        if k == 1 {
            self.emit(vec![
                Self::rex(true, false, false, dst.hi()),
                0xD1,
                0xE8 | dst.low3(),
            ]);
        } else {
            self.emit(vec![
                Self::rex(true, false, false, dst.hi()),
                0xC1,
                0xE8 | dst.low3(),
                k,
            ]);
        }
    }

    fn lea_r64(&mut self, dst: Reg, mem: MemAddr) {
        if self.peep_rules.is_some() && dst != Reg::Rsp {
            let d = dst.enc();
            match mem {
                MemAddr::BaseDisp { base, disp } => {
                    let b = base.enc();
                    let imm = disp as i64 as u64;
                    self.record_peep(PeepRuleRec {
                        rule_kind: 2,
                        subform: 0,
                        live_out_regs: 0xFFFF,
                        flags_live_out: 0,
                        before: vec![
                            PeepX86InsnRec::simple(2, 64, d, b, 0),
                            PeepX86InsnRec::simple(4, 64, d, 0, imm),
                        ],
                        after: Some(PeepX86InsnRec {
                            opcode: 11,
                            width: 64,
                            dst: d,
                            src1: b,
                            src2: 255,
                            scale: 1,
                            pad: 0,
                            imm,
                        }),
                        rule_isa_req: 0,
                    });
                }
                MemAddr::BaseIdxDisp {
                    base,
                    idx,
                    scale: 1,
                    disp: 0,
                } if idx != Reg::Rsp => {
                    let b = base.enc();
                    let ix = idx.enc();
                    let (first, second) = if d == ix && b != ix { (ix, b) } else { (b, ix) };
                    self.record_peep(PeepRuleRec {
                        rule_kind: 2,
                        subform: 1,
                        live_out_regs: 0xFFFF,
                        flags_live_out: 0,
                        before: vec![
                            PeepX86InsnRec::simple(2, 64, d, first, 0),
                            PeepX86InsnRec::simple(5, 64, d, second, 0),
                        ],
                        after: Some(PeepX86InsnRec {
                            opcode: 11,
                            width: 64,
                            dst: d,
                            src1: b,
                            src2: ix,
                            scale: 1,
                            pad: 0,
                            imm: 0,
                        }),
                        rule_isa_req: 0,
                    });
                }
                MemAddr::BaseIdxDisp {
                    base,
                    idx,
                    scale,
                    disp: 0,
                } if matches!(scale, 2 | 4 | 8) && idx != Reg::Rsp && dst != base => {
                    let b = base.enc();
                    let ix = idx.enc();
                    let k = u64::from(scale.trailing_zeros());
                    self.record_peep(PeepRuleRec {
                        rule_kind: 2,
                        subform: 2,
                        live_out_regs: 0xFFFF,
                        flags_live_out: 0,
                        before: vec![
                            PeepX86InsnRec::simple(2, 64, d, ix, 0),
                            PeepX86InsnRec::simple(6, 64, d, 0, k),
                            PeepX86InsnRec::simple(5, 64, d, b, 0),
                        ],
                        after: Some(PeepX86InsnRec {
                            opcode: 11,
                            width: 64,
                            dst: d,
                            src1: b,
                            src2: ix,
                            scale,
                            pad: 0,
                            imm: 0,
                        }),
                        rule_isa_req: 0,
                    });
                }
                _ => {}
            }
        }
        let (x, b_bit) = Self::mem_xb(mem);
        let mut buf = Vec::with_capacity(8);
        buf.push(Self::rex(true, dst.hi(), x, b_bit));
        buf.push(0x8D);
        Self::encode_mem_tail(&mut buf, dst.low3(), mem);
        self.emit(buf);
    }

    /// 32-bit `lea dst32, [mem]` (computes low 32 bits of effective address, zero-extended to 64!).
    fn lea_r32(&mut self, dst: Reg, mem: MemAddr) {
        let (x, b_bit) = Self::mem_xb(mem);
        let mut buf = Vec::with_capacity(8);
        Self::push_rex_if_needed(&mut buf, false, dst.hi(), x, b_bit, false);
        buf.push(0x8D);
        Self::encode_mem_tail(&mut buf, dst.low3(), mem);
        self.emit(buf);
    }

    /// BMI1 `andn dst64, not_lhs64, rhs64` (`dst = (~not_lhs) & rhs`).
    /// Encoding: `VEX.LZ.0F38.W1 F2 /r` (reg = dst, vvvv = not_lhs, rm = rhs).
    fn andn_r64(&mut self, dst: Reg, not_lhs: Reg, rhs: Reg) {
        if self.peep_rules.is_some() && dst != Reg::Rsp {
            let d = dst.enc();
            let x = not_lhs.enc();
            let y = rhs.enc();
            if d == x {
                self.record_peep(PeepRuleRec {
                    rule_kind: 4,
                    subform: 0,
                    live_out_regs: 0xFFFF,
                    flags_live_out: 0,
                    before: vec![
                        PeepX86InsnRec::simple(9, 64, d, 0, 0),
                        PeepX86InsnRec::simple(10, 64, d, y, 0),
                    ],
                    after: Some(PeepX86InsnRec {
                        opcode: 14,
                        width: 64,
                        dst: d,
                        src1: x,
                        src2: y,
                        scale: 0,
                        pad: 0,
                        imm: 0,
                    }),
                    rule_isa_req: 1,
                });
            } else if d != y {
                self.record_peep(PeepRuleRec {
                    rule_kind: 4,
                    subform: 1,
                    live_out_regs: 0xFFFF,
                    flags_live_out: 0,
                    before: vec![
                        PeepX86InsnRec::simple(2, 64, d, x, 0),
                        PeepX86InsnRec::simple(9, 64, d, 0, 0),
                        PeepX86InsnRec::simple(10, 64, d, y, 0),
                    ],
                    after: Some(PeepX86InsnRec {
                        opcode: 14,
                        width: 64,
                        dst: d,
                        src1: x,
                        src2: y,
                        scale: 0,
                        pad: 0,
                        imm: 0,
                    }),
                    rule_isa_req: 1,
                });
            }
        }
        let r_inv = u8::from(!dst.hi()) << 7;
        let x_inv = 1u8 << 6;
        let b_inv = u8::from(!rhs.hi()) << 5;
        let byte1 = r_inv | x_inv | b_inv | 0b00010; // 0F38
        let vvvv_inv = ((!not_lhs.enc()) & 0x0F) << 3;
        let byte2 = 0x80 | vvvv_inv; // W=1, L=0, pp=00
        self.emit(vec![
            0xC4,
            byte1,
            byte2,
            0xF2,
            0xC0 | (dst.low3() << 3) | rhs.low3(),
        ]);
    }

    /// BMI2 `rorx dst32, src32, imm8` (`dst = rotr32(src, imm8)`, zero-extended to 64!).
    /// Encoding: `VEX.LZ.F2.0F3A.W0 F0 /r ib` (reg = dst, vvvv = 1111, rm = src).
    fn rorx_r32(&mut self, dst: Reg, src: Reg, imm: u8) {
        let k1 = u64::from(imm & 31);
        if self.peep_rules.is_some()
            && dst != Reg::Rsp
            && dst != SCRATCH
            && src != SCRATCH
            && (1..32).contains(&k1)
        {
            let d = dst.enc();
            let s = src.enc();
            let t = SCRATCH.enc();
            let k2 = 32 - k1;
            let live_out = !(1u16 << t);
            if d == s {
                self.record_peep(PeepRuleRec {
                    rule_kind: 3,
                    subform: 0,
                    live_out_regs: live_out,
                    flags_live_out: 0,
                    before: vec![
                        PeepX86InsnRec::simple(2, 32, t, s, 0),
                        PeepX86InsnRec::simple(7, 32, t, 0, k1),
                        PeepX86InsnRec::simple(6, 32, s, 0, k2),
                        PeepX86InsnRec::simple(8, 32, s, t, 0),
                    ],
                    after: Some(PeepX86InsnRec::simple(13, 32, d, s, k1)),
                    rule_isa_req: 2,
                });
            } else {
                self.record_peep(PeepRuleRec {
                    rule_kind: 3,
                    subform: 1,
                    live_out_regs: live_out,
                    flags_live_out: 0,
                    before: vec![
                        PeepX86InsnRec::simple(2, 32, d, s, 0),
                        PeepX86InsnRec::simple(7, 32, d, 0, k1),
                        PeepX86InsnRec::simple(2, 32, t, s, 0),
                        PeepX86InsnRec::simple(6, 32, t, 0, k2),
                        PeepX86InsnRec::simple(8, 32, d, t, 0),
                    ],
                    after: Some(PeepX86InsnRec::simple(13, 32, d, s, k1)),
                    rule_isa_req: 2,
                });
            }
        }
        let r_inv = u8::from(!dst.hi()) << 7;
        let x_inv = 1u8 << 6;
        let b_inv = u8::from(!src.hi()) << 5;
        let byte1 = r_inv | x_inv | b_inv | 0b00011; // 0F3A
        let byte2 = (0x0F << 3) | 0b11; // W=0, ~vvvv=1111, L=0, pp=11 (F2)
        self.emit(vec![
            0xC4,
            byte1,
            byte2,
            0xF0,
            0xC0 | (dst.low3() << 3) | src.low3(),
            imm & 31,
        ]);
    }

    /// BMI2 `rorx dst64, src64, imm8` (`dst = rotr64(src, imm8)`).
    /// Encoding: `VEX.LZ.F2.0F3A.W1 F0 /r ib`.
    fn rorx_r64(&mut self, dst: Reg, src: Reg, imm: u8) {
        let k1 = u64::from(imm & 63);
        if self.peep_rules.is_some()
            && dst != Reg::Rsp
            && dst != SCRATCH
            && src != SCRATCH
            && (1..64).contains(&k1)
        {
            let d = dst.enc();
            let s = src.enc();
            let t = SCRATCH.enc();
            let k2 = 64 - k1;
            let live_out = !(1u16 << t);
            if d == s {
                self.record_peep(PeepRuleRec {
                    rule_kind: 3,
                    subform: 0,
                    live_out_regs: live_out,
                    flags_live_out: 0,
                    before: vec![
                        PeepX86InsnRec::simple(2, 64, t, s, 0),
                        PeepX86InsnRec::simple(7, 64, t, 0, k1),
                        PeepX86InsnRec::simple(6, 64, s, 0, k2),
                        PeepX86InsnRec::simple(8, 64, s, t, 0),
                    ],
                    after: Some(PeepX86InsnRec::simple(13, 64, d, s, k1)),
                    rule_isa_req: 2,
                });
            } else {
                self.record_peep(PeepRuleRec {
                    rule_kind: 3,
                    subform: 1,
                    live_out_regs: live_out,
                    flags_live_out: 0,
                    before: vec![
                        PeepX86InsnRec::simple(2, 64, d, s, 0),
                        PeepX86InsnRec::simple(7, 64, d, 0, k1),
                        PeepX86InsnRec::simple(2, 64, t, s, 0),
                        PeepX86InsnRec::simple(6, 64, t, 0, k2),
                        PeepX86InsnRec::simple(8, 64, d, t, 0),
                    ],
                    after: Some(PeepX86InsnRec::simple(13, 64, d, s, k1)),
                    rule_isa_req: 2,
                });
            }
        }
        let r_inv = u8::from(!dst.hi()) << 7;
        let x_inv = 1u8 << 6;
        let b_inv = u8::from(!src.hi()) << 5;
        let byte1 = r_inv | x_inv | b_inv | 0b00011; // 0F3A
        let byte2 = 0x80 | (0x0F << 3) | 0b11; // W=1, ~vvvv=1111, L=0, pp=11 (F2)
        self.emit(vec![
            0xC4,
            byte1,
            byte2,
            0xF0,
            0xC0 | (dst.low3() << 3) | src.low3(),
            imm & 63,
        ]);
    }

    /// BMI2 `shlx dst64, src64, cnt64` (`VEX.LZ.66.0F38.W1 F7 /r`, reg=dst, vvvv=cnt, rm=src).
    fn shlx_r64(&mut self, dst: Reg, src: Reg, cnt: Reg) {
        let r_inv = u8::from(!dst.hi()) << 7;
        let x_inv = 1u8 << 6;
        let b_inv = u8::from(!src.hi()) << 5;
        let byte1 = r_inv | x_inv | b_inv | 0b00010; // 0F38
        let vvvv_inv = ((!cnt.enc()) & 0x0F) << 3;
        let byte2 = 0x80 | vvvv_inv | 0b01; // W=1, L=0, pp=01 (66)
        self.emit(vec![
            0xC4,
            byte1,
            byte2,
            0xF7,
            0xC0 | (dst.low3() << 3) | src.low3(),
        ]);
    }

    /// BMI2 `shrx dst64, src64, cnt64` (`VEX.LZ.F2.0F38.W1 F7 /r`, reg=dst, vvvv=cnt, rm=src).
    fn shrx_r64(&mut self, dst: Reg, src: Reg, cnt: Reg) {
        let r_inv = u8::from(!dst.hi()) << 7;
        let x_inv = 1u8 << 6;
        let b_inv = u8::from(!src.hi()) << 5;
        let byte1 = r_inv | x_inv | b_inv | 0b00010; // 0F38
        let vvvv_inv = ((!cnt.enc()) & 0x0F) << 3;
        let byte2 = 0x80 | vvvv_inv | 0b11; // W=1, L=0, pp=11 (F2)
        self.emit(vec![
            0xC4,
            byte1,
            byte2,
            0xF7,
            0xC0 | (dst.low3() << 3) | src.low3(),
        ]);
    }

    // ------------------------------------------------------------------------
    // AVX2 256-bit VEX + Helper Encodings (used by structural auto-vectorization)
    // ------------------------------------------------------------------------

    fn test_r32_r32(&mut self, lhs: Reg, rhs: Reg) {
        let mut b = Vec::with_capacity(3);
        Self::push_rex_if_needed(&mut b, false, rhs.hi(), false, lhs.hi(), false);
        b.push(0x85);
        b.push(0xC0 | (rhs.low3() << 3) | lhs.low3());
        self.emit(b);
    }

    fn bsf_r32_r32(&mut self, dst: Reg, src: Reg) {
        let mut b = Vec::with_capacity(4);
        Self::push_rex_if_needed(&mut b, false, dst.hi(), false, src.hi(), false);
        b.push(0x0F);
        b.push(0xBC);
        b.push(0xC0 | (dst.low3() << 3) | src.low3());
        self.emit(b);
    }

    fn and_r32_imm8(&mut self, dst: Reg, imm: i8) {
        let mut b = Vec::with_capacity(4);
        Self::push_rex_if_needed(&mut b, false, false, false, dst.hi(), false);
        b.push(0x83);
        b.push(0xE0 | dst.low3());
        b.push(imm as u8);
        self.emit(b);
    }

    /// `vzeroupper` (`C5 F8 77`) — zero upper 128 bits of all YMM registers cleanly.
    fn vzeroupper(&mut self) {
        self.emit(vec![0xC5, 0xF8, 0x77]);
    }

    /// `vmovq xmm, r64` (`VEX.128.66.0F.W1 6E /r`).
    fn vmovq_xmm_r64(&mut self, xmm: u8, gpr: Reg) {
        let r_inv = u8::from(xmm < 8) << 7;
        let x_inv = 1u8 << 6;
        let b_inv = u8::from(!gpr.hi()) << 5;
        let byte1 = r_inv | x_inv | b_inv | 0b00001; // 0F
        let byte2 = 0x80 | (0x0F << 3) | 0b01; // W=1, ~vvvv=1111, L=0, pp=66
        self.emit(vec![
            0xC4,
            byte1,
            byte2,
            0x6E,
            0xC0 | ((xmm & 7) << 3) | gpr.low3(),
        ]);
    }

    /// `vmovq r64, xmm` (`VEX.128.66.0F.W1 7E /r`).
    fn vmovq_r64_xmm(&mut self, gpr: Reg, xmm: u8) {
        let r_inv = u8::from(xmm < 8) << 7;
        let x_inv = 1u8 << 6;
        let b_inv = u8::from(!gpr.hi()) << 5;
        let byte1 = r_inv | x_inv | b_inv | 0b00001; // 0F
        let byte2 = 0x80 | (0x0F << 3) | 0b01; // W=1, ~vvvv=1111, L=0, pp=66
        self.emit(vec![
            0xC4,
            byte1,
            byte2,
            0x7E,
            0xC0 | ((xmm & 7) << 3) | gpr.low3(),
        ]);
    }

    /// `vmovq xmm, m64` (`VEX.128.F3.0F.WIG 7E /r`).
    fn vmovq_xmm_mem(&mut self, xmm: u8, mem: MemAddr) {
        let (x, b_bit) = Self::mem_xb(mem);
        let r_inv = u8::from(xmm < 8) << 7;
        let x_inv = u8::from(!x) << 6;
        let b_inv = u8::from(!b_bit) << 5;
        let byte1 = r_inv | x_inv | b_inv | 0b00001; // 0F
        let byte2 = (0x0F << 3) | 0b10; // W=0, ~vvvv=1111, L=0, pp=F3
        let mut buf = Vec::with_capacity(10);
        buf.push(0xC4);
        buf.push(byte1);
        buf.push(byte2);
        buf.push(0x7E);
        Self::encode_mem_tail(&mut buf, xmm & 7, mem);
        self.emit(buf);
    }

    /// `vpbroadcastb ymm_dst, xmm_src` (`VEX.256.66.0F38.W0 78 /r`).
    fn vpbroadcastb_ymm_xmm(&mut self, dst: u8, src: u8) {
        let r_inv = u8::from(dst < 8) << 7;
        let x_inv = 1u8 << 6;
        let b_inv = u8::from(src < 8) << 5;
        let byte1 = r_inv | x_inv | b_inv | 0b00010; // 0F38
        let byte2 = (0x0F << 3) | (1 << 2) | 0b01; // W=0, ~vvvv=1111, L=1, pp=66
        self.emit(vec![
            0xC4,
            byte1,
            byte2,
            0x78,
            0xC0 | ((dst & 7) << 3) | (src & 7),
        ]);
    }

    /// `vmovdqu ymm_dst, m256` (`VEX.256.F3.0F.WIG 6F /r`).
    fn vmovdqu_ymm_mem(&mut self, dst: u8, mem: MemAddr) {
        let (x, b_bit) = Self::mem_xb(mem);
        let r_inv = u8::from(dst < 8) << 7;
        let x_inv = u8::from(!x) << 6;
        let b_inv = u8::from(!b_bit) << 5;
        let byte1 = r_inv | x_inv | b_inv | 0b00001; // 0F
        let byte2 = (0x0F << 3) | (1 << 2) | 0b10; // W=0, ~vvvv=1111, L=1, pp=F3
        let mut buf = Vec::with_capacity(10);
        buf.push(0xC4);
        buf.push(byte1);
        buf.push(byte2);
        buf.push(0x6F);
        Self::encode_mem_tail(&mut buf, dst & 7, mem);
        self.emit(buf);
    }

    /// Generic 3-operand VEX `.66.0F.WIG` ALU (`vpcmpeqb`/`vpand`/`vpor`/`vpxor`/`vpsadbw`/`vpaddq`/`vpaddd`).
    fn vex_66_0f_rrr(&mut self, opcode: u8, l256: bool, dst: u8, src1: u8, src2: u8) {
        let r_inv = u8::from(dst < 8) << 7;
        let x_inv = 1u8 << 6;
        let b_inv = u8::from(src2 < 8) << 5;
        let byte1 = r_inv | x_inv | b_inv | 0b00001; // 0F
        let vvvv_inv = ((!src1) & 0x0F) << 3;
        let byte2 = vvvv_inv | (u8::from(l256) << 2) | 0b01; // W=0, pp=66
        self.emit(vec![
            0xC4,
            byte1,
            byte2,
            opcode,
            0xC0 | ((dst & 7) << 3) | (src2 & 7),
        ]);
    }

    fn vpcmpeqb_ymm(&mut self, dst: u8, src1: u8, src2: u8) {
        self.vex_66_0f_rrr(0x74, true, dst, src1, src2);
    }

    fn vpand_ymm(&mut self, dst: u8, src1: u8, src2: u8) {
        self.vex_66_0f_rrr(0xDB, true, dst, src1, src2);
    }

    fn vpor_ymm(&mut self, dst: u8, src1: u8, src2: u8) {
        self.vex_66_0f_rrr(0xEB, true, dst, src1, src2);
    }

    fn vpxor_ymm(&mut self, dst: u8, src1: u8, src2: u8) {
        self.vex_66_0f_rrr(0xEF, true, dst, src1, src2);
    }

    fn vpsadbw_ymm(&mut self, dst: u8, src1: u8, src2: u8) {
        self.vex_66_0f_rrr(0xF6, true, dst, src1, src2);
    }

    fn vpaddq_ymm(&mut self, dst: u8, src1: u8, src2: u8) {
        self.vex_66_0f_rrr(0xD4, true, dst, src1, src2);
    }

    fn vpaddq_xmm(&mut self, dst: u8, src1: u8, src2: u8) {
        self.vex_66_0f_rrr(0xD4, false, dst, src1, src2);
    }

    fn vpaddd_ymm(&mut self, dst: u8, src1: u8, src2: u8) {
        self.vex_66_0f_rrr(0xFE, true, dst, src1, src2);
    }

    fn vpaddd_xmm(&mut self, dst: u8, src1: u8, src2: u8) {
        self.vex_66_0f_rrr(0xFE, false, dst, src1, src2);
    }

    /// `vpmovmskb r32_dst, ymm_src` (`VEX.256.66.0F.WIG D7 /r`).
    fn vpmovmskb_r32_ymm(&mut self, dst: Reg, src: u8) {
        let r_inv = u8::from(!dst.hi()) << 7;
        let x_inv = 1u8 << 6;
        let b_inv = u8::from(src < 8) << 5;
        let byte1 = r_inv | x_inv | b_inv | 0b00001; // 0F
        let byte2 = (0x0F << 3) | (1 << 2) | 0b01; // W=0, ~vvvv=1111, L=1, pp=66
        self.emit(vec![
            0xC4,
            byte1,
            byte2,
            0xD7,
            0xC0 | (dst.low3() << 3) | (src & 7),
        ]);
    }

    /// `vextracti128 xmm_dst, ymm_src, imm8` (`VEX.256.66.0F3A.W0 39 /r ib`).
    fn vextracti128(&mut self, dst: u8, src: u8, imm: u8) {
        let r_inv = u8::from(src < 8) << 7;
        let x_inv = 1u8 << 6;
        let b_inv = u8::from(dst < 8) << 5;
        let byte1 = r_inv | x_inv | b_inv | 0b00011; // 0F3A
        let byte2 = (0x0F << 3) | (1 << 2) | 0b01; // W=0, ~vvvv=1111, L=1, pp=66
        self.emit(vec![
            0xC4,
            byte1,
            byte2,
            0x39,
            0xC0 | ((src & 7) << 3) | (dst & 7),
            imm,
        ]);
    }

    /// `vpsrldq xmm_dst, xmm_src, imm8` (`VEX.128.66.0F.WIG 73 /3 ib`).
    fn vpsrldq_xmm(&mut self, dst: u8, src: u8, imm: u8) {
        let r_inv = 1u8 << 7;
        let x_inv = 1u8 << 6;
        let b_inv = u8::from(src < 8) << 5;
        let byte1 = r_inv | x_inv | b_inv | 0b00001; // 0F
        let vvvv_inv = ((!dst) & 0x0F) << 3;
        let byte2 = vvvv_inv | 0b01; // W=0, L=0, pp=66
        self.emit(vec![
            0xC4,
            byte1,
            byte2,
            0x73,
            0xC0 | (3 << 3) | (src & 7),
            imm,
        ]);
    }

    /// `setcc dst8` followed by `movzx dst32, dst8` (zero-extends to 64 bits).
    fn setcc_zext(&mut self, cc: Jcc, dst: Reg) {
        // setcc r/m8 (force REX for rsp/rbp/rsi/rdi so low byte is accessed)
        let force_rex = dst.enc() >= 4;
        let mut b = Vec::with_capacity(8);
        Self::push_rex_if_needed(&mut b, false, false, false, dst.hi(), force_rex);
        b.push(0x0F);
        b.push(0x90 | (cc as u8));
        b.push(0xC0 | dst.low3());
        // movzx dst32, dst8
        Self::push_rex_if_needed(&mut b, false, dst.hi(), false, dst.hi(), force_rex);
        b.push(0x0F);
        b.push(0xB6);
        b.push(0xC0 | (dst.low3() << 3) | dst.low3());
        self.emit(b);
    }

    fn load_mem(&mut self, width: LoadWidth, dst: Reg, mem: MemAddr) {
        let (x, b_bit) = Self::mem_xb(mem);
        let mut buf = Vec::with_capacity(10);
        match width {
            LoadWidth::U8 => {
                // movzx dst32, byte ptr [mem]
                Self::push_rex_if_needed(&mut buf, false, dst.hi(), x, b_bit, false);
                buf.push(0x0F);
                buf.push(0xB6);
                Self::encode_mem_tail(&mut buf, dst.low3(), mem);
            }
            LoadWidth::U16 => {
                // movzx dst32, word ptr [mem]
                Self::push_rex_if_needed(&mut buf, false, dst.hi(), x, b_bit, false);
                buf.push(0x0F);
                buf.push(0xB7);
                Self::encode_mem_tail(&mut buf, dst.low3(), mem);
            }
            LoadWidth::U32 => {
                // mov dst32, dword ptr [mem] (zero-extends to 64)
                Self::push_rex_if_needed(&mut buf, false, dst.hi(), x, b_bit, false);
                buf.push(0x8B);
                Self::encode_mem_tail(&mut buf, dst.low3(), mem);
            }
            LoadWidth::U64 => {
                // mov dst64, qword ptr [mem]
                buf.push(Self::rex(true, dst.hi(), x, b_bit));
                buf.push(0x8B);
                Self::encode_mem_tail(&mut buf, dst.low3(), mem);
            }
        }
        self.emit(buf);
    }

    fn store_mem(&mut self, width: StoreWidth, mem: MemAddr, val: Reg) {
        let (x, b_bit) = Self::mem_xb(mem);
        let mut buf = Vec::with_capacity(10);
        match width {
            StoreWidth::U8 => {
                let force_rex = val.enc() >= 4;
                Self::push_rex_if_needed(&mut buf, false, val.hi(), x, b_bit, force_rex);
                buf.push(0x88);
                Self::encode_mem_tail(&mut buf, val.low3(), mem);
            }
            StoreWidth::U16 => {
                buf.push(0x66);
                Self::push_rex_if_needed(&mut buf, false, val.hi(), x, b_bit, false);
                buf.push(0x89);
                Self::encode_mem_tail(&mut buf, val.low3(), mem);
            }
            StoreWidth::U32 => {
                Self::push_rex_if_needed(&mut buf, false, val.hi(), x, b_bit, false);
                buf.push(0x89);
                Self::encode_mem_tail(&mut buf, val.low3(), mem);
            }
            StoreWidth::U64 => {
                buf.push(Self::rex(true, val.hi(), x, b_bit));
                buf.push(0x89);
                Self::encode_mem_tail(&mut buf, val.low3(), mem);
            }
        }
        self.emit(buf);
    }

    fn bswap_for_width(&mut self, reg: Reg, byte_len: usize) {
        match byte_len {
            2 => {
                // rol r16, 8 (`66 [REX.B] C1 C0+r 08`)
                let mut b = Vec::with_capacity(5);
                b.push(0x66);
                Self::push_rex_if_needed(&mut b, false, false, false, reg.hi(), false);
                b.push(0xC1);
                b.push(0xC0 | reg.low3());
                b.push(8);
                self.emit(b);
            }
            4 => {
                // bswap r32 (`[REX.B] 0F C8+r`)
                let mut b = Vec::with_capacity(3);
                Self::push_rex_if_needed(&mut b, false, false, false, reg.hi(), false);
                b.push(0x0F);
                b.push(0xC8 | reg.low3());
                self.emit(b);
            }
            8 => {
                // bswap r64 (`REX.W [B] 0F C8+r`)
                self.emit(vec![
                    Self::rex(true, false, false, reg.hi()),
                    0x0F,
                    0xC8 | reg.low3(),
                ]);
            }
            _ => {}
        }
    }

    fn load_stack(&mut self, dst: Reg, off: u32) {
        self.load_mem(
            LoadWidth::U64,
            dst,
            MemAddr::BaseDisp {
                base: Reg::Rsp,
                disp: off as i32,
            },
        );
    }

    fn store_stack(&mut self, off: u32, src: Reg) {
        self.store_mem(
            StoreWidth::U64,
            MemAddr::BaseDisp {
                base: Reg::Rsp,
                disp: off as i32,
            },
            src,
        );
    }

    /// 2-pass iterative branch relaxation (`rel8` whenever distance fits in `i8`, else `rel32`).
    fn finalize(self) -> Result<Vec<u8>, CallError> {
        let mut is_short = vec![true; self.items.len()];
        let mut label_off = vec![0usize; self.next_label];

        for _ in 0..32 {
            let mut pc = 0usize;
            for (idx, item) in self.items.iter().enumerate() {
                match item {
                    AsmItem::Bytes(b) => pc = pc.saturating_add(b.len()),
                    AsmItem::Label(l) => label_off[*l] = pc,
                    AsmItem::Jmp(_) => pc = pc.saturating_add(if is_short[idx] { 2 } else { 5 }),
                    AsmItem::Jcc(_, _) => {
                        pc = pc.saturating_add(if is_short[idx] { 2 } else { 6 })
                    }
                    AsmItem::Align16 => {
                        let pad = (16 - (pc & 15)) & 15;
                        pc = pc.saturating_add(pad);
                    }
                }
            }

            let mut changed = false;
            pc = 0;
            for (idx, item) in self.items.iter().enumerate() {
                match item {
                    AsmItem::Bytes(b) => pc = pc.saturating_add(b.len()),
                    AsmItem::Label(_) => {}
                    AsmItem::Align16 => {
                        let pad = (16 - (pc & 15)) & 15;
                        pc = pc.saturating_add(pad);
                    }
                    AsmItem::Jmp(target) => {
                        let len = if is_short[idx] { 2 } else { 5 };
                        pc = pc.saturating_add(len);
                        let delta = label_off[*target] as isize - pc as isize;
                        if is_short[idx] && !(-128..=127).contains(&delta) {
                            is_short[idx] = false;
                            changed = true;
                        }
                    }
                    AsmItem::Jcc(_, target) => {
                        let len = if is_short[idx] { 2 } else { 6 };
                        pc = pc.saturating_add(len);
                        let delta = label_off[*target] as isize - pc as isize;
                        if is_short[idx] && !(-128..=127).contains(&delta) {
                            is_short[idx] = false;
                            changed = true;
                        }
                    }
                }
            }
            if !changed {
                break;
            }
        }

        let mut code = Vec::new();
        for (idx, item) in self.items.iter().enumerate() {
            match item {
                AsmItem::Bytes(b) => code.extend_from_slice(b),
                AsmItem::Label(_) => {}
                AsmItem::Align16 => {
                    let mut pad = (16 - (code.len() & 15)) & 15;
                    while pad > 0 {
                        // Canonical multi-byte NOPs (AMD/Intel recommended)
                        let nop: &[u8] = match pad {
                            1 => &[0x90],
                            2 => &[0x66, 0x90],
                            3 => &[0x0F, 0x1F, 0x00],
                            4 => &[0x0F, 0x1F, 0x40, 0x00],
                            5 => &[0x0F, 0x1F, 0x44, 0x00, 0x00],
                            6 => &[0x66, 0x0F, 0x1F, 0x44, 0x00, 0x00],
                            7 => &[0x0F, 0x1F, 0x80, 0x00, 0x00, 0x00, 0x00],
                            8 => &[0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00],
                            _ => &[0x66, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00],
                        };
                        code.extend_from_slice(nop);
                        pad -= nop.len();
                    }
                }
                AsmItem::Jmp(target) => {
                    if is_short[idx] {
                        let next_pc = code.len().saturating_add(2);
                        let delta = label_off[*target] as isize - next_pc as isize;
                        code.push(0xEB);
                        code.push(delta as i8 as u8);
                    } else {
                        let next_pc = code.len().saturating_add(5);
                        let delta = label_off[*target] as isize - next_pc as isize;
                        let rel32 = i32::try_from(delta).map_err(|_| {
                            CallError::new("E_FAST_BRANCH_RANGE", "jmp target exceeds i32 range")
                        })?;
                        code.push(0xE9);
                        code.extend_from_slice(&rel32.to_le_bytes());
                    }
                }
                AsmItem::Jcc(cc, target) => {
                    if is_short[idx] {
                        let next_pc = code.len().saturating_add(2);
                        let delta = label_off[*target] as isize - next_pc as isize;
                        code.push(0x70 | (*cc as u8));
                        code.push(delta as i8 as u8);
                    } else {
                        let next_pc = code.len().saturating_add(6);
                        let delta = label_off[*target] as isize - next_pc as isize;
                        let rel32 = i32::try_from(delta).map_err(|_| {
                            CallError::new("E_FAST_BRANCH_RANGE", "jcc target exceeds i32 range")
                        })?;
                        code.push(0x0F);
                        code.push(0x80 | (*cc as u8));
                        code.extend_from_slice(&rel32.to_le_bytes());
                    }
                }
            }
        }
        Ok(code)
    }
}

// ============================================================================
// Stage 5: Code Generator with Block-Local Belady Register Cache & Outlining
// ============================================================================

/// Emit parallel register-to-register moves `dst <- src` using `SCRATCH` (`r11`) to break cycles.
fn emit_parallel_reg_moves(asm: &mut X64Asm, moves: &[(Reg, Reg)]) {
    let mut pending: Vec<(Reg, Reg)> = moves.iter().copied().filter(|(d, s)| d != s).collect();
    while !pending.is_empty() {
        // Find a move `(d, s)` whose `d` is NOT read as a `src` by any other pending move
        if let Some(pos) = pending
            .iter()
            .position(|&(d, _)| !pending.iter().any(|&(_, s2)| s2 == d))
        {
            let (d, s) = pending.remove(pos);
            asm.mov_r64_r64(d, s);
        } else {
            // Cycle! Break it via SCRATCH (`r11`)
            let (d, s) = pending[0];
            asm.mov_r64_r64(SCRATCH, d);
            for item in &mut pending {
                if item.1 == d {
                    item.1 = SCRATCH;
                }
            }
            let _ = s;
        }
    }
}

/// Block-local Belady register state used inside straight-line sequences when spilled slots exist!
struct BeladyCache {
    /// Current register holding `slot`, if any.
    slot_reg: BTreeMap<usize, Reg>,
    /// Current slot occupying `reg`, if any.
    reg_slot: [Option<usize>; 16],
    /// Whether `slot`'s value in its current register is newer than its stack/spill slot.
    dirty: BTreeSet<usize>,
}

impl BeladyCache {
    fn from_live_in(live_in: &BTreeSet<usize>, plan: &RegAllocPlan) -> Self {
        let mut slot_reg = BTreeMap::new();
        let mut reg_slot = [None; 16];
        let mut dirty = BTreeSet::new();
        for &s in live_in {
            if let Some(&Home::Reg(r)) = plan.homes.get(&s) {
                slot_reg.insert(s, r);
                reg_slot[r.enc() as usize] = Some(s);
                // `Home::Reg` slots do not have their current value in `belady_spill_slots` yet!
                dirty.insert(s);
            }
        }
        Self {
            slot_reg,
            reg_slot,
            dirty,
        }
    }

    fn stack_off_of(&self, slot: usize, plan: &RegAllocPlan) -> Result<u32, CallError> {
        match plan.homes.get(&slot).copied() {
            Some(Home::Stack(off)) => Ok(off),
            Some(Home::Reg(_)) => plan.belady_spill_slots.get(&slot).copied().ok_or_else(|| {
                CallError::new(
                    "E_FAST_MISSING_BELADY_SPILL_SLOT",
                    format!(
                        "Belady cache eviction/reload for register-homed slot {slot} has no reserved spill offset (refusing to alias [rsp+0])"
                    ),
                )
            }),
            None => Err(CallError::new(
                "E_FAST_MISSING_BELADY_SPILL_SLOT",
                format!(
                    "Belady cache accessed unallocated slot {slot} with no home (refusing to alias [rsp+0])"
                ),
            )),
        }
    }

    /// Evict the slot in the active register pool (not in `pinned`) whose next use is furthest away!
    fn pick_victim(
        &self,
        pinned: &[Reg],
        next_use: &BTreeMap<usize, usize>,
        live_after: &BTreeSet<usize>,
        pool: &[Reg],
    ) -> Reg {
        // 1. Free register first
        for &r in pool {
            if !pinned.contains(&r) && self.reg_slot[r.enc() as usize].is_none() {
                return r;
            }
        }
        // 2. Register holding a slot that is NO LONGER LIVE!
        for &r in pool {
            if pinned.contains(&r) {
                continue;
            }
            if let Some(s) = self.reg_slot[r.enc() as usize] {
                if !live_after.contains(&s) && !next_use.contains_key(&s) {
                    return r;
                }
            }
        }
        // 3. Furthest next use (Belady's optimal MIN!)
        let mut best_r = pool[0];
        let mut best_dist = 0usize;
        let mut found = false;
        for &r in pool {
            if pinned.contains(&r) {
                continue;
            }
            let s = match self.reg_slot[r.enc() as usize] {
                Some(s) => s,
                None => return r,
            };
            let dist = next_use.get(&s).copied().unwrap_or(usize::MAX);
            if !found || dist > best_dist {
                best_dist = dist;
                best_r = r;
                found = true;
            }
        }
        best_r
    }

    fn evict_reg(
        &mut self,
        r: Reg,
        plan: &RegAllocPlan,
        asm: &mut X64Asm,
        stats: &mut FastCodegenStats,
        live_now: &BTreeSet<usize>,
    ) -> Result<(), CallError> {
        if let Some(old_s) = self.reg_slot[r.enc() as usize].take() {
            self.slot_reg.remove(&old_s);
            if self.dirty.remove(&old_s) && live_now.contains(&old_s) {
                let off = self.stack_off_of(old_s, plan)?;
                asm.store_stack(off, r);
                stats.belady_evictions = stats.belady_evictions.saturating_add(1);
            }
        }
        Ok(())
    }

    fn ensure_read(
        &mut self,
        slot: usize,
        pinned: &[Reg],
        next_use: &BTreeMap<usize, usize>,
        live_now: &BTreeSet<usize>,
        plan: &RegAllocPlan,
        asm: &mut X64Asm,
        stats: &mut FastCodegenStats,
    ) -> Result<Reg, CallError> {
        if let Some(&r) = self.slot_reg.get(&slot) {
            if matches!(plan.homes.get(&slot), Some(Home::Stack(_))) {
                stats.belady_cache_hits = stats.belady_cache_hits.saturating_add(1);
            }
            return Ok(r);
        }
        let r = self.pick_victim(pinned, next_use, live_now, plan.alloc_pool());
        self.evict_reg(r, plan, asm, stats, live_now)?;
        let off = self.stack_off_of(slot, plan)?;
        asm.load_stack(r, off);
        self.slot_reg.insert(slot, r);
        self.reg_slot[r.enc() as usize] = Some(slot);
        self.dirty.remove(&slot);
        Ok(r)
    }

    fn alloc_write(
        &mut self,
        dst: usize,
        prefer: Option<Reg>,
        pinned: &[Reg],
        next_use: &BTreeMap<usize, usize>,
        live_after: &BTreeSet<usize>,
        plan: &RegAllocPlan,
        asm: &mut X64Asm,
        stats: &mut FastCodegenStats,
    ) -> Result<Reg, CallError> {
        // If `dst` already has a reg and it's not pinned, reuse it!
        if let Some(&r) = self.slot_reg.get(&dst) {
            if !pinned.contains(&r) {
                self.dirty.insert(dst);
                return Ok(r);
            }
        }
        // If `prefer` is free or holds a dead value (and not pinned), grab it!
        if let Some(pr) = prefer {
            if !pinned.contains(&pr) {
                let usable = match self.reg_slot[pr.enc() as usize] {
                    None => true,
                    Some(s) => s == dst || !live_after.contains(&s),
                };
                if usable {
                    if let Some(old_r) = self.slot_reg.remove(&dst) {
                        self.reg_slot[old_r.enc() as usize] = None;
                    }
                    if let Some(old_s) = self.reg_slot[pr.enc() as usize].take() {
                        self.slot_reg.remove(&old_s);
                        self.dirty.remove(&old_s);
                    }
                    self.slot_reg.insert(dst, pr);
                    self.reg_slot[pr.enc() as usize] = Some(dst);
                    self.dirty.insert(dst);
                    return Ok(pr);
                }
            }
        }
        // Otherwise pick a victim (preferring dst's canonical home reg if free/dead)
        if let Some(old_r) = self.slot_reg.remove(&dst) {
            self.reg_slot[old_r.enc() as usize] = None;
        }
        let r = self.pick_victim(pinned, next_use, live_after, plan.alloc_pool());
        self.evict_reg(r, plan, asm, stats, live_after)?;
        self.slot_reg.insert(dst, r);
        self.reg_slot[r.enc() as usize] = Some(dst);
        self.dirty.insert(dst);
        Ok(r)
    }

    /// Synchronize all `live_out` slots back to their canonical `Home::Reg` / `Home::Stack`!
    fn sync_to_homes(
        &mut self,
        live_out: &BTreeSet<usize>,
        plan: &RegAllocPlan,
        asm: &mut X64Asm,
    ) -> Result<(), CallError> {
        // 1. Flush any dirty `Home::Stack` slots that are live_out
        for &s in live_out {
            if let Some(&Home::Stack(off)) = plan.homes.get(&s) {
                if let Some(&r) = self.slot_reg.get(&s) {
                    if self.dirty.contains(&s) {
                        asm.store_stack(off, r);
                    }
                }
            }
        }
        // 2. Parallel-move live_out `Home::Reg` slots currently in registers to their target regs
        let mut reg_moves = Vec::new();
        let mut reloads = Vec::new();
        for &s in live_out {
            if let Some(&Home::Reg(target_r)) = plan.homes.get(&s) {
                if let Some(&cur_r) = self.slot_reg.get(&s) {
                    if cur_r != target_r {
                        reg_moves.push((target_r, cur_r));
                    }
                } else {
                    let off = self.stack_off_of(s, plan)?;
                    reloads.push((target_r, off));
                }
            }
        }
        emit_parallel_reg_moves(asm, &reg_moves);
        for (target_r, off) in reloads {
            asm.load_stack(target_r, off);
        }
        Ok(())
    }
}

#[derive(Clone)]
struct ColdBlock {
    entry_label: usize,
    resume_label: usize,
    body: Vec<FastStmt>,
    live_out: BTreeSet<usize>,
    break_label: Option<usize>,
    break_live: Option<BTreeSet<usize>>,
    homes_snapshot: BTreeMap<usize, Home>,
}

struct Codegen<'a> {
    plan: &'a mut RegAllocPlan,
    asm: X64Asm,
    stats: &'a mut FastCodegenStats,
    cold_blocks: Vec<ColdBlock>,
}

impl<'a> Codegen<'a> {
    fn emit_cond_jump(
        &mut self,
        cond: CondExpr,
        jump_if_true: bool,
        target: usize,
        cache: Option<&mut BeladyCache>,
        next_use: &BTreeMap<usize, usize>,
        live_now: &BTreeSet<usize>,
    ) -> Result<(), CallError> {
        let get_r = |slot: usize,
                     pinned: &[Reg],
                     cache: &mut Option<&mut BeladyCache>,
                     asm: &mut X64Asm,
                     stats: &mut FastCodegenStats|
         -> Result<Reg, CallError> {
            if let Some(c) = cache.as_deref_mut() {
                c.ensure_read(slot, pinned, next_use, live_now, self.plan, asm, stats)
            } else {
                Ok(match self.plan.homes.get(&slot).copied() {
                    Some(Home::Reg(r)) => r,
                    Some(Home::Stack(off)) => {
                        asm.load_stack(SCRATCH, off);
                        SCRATCH
                    }
                    None => SCRATCH,
                })
            }
        };
        let mut cache_opt = cache;
        match cond {
            CondExpr::NonZero(s) => {
                let r = get_r(s, &[], &mut cache_opt, &mut self.asm, self.stats)?;
                self.asm.test_r64_r64(r, r);
                self.asm.jcc(if jump_if_true { Jcc::Ne } else { Jcc::E }, target);
            }
            CondExpr::SignNonNeg(s) => {
                let r = get_r(s, &[], &mut cache_opt, &mut self.asm, self.stats)?;
                self.asm.test_r64_r64(r, r);
                self.asm.jcc(if jump_if_true { Jcc::Ns } else { Jcc::S }, target);
            }
            CondExpr::SignNeg(s) => {
                let r = get_r(s, &[], &mut cache_opt, &mut self.asm, self.stats)?;
                self.asm.test_r64_r64(r, r);
                self.asm.jcc(if jump_if_true { Jcc::S } else { Jcc::Ns }, target);
            }
            CondExpr::TestImm { lhs, imm, nonzero } => {
                let r = get_r(lhs, &[], &mut cache_opt, &mut self.asm, self.stats)?;
                self.asm.test_r32_imm32(r, imm);
                let want_nz = if jump_if_true { nonzero } else { !nonzero };
                self.asm.jcc(if want_nz { Jcc::Ne } else { Jcc::E }, target);
            }
            CondExpr::CmpImm { op, lhs, imm } => {
                let r = get_r(lhs, &[], &mut cache_opt, &mut self.asm, self.stats)?;
                if imm == 0 && matches!(op, CmpOp::Eq | CmpOp::Ne) {
                    self.asm.test_r64_r64(r, r);
                } else {
                    self.asm.alu_r64_imm(7, r, imm);
                }
                let cc = if jump_if_true {
                    op.jcc_code()
                } else {
                    op.invert().jcc_code()
                };
                self.asm.jcc(cc, target);
            }
            CondExpr::CmpReg { op, lhs, rhs } => {
                let cc = if jump_if_true {
                    op.jcc_code()
                } else {
                    op.invert().jcc_code()
                };
                let rl = get_r(lhs, &[], &mut cache_opt, &mut self.asm, self.stats)?;
                if cache_opt.is_some() {
                    let rr = get_r(rhs, &[rl], &mut cache_opt, &mut self.asm, self.stats)?;
                    self.asm.cmp_r64_r64(rl, rr);
                } else {
                    match self.plan.homes.get(&rhs).copied() {
                        Some(Home::Reg(rr)) => self.asm.cmp_r64_r64(rl, rr),
                        Some(Home::Stack(off)) => self.asm.cmp_r64_mem(
                            rl,
                            MemAddr::BaseDisp {
                                base: Reg::Rsp,
                                disp: off as i32,
                            },
                        ),
                        None => self.asm.cmp_r64_r64(rl, SCRATCH),
                    }
                }
                self.asm.jcc(cc, target);
            }
        }
        Ok(())
    }

    fn emit_block(
        &mut self,
        stmts: &[FastStmt],
        live_out: &BTreeSet<usize>,
        break_label: Option<usize>,
        break_live: Option<&BTreeSet<usize>>,
        loop_depth: usize,
    ) -> Result<(), CallError> {
        let live_after = compute_live_after_vec(stmts, live_out, break_live);
        let use_belady = self.plan.frame_bytes > 0;

        // Partition `stmts` into maximal straight-line runs vs control-flow statements!
        let mut i = 0usize;
        while i < stmts.len() {
            if matches!(
                stmts[i],
                FastStmt::IfNz { .. } | FastStmt::ForLoop { .. } | FastStmt::BreakIf { .. }
            ) {
                let la = &live_after[i];
                let empty_nu = BTreeMap::new();
                match &stmts[i] {
                    FastStmt::BreakIf { cond } => {
                        if let Some(blab) = break_label {
                            self.emit_cond_jump(*cond, true, blab, None, &empty_nu, la)?;
                        }
                    }
                    FastStmt::IfNz {
                        cond,
                        then_body,
                        else_body,
                    } => {
                        // General Cold-Branch Outlining heuristic:
                        // Inside a loop, an `IfNz` with empty `else_body` and a `then_body`
                        // containing a nested loop is a rare/cold path -> outline after loop!
                        if loop_depth > 0 && else_body.is_empty() && has_any_loop(then_body) {
                            let cold_entry = self.asm.new_label();
                            let resume = self.asm.new_label();
                            self.emit_cond_jump(*cond, true, cold_entry, None, &empty_nu, la)?;
                            self.asm.bind(resume);
                            self.cold_blocks.push(ColdBlock {
                                entry_label: cold_entry,
                                resume_label: resume,
                                body: then_body.clone(),
                                live_out: la.clone(),
                                break_label,
                                break_live: break_live.cloned(),
                                homes_snapshot: self.plan.homes.clone(),
                            });
                            self.stats.cold_branches_outlined =
                                self.stats.cold_branches_outlined.saturating_add(1);
                        } else if else_body.is_empty() {
                            let skip = self.asm.new_label();
                            self.emit_cond_jump(*cond, false, skip, None, &empty_nu, la)?;
                            self.emit_block(then_body, la, break_label, break_live, loop_depth)?;
                            self.asm.bind(skip);
                        } else if then_body.is_empty() {
                            let skip = self.asm.new_label();
                            self.emit_cond_jump(*cond, true, skip, None, &empty_nu, la)?;
                            self.emit_block(else_body, la, break_label, break_live, loop_depth)?;
                            self.asm.bind(skip);
                        } else {
                            let else_l = self.asm.new_label();
                            let end_l = self.asm.new_label();
                            self.emit_cond_jump(*cond, false, else_l, None, &empty_nu, la)?;
                            self.emit_block(then_body, la, break_label, break_live, loop_depth)?;
                            self.asm.jmp(end_l);
                            self.asm.bind(else_l);
                            self.emit_block(else_body, la, break_label, break_live, loop_depth)?;
                            self.asm.bind(end_l);
                        }
                    }
                    FastStmt::ForLoop {
                        count_slot,
                        iter_slot,
                        countdown_slot,
                        autovec,
                        body,
                    } => {
                        let head_l = self.asm.new_label();
                        let exit_l = self.asm.new_label();
                        let cold_start = self.cold_blocks.len();

                        // Compute backedge live set for loop body
                        let mut av_uses = Vec::new();
                        if let Some(plan) = autovec {
                            collect_autovec_uses(plan, &mut av_uses);
                        }
                        let mut head_live = la.clone();
                        for &u in &av_uses {
                            head_live.insert(u);
                        }
                        for _ in 0..32 {
                            let mut back = head_live.clone();
                            if let Some(cs) = countdown_slot {
                                back.insert(*cs);
                            } else {
                                back.insert(*iter_slot);
                                back.insert(*count_slot);
                            }
                            let bin = compute_live_in(body, &back, Some(la));
                            let mut next = la.clone();
                            for &u in &av_uses {
                                next.insert(u);
                            }
                            next.extend(bin);
                            if next == head_live {
                                break;
                            }
                            head_live = next;
                        }
                        let mut loop_back_live = head_live;
                        if let Some(cs) = countdown_slot {
                            loop_back_live.insert(*cs);
                        } else {
                            loop_back_live.insert(*iter_slot);
                            loop_back_live.insert(*count_slot);
                        }

                        // General Loop Spill Promotion: if this ForLoop touches any
                        // `Home::Stack` slots and free GPRs exist in the active pool unused anywhere
                        // inside the loop (including nested blocks), hoist those stack slots into
                        // free GPRs across the entire loop!
                        let mut promoted: Vec<(usize, u32, Reg, bool)> = Vec::new();
                        if self.plan.frame_bytes > 0 {
                            let mut used_in_loop = BTreeSet::new();
                            collect_all_uses_recursive(body, &mut used_in_loop);
                            for &u in &av_uses {
                                used_in_loop.insert(u);
                            }
                            let mut mods_in_loop = BTreeSet::new();
                            collect_modified_slots(body, &mut mods_in_loop);
                            used_in_loop.insert(*count_slot);
                            if let Some(cs) = *countdown_slot {
                                used_in_loop.insert(cs);
                                mods_in_loop.insert(cs);
                            } else {
                                used_in_loop.insert(*iter_slot);
                                mods_in_loop.insert(*iter_slot);
                            }
                            let mut busy_regs = [false; 16];
                            for &s in loop_back_live
                                .iter()
                                .chain(la.iter())
                                .chain(used_in_loop.iter())
                                .chain(mods_in_loop.iter())
                            {
                                if let Some(Home::Reg(r)) = self.plan.homes.get(&s).copied() {
                                    busy_regs[r.enc() as usize] = true;
                                }
                            }
                            let free_regs: Vec<Reg> = self
                                .plan
                                .alloc_pool()
                                .iter()
                                .copied()
                                .filter(|r| !busy_regs[r.enc() as usize])
                                .collect();
                            if !free_regs.is_empty() {
                                // Rank spilled slots used/modified in this loop by frequency
                                let mut freq: BTreeMap<usize, usize> = BTreeMap::new();
                                for &s in used_in_loop.iter().chain(mods_in_loop.iter()) {
                                    if matches!(self.plan.homes.get(&s), Some(Home::Stack(_))) {
                                        *freq.entry(s).or_insert(0) += 1;
                                    }
                                }
                                let mut cands: Vec<(usize, usize)> = freq.into_iter().collect();
                                cands.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
                                for ((slot, _), reg) in cands.into_iter().zip(free_regs.into_iter())
                                {
                                    if let Some(Home::Stack(off)) =
                                        self.plan.homes.get(&slot).copied()
                                    {
                                        let need_load = loop_back_live.contains(&slot)
                                            || slot == *count_slot
                                            || la.contains(&slot);
                                        let need_store =
                                            mods_in_loop.contains(&slot) && la.contains(&slot);
                                        if need_load {
                                            self.asm.load_stack(reg, off);
                                        }
                                        // Record the slot's true stack offset so any Belady eviction
                                        // inside this loop (or an outlined cold block from it) spills
                                        // back to `off` instead of failing or aliasing `[rsp+0]`.
                                        self.plan.belady_spill_slots.entry(slot).or_insert(off);
                                        self.plan.homes.insert(slot, Home::Reg(reg));
                                        promoted.push((slot, off, reg, need_store));
                                    }
                                }
                            }
                        }

                        if let Some(cs) = *countdown_slot {
                            // Countdown loop: `cs = count; test cs, cs; jz exit; head: body; dec cs; jnz head; exit:`
                            let c_reg = self.load_home_to_reg(*count_slot, SCRATCH);
                            match self.plan.homes.get(&cs).copied() {
                                Some(Home::Reg(r)) => {
                                    self.asm.mov_r64_r64(r, c_reg);
                                    self.asm.test_r64_r64(r, r);
                                    self.asm.jcc(Jcc::E, exit_l);
                                }
                                Some(Home::Stack(off)) => {
                                    self.asm.store_stack(off, c_reg);
                                    self.asm.test_r64_r64(c_reg, c_reg);
                                    self.asm.jcc(Jcc::E, exit_l);
                                }
                                None => {
                                    self.asm.test_r64_r64(c_reg, c_reg);
                                    self.asm.jcc(Jcc::E, exit_l);
                                }
                            }
                            if let Some(plan @ AutoVecPlan::ByteSum { .. }) = autovec {
                                self.emit_autovec_byte_sum(
                                    *count_slot,
                                    *iter_slot,
                                    Some(cs),
                                    plan,
                                    head_l,
                                    exit_l,
                                );
                            }
                            self.asm.align16();
                            self.asm.bind(head_l);
                            if let Some(plan @ AutoVecPlan::ByteScan { .. }) = autovec {
                                self.emit_autovec_byte_scan(
                                    *count_slot,
                                    *iter_slot,
                                    Some(cs),
                                    plan,
                                    la,
                                    exit_l,
                                )?;
                            }
                            self.emit_block(
                                body,
                                &loop_back_live,
                                Some(exit_l),
                                Some(la),
                                loop_depth.saturating_add(1),
                            )?;
                            match self.plan.homes.get(&cs).copied() {
                                Some(Home::Reg(r)) => {
                                    self.asm.dec_r64(r);
                                    self.asm.jcc(Jcc::Ne, head_l);
                                }
                                Some(Home::Stack(off)) => {
                                    self.asm.load_stack(SCRATCH, off);
                                    self.asm.dec_r64(SCRATCH);
                                    self.asm.store_stack(off, SCRATCH);
                                    self.asm.jcc(Jcc::Ne, head_l);
                                }
                                None => {}
                            }
                            self.asm.bind(exit_l);
                        } else {
                            // Standard bottom-tested induction loop:
                            // `iter = 0; test count, count; jz exit; head: body; inc iter; cmp iter, count; jne head; exit:`
                            match self.plan.homes.get(iter_slot).copied() {
                                Some(Home::Reg(r)) => self.asm.mov_r64_imm64(r, 0),
                                Some(Home::Stack(off)) => {
                                    self.asm.mov_r64_imm64(SCRATCH, 0);
                                    self.asm.store_stack(off, SCRATCH);
                                }
                                None => {}
                            }
                            let cnt_r = self.load_home_to_reg(*count_slot, SCRATCH);
                            self.asm.test_r64_r64(cnt_r, cnt_r);
                            self.asm.jcc(Jcc::E, exit_l);
                            if let Some(plan @ AutoVecPlan::ByteSum { .. }) = autovec {
                                self.emit_autovec_byte_sum(
                                    *count_slot,
                                    *iter_slot,
                                    None,
                                    plan,
                                    head_l,
                                    exit_l,
                                );
                            }
                            self.asm.align16();
                            self.asm.bind(head_l);
                            if let Some(plan @ AutoVecPlan::ByteScan { .. }) = autovec {
                                self.emit_autovec_byte_scan(
                                    *count_slot,
                                    *iter_slot,
                                    None,
                                    plan,
                                    la,
                                    exit_l,
                                )?;
                            }
                            self.emit_block(
                                body,
                                &loop_back_live,
                                Some(exit_l),
                                Some(la),
                                loop_depth.saturating_add(1),
                            )?;
                            match (
                                self.plan.homes.get(iter_slot).copied(),
                                self.plan.homes.get(count_slot).copied(),
                            ) {
                                (Some(Home::Reg(ir)), Some(Home::Reg(cr))) => {
                                    self.asm.inc_r64(ir);
                                    self.asm.cmp_r64_r64(ir, cr);
                                    self.asm.jcc(Jcc::Ne, head_l);
                                }
                                (Some(Home::Reg(ir)), Some(Home::Stack(coff))) => {
                                    self.asm.inc_r64(ir);
                                    self.asm.load_stack(SCRATCH, coff);
                                    self.asm.cmp_r64_r64(ir, SCRATCH);
                                    self.asm.jcc(Jcc::Ne, head_l);
                                }
                                (Some(Home::Stack(ioff)), Some(Home::Reg(cr))) => {
                                    self.asm.load_stack(SCRATCH, ioff);
                                    self.asm.inc_r64(SCRATCH);
                                    self.asm.store_stack(ioff, SCRATCH);
                                    self.asm.cmp_r64_r64(SCRATCH, cr);
                                    self.asm.jcc(Jcc::Ne, head_l);
                                }
                                (Some(Home::Stack(ioff)), Some(Home::Stack(coff))) => {
                                    self.asm.load_stack(SCRATCH, ioff);
                                    self.asm.inc_r64(SCRATCH);
                                    self.asm.store_stack(ioff, SCRATCH);
                                    self.asm.cmp_r64_mem(
                                        SCRATCH,
                                        MemAddr::BaseDisp {
                                            base: Reg::Rsp,
                                            disp: coff as i32,
                                        },
                                    );
                                    self.asm.jcc(Jcc::Ne, head_l);
                                }
                                _ => {}
                            }
                            self.asm.bind(exit_l);
                        }

                        // Restore promoted stack slots cleanly after loop exit!
                        for (slot, off, reg, need_store) in promoted {
                            self.plan.homes.insert(slot, Home::Stack(off));
                            if need_store {
                                self.asm.store_stack(off, reg);
                            }
                        }

                        // Emit any cold blocks outlined from inside this loop right after `exit_l`
                        // (jumping over them if we're not at function end — wait: emit at function end instead so ZERO jump-over is needed!)
                        let _ = cold_start;
                    }
                    _ => {}
                }
                i += 1;
            } else {
                // Maximal straight-line run `[i..end)`!
                let start = i;
                while i < stmts.len()
                    && !matches!(
                        stmts[i],
                        FastStmt::IfNz { .. } | FastStmt::ForLoop { .. } | FastStmt::BreakIf { .. }
                    )
                {
                    i += 1;
                }
                let run = &stmts[start..i];
                let run_la = &live_after[start..i];
                let run_out = &live_after[i - 1];
                let run_in = compute_live_in(run, run_out, break_live);
                let run_has_spill = use_belady && run_touches_stack(run, &self.plan.homes);
                if run_has_spill {
                    self.emit_straight_line_belady(run, run_la, &run_in, run_out)?;
                } else {
                    self.emit_straight_line_direct(run, run_la);
                }
            }
        }
        Ok(())
    }

    fn load_home_to_reg(&mut self, slot: usize, fallback: Reg) -> Reg {
        match self.plan.homes.get(&slot).copied() {
            Some(Home::Reg(r)) => r,
            Some(Home::Stack(off)) => {
                self.asm.load_stack(fallback, off);
                fallback
            }
            None => fallback,
        }
    }

    fn load_home_to_xmm(&mut self, xmm: u8, slot: usize) {
        match self.plan.homes.get(&slot).copied() {
            Some(Home::Reg(r)) => self.asm.vmovq_xmm_r64(xmm, r),
            Some(Home::Stack(off)) => self.asm.vmovq_xmm_mem(
                xmm,
                MemAddr::BaseDisp {
                    base: Reg::Rsp,
                    disp: off as i32,
                },
            ),
            None => {
                self.asm.mov_r64_imm64(SCRATCH, 0);
                self.asm.vmovq_xmm_r64(xmm, SCRATCH);
            }
        }
    }

    fn pick_borrowed_caller_regs(&self, exclude_slots: &[usize], count: usize) -> Vec<Reg> {
        const CALLER_POOL: [Reg; 8] = [
            Reg::Rax,
            Reg::Rcx,
            Reg::Rdx,
            Reg::Rsi,
            Reg::Rdi,
            Reg::R8,
            Reg::R9,
            Reg::R10,
        ];
        let mut excl = [false; 16];
        for &s in exclude_slots {
            if let Some(Home::Reg(r)) = self.plan.homes.get(&s).copied() {
                excl[r.enc() as usize] = true;
            }
        }
        CALLER_POOL
            .iter()
            .copied()
            .filter(|r| !excl[r.enc() as usize])
            .take(count)
            .collect()
    }

    fn emit_autovec_byte_scan(
        &mut self,
        count_slot: usize,
        iter_slot: usize,
        countdown_slot: Option<usize>,
        plan: &AutoVecPlan,
        la: &BTreeSet<usize>,
        exit_l: usize,
    ) -> Result<(), CallError> {
        let AutoVecPlan::ByteScan {
            cursor_slot,
            stride,
            pre_breaks,
            bounds_guard,
            streams,
        } = plan
        else {
            return Ok(());
        };
        let Some(g) = bounds_guard.as_ref() else {
            // Fail closed: never emit speculative 32B/64B vector loads without a bounds guard.
            return Ok(());
        };
        let mut max_disp: u64 = 0;
        for st in streams {
            let Ok(d) = u64::try_from(st.disp) else {
                return Ok(());
            };
            max_disp = max_disp.max(d);
        }
        let Some(guard_tail_imm) = g.add_imm.checked_add(max_disp) else {
            return Ok(());
        };
        let cursor_slot = *cursor_slot;
        let stride = *stride;
        let scalar_l = self.asm.new_label();
        let empty_nu = BTreeMap::new();
        for &cond in pre_breaks {
            self.emit_cond_jump(cond, true, scalar_l, None, &empty_nu, la)?;
        }

        let iters_per_32: i32 = if stride == 8 { 4 } else { 32 };
        let shift_per_32: u8 = if stride == 8 { 2 } else { 5 };
        // Quick GPR-only short-trip exit before touching any YMM register!
        if let Some(cs) = countdown_slot {
            let cr = self.load_home_to_reg(cs, SCRATCH);
            self.asm.alu_r64_imm(7, cr, iters_per_32);
            self.asm.jcc(Jcc::B, scalar_l);
        } else if let (Some(Home::Reg(cr)), Some(Home::Reg(ir))) = (
            self.plan.homes.get(&count_slot).copied(),
            self.plan.homes.get(&iter_slot).copied(),
        ) {
            self.asm.mov_r64_r64(SCRATCH, cr);
            self.asm.sub_r64_r64(SCRATCH, ir);
            self.asm.alu_r64_imm(7, SCRATCH, iters_per_32);
            self.asm.jcc(Jcc::B, scalar_l);
        }

        let two_streams = streams.len() == 2;
        let cursor_home = self.plan.homes.get(&cursor_slot).copied();
        let cursor_is_reg = matches!(cursor_home, Some(Home::Reg(_)));
        let mut excl = vec![cursor_slot];
        if let Some(cs) = countdown_slot {
            excl.push(cs);
        } else {
            excl.push(iter_slot);
        }
        let need_borrowed = 3usize + usize::from(two_streams) + usize::from(!cursor_is_reg);
        let borrowed = self.pick_borrowed_caller_regs(&excl, need_borrowed);
        if borrowed.len() < need_borrowed {
            self.asm.bind(scalar_l);
            return Ok(());
        }
        let r_chunks = borrowed[0];
        let r_p_start = borrowed[1];
        let r_b1 = borrowed[2];
        let mut next_b = 3usize;
        let r_b2 = if two_streams {
            let r = borrowed[next_b];
            next_b += 1;
            Some(r)
        } else {
            None
        };
        let r_p = match cursor_home {
            Some(Home::Reg(r)) => r,
            _ => borrowed[next_b],
        };

        // Read Phase: stash all read-only inputs into xmm0..xmm10 BEFORE saving/overwriting borrowed GPRs!
        match streams[0].target {
            AutoVecTarget::SlotByte(s) => self.load_home_to_xmm(0, s),
            AutoVecTarget::ConstByte(b) => {
                self.asm.mov_r64_imm64(SCRATCH, u64::from(b));
                self.asm.vmovq_xmm_r64(0, SCRATCH);
            }
        }
        self.asm.vpbroadcastb_ymm_xmm(0, 0);
        if two_streams {
            match streams[1].target {
                AutoVecTarget::SlotByte(s) => self.load_home_to_xmm(1, s),
                AutoVecTarget::ConstByte(b) => {
                    self.asm.mov_r64_imm64(SCRATCH, u64::from(b));
                    self.asm.vmovq_xmm_r64(1, SCRATCH);
                }
            }
            self.asm.vpbroadcastb_ymm_xmm(1, 1);
        }
        self.load_home_to_xmm(6, streams[0].base);
        if two_streams {
            self.load_home_to_xmm(7, streams[1].base);
        }
        self.load_home_to_xmm(8, g.len_slot);
        if let Some(add_s) = g.add_slot {
            self.load_home_to_xmm(9, add_s);
        }
        if let Some(cs) = countdown_slot {
            self.load_home_to_xmm(10, cs);
        } else {
            self.load_home_to_xmm(10, count_slot);
        }

        // Save Phase: save borrowed GPRs into xmm11..xmm15
        for (i, &reg) in borrowed.iter().enumerate() {
            self.asm.vmovq_xmm_r64(11 + i as u8, reg);
        }

        let avx_restore = self.asm.new_label();
        let avx_loop64 = self.asm.new_label();
        let avx_tail32 = self.asm.new_label();
        let avx_hit64 = self.asm.new_label();
        let avx_hit32 = self.asm.new_label();
        let avx_update = self.asm.new_label();

        if let Some(Home::Stack(off)) = cursor_home {
            self.asm.load_stack(r_p, off);
        }
        self.asm.mov_r64_r64(r_p_start, r_p);

        // Compute `k_iter` into `r_chunks`
        self.asm.vmovq_r64_xmm(r_chunks, 10);
        if countdown_slot.is_none() {
            if iter_slot == cursor_slot {
                self.asm.sub_r64_r64(r_chunks, r_p);
            } else {
                let ir = self.load_home_to_reg(iter_slot, SCRATCH);
                self.asm.sub_r64_r64(r_chunks, ir);
            }
        }
        self.asm.shr_r64_imm(r_chunks, shift_per_32);

        // Apply bounds guard, subtracting both `guard_add` and `max_disp` so every 32B/64B
        // vector load `[base + p + disp .. base + p + disp + 32)` stays strictly `< len`!
        self.asm.vmovq_r64_xmm(SCRATCH, 8); // len
        if g.add_slot.is_some() {
            self.asm.vmovq_r64_xmm(r_b1, 9);
            if guard_tail_imm != 0 {
                if let Ok(imm32) = i32::try_from(guard_tail_imm) {
                    self.asm.add_r64_imm(r_b1, imm32);
                    self.asm.jcc(Jcc::B, avx_restore);
                } else {
                    self.asm.mov_r64_imm64(SCRATCH, guard_tail_imm);
                    self.asm.add_r64_r64(r_b1, SCRATCH);
                    self.asm.jcc(Jcc::B, avx_restore);
                    self.asm.vmovq_r64_xmm(SCRATCH, 8); // reload len
                }
            }
        } else {
            self.asm.mov_r64_imm64(r_b1, guard_tail_imm);
        }
        self.asm.cmp_r64_r64(SCRATCH, r_b1);
        self.asm.jcc(Jcc::B, avx_restore);
        self.asm.sub_r64_r64(SCRATCH, r_b1); // limit = len - (guard_add + max_disp)
        self.asm.cmp_r64_r64(SCRATCH, r_p);
        self.asm.jcc(Jcc::B, avx_restore);
        self.asm.sub_r64_r64(SCRATCH, r_p); // avail = limit - p
        self.asm.shr_r64_imm(SCRATCH, 5); // k_guard = avail / 32
        let keep_iter = self.asm.new_label();
        self.asm.cmp_r64_r64(r_chunks, SCRATCH);
        self.asm.jcc(Jcc::Be, keep_iter);
        self.asm.mov_r64_r64(r_chunks, SCRATCH);
        self.asm.bind(keep_iter);

        self.asm.test_r64_r64(r_chunks, r_chunks);
        self.asm.jcc(Jcc::E, avx_restore);

        // Load stream base pointers
        self.asm.vmovq_r64_xmm(r_b1, 6);
        if let Some(rb2) = r_b2 {
            self.asm.vmovq_r64_xmm(rb2, 7);
        }
        let d0 = streams[0].disp;
        let d1 = if two_streams { streams[1].disp } else { 0 };

        // 64-byte unrolled AVX2 scan loop
        self.asm.alu_r64_imm(7, r_chunks, 2);
        self.asm.jcc(Jcc::B, avx_tail32);
        self.asm.align16();
        self.asm.bind(avx_loop64);
        self.asm.vmovdqu_ymm_mem(
            2,
            MemAddr::BaseIdxDisp {
                base: r_b1,
                idx: r_p,
                scale: 1,
                disp: d0,
            },
        );
        self.asm.vmovdqu_ymm_mem(
            3,
            MemAddr::BaseIdxDisp {
                base: r_b1,
                idx: r_p,
                scale: 1,
                disp: d0 + 32,
            },
        );
        self.asm.vpcmpeqb_ymm(2, 2, 0);
        self.asm.vpcmpeqb_ymm(3, 3, 0);
        if let Some(rb2) = r_b2 {
            self.asm.vmovdqu_ymm_mem(
                4,
                MemAddr::BaseIdxDisp {
                    base: rb2,
                    idx: r_p,
                    scale: 1,
                    disp: d1,
                },
            );
            self.asm.vmovdqu_ymm_mem(
                5,
                MemAddr::BaseIdxDisp {
                    base: rb2,
                    idx: r_p,
                    scale: 1,
                    disp: d1 + 32,
                },
            );
            self.asm.vpcmpeqb_ymm(4, 4, 1);
            self.asm.vpcmpeqb_ymm(5, 5, 1);
            self.asm.vpand_ymm(2, 2, 4);
            self.asm.vpand_ymm(3, 3, 5);
        }
        self.asm.vpor_ymm(4, 2, 3);
        self.asm.vpmovmskb_r32_ymm(SCRATCH, 4);
        self.asm.test_r32_r32(SCRATCH, SCRATCH);
        self.asm.jcc(Jcc::Ne, avx_hit64);
        self.asm.add_r64_imm(r_p, 64);
        self.asm.sub_r64_imm(r_chunks, 2);
        self.asm.alu_r64_imm(7, r_chunks, 2);
        self.asm.jcc(Jcc::Ae, avx_loop64);

        // Single 32-byte chunk
        self.asm.bind(avx_tail32);
        self.asm.test_r64_r64(r_chunks, r_chunks);
        self.asm.jcc(Jcc::E, avx_update);
        self.asm.vmovdqu_ymm_mem(
            2,
            MemAddr::BaseIdxDisp {
                base: r_b1,
                idx: r_p,
                scale: 1,
                disp: d0,
            },
        );
        self.asm.vpcmpeqb_ymm(2, 2, 0);
        if let Some(rb2) = r_b2 {
            self.asm.vmovdqu_ymm_mem(
                4,
                MemAddr::BaseIdxDisp {
                    base: rb2,
                    idx: r_p,
                    scale: 1,
                    disp: d1,
                },
            );
            self.asm.vpcmpeqb_ymm(4, 4, 1);
            self.asm.vpand_ymm(2, 2, 4);
        }
        self.asm.vpmovmskb_r32_ymm(SCRATCH, 2);
        self.asm.test_r32_r32(SCRATCH, SCRATCH);
        self.asm.jcc(Jcc::Ne, avx_hit32);
        self.asm.add_r64_imm(r_p, 32);
        self.asm.jmp(avx_update);

        // Exact hit landing via `bsf` (zero wasted scalar iterations!)
        self.asm.bind(avx_hit64);
        self.asm.vpmovmskb_r32_ymm(SCRATCH, 2);
        self.asm.test_r32_r32(SCRATCH, SCRATCH);
        self.asm.jcc(Jcc::Ne, avx_hit32);
        self.asm.add_r64_imm(r_p, 32);
        self.asm.vpmovmskb_r32_ymm(SCRATCH, 3);

        self.asm.bind(avx_hit32);
        self.asm.bsf_r32_r32(SCRATCH, SCRATCH);
        if stride == 8 {
            self.asm.and_r32_imm8(SCRATCH, -8);
        }
        self.asm.add_r64_r64(r_p, SCRATCH);

        // Update cursor & loop counter
        self.asm.bind(avx_update);
        self.asm.mov_r64_r64(SCRATCH, r_p);
        self.asm.sub_r64_r64(SCRATCH, r_p_start);
        if stride == 8 {
            self.asm.shr_r64_imm(SCRATCH, 3);
        }
        if let Some(Home::Stack(off)) = cursor_home {
            self.asm.store_stack(off, r_p);
        }
        if let Some(cs) = countdown_slot {
            match self.plan.homes.get(&cs).copied() {
                Some(Home::Reg(cr)) => self.asm.sub_r64_r64(cr, SCRATCH),
                Some(Home::Stack(off)) => {
                    self.asm.load_stack(r_chunks, off);
                    self.asm.sub_r64_r64(r_chunks, SCRATCH);
                    self.asm.store_stack(off, r_chunks);
                }
                None => {}
            }
        } else if iter_slot != cursor_slot {
            match self.plan.homes.get(&iter_slot).copied() {
                Some(Home::Reg(ir)) => self.asm.add_r64_r64(ir, SCRATCH),
                Some(Home::Stack(off)) => {
                    self.asm.load_stack(r_chunks, off);
                    self.asm.add_r64_r64(r_chunks, SCRATCH);
                    self.asm.store_stack(off, r_chunks);
                }
                None => {}
            }
        }

        // Restore borrowed GPRs + `vzeroupper`
        self.asm.bind(avx_restore);
        for (i, &reg) in borrowed.iter().enumerate() {
            self.asm.vmovq_r64_xmm(reg, 11 + i as u8);
        }
        self.asm.vzeroupper();

        // If AVX2 skipped all remaining iterations, jump directly to `exit_l`!
        if let Some(cs) = countdown_slot {
            let cr = self.load_home_to_reg(cs, SCRATCH);
            self.asm.test_r64_r64(cr, cr);
            self.asm.jcc(Jcc::E, exit_l);
        } else {
            match (
                self.plan.homes.get(&iter_slot).copied(),
                self.plan.homes.get(&count_slot).copied(),
            ) {
                (Some(Home::Reg(ir)), Some(Home::Reg(cr))) => {
                    self.asm.cmp_r64_r64(ir, cr);
                    self.asm.jcc(Jcc::Ae, exit_l);
                }
                (Some(Home::Reg(ir)), Some(Home::Stack(coff))) => {
                    self.asm.load_stack(SCRATCH, coff);
                    self.asm.cmp_r64_r64(ir, SCRATCH);
                    self.asm.jcc(Jcc::Ae, exit_l);
                }
                (Some(Home::Stack(ioff)), Some(Home::Reg(cr))) => {
                    self.asm.load_stack(SCRATCH, ioff);
                    self.asm.cmp_r64_r64(SCRATCH, cr);
                    self.asm.jcc(Jcc::Ae, exit_l);
                }
                (Some(Home::Stack(ioff)), Some(Home::Stack(coff))) => {
                    self.asm.load_stack(SCRATCH, ioff);
                    self.asm.cmp_r64_mem(
                        SCRATCH,
                        MemAddr::BaseDisp {
                            base: Reg::Rsp,
                            disp: coff as i32,
                        },
                    );
                    self.asm.jcc(Jcc::Ae, exit_l);
                }
                _ => {}
            }
        }

        self.asm.bind(scalar_l);
        Ok(())
    }

    fn emit_autovec_byte_sum(
        &mut self,
        count_slot: usize,
        iter_slot: usize,
        countdown_slot: Option<usize>,
        plan: &AutoVecPlan,
        head_l: usize,
        exit_l: usize,
    ) {
        let AutoVecPlan::ByteSum {
            cursor_slot,
            base,
            disp,
            acc_slot,
            is_u32,
            weight_imm,
            shift_imm,
        } = *plan
        else {
            return;
        };
        // Short-trip fast bypass before touching any YMM register!
        let cnt_slot = countdown_slot.unwrap_or(count_slot);
        let cr = self.load_home_to_reg(cnt_slot, SCRATCH);
        self.asm.alu_r64_imm(7, cr, 32);
        self.asm.jcc(Jcc::B, head_l);

        let cursor_home = self.plan.homes.get(&cursor_slot).copied();
        let acc_home = self.plan.homes.get(&acc_slot).copied();
        let cursor_is_reg = matches!(cursor_home, Some(Home::Reg(_)));
        let mut excl = vec![cursor_slot, acc_slot];
        if let Some(cs) = countdown_slot {
            excl.push(cs);
        } else {
            excl.push(iter_slot);
        }
        let need_borrowed = 2usize + usize::from(!cursor_is_reg);
        let borrowed = self.pick_borrowed_caller_regs(&excl, need_borrowed);
        if borrowed.len() < need_borrowed {
            return;
        }
        let r_base = borrowed[0];
        let r_chunks = borrowed[1];
        let r_p = match cursor_home {
            Some(Home::Reg(r)) => r,
            _ => borrowed[2],
        };

        // Read Phase
        self.load_home_to_xmm(6, base);
        self.load_home_to_xmm(7, cnt_slot);

        // Save Phase
        for (i, &reg) in borrowed.iter().enumerate() {
            self.asm.vmovq_xmm_r64(12 + i as u8, reg);
        }

        if let Some(Home::Stack(off)) = cursor_home {
            self.asm.load_stack(r_p, off);
        }
        self.asm.vmovq_r64_xmm(r_base, 6);
        self.asm.vmovq_r64_xmm(r_chunks, 7);
        self.asm.shr_r64_imm(r_chunks, 5); // >= 1
        self.asm.vmovq_xmm_r64(8, r_chunks); // save chunk count for counter update

        self.asm.vpxor_ymm(0, 0, 0);
        self.asm.vpxor_ymm(1, 1, 1);
        self.asm.vpxor_ymm(2, 2, 2);

        let sum64 = self.asm.new_label();
        let sum32 = self.asm.new_label();
        let sum_reduce = self.asm.new_label();

        self.asm.alu_r64_imm(7, r_chunks, 2);
        self.asm.jcc(Jcc::B, sum32);
        self.asm.align16();
        self.asm.bind(sum64);
        self.asm.vmovdqu_ymm_mem(
            3,
            MemAddr::BaseIdxDisp {
                base: r_base,
                idx: r_p,
                scale: 1,
                disp,
            },
        );
        self.asm.vmovdqu_ymm_mem(
            4,
            MemAddr::BaseIdxDisp {
                base: r_base,
                idx: r_p,
                scale: 1,
                disp: disp + 32,
            },
        );
        self.asm.vpsadbw_ymm(3, 3, 0);
        self.asm.vpsadbw_ymm(4, 4, 0);
        if is_u32 {
            self.asm.vpaddd_ymm(1, 1, 3);
            self.asm.vpaddd_ymm(2, 2, 4);
        } else {
            self.asm.vpaddq_ymm(1, 1, 3);
            self.asm.vpaddq_ymm(2, 2, 4);
        }
        self.asm.add_r64_imm(r_p, 64);
        self.asm.sub_r64_imm(r_chunks, 2);
        self.asm.alu_r64_imm(7, r_chunks, 2);
        self.asm.jcc(Jcc::Ae, sum64);

        if is_u32 {
            self.asm.vpaddd_ymm(1, 1, 2);
        } else {
            self.asm.vpaddq_ymm(1, 1, 2);
        }

        self.asm.bind(sum32);
        self.asm.test_r64_r64(r_chunks, r_chunks);
        self.asm.jcc(Jcc::E, sum_reduce);
        self.asm.vmovdqu_ymm_mem(
            3,
            MemAddr::BaseIdxDisp {
                base: r_base,
                idx: r_p,
                scale: 1,
                disp,
            },
        );
        self.asm.vpsadbw_ymm(3, 3, 0);
        if is_u32 {
            self.asm.vpaddd_ymm(1, 1, 3);
        } else {
            self.asm.vpaddq_ymm(1, 1, 3);
        }
        self.asm.add_r64_imm(r_p, 32);

        // Horizontal reduction -> SCRATCH
        self.asm.bind(sum_reduce);
        self.asm.vextracti128(2, 1, 1);
        if is_u32 {
            self.asm.vpaddd_xmm(1, 1, 2);
            self.asm.vpsrldq_xmm(2, 1, 8);
            self.asm.vpaddd_xmm(1, 1, 2);
        } else {
            self.asm.vpaddq_xmm(1, 1, 2);
            self.asm.vpsrldq_xmm(2, 1, 8);
            self.asm.vpaddq_xmm(1, 1, 2);
        }
        self.asm.vmovq_r64_xmm(SCRATCH, 1);
        if shift_imm > 0 {
            self.asm.shl_r64_imm(SCRATCH, shift_imm);
        }
        if weight_imm != 1 {
            if let Some(imm32) = fits_i32(weight_imm) {
                self.asm.imul_r64_r64_imm(SCRATCH, SCRATCH, imm32);
            } else {
                self.asm.mov_r64_imm64(r_chunks, weight_imm);
                self.asm.imul_r64_r64(SCRATCH, r_chunks);
            }
        }
        match acc_home {
            Some(Home::Reg(ar)) => {
                if is_u32 {
                    self.asm.alu_r32_r32(0x01, ar, SCRATCH);
                } else {
                    self.asm.add_r64_r64(ar, SCRATCH);
                }
            }
            Some(Home::Stack(off)) => {
                self.asm.load_stack(r_chunks, off);
                if is_u32 {
                    self.asm.alu_r32_r32(0x01, r_chunks, SCRATCH);
                } else {
                    self.asm.add_r64_r64(r_chunks, SCRATCH);
                }
                self.asm.store_stack(off, r_chunks);
            }
            None => {}
        }

        if let Some(Home::Stack(off)) = cursor_home {
            self.asm.store_stack(off, r_p);
        }
        self.asm.vmovq_r64_xmm(SCRATCH, 8);
        self.asm.shl_r64_imm(SCRATCH, 5); // skipped_bytes
        if let Some(cs) = countdown_slot {
            match self.plan.homes.get(&cs).copied() {
                Some(Home::Reg(cr_reg)) => self.asm.sub_r64_r64(cr_reg, SCRATCH),
                Some(Home::Stack(off)) => {
                    self.asm.load_stack(r_chunks, off);
                    self.asm.sub_r64_r64(r_chunks, SCRATCH);
                    self.asm.store_stack(off, r_chunks);
                }
                None => {}
            }
        } else if iter_slot != cursor_slot {
            match self.plan.homes.get(&iter_slot).copied() {
                Some(Home::Reg(ir)) => self.asm.add_r64_r64(ir, SCRATCH),
                Some(Home::Stack(off)) => {
                    self.asm.load_stack(r_chunks, off);
                    self.asm.add_r64_r64(r_chunks, SCRATCH);
                    self.asm.store_stack(off, r_chunks);
                }
                None => {}
            }
        }

        // Restore borrowed GPRs + `vzeroupper`
        for (i, &reg) in borrowed.iter().enumerate() {
            self.asm.vmovq_r64_xmm(reg, 12 + i as u8);
        }
        self.asm.vzeroupper();

        // If AVX2 consumed all iterations, jump directly to `exit_l`
        if let Some(cs) = countdown_slot {
            let cr2 = self.load_home_to_reg(cs, SCRATCH);
            self.asm.test_r64_r64(cr2, cr2);
            self.asm.jcc(Jcc::E, exit_l);
        } else {
            match (
                self.plan.homes.get(&iter_slot).copied(),
                self.plan.homes.get(&count_slot).copied(),
            ) {
                (Some(Home::Reg(ir)), Some(Home::Reg(cr2))) => {
                    self.asm.cmp_r64_r64(ir, cr2);
                    self.asm.jcc(Jcc::Ae, exit_l);
                }
                (Some(Home::Reg(ir)), Some(Home::Stack(coff))) => {
                    self.asm.load_stack(SCRATCH, coff);
                    self.asm.cmp_r64_r64(ir, SCRATCH);
                    self.asm.jcc(Jcc::Ae, exit_l);
                }
                (Some(Home::Stack(ioff)), Some(Home::Reg(cr2))) => {
                    self.asm.load_stack(SCRATCH, ioff);
                    self.asm.cmp_r64_r64(SCRATCH, cr2);
                    self.asm.jcc(Jcc::Ae, exit_l);
                }
                (Some(Home::Stack(ioff)), Some(Home::Stack(coff))) => {
                    self.asm.load_stack(SCRATCH, ioff);
                    self.asm.cmp_r64_mem(
                        SCRATCH,
                        MemAddr::BaseDisp {
                            base: Reg::Rsp,
                            disp: coff as i32,
                        },
                    );
                    self.asm.jcc(Jcc::Ae, exit_l);
                }
                _ => {}
            }
        }
    }

    fn emit_straight_line_direct(&mut self, run: &[FastStmt], run_la: &[BTreeSet<usize>]) {
        for (idx, stmt) in run.iter().enumerate() {
            let _la = &run_la[idx];
            let mut op_regs = BTreeMap::new();
            let mut uses = Vec::new();
            collect_stmt_uses(stmt, &mut uses);
            for u in uses {
                let r = match self.plan.homes.get(&u).copied() {
                    Some(Home::Reg(r)) => r,
                    _ => SCRATCH,
                };
                op_regs.insert(u, r);
            }
            let mut defs = Vec::new();
            collect_stmt_defs(stmt, &mut defs);
            let reg_of = |s: usize, homes: &BTreeMap<usize, Home>| -> Reg {
                match homes.get(&s).copied() {
                    Some(Home::Reg(r)) => r,
                    _ => SCRATCH,
                }
            };
            match stmt {
                FastStmt::AddCarry {
                    dst_sum,
                    dst_carry,
                    lhs,
                    rhs,
                } => {
                    let sr = reg_of(*dst_sum, &self.plan.homes);
                    let cr = reg_of(*dst_carry, &self.plan.homes);
                    let lr = op_regs[lhs];
                    let rr = op_regs[rhs];
                    if cr != lr && cr != rr && cr != sr {
                        self.asm.mov_r64_imm64(cr, 0);
                        if sr == lr {
                            self.asm.add_r64_r64(sr, rr);
                        } else if sr == rr {
                            self.asm.add_r64_r64(sr, lr);
                        } else {
                            self.asm.mov_r64_r64(sr, lr);
                            self.asm.add_r64_r64(sr, rr);
                        }
                        self.asm.adc_r64_imm0(cr);
                    } else {
                        if sr == lr {
                            self.asm.add_r64_r64(sr, rr);
                        } else if sr == rr {
                            self.asm.add_r64_r64(sr, lr);
                        } else {
                            self.asm.mov_r64_r64(sr, lr);
                            self.asm.add_r64_r64(sr, rr);
                        }
                        self.asm.setcc_zext(Jcc::B, cr);
                    }
                }
                FastStmt::AddCarryChain {
                    dst_sum,
                    dst_carry,
                    lhs,
                    rhs,
                    carry_in,
                } => {
                    let sr = reg_of(*dst_sum, &self.plan.homes);
                    let cr = reg_of(*dst_carry, &self.plan.homes);
                    let lr = op_regs[lhs];
                    let rr = op_regs[rhs];
                    let cin = op_regs[carry_in];
                    let c_acc = if cr != lr && cr != rr && cr != cin && cr != sr {
                        cr
                    } else {
                        SCRATCH
                    };
                    if sr == cin {
                        self.asm.mov_r64_r64(SCRATCH, cin);
                        self.asm.mov_r64_r64(sr, lr);
                        self.asm.add_r64_r64(sr, rr);
                        self.asm.setcc_zext(Jcc::B, cr);
                        self.asm.add_r64_r64(sr, SCRATCH);
                        self.asm.adc_r64_imm0(cr);
                        continue;
                    }
                    self.asm.mov_r64_imm64(c_acc, 0);
                    if sr == lr {
                        self.asm.add_r64_r64(sr, rr);
                    } else if sr == rr {
                        self.asm.add_r64_r64(sr, lr);
                    } else {
                        self.asm.mov_r64_r64(sr, lr);
                        self.asm.add_r64_r64(sr, rr);
                    }
                    self.asm.adc_r64_imm0(c_acc);
                    self.asm.add_r64_r64(sr, cin);
                    self.asm.adc_r64_imm0(c_acc);
                    if c_acc != cr {
                        self.asm.mov_r64_r64(cr, c_acc);
                    }
                }
                other => {
                    let dst_r = defs.first().map(|&d| reg_of(d, &self.plan.homes));
                    self.emit_leaf_inst_split(other, dst_r, &op_regs);
                }
            }
        }
    }

    fn emit_straight_line_belady(
        &mut self,
        run: &[FastStmt],
        run_la: &[BTreeSet<usize>],
        run_in: &BTreeSet<usize>,
        run_out: &BTreeSet<usize>,
    ) -> Result<(), CallError> {
        // Precompute next-use table backwards for every index in `run`!
        let mut next_uses: Vec<BTreeMap<usize, usize>> = vec![BTreeMap::new(); run.len() + 1];
        let mut uses = Vec::new();
        for idx in (0..run.len()).rev() {
            let mut m = next_uses[idx + 1].clone();
            uses.clear();
            collect_stmt_uses(&run[idx], &mut uses);
            for &u in &uses {
                m.insert(u, idx);
            }
            next_uses[idx] = m;
        }

        let mut cache = BeladyCache::from_live_in(run_in, self.plan);

        for (idx, stmt) in run.iter().enumerate() {
            let la = &run_la[idx];
            let nu_after = &next_uses[idx + 1];
            // Live set right BEFORE executing this statement (needed when evicting during reads!)
            let mut live_before = la.clone();
            uses.clear();
            collect_stmt_uses(stmt, &mut uses);
            for &u in &uses {
                live_before.insert(u);
            }
            let mut defs = Vec::new();
            collect_stmt_defs(stmt, &mut defs);
            for &d in &defs {
                if !uses.contains(&d) {
                    live_before.remove(&d);
                }
            }

            // Ensure all used operands are in registers simultaneously (pinned)!
            let mut pinned = Vec::new();
            let mut op_regs: BTreeMap<usize, Reg> = BTreeMap::new();
            for &u in &uses {
                if let Some(&r) = op_regs.get(&u) {
                    let _ = r;
                    continue;
                }
                let r = cache.ensure_read(
                    u,
                    &pinned,
                    &next_uses[idx],
                    &live_before,
                    self.plan,
                    &mut self.asm,
                    self.stats,
                )?;
                pinned.push(r);
                op_regs.insert(u, r);
            }

            // Allocate destination register(s), preferring a dying operand register for 2-op ALU!
            match stmt {
                FastStmt::Copy { dst, src } => {
                    if dst == src {
                        continue;
                    }
                    let sr = op_regs[src];
                    // If `src` dies here and `dst != src`, zero-cost register rename!
                    if !la.contains(src) {
                        if let Some(old_r) = cache.slot_reg.remove(dst) {
                            cache.reg_slot[old_r.enc() as usize] = None;
                        }
                        cache.slot_reg.remove(src);
                        cache.dirty.remove(src);
                        cache.slot_reg.insert(*dst, sr);
                        cache.reg_slot[sr.enc() as usize] = Some(*dst);
                        cache.dirty.insert(*dst);
                        continue;
                    }
                    let dr = cache.alloc_write(
                        *dst,
                        None,
                        &pinned,
                        nu_after,
                        la,
                        self.plan,
                        &mut self.asm,
                        self.stats,
                    )?;
                    self.asm.mov_r64_r64(dr, sr);
                }
                FastStmt::AddCarry {
                    dst_sum,
                    dst_carry,
                    lhs,
                    rhs,
                } => {
                    let lr = op_regs[lhs];
                    let rr = op_regs[rhs];
                    let pref = if lhs == dst_sum || !la.contains(lhs) {
                        Some(lr)
                    } else if rhs == dst_sum || !la.contains(rhs) {
                        Some(rr)
                    } else {
                        None
                    };
                    // Allow reusing `lr`/`rr` for `dst_sum` if dying or same slot
                    let mut sum_pin = Vec::new();
                    if la.contains(lhs) && *dst_sum != *lhs {
                        sum_pin.push(lr);
                    }
                    if la.contains(rhs) && *dst_sum != *rhs {
                        sum_pin.push(rr);
                    }
                    let sr = cache.alloc_write(
                        *dst_sum,
                        pref,
                        &sum_pin,
                        nu_after,
                        la,
                        self.plan,
                        &mut self.asm,
                        self.stats,
                    )?;
                    let mut c_pin = sum_pin;
                    c_pin.push(sr);
                    let cr = cache.alloc_write(
                        *dst_carry,
                        None,
                        &c_pin,
                        nu_after,
                        la,
                        self.plan,
                        &mut self.asm,
                        self.stats,
                    )?;
                    if cr != lr && cr != rr && cr != sr {
                        self.asm.mov_r64_imm64(cr, 0);
                        if sr == lr {
                            self.asm.add_r64_r64(sr, rr);
                        } else if sr == rr {
                            self.asm.add_r64_r64(sr, lr);
                        } else {
                            self.asm.mov_r64_r64(sr, lr);
                            self.asm.add_r64_r64(sr, rr);
                        }
                        self.asm.adc_r64_imm0(cr);
                    } else {
                        if sr == lr {
                            self.asm.add_r64_r64(sr, rr);
                        } else if sr == rr {
                            self.asm.add_r64_r64(sr, lr);
                        } else {
                            self.asm.mov_r64_r64(sr, lr);
                            self.asm.add_r64_r64(sr, rr);
                        }
                        self.asm.setcc_zext(Jcc::B, cr);
                    }
                }
                FastStmt::AddCarryChain {
                    dst_sum,
                    dst_carry,
                    lhs,
                    rhs,
                    carry_in,
                } => {
                    let lr = op_regs[lhs];
                    let rr = op_regs[rhs];
                    let cin = op_regs[carry_in];
                    let pref = if lhs == dst_sum || !la.contains(lhs) {
                        Some(lr)
                    } else if rhs == dst_sum || !la.contains(rhs) {
                        Some(rr)
                    } else {
                        None
                    };
                    let mut sum_pin = vec![cin];
                    if la.contains(lhs) && *dst_sum != *lhs {
                        sum_pin.push(lr);
                    }
                    if la.contains(rhs) && *dst_sum != *rhs {
                        sum_pin.push(rr);
                    }
                    let sr = cache.alloc_write(
                        *dst_sum,
                        pref,
                        &sum_pin,
                        nu_after,
                        la,
                        self.plan,
                        &mut self.asm,
                        self.stats,
                    )?;
                    let mut c_pin = sum_pin;
                    c_pin.push(sr);
                    let cr = cache.alloc_write(
                        *dst_carry,
                        None,
                        &c_pin,
                        nu_after,
                        la,
                        self.plan,
                        &mut self.asm,
                        self.stats,
                    )?;
                    let c_acc = if cr != lr && cr != rr && cr != cin && cr != sr {
                        cr
                    } else {
                        SCRATCH
                    };
                    self.asm.mov_r64_imm64(c_acc, 0);
                    if sr == lr {
                        self.asm.add_r64_r64(sr, rr);
                    } else if sr == rr {
                        self.asm.add_r64_r64(sr, lr);
                    } else {
                        self.asm.mov_r64_r64(sr, lr);
                        self.asm.add_r64_r64(sr, rr);
                    }
                    self.asm.adc_r64_imm0(c_acc);
                    self.asm.add_r64_r64(sr, cin);
                    self.asm.adc_r64_imm0(c_acc);
                    if c_acc != cr {
                        self.asm.mov_r64_r64(cr, c_acc);
                    }
                }
                other => {
                    let mut dst_reg_opt = None;
                    if defs.len() == 1 {
                        let d = defs[0];
                        let reusable = |u: usize| u == d || !la.contains(&u);
                        // Prefer reusing `d`'s own register or a dying operand for 2-op ALU!
                        let pref = match other {
                            FastStmt::BinOp { op, lhs, rhs, .. } => {
                                if reusable(*lhs) {
                                    Some(op_regs[lhs])
                                } else if is_commutative(*op) && reusable(*rhs) {
                                    Some(op_regs[rhs])
                                } else {
                                    None
                                }
                            }
                            FastStmt::Alu32 { op, lhs, rhs, .. } => {
                                if reusable(*lhs) {
                                    Some(op_regs[lhs])
                                } else if !matches!(op, Alu32Op::Sub) && reusable(*rhs) {
                                    Some(op_regs[rhs])
                                } else {
                                    None
                                }
                            }
                            FastStmt::BinOpImm { lhs, .. }
                            | FastStmt::BitNot { src: lhs, .. } => {
                                if reusable(*lhs) {
                                    Some(op_regs[lhs])
                                } else {
                                    None
                                }
                            }
                            FastStmt::Alu32Mem { lhs, base, .. } => {
                                if reusable(*lhs) && op_regs[lhs] != op_regs[base] {
                                    Some(op_regs[lhs])
                                } else {
                                    None
                                }
                            }
                            _ => None,
                        };
                        let mut write_pin: Vec<Reg> = pinned
                            .iter()
                            .copied()
                            .filter(|&r| {
                                Some(r) != pref
                                    || uses
                                        .iter()
                                        .any(|u| op_regs[u] == r && *u != d && la.contains(u))
                            })
                            .collect();
                        match other {
                            FastStmt::BinOp {
                                op: ScalarBinOp::Sub,
                                lhs,
                                rhs,
                                ..
                            }
                            | FastStmt::Alu32 {
                                op: Alu32Op::Sub,
                                lhs,
                                rhs,
                                ..
                            } => {
                                if op_regs[rhs] != op_regs[lhs] {
                                    write_pin.push(op_regs[rhs]);
                                }
                            }
                            FastStmt::Alu32Mem { base, .. } => {
                                write_pin.push(op_regs[base]);
                            }
                            _ => {}
                        }
                        let dr = cache.alloc_write(
                            d,
                            pref,
                            &write_pin,
                            nu_after,
                            la,
                            self.plan,
                            &mut self.asm,
                            self.stats,
                        )?;
                        dst_reg_opt = Some((d, dr));
                    }

                    self.emit_leaf_inst_split(other, dst_reg_opt.map(|(_, r)| r), &op_regs);
                }
            }

            // Reclaim dead registers immediately so next instructions see free regs!
            for &u in &uses {
                if !la.contains(&u) && !defs.contains(&u) {
                    if let Some(r) = cache.slot_reg.remove(&u) {
                        if cache.reg_slot[r.enc() as usize] == Some(u) {
                            cache.reg_slot[r.enc() as usize] = None;
                        }
                        cache.dirty.remove(&u);
                    }
                }
            }
        }

        cache.sync_to_homes(run_out, self.plan, &mut self.asm)?;
        Ok(())
    }

    /// Emit any leaf `FastStmt` with explicit destination register `dst_r` and read map `op_regs`!
    fn emit_leaf_inst_split(
        &mut self,
        stmt: &FastStmt,
        dst_r: Option<Reg>,
        op_regs: &BTreeMap<usize, Reg>,
    ) {
        match stmt {
            FastStmt::SetConst { imm, .. } => {
                if let Some(dr) = dst_r {
                    self.asm.mov_r64_imm64(dr, *imm);
                }
            }
            FastStmt::Copy { src, .. } => {
                if let Some(dr) = dst_r {
                    self.asm.mov_r64_r64(dr, op_regs[src]);
                }
            }
            FastStmt::BitNot { src, .. } => {
                if let Some(dr) = dst_r {
                    let sr = op_regs[src];
                    self.asm.mov_r64_r64(dr, sr);
                    self.asm.not_r64(dr);
                }
            }
            FastStmt::AndNot { not_lhs, rhs, .. } => {
                if let Some(dr) = dst_r {
                    self.asm.andn_r64(dr, op_regs[not_lhs], op_regs[rhs]);
                }
            }
            FastStmt::Ror32 { src, imm, .. } => {
                if let Some(dr) = dst_r {
                    self.asm.rorx_r32(dr, op_regs[src], *imm);
                }
            }
            FastStmt::Ror64 { src, imm, .. } => {
                if let Some(dr) = dst_r {
                    self.asm.rorx_r64(dr, op_regs[src], *imm);
                }
            }
            FastStmt::Alu32 { op, lhs, rhs, .. } => {
                if let Some(dr) = dst_r {
                    let lr = op_regs[lhs];
                    let rr = op_regs[rhs];
                    match op {
                        Alu32Op::Add => {
                            if dr == lr {
                                self.asm.alu_r32_r32(0x01, dr, rr);
                            } else if dr == rr {
                                self.asm.alu_r32_r32(0x01, dr, lr);
                            } else {
                                self.asm.lea_r32(
                                    dr,
                                    MemAddr::BaseIdxDisp {
                                        base: lr,
                                        idx: rr,
                                        scale: 1,
                                        disp: 0,
                                    },
                                );
                            }
                        }
                        Alu32Op::Sub => {
                            if dr == lr {
                                self.asm.alu_r32_r32(0x29, dr, rr);
                            } else if dr == rr {
                                self.asm.mov_r32_r32(SCRATCH, lr);
                                self.asm.alu_r32_r32(0x29, SCRATCH, rr);
                                self.asm.mov_r32_r32(dr, SCRATCH);
                            } else {
                                self.asm.mov_r32_r32(dr, lr);
                                self.asm.alu_r32_r32(0x29, dr, rr);
                            }
                        }
                        Alu32Op::Band | Alu32Op::Bor | Alu32Op::Bxor => {
                            let opc = match op {
                                Alu32Op::Band => 0x21,
                                Alu32Op::Bor => 0x09,
                                _ => 0x31,
                            };
                            if dr == lr {
                                self.asm.alu_r32_r32(opc, dr, rr);
                            } else if dr == rr {
                                self.asm.alu_r32_r32(opc, dr, lr);
                            } else {
                                self.asm.mov_r32_r32(dr, lr);
                                self.asm.alu_r32_r32(opc, dr, rr);
                            }
                        }
                    }
                }
            }
            FastStmt::Alu32Mem {
                op,
                lhs,
                base,
                disp,
                ..
            } => {
                if let Some(dr) = dst_r {
                    let lr = op_regs[lhs];
                    let br = op_regs[base];
                    let opc = match op {
                        Alu32Op::Add => 0x03,
                        Alu32Op::Sub => 0x2B,
                        Alu32Op::Band => 0x23,
                        Alu32Op::Bor => 0x0B,
                        Alu32Op::Bxor => 0x33,
                    };
                    if dr == br {
                        self.asm.mov_r32_r32(SCRATCH, lr);
                        self.asm.alu_r32_mem(
                            opc,
                            SCRATCH,
                            MemAddr::BaseDisp {
                                base: br,
                                disp: *disp,
                            },
                        );
                        self.asm.mov_r32_r32(dr, SCRATCH);
                    } else {
                        if dr != lr {
                            self.asm.mov_r32_r32(dr, lr);
                        }
                        self.asm.alu_r32_mem(
                            opc,
                            dr,
                            MemAddr::BaseDisp {
                                base: br,
                                disp: *disp,
                            },
                        );
                    }
                }
            }
            FastStmt::Lea {
                base, idx, disp, ..
            } => {
                if let Some(dr) = dst_r {
                    let mem = match (base, idx) {
                        (Some(b), Some((i, sc))) => MemAddr::BaseIdxDisp {
                            base: op_regs[b],
                            idx: op_regs[i],
                            scale: *sc,
                            disp: *disp,
                        },
                        (Some(b), None) => MemAddr::BaseDisp {
                            base: op_regs[b],
                            disp: *disp,
                        },
                        (None, Some((i, sc))) => MemAddr::IdxDisp {
                            idx: op_regs[i],
                            scale: *sc,
                            disp: *disp,
                        },
                        (None, None) => {
                            self.asm.mov_r64_imm64(dr, *disp as i64 as u64);
                            return;
                        }
                    };
                    self.asm.lea_r64(dr, mem);
                }
            }
            FastStmt::BinOp { op, lhs, rhs, .. } => {
                if let Some(dr) = dst_r {
                    let lr = op_regs[lhs];
                    let rr = op_regs[rhs];
                    match op {
                        ScalarBinOp::Add => {
                            if dr == lr {
                                self.asm.add_r64_r64(dr, rr);
                            } else if dr == rr {
                                self.asm.add_r64_r64(dr, lr);
                            } else {
                                self.asm.lea_r64(
                                    dr,
                                    MemAddr::BaseIdxDisp {
                                        base: lr,
                                        idx: rr,
                                        scale: 1,
                                        disp: 0,
                                    },
                                );
                            }
                        }
                        ScalarBinOp::Sub => {
                            if dr == lr {
                                self.asm.sub_r64_r64(dr, rr);
                            } else if dr == rr {
                                self.asm.mov_r64_r64(SCRATCH, lr);
                                self.asm.sub_r64_r64(SCRATCH, rr);
                                self.asm.mov_r64_r64(dr, SCRATCH);
                            } else {
                                self.asm.mov_r64_r64(dr, lr);
                                self.asm.sub_r64_r64(dr, rr);
                            }
                        }
                        ScalarBinOp::Mul => {
                            if dr == lr {
                                self.asm.imul_r64_r64(dr, rr);
                            } else if dr == rr {
                                self.asm.imul_r64_r64(dr, lr);
                            } else {
                                self.asm.mov_r64_r64(dr, lr);
                                self.asm.imul_r64_r64(dr, rr);
                            }
                        }
                        ScalarBinOp::Band => {
                            if dr == lr {
                                self.asm.and_r64_r64(dr, rr);
                            } else if dr == rr {
                                self.asm.and_r64_r64(dr, lr);
                            } else {
                                self.asm.mov_r64_r64(dr, lr);
                                self.asm.and_r64_r64(dr, rr);
                            }
                        }
                        ScalarBinOp::Bor => {
                            if dr == lr {
                                self.asm.or_r64_r64(dr, rr);
                            } else if dr == rr {
                                self.asm.or_r64_r64(dr, lr);
                            } else {
                                self.asm.mov_r64_r64(dr, lr);
                                self.asm.or_r64_r64(dr, rr);
                            }
                        }
                        ScalarBinOp::Bxor => {
                            if dr == lr {
                                self.asm.xor_r64_r64(dr, rr);
                            } else if dr == rr {
                                self.asm.xor_r64_r64(dr, lr);
                            } else {
                                self.asm.mov_r64_r64(dr, lr);
                                self.asm.xor_r64_r64(dr, rr);
                            }
                        }
                        ScalarBinOp::Shl => {
                            self.asm.shlx_r64(dr, lr, rr);
                        }
                        ScalarBinOp::Shr => {
                            self.asm.shrx_r64(dr, lr, rr);
                        }
                        ScalarBinOp::Eq
                        | ScalarBinOp::Ne
                        | ScalarBinOp::Ult
                        | ScalarBinOp::Ule
                        | ScalarBinOp::Slt
                        | ScalarBinOp::Sle => {
                            self.asm.cmp_r64_r64(lr, rr);
                            let cc = match CmpOp::from_scalar(*op) {
                                Some(c) => c.jcc_code(),
                                None => Jcc::E,
                            };
                            self.asm.setcc_zext(cc, dr);
                        }
                    }
                }
            }
            FastStmt::BinOpImm { op, lhs, imm, .. } => {
                if let Some(dr) = dst_r {
                    let lr = op_regs[lhs];
                    match op {
                        ScalarBinOp::Add => {
                            if let Some(i32v) = fits_i32(*imm) {
                                if dr == lr {
                                    self.asm.add_r64_imm(dr, i32v);
                                } else {
                                    self.asm
                                        .lea_r64(dr, MemAddr::BaseDisp { base: lr, disp: i32v });
                                }
                            } else {
                                self.asm.mov_r64_imm64(SCRATCH, *imm);
                                self.asm.mov_r64_r64(dr, lr);
                                self.asm.add_r64_r64(dr, SCRATCH);
                            }
                        }
                        ScalarBinOp::Sub => {
                            if let Some(i32v) = fits_i32(*imm) {
                                if dr == lr {
                                    self.asm.sub_r64_imm(dr, i32v);
                                } else if let Some(neg) = i32v.checked_neg() {
                                    self.asm
                                        .lea_r64(dr, MemAddr::BaseDisp { base: lr, disp: neg });
                                } else {
                                    self.asm.mov_r64_r64(dr, lr);
                                    self.asm.sub_r64_imm(dr, i32v);
                                }
                            } else {
                                self.asm.mov_r64_imm64(SCRATCH, *imm);
                                self.asm.mov_r64_r64(dr, lr);
                                self.asm.sub_r64_r64(dr, SCRATCH);
                            }
                        }
                        ScalarBinOp::Mul => {
                            if let Some(i32v) = fits_i32(*imm) {
                                self.asm.imul_r64_r64_imm(dr, lr, i32v);
                            } else {
                                self.asm.mov_r64_imm64(SCRATCH, *imm);
                                self.asm.mov_r64_r64(dr, lr);
                                self.asm.imul_r64_r64(dr, SCRATCH);
                            }
                        }
                        ScalarBinOp::Band => {
                            if *imm == 0xffff_ffff {
                                self.asm.mov_r32_r32(dr, lr);
                            } else if let Some(i32v) = fits_i32(*imm) {
                                self.asm.mov_r64_r64(dr, lr);
                                self.asm.alu_r64_imm(4, dr, i32v);
                            } else {
                                self.asm.mov_r64_imm64(SCRATCH, *imm);
                                self.asm.mov_r64_r64(dr, lr);
                                self.asm.and_r64_r64(dr, SCRATCH);
                            }
                        }
                        ScalarBinOp::Bor => {
                            if let Some(i32v) = fits_i32(*imm) {
                                self.asm.mov_r64_r64(dr, lr);
                                self.asm.alu_r64_imm(1, dr, i32v);
                            } else {
                                self.asm.mov_r64_imm64(SCRATCH, *imm);
                                self.asm.mov_r64_r64(dr, lr);
                                self.asm.or_r64_r64(dr, SCRATCH);
                            }
                        }
                        ScalarBinOp::Bxor => {
                            if let Some(i32v) = fits_i32(*imm) {
                                self.asm.mov_r64_r64(dr, lr);
                                self.asm.alu_r64_imm(6, dr, i32v);
                            } else {
                                self.asm.mov_r64_imm64(SCRATCH, *imm);
                                self.asm.mov_r64_r64(dr, lr);
                                self.asm.xor_r64_r64(dr, SCRATCH);
                            }
                        }
                        ScalarBinOp::Shl => {
                            let k = (*imm & 63) as u8;
                            if k == 1 && dr != lr {
                                self.asm.lea_r64(
                                    dr,
                                    MemAddr::BaseIdxDisp {
                                        base: lr,
                                        idx: lr,
                                        scale: 1,
                                        disp: 0,
                                    },
                                );
                            } else {
                                self.asm.mov_r64_r64(dr, lr);
                                self.asm.shl_r64_imm(dr, k);
                            }
                        }
                        ScalarBinOp::Shr => {
                            let k = (*imm & 63) as u8;
                            self.asm.mov_r64_r64(dr, lr);
                            self.asm.shr_r64_imm(dr, k);
                        }
                        ScalarBinOp::Eq
                        | ScalarBinOp::Ne
                        | ScalarBinOp::Ult
                        | ScalarBinOp::Ule
                        | ScalarBinOp::Slt
                        | ScalarBinOp::Sle => {
                            if let Some(i32v) = fits_i32(*imm) {
                                if i32v == 0 && matches!(op, ScalarBinOp::Eq | ScalarBinOp::Ne) {
                                    self.asm.test_r64_r64(lr, lr);
                                } else {
                                    self.asm.alu_r64_imm(7, lr, i32v);
                                }
                            } else {
                                self.asm.mov_r64_imm64(SCRATCH, *imm);
                                self.asm.cmp_r64_r64(lr, SCRATCH);
                            }
                            let cc = match CmpOp::from_scalar(*op) {
                                Some(c) => c.jcc_code(),
                                None => Jcc::E,
                            };
                            self.asm.setcc_zext(cc, dr);
                        }
                    }
                }
            }
            FastStmt::Load {
                width,
                be,
                base,
                idx,
                disp,
                ..
            } => {
                if let Some(dr) = dst_r {
                    let mem = match idx {
                        Some((i_slot, sc)) => MemAddr::BaseIdxDisp {
                            base: op_regs[base],
                            idx: op_regs[i_slot],
                            scale: *sc,
                            disp: *disp,
                        },
                        None => MemAddr::BaseDisp {
                            base: op_regs[base],
                            disp: *disp,
                        },
                    };
                    self.asm.load_mem(*width, dr, mem);
                    if *be {
                        self.asm.bswap_for_width(dr, width.byte_len());
                    }
                }
            }
            FastStmt::Store {
                width,
                be,
                base,
                idx,
                disp,
                val,
                ..
            } => {
                let mem = match idx {
                    Some((i_slot, sc)) => MemAddr::BaseIdxDisp {
                        base: op_regs[base],
                        idx: op_regs[i_slot],
                        scale: *sc,
                        disp: *disp,
                    },
                    None => MemAddr::BaseDisp {
                        base: op_regs[base],
                        disp: *disp,
                    },
                };
                let vr = op_regs[val];
                if *be && width.byte_len() > 1 {
                    self.asm.mov_r64_r64(SCRATCH, vr);
                    self.asm.bswap_for_width(SCRATCH, width.byte_len());
                    self.asm.store_mem(*width, mem, SCRATCH);
                } else {
                    self.asm.store_mem(*width, mem, vr);
                }
            }
            FastStmt::AddCarry { .. }
            | FastStmt::AddCarryChain { .. }
            | FastStmt::IfNz { .. }
            | FastStmt::ForLoop { .. }
            | FastStmt::BreakIf { .. } => {}
        }
    }
}

// ============================================================================
// Public Entrypoints
// ============================================================================

/// Compile any arbitrary leaf [`StoreWorldSsaProgram`] to fast x86-64+BMI1/BMI2 machine code
/// and a standalone PIC ELF64 `.so` shared library.
///
/// **Zero-Cheat Guarantee:** Never branches on `prog.fn_name()`; all passes are 100% general
/// IR optimizations on `StoreWorldStmt`.
pub fn compile_store_world_fast(
    prog: &StoreWorldSsaProgram,
) -> Result<FastCompiledArtifact, CallError> {
    compile_store_world_fast_opts(prog, FastCodegenOptions::PRODUCTION).map(|(a, _)| a)
}

/// Compile with self-hosted translation-validation witness emission enabled.
pub fn compile_store_world_fast_with_tv(
    prog: &StoreWorldSsaProgram,
) -> Result<(FastCompiledArtifact, FastTvWitnessBundle), CallError> {
    let (art, tv) = compile_store_world_fast_opts(prog, FastCodegenOptions::WITH_TV)?;
    match tv {
        Some(bundle) => Ok((art, bundle)),
        None => Err(CallError::new(
            "E_FAST_TV_MISSING",
            "witness emission was requested but no witness bundle was produced",
        )),
    }
}

/// Parse `.nssa` source and compile via [`compile_store_world_fast_with_tv`].
pub fn compile_store_world_ssa_fast_with_tv(
    src: &str,
    registry: &CalleeRegistry,
) -> Result<(FastCompiledArtifact, FastTvWitnessBundle), CallError> {
    let prog = parse_store_world_ssa(src, registry)?;
    compile_store_world_fast_with_tv(&prog)
}

/// General entry point: compile under explicit [`FastCodegenOptions`].
pub fn compile_store_world_fast_opts(
    prog: &StoreWorldSsaProgram,
    opts: FastCodegenOptions,
) -> Result<(FastCompiledArtifact, Option<FastTvWitnessBundle>), CallError> {
    if prog.arity() > ENTRY_REGS.len() {
        return Err(CallError::new(
            "E_FAST_ARITY_EXCEEDED",
            format!(
                "function `{}` has arity {}, exceeding System V AMD64 register arg cap ({})",
                prog.fn_name(),
                prog.arity(),
                ENTRY_REGS.len()
            ),
        ));
    }
    if !prog.callees().is_empty() || !prog.sw_callees().is_empty() || !prog.sw_imports().is_empty()
    {
        return Err(CallError::new(
            "E_FAST_UNSUPPORTED_CALL",
            "nssa_fast_codegen compiles leaf StoreWorldSsaProgram without external callees",
        ));
    }

    let mut stmts = Vec::new();
    flatten_store_world_stmt(prog.body(), &mut stmts)?;

    let mut ctx = OptCtx {
        next_slot: prog.num_slots(),
        stats: FastCodegenStats::default(),
    };

    let mut exit_live = BTreeSet::new();
    exit_live.insert(prog.ret_slot());

    // Pass 1: Unroll constant-trip loops (<= 16 iters, no top-level BreakIf)
    let mut init_consts = BTreeMap::new();
    stmts = unroll_constant_loops(stmts, &mut init_consts, &mut ctx);

    // Fixpoint optimization rounds (propagate -> idioms -> licm -> propagate -> dce)
    for _round in 0..3 {
        let mut penv = PropEnv::default();
        stmts = propagate_and_fold(stmts, &mut penv, &mut ctx);
        stmts = recognize_idioms(
            stmts,
            &BTreeSet::new(),
            &BTreeSet::new(),
            &BTreeMap::new(),
            &exit_live,
            None,
            &mut ctx,
        );
        stmts = licm_pass(stmts, &exit_live, None, &mut ctx);
        let mut penv2 = PropEnv::default();
        stmts = propagate_and_fold(stmts, &mut penv2, &mut ctx);
        let (pruned, _) = dce_block(stmts, &exit_live, None, &mut ctx);
        stmts = pruned;
    }

    // Fold read-only loads into ALU memory operands in store-free straight-line regions
    stmts = fold_readonly_loads(stmts, &mut ctx);

    // Branch fusion + final DCE + loop countdown/snapshot normalization
    stmts = fuse_branches(stmts, &BTreeMap::new(), &mut ctx);
    let (pruned, _) = dce_block(stmts, &exit_live, None, &mut ctx);
    stmts = normalize_loops(pruned, &exit_live, None, &mut ctx);
    let (pruned2, mut entry_live) = dce_block(stmts, &exit_live, None, &mut ctx);
    stmts = pruned2;

    if opts.autovec {
        let mut fn_mods = BTreeSet::new();
        collect_modified_slots(&stmts, &mut fn_mods);
        let mut facts = AutoVecFacts::default();
        stmts = analyze_autovec_loops(
            stmts,
            &exit_live,
            None,
            &mut facts,
            prog.entry_pre(),
            &fn_mods,
            &mut ctx,
        );
        // Recompute entry liveness AFTER autovec so entry arg moves and zero-inits
        // reflect any slot referenced by an attached `AutoVecPlan`.
        entry_live = compute_live_in(&stmts, &exit_live, None);
    }

    // 14-GPR (or 13-GPR TV-modeled) loop-weighted interference graph coloring
    let allow_rbp = !opts.emit_tv_witnesses;
    let mut plan = build_regalloc_plan(
        &stmts,
        prog.arity(),
        prog.ret_slot(),
        allow_rbp,
        &mut ctx.stats,
    );

    // Move live entry arguments `0..arity` from `[Rdi, Rsi, Rdx, Rcx, R8, R9]` into their assigned homes!
    let mut arg_reg_moves = Vec::new();
    let mut arg_stack_stores = Vec::new();
    for (a, &entry_reg) in ENTRY_REGS.iter().enumerate().take(prog.arity()) {
        if entry_live.contains(&a) {
            match plan.homes.get(&a).copied() {
                Some(Home::Reg(target)) => arg_reg_moves.push((target, entry_reg)),
                Some(Home::Stack(off)) => arg_stack_stores.push((off, entry_reg)),
                None => {}
            }
        }
    }
    let entry_zero_inits: Vec<(usize, Home)> = entry_live
        .iter()
        .copied()
        .filter(|&s| s >= prog.arity())
        .filter_map(|s| plan.homes.get(&s).copied().map(|h| (s, h)))
        .collect();
    let ret_home = plan.homes.get(&prog.ret_slot()).copied();
    let used_callee_regs = plan.used_callee_regs.clone();
    let frame_bytes_u32 = plan.frame_bytes;

    // Emit machine code!
    let mut cg = Codegen {
        plan: &mut plan,
        asm: X64Asm::new(opts.emit_tv_witnesses),
        stats: &mut ctx.stats,
        cold_blocks: Vec::new(),
    };

    // Prologue: push used callee-saved regs + allocate RSP-relative frame if needed
    for &r in &used_callee_regs {
        cg.asm.push_reg(r);
    }
    if frame_bytes_u32 > 0 {
        cg.asm.sub_r64_imm(Reg::Rsp, frame_bytes_u32 as i32);
    }

    for (off, src_r) in arg_stack_stores {
        cg.asm.store_stack(off, src_r);
    }
    emit_parallel_reg_moves(&mut cg.asm, &arg_reg_moves);

    // Zero-initialize any non-argument slot that is somehow live-in at entry (matches `eval_store_world_ssa`)
    for (_s, home) in entry_zero_inits {
        match home {
            Home::Reg(r) => cg.asm.mov_r64_imm64(r, 0),
            Home::Stack(off) => {
                cg.asm.mov_r64_imm64(SCRATCH, 0);
                cg.asm.store_stack(off, SCRATCH);
            }
        }
    }

    // Emit body
    cg.emit_block(&stmts, &exit_live, None, None, 0)?;

    // Return value -> Rax
    match ret_home {
        Some(Home::Reg(r)) => cg.asm.mov_r64_r64(Reg::Rax, r),
        Some(Home::Stack(off)) => cg.asm.load_stack(Reg::Rax, off),
        None => cg.asm.mov_r64_imm64(Reg::Rax, 0),
    }

    // Epilogue
    if frame_bytes_u32 > 0 {
        cg.asm.add_r64_imm(Reg::Rsp, frame_bytes_u32 as i32);
    }
    for &r in used_callee_regs.iter().rev() {
        cg.asm.pop_reg(r);
    }
    cg.asm.ret();

    // Emit outlined cold blocks AFTER `ret` (zero fallthrough jump cost on hot path!)
    let mut cold_idx = 0usize;
    while cold_idx < cg.cold_blocks.len() {
        let cb = cg.cold_blocks[cold_idx].clone();
        cold_idx += 1;
        let saved_homes = cg.plan.homes.clone();
        cg.plan.homes = cb.homes_snapshot;
        cg.asm.bind(cb.entry_label);
        cg.emit_block(
            &cb.body,
            &cb.live_out,
            cb.break_label,
            cb.break_live.as_ref(),
            1,
        )?;
        cg.asm.jmp(cb.resume_label);
        cg.plan.homes = saved_homes;
    }

    let recorded_peep_rules = cg.asm.peep_rules.take().unwrap_or_default();
    let text_bytes = cg.asm.finalize()?;
    let tv_bundle: Option<FastTvWitnessBundle> = if opts.emit_tv_witnesses {
        Some(build_tv_witness_bundle(
            &stmts,
            prog.arity(),
            prog.ret_slot(),
            &entry_live,
            &plan,
            &recorded_peep_rules,
            &text_bytes,
        )?)
    } else {
        None
    };
    let elf_bytes = package_linked_pic_elf64_so(prog.fn_name(), &text_bytes, &[])?;

    let saved_callee_regs: Vec<String> = plan
        .used_callee_regs
        .iter()
        .map(|r| r.name().to_string())
        .collect();
    let frame_bytes = plan.frame_bytes as usize;
    let push_bytes = plan.used_callee_regs.len().saturating_mul(8);
    let static_stack_bound_bytes = frame_bytes.saturating_add(push_bytes).saturating_add(8);

    let text_blake3 = hash_pcc_text_bytes(&text_bytes);
    let raw_text_blake3 = blake3::hash(&text_bytes).to_hex().to_string();
    let elf_blake3 = blake3::hash(&elf_bytes).to_hex().to_string();
    let isa_required = if ctx.stats.autovec_loops_vectorized > 0 {
        "x86_64+bmi1+bmi2+avx2".to_string()
    } else {
        "x86_64+bmi1+bmi2".to_string()
    };

    Ok((
        FastCompiledArtifact {
            schema: "noble-nssa-fast-codegen/v1".to_string(),
            trust_role: "untrusted_compiler_zero_lean_emission".to_string(),
            fn_name: prog.fn_name().to_string(),
            ssa_blake3: prog.ssa_blake3().to_string(),
            isa_required,
            text_len: text_bytes.len(),
            frame_bytes,
            static_stack_bound_bytes,
            saved_callee_regs,
            text_blake3,
            raw_text_blake3,
            elf_blake3,
            stats: ctx.stats,
            text_bytes,
            elf_bytes,
        },
        tv_bundle,
    ))
}

// ============================================================================
// Stage 5: Self-Hosted Translation-Validation Witness Emission
// ============================================================================
// Emits compact 32,768-byte binary witness buffers matching the EXACT wire formats of:
//   1. `kernels/verify/tv_cfg_regalloc.nssa`  (CFG + RegAlloc + Callee-Saved + Stack Bound)
//   2. `kernels/verify/tv_peephole_equiv.nssa` (Batched local x86-64 peephole rewrites)
// Strictly untrusted data-only witnesses — validated independently by the self-hosted `.nssa` checkers.

const TV_CFG_MAGIC: u64 = 0x4346_4752_4156_3031;
const TV_PEEP_MAGIC: u64 = 0x5045_4550_4551_5631;
const TV_CFG_CALLEE_SAVED: [u16; 5] = [3, 10, 11, 12, 13];
const TV_CFG_ABI_ARGS: [u16; 6] = [5, 4, 2, 1, 6, 7];
const TV_CFG_SCRATCH: u16 = 9; // R11

fn tv_put_u8(buf: &mut [u8], off: usize, v: u8) {
    buf[off] = v;
}

fn tv_put_u16(buf: &mut [u8], off: usize, v: u16) {
    buf[off..off + 2].copy_from_slice(&v.to_le_bytes());
}

fn tv_put_u32(buf: &mut [u8], off: usize, v: u32) {
    buf[off..off + 4].copy_from_slice(&v.to_le_bytes());
}

fn tv_put_u64(buf: &mut [u8], off: usize, v: u64) {
    buf[off..off + 8].copy_from_slice(&v.to_le_bytes());
}

fn tv_cfg_reg_id(r: Reg) -> Option<u16> {
    match r {
        Reg::Rax => Some(0),
        Reg::Rcx => Some(1),
        Reg::Rdx => Some(2),
        Reg::Rbx => Some(3),
        Reg::Rsi => Some(4),
        Reg::Rdi => Some(5),
        Reg::R8 => Some(6),
        Reg::R9 => Some(7),
        Reg::R10 => Some(8),
        Reg::R11 => Some(9),
        Reg::R12 => Some(10),
        Reg::R13 => Some(11),
        Reg::R14 => Some(12),
        Reg::R15 => Some(13),
        Reg::Rsp | Reg::Rbp => None,
    }
}

fn tv_cfg_binop_code(op: ScalarBinOp) -> Option<u16> {
    match op {
        ScalarBinOp::Add => Some(0),
        ScalarBinOp::Sub => Some(1),
        ScalarBinOp::Mul => Some(2),
        ScalarBinOp::Band => Some(3),
        ScalarBinOp::Bor => Some(4),
        ScalarBinOp::Bxor => Some(5),
        ScalarBinOp::Shl => Some(6),
        ScalarBinOp::Shr => Some(7),
        ScalarBinOp::Eq
        | ScalarBinOp::Ne
        | ScalarBinOp::Ult
        | ScalarBinOp::Ule
        | ScalarBinOp::Slt
        | ScalarBinOp::Sle => None,
    }
}

fn tv_cfg_alu32_code(op: Alu32Op) -> u16 {
    match op {
        Alu32Op::Add => 0,
        Alu32Op::Sub => 1,
        Alu32Op::Band => 3,
        Alu32Op::Bor => 4,
        Alu32Op::Bxor => 5,
    }
}

#[derive(Clone, Copy)]
enum TvCfgLoc {
    Reg(u16),
    Slot(u16),
}

#[derive(Clone, Copy)]
struct TvCfgSrcOp {
    kind: u16,
    bin_op: u16,
    dst: u32,
    lhs: u32,
    rhs: u32,
    imm: u64,
}

#[derive(Clone, Copy)]
struct TvCfgSrcBlk {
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
struct TvCfgTgtOp {
    kind: u16,
    bin_op: u16,
    dst_or_slot: u16,
    src1: u16,
    src2_or_dst2: u16,
    par_src2: u16,
    imm: u64,
}

#[derive(Clone, Copy)]
struct TvCfgTgtBlk {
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
struct TvCfgLocEq {
    loc_id: u32,
    val_tag: u32,
    val_data: u64,
}

struct TvCfgBuilder {
    arity: usize,
    abs_env: [(u32, u64); 46],
    slot_loc: BTreeMap<usize, TvCfgLoc>,
    cs_saved: Vec<(u16, u16)>,
    protected_cs: [bool; 14],
    next_synth_var: u32,
    max_used_slots: u16,
    src_blocks: Vec<TvCfgSrcBlk>,
    tgt_blocks: Vec<TvCfgTgtBlk>,
    entry_spans: Vec<(u32, u32)>,
    src_ops: Vec<TvCfgSrcOp>,
    tgt_ops: Vec<TvCfgTgtOp>,
    entry_eqs: Vec<TvCfgLocEq>,
    cur_src_start: u32,
    cur_tgt_start: u32,
    covered_stmts: usize,
    budget_hit: bool,
}

impl TvCfgBuilder {
    fn new(arity: usize, plan: &RegAllocPlan, max_existing_slot: usize) -> Result<Self, CallError> {
        if arity > TV_CFG_ABI_ARGS.len() {
            return Err(CallError::new(
                "E_FAST_TV_ARITY_EXCEEDED",
                format!(
                    "TV CFG witness arity {arity} exceeds System V AMD64 limit ({})",
                    TV_CFG_ABI_ARGS.len()
                ),
            ));
        }
        let mut abs_env = [(0u32, 0u64); 46];
        for (a, &reg_id) in TV_CFG_ABI_ARGS.iter().take(arity).enumerate() {
            abs_env[usize::from(reg_id)] = (1, a as u64);
        }
        for &cs in &TV_CFG_CALLEE_SAVED {
            abs_env[usize::from(cs)] = (2, u64::from(cs));
        }

        let mut protected_cs = [false; 14];
        for &cs in &TV_CFG_CALLEE_SAVED {
            protected_cs[usize::from(cs)] = true;
        }

        let mut used_cs_ids = BTreeSet::new();
        for &r in &plan.used_callee_regs {
            let cid = tv_cfg_reg_id(r).ok_or_else(|| {
                CallError::new(
                    "E_FAST_TV_UNMODELED_REG",
                    format!(
                        "TV CFG witness cannot model callee-saved register {} (not in tv_cfg_regalloc 14-reg model; refusing fake stack-slot lie)",
                        r.name()
                    ),
                )
            })?;
            if TV_CFG_CALLEE_SAVED.contains(&cid) {
                used_cs_ids.insert(cid);
            }
        }
        // Also ensure any callee-saved reg appearing in `plan.homes` is saved!
        for &h in plan.homes.values() {
            if let Home::Reg(r) = h {
                let cid = tv_cfg_reg_id(r).ok_or_else(|| {
                    CallError::new(
                        "E_FAST_TV_UNMODELED_REG",
                        format!(
                            "TV CFG witness cannot model allocated register {} (not in tv_cfg_regalloc 14-reg model; refusing fake stack-slot lie)",
                            r.name()
                        ),
                    )
                })?;
                if TV_CFG_CALLEE_SAVED.contains(&cid) {
                    used_cs_ids.insert(cid);
                }
            }
        }

        let mut cs_saved = Vec::new();
        let mut next_stack_slot = 0u16;
        for cid in used_cs_ids {
            if next_stack_slot >= 32 {
                return Err(CallError::new(
                    "E_FAST_TV_SPILL_BUDGET_EXCEEDED",
                    "TV CFG witness exceeded 32-slot stack budget while reserving callee-saved slots",
                ));
            }
            cs_saved.push((cid, next_stack_slot));
            protected_cs[usize::from(cid)] = false;
            next_stack_slot += 1;
        }

        let mut stack_off_to_slot: BTreeMap<u32, u16> = BTreeMap::new();
        let mut slot_loc = BTreeMap::new();
        for (&s, &h) in &plan.homes {
            match h {
                Home::Reg(r) => {
                    let cid = tv_cfg_reg_id(r).ok_or_else(|| {
                        CallError::new(
                            "E_FAST_TV_UNMODELED_REG",
                            format!(
                                "TV CFG witness cannot model register {} for slot {s}",
                                r.name()
                            ),
                        )
                    })?;
                    slot_loc.insert(s, TvCfgLoc::Reg(cid));
                }
                Home::Stack(off) => {
                    if let Some(&sl) = stack_off_to_slot.get(&off) {
                        slot_loc.insert(s, TvCfgLoc::Slot(sl));
                    } else if next_stack_slot < 32 {
                        let sl = next_stack_slot;
                        next_stack_slot += 1;
                        stack_off_to_slot.insert(off, sl);
                        slot_loc.insert(s, TvCfgLoc::Slot(sl));
                    } else {
                        return Err(CallError::new(
                            "E_FAST_TV_SPILL_BUDGET_EXCEEDED",
                            format!(
                                "TV CFG witness requires > 32 stack spill slots (slot {s}, offset {off}); refusing to silently alias onto scratch r11"
                            ),
                        ));
                    }
                }
            }
        }

        Ok(Self {
            arity,
            abs_env,
            slot_loc,
            cs_saved,
            protected_cs,
            next_synth_var: (max_existing_slot as u32).saturating_add(1024),
            max_used_slots: 0,
            src_blocks: Vec::new(),
            tgt_blocks: Vec::new(),
            entry_spans: Vec::new(),
            src_ops: Vec::new(),
            tgt_ops: Vec::new(),
            entry_eqs: Vec::new(),
            cur_src_start: 0,
            cur_tgt_start: 0,
            covered_stmts: 0,
            budget_hit: false,
        })
    }

    fn kill_src_var(&mut self, var: u32) {
        let v = u64::from(var);
        for slot in &mut self.abs_env {
            if slot.0 == 1 && slot.1 == v {
                *slot = (0, 0);
            }
        }
    }

    fn snapshot_eqs(&mut self) -> (u32, u32) {
        let start = self.entry_eqs.len() as u32;
        for (loc, &(tag, val)) in self.abs_env.iter().enumerate() {
            if tag != 0 && self.entry_eqs.len() < 512 {
                self.entry_eqs.push(TvCfgLocEq {
                    loc_id: loc as u32,
                    val_tag: tag,
                    val_data: val,
                });
            }
        }
        let len = (self.entry_eqs.len() as u32) - start;
        (start, len)
    }

    fn emit_spill(&mut self, slot: u16, src_reg: u16) {
        let val = self.abs_env[usize::from(src_reg)];
        debug_assert!(val.0 != 0 && slot < 32);
        self.abs_env[14 + usize::from(slot)] = val;
        self.max_used_slots = self.max_used_slots.max(slot + 1);
        self.tgt_ops.push(TvCfgTgtOp {
            kind: 2,
            bin_op: 0,
            dst_or_slot: slot,
            src1: src_reg,
            src2_or_dst2: 0,
            par_src2: 0,
            imm: 0,
        });
    }

    fn emit_reload(&mut self, dst_reg: u16, slot: u16) {
        let val = self.abs_env[14 + usize::from(slot)];
        debug_assert!(val.0 != 0 && slot < 32);
        self.abs_env[usize::from(dst_reg)] = val;
        self.max_used_slots = self.max_used_slots.max(slot + 1);
        self.tgt_ops.push(TvCfgTgtOp {
            kind: 3,
            bin_op: 0,
            dst_or_slot: dst_reg,
            src1: slot,
            src2_or_dst2: 0,
            par_src2: 0,
            imm: 0,
        });
    }

    fn emit_pure_mov(&mut self, dst: u16, src: u16) {
        if dst == src {
            return;
        }
        let val = self.abs_env[usize::from(src)];
        debug_assert!(val.0 != 0);
        self.abs_env[usize::from(dst)] = val;
        self.tgt_ops.push(TvCfgTgtOp {
            kind: 0,
            bin_op: 0,
            dst_or_slot: dst,
            src1: src,
            src2_or_dst2: 0,
            par_src2: 0,
            imm: 0,
        });
    }

    fn emit_parcopy2(&mut self, dst1: u16, src1: u16, dst2: u16, src2: u16) {
        debug_assert!(dst1 != dst2);
        let v1 = self.abs_env[usize::from(src1)];
        let v2 = self.abs_env[usize::from(src2)];
        debug_assert!(v1.0 != 0 && v2.0 != 0);
        self.abs_env[usize::from(dst1)] = v1;
        self.abs_env[usize::from(dst2)] = v2;
        self.tgt_ops.push(TvCfgTgtOp {
            kind: 5,
            bin_op: 0,
            dst_or_slot: dst1,
            src1,
            src2_or_dst2: dst2,
            par_src2: src2,
            imm: 0,
        });
    }

    fn emit_src_const(&mut self, dst_var: u32, dst_reg: u16, imm: u64) {
        self.kill_src_var(dst_var);
        self.abs_env[usize::from(dst_reg)] = (1, u64::from(dst_var));
        self.src_ops.push(TvCfgSrcOp {
            kind: 0,
            bin_op: 0,
            dst: dst_var,
            lhs: 0,
            rhs: 0,
            imm,
        });
        self.tgt_ops.push(TvCfgTgtOp {
            kind: 1,
            bin_op: 0,
            dst_or_slot: dst_reg,
            src1: 0,
            src2_or_dst2: 0,
            par_src2: 0,
            imm,
        });
    }

    fn emit_src_copy(&mut self, dst_var: u32, src_var: u32, dst_reg: u16, src_reg: u16) {
        debug_assert_eq!(self.abs_env[usize::from(src_reg)], (1, u64::from(src_var)));
        self.kill_src_var(dst_var);
        self.abs_env[usize::from(dst_reg)] = (1, u64::from(dst_var));
        self.src_ops.push(TvCfgSrcOp {
            kind: 1,
            bin_op: 0,
            dst: dst_var,
            lhs: src_var,
            rhs: 0,
            imm: 0,
        });
        self.tgt_ops.push(TvCfgTgtOp {
            kind: 0,
            bin_op: 0,
            dst_or_slot: dst_reg,
            src1: src_reg,
            src2_or_dst2: 0,
            par_src2: 0,
            imm: 0,
        });
    }

    fn emit_src_binop(
        &mut self,
        opb: u16,
        dst_var: u32,
        lhs_var: u32,
        rhs_var: u32,
        dst_reg: u16,
        lhs_reg: u16,
        rhs_reg: u16,
    ) {
        debug_assert_eq!(self.abs_env[usize::from(lhs_reg)], (1, u64::from(lhs_var)));
        debug_assert_eq!(self.abs_env[usize::from(rhs_reg)], (1, u64::from(rhs_var)));
        self.kill_src_var(dst_var);
        self.abs_env[usize::from(dst_reg)] = (1, u64::from(dst_var));
        self.src_ops.push(TvCfgSrcOp {
            kind: 2,
            bin_op: opb,
            dst: dst_var,
            lhs: lhs_var,
            rhs: rhs_var,
            imm: 0,
        });
        self.tgt_ops.push(TvCfgTgtOp {
            kind: 4,
            bin_op: opb,
            dst_or_slot: dst_reg,
            src1: lhs_reg,
            src2_or_dst2: rhs_reg,
            par_src2: 0,
            imm: 0,
        });
    }

    fn pick_temp_reg(&self, exclude: Option<u16>) -> u16 {
        if Some(TV_CFG_SCRATCH) != exclude && !self.protected_cs[usize::from(TV_CFG_SCRATCH)] {
            return TV_CFG_SCRATCH;
        }
        for r in [8u16, 7, 6, 0, 1, 2, 4, 5] {
            if Some(r) != exclude && !self.protected_cs[usize::from(r)] {
                return r;
            }
        }
        TV_CFG_SCRATCH
    }

    fn dst_target(&self, slot: usize) -> (u16, Option<u16>) {
        match self.slot_loc.get(&slot).copied() {
            Some(TvCfgLoc::Reg(r)) if !self.protected_cs[usize::from(r)] => (r, None),
            Some(TvCfgLoc::Slot(sl)) => (TV_CFG_SCRATCH, Some(sl)),
            _ => (TV_CFG_SCRATCH, None),
        }
    }

    fn ensure_var_in_reg(&mut self, slot: usize, exclude: Option<u16>) -> u16 {
        let v = slot as u64;
        // 1. Prefer its home register if it already holds `srcVar(slot)`.
        if let Some(TvCfgLoc::Reg(hr)) = self.slot_loc.get(&slot).copied() {
            if self.abs_env[usize::from(hr)] == (1, v) {
                return hr;
            }
        }
        // 2. Any register currently holding `srcVar(slot)`.
        for r in 0..14u16 {
            if self.abs_env[usize::from(r)] == (1, v) {
                return r;
            }
        }
        // 3. Reload from any stack slot holding `srcVar(slot)`.
        for sl in 0..32u16 {
            if self.abs_env[14 + usize::from(sl)] == (1, v) {
                let dst = self.pick_temp_reg(exclude);
                self.emit_reload(dst, sl);
                return dst;
            }
        }
        // 4. Materialize as `src::const(slot, 0)` so lockstep abstract state remains initialized.
        let dst = match self.slot_loc.get(&slot).copied() {
            Some(TvCfgLoc::Reg(hr))
                if Some(hr) != exclude && !self.protected_cs[usize::from(hr)] =>
            {
                hr
            }
            _ => self.pick_temp_reg(exclude),
        };
        self.emit_src_const(slot as u32, dst, 0);
        if let Some(TvCfgLoc::Slot(sl)) = self.slot_loc.get(&slot).copied() {
            self.emit_spill(sl, dst);
        }
        dst
    }

    fn has_budget(&self, extra_src: usize, extra_tgt: usize) -> bool {
        !self.budget_hit
            && self.src_ops.len() + extra_src <= 248
            && self.tgt_ops.len() + extra_tgt <= 488
    }

    fn emit_prologue(&mut self, entry_live: &BTreeSet<usize>) {
        // Block 0: inserted prologue block anchored to src_0 (`rank = 1`)
        let span0 = self.snapshot_eqs();
        self.entry_spans.push(span0);
        let t_start = self.tgt_ops.len() as u32;

        // 1. Spill all used callee-saved registers
        let cs_list = self.cs_saved.clone();
        for (cs_reg, sl) in cs_list {
            self.emit_spill(sl, cs_reg);
        }

        // 2. Move live entry arguments into their allocated homes
        let mut reg_moves: Vec<(u16, u16)> = Vec::new();
        for (a, &src_r) in TV_CFG_ABI_ARGS.iter().enumerate().take(self.arity) {
            if !entry_live.contains(&a) {
                continue;
            }
            match self.slot_loc.get(&a).copied() {
                Some(TvCfgLoc::Slot(sl)) => self.emit_spill(sl, src_r),
                Some(TvCfgLoc::Reg(dst_r)) if dst_r != src_r => reg_moves.push((dst_r, src_r)),
                _ => {}
            }
        }
        // Parallel move scheduling (using `parCopy2` for 2-cycles!)
        let mut pending = reg_moves;
        while !pending.is_empty() {
            if let Some(pos) = pending
                .iter()
                .position(|&(d, _)| !pending.iter().any(|&(_, s)| s == d))
            {
                let (d, s) = pending.remove(pos);
                self.emit_pure_mov(d, s);
            } else if pending.len() >= 2 {
                // Check for a 2-cycle `(a <- b, b <- a)` -> emit native `parCopy2`!
                let (d0, s0) = pending[0];
                if let Some(p2) = pending.iter().position(|&(d, s)| d == s0 && s == d0) {
                    pending.remove(p2);
                    pending.remove(0);
                    self.emit_parcopy2(d0, s0, s0, d0);
                } else {
                    // Break longer cycle via scratch `R11`
                    self.emit_pure_mov(TV_CFG_SCRATCH, s0);
                    pending[0].1 = TV_CFG_SCRATCH;
                }
            } else {
                let (d, s) = pending.remove(0);
                self.emit_pure_mov(d, s);
            }
        }

        let t_len = (self.tgt_ops.len() as u32) - t_start;
        self.tgt_blocks.push(TvCfgTgtBlk {
            ops_start: t_start,
            ops_len: t_len,
            term_kind: 0, // jmp to tgt_1
            cmp_op: 0,
            lhs_reg: 0,
            rhs_reg: 0,
            then_or_jmp: 1,
            else_blk: 0,
            origin_kind: 1, // inserted
            origin_src: 0,
            origin_rank: 1,
        });

        // Start tgt_1 (fromSrc, origin_src = 0)
        let span1 = self.snapshot_eqs();
        self.entry_spans.push(span1);
        self.cur_src_start = self.src_ops.len() as u32;
        self.cur_tgt_start = self.tgt_ops.len() as u32;
    }

    fn maybe_split_block(&mut self) {
        if self.src_blocks.len() >= 28 || self.tgt_blocks.len() >= 29 || self.entry_eqs.len() >= 450
        {
            return;
        }
        let s_len = (self.src_ops.len() as u32) - self.cur_src_start;
        let t_len = (self.tgt_ops.len() as u32) - self.cur_tgt_start;
        if s_len == 0 && t_len == 0 {
            return;
        }
        let cur_src_id = self.src_blocks.len() as u32;
        let next_src_id = cur_src_id + 1;
        let next_tgt_id = (self.tgt_blocks.len() as u32) + 1;
        self.src_blocks.push(TvCfgSrcBlk {
            ops_start: self.cur_src_start,
            ops_len: s_len,
            term_kind: 0,
            cmp_op: 0,
            lhs_or_ret: 0,
            rhs: 0,
            then_or_jmp: next_src_id,
            else_blk: 0,
        });
        self.tgt_blocks.push(TvCfgTgtBlk {
            ops_start: self.cur_tgt_start,
            ops_len: t_len,
            term_kind: 0,
            cmp_op: 0,
            lhs_reg: 0,
            rhs_reg: 0,
            then_or_jmp: next_tgt_id,
            else_blk: 0,
            origin_kind: 0,
            origin_src: cur_src_id as u16,
            origin_rank: 0,
        });
        let span = self.snapshot_eqs();
        self.entry_spans.push(span);
        self.cur_src_start = self.src_ops.len() as u32;
        self.cur_tgt_start = self.tgt_ops.len() as u32;
    }

    fn walk_stmts(&mut self, stmts: &[FastStmt]) {
        for s in stmts {
            if self.budget_hit {
                return;
            }
            match s {
                FastStmt::SetConst { dst, imm } => {
                    if !self.has_budget(1, 2) {
                        self.budget_hit = true;
                        return;
                    }
                    let (dr, sp) = self.dst_target(*dst);
                    self.emit_src_const(*dst as u32, dr, *imm);
                    if let Some(sl) = sp {
                        self.emit_spill(sl, dr);
                    }
                    self.covered_stmts += 1;
                }
                FastStmt::Copy { dst, src } => {
                    if !self.has_budget(2, 4) {
                        self.budget_hit = true;
                        return;
                    }
                    let sr = self.ensure_var_in_reg(*src, None);
                    let (dr, sp) = self.dst_target(*dst);
                    self.emit_src_copy(*dst as u32, *src as u32, dr, sr);
                    if let Some(sl) = sp {
                        self.emit_spill(sl, dr);
                    }
                    self.covered_stmts += 1;
                }
                FastStmt::BinOp { op, dst, lhs, rhs } => {
                    if !self.has_budget(3, 6) {
                        self.budget_hit = true;
                        return;
                    }
                    if let Some(opb) = tv_cfg_binop_code(*op) {
                        let lr = self.ensure_var_in_reg(*lhs, None);
                        let rr = if lhs == rhs {
                            lr
                        } else {
                            self.ensure_var_in_reg(*rhs, Some(lr))
                        };
                        let (dr, sp) = self.dst_target(*dst);
                        self.emit_src_binop(opb, *dst as u32, *lhs as u32, *rhs as u32, dr, lr, rr);
                        if let Some(sl) = sp {
                            self.emit_spill(sl, dr);
                        }
                    } else {
                        let (dr, sp) = self.dst_target(*dst);
                        self.emit_src_const(*dst as u32, dr, 0);
                        if let Some(sl) = sp {
                            self.emit_spill(sl, dr);
                        }
                    }
                    self.covered_stmts += 1;
                }
                FastStmt::Alu32 { op, dst, lhs, rhs } => {
                    if !self.has_budget(3, 6) {
                        self.budget_hit = true;
                        return;
                    }
                    let opb = tv_cfg_alu32_code(*op);
                    let lr = self.ensure_var_in_reg(*lhs, None);
                    let rr = if lhs == rhs {
                        lr
                    } else {
                        self.ensure_var_in_reg(*rhs, Some(lr))
                    };
                    let (dr, sp) = self.dst_target(*dst);
                    self.emit_src_binop(opb, *dst as u32, *lhs as u32, *rhs as u32, dr, lr, rr);
                    if let Some(sl) = sp {
                        self.emit_spill(sl, dr);
                    }
                    self.covered_stmts += 1;
                }
                FastStmt::BinOpImm { op, dst, lhs, imm } => {
                    if !self.has_budget(3, 6) {
                        self.budget_hit = true;
                        return;
                    }
                    if let Some(opb) = tv_cfg_binop_code(*op) {
                        let lr = self.ensure_var_in_reg(*lhs, None);
                        let imm_reg = self.pick_temp_reg(Some(lr));
                        let imm_var = self.next_synth_var;
                        self.next_synth_var = self.next_synth_var.saturating_add(1);
                        self.emit_src_const(imm_var, imm_reg, *imm);
                        let (dr, sp) = self.dst_target(*dst);
                        self.emit_src_binop(opb, *dst as u32, *lhs as u32, imm_var, dr, lr, imm_reg);
                        if let Some(sl) = sp {
                            self.emit_spill(sl, dr);
                        }
                    } else {
                        let (dr, sp) = self.dst_target(*dst);
                        self.emit_src_const(*dst as u32, dr, 0);
                        if let Some(sl) = sp {
                            self.emit_spill(sl, dr);
                        }
                    }
                    self.covered_stmts += 1;
                }
                FastStmt::IfNz {
                    then_body,
                    else_body,
                    ..
                } => {
                    self.maybe_split_block();
                    self.walk_stmts(then_body);
                    if !else_body.is_empty() && !self.budget_hit {
                        self.maybe_split_block();
                        self.walk_stmts(else_body);
                    }
                }
                FastStmt::ForLoop {
                    iter_slot,
                    countdown_slot,
                    body,
                    ..
                } => {
                    self.maybe_split_block();
                    if self.has_budget(1, 2) {
                        let init_s = countdown_slot.unwrap_or(*iter_slot);
                        let (dr, sp) = self.dst_target(init_s);
                        self.emit_src_const(init_s as u32, dr, 0);
                        if let Some(sl) = sp {
                            self.emit_spill(sl, dr);
                        }
                    }
                    self.walk_stmts(body);
                }
                FastStmt::Store { .. } | FastStmt::BreakIf { .. } => {
                    self.covered_stmts += 1;
                }
                other => {
                    let mut defs = Vec::new();
                    collect_stmt_defs(other, &mut defs);
                    for d in defs {
                        if !self.has_budget(1, 2) {
                            self.budget_hit = true;
                            return;
                        }
                        let (dr, sp) = self.dst_target(d);
                        self.emit_src_const(d as u32, dr, 0);
                        if let Some(sl) = sp {
                            self.emit_spill(sl, dr);
                        }
                    }
                    self.covered_stmts += 1;
                }
            }
        }
    }

    fn finish_ret(mut self, ret_slot: usize) -> (FastTvWitness, usize, usize, usize, usize) {
        // Ensure `ret_slot` is placed in `REG_RAX (0)`
        let rv = ret_slot as u64;
        if self.abs_env[0] != (1, rv) {
            if let Some(r) = (0..14u16).find(|&r| self.abs_env[usize::from(r)] == (1, rv)) {
                self.emit_pure_mov(0, r);
            } else if let Some(sl) =
                (0..32u16).find(|&sl| self.abs_env[14 + usize::from(sl)] == (1, rv))
            {
                self.emit_reload(0, sl);
            } else {
                self.emit_src_const(ret_slot as u32, 0, 0);
            }
        }
        // Restore every spilled callee-saved register (none of them is RAX = 0!)
        let cs_list = self.cs_saved.clone();
        for (cs_reg, sl) in cs_list {
            self.emit_reload(cs_reg, sl);
        }

        let cur_src_id = self.src_blocks.len() as u32;
        let s_len = (self.src_ops.len() as u32) - self.cur_src_start;
        let t_len = (self.tgt_ops.len() as u32) - self.cur_tgt_start;
        self.src_blocks.push(TvCfgSrcBlk {
            ops_start: self.cur_src_start,
            ops_len: s_len,
            term_kind: 2, // ret
            cmp_op: 0,
            lhs_or_ret: ret_slot as u32,
            rhs: 0,
            then_or_jmp: 0,
            else_blk: 0,
        });
        self.tgt_blocks.push(TvCfgTgtBlk {
            ops_start: self.cur_tgt_start,
            ops_len: t_len,
            term_kind: 2, // ret
            cmp_op: 0,
            lhs_reg: 0,
            rhs_reg: 0,
            then_or_jmp: 0,
            else_blk: 0,
            origin_kind: 0, // fromSrc
            origin_src: cur_src_id as u16,
            origin_rank: 0,
        });

        let peak_stack_bytes = u64::from(self.max_used_slots) * 8;
        let mut buf = vec![0u8; FAST_TV_WITNESS_BYTES];
        tv_put_u64(&mut buf, 0, TV_CFG_MAGIC);
        tv_put_u64(&mut buf, 8, self.arity as u64);
        tv_put_u64(&mut buf, 16, 0); // src_entry
        tv_put_u64(&mut buf, 24, 0); // tgt_entry
        tv_put_u64(&mut buf, 32, self.src_blocks.len() as u64);
        tv_put_u64(&mut buf, 40, self.tgt_blocks.len() as u64);
        tv_put_u64(&mut buf, 48, peak_stack_bytes);
        let counts = (self.src_ops.len() as u64)
            | ((self.tgt_ops.len() as u64) << 16)
            | ((self.entry_eqs.len() as u64) << 32);
        tv_put_u64(&mut buf, 56, counts);

        for (i, sb) in self.src_blocks.iter().enumerate() {
            let b = 64 + i * 32;
            tv_put_u32(&mut buf, b, sb.ops_start);
            tv_put_u32(&mut buf, b + 4, sb.ops_len);
            tv_put_u16(&mut buf, b + 8, sb.term_kind);
            tv_put_u16(&mut buf, b + 10, sb.cmp_op);
            tv_put_u32(&mut buf, b + 12, sb.lhs_or_ret);
            tv_put_u32(&mut buf, b + 16, sb.rhs);
            tv_put_u32(&mut buf, b + 20, sb.then_or_jmp);
            tv_put_u32(&mut buf, b + 24, sb.else_blk);
            tv_put_u32(&mut buf, b + 28, 0);
        }
        for (i, tb) in self.tgt_blocks.iter().enumerate() {
            let b = 1088 + i * 32;
            tv_put_u32(&mut buf, b, tb.ops_start);
            tv_put_u32(&mut buf, b + 4, tb.ops_len);
            tv_put_u16(&mut buf, b + 8, tb.term_kind);
            tv_put_u16(&mut buf, b + 10, tb.cmp_op);
            tv_put_u16(&mut buf, b + 12, tb.lhs_reg);
            tv_put_u16(&mut buf, b + 14, tb.rhs_reg);
            tv_put_u32(&mut buf, b + 16, tb.then_or_jmp);
            tv_put_u32(&mut buf, b + 20, tb.else_blk);
            tv_put_u16(&mut buf, b + 24, tb.origin_kind);
            tv_put_u16(&mut buf, b + 26, tb.origin_src);
            tv_put_u32(&mut buf, b + 28, tb.origin_rank);
        }
        for (i, &(st, ln)) in self.entry_spans.iter().enumerate() {
            let b = 2112 + i * 8;
            tv_put_u32(&mut buf, b, st);
            tv_put_u32(&mut buf, b + 4, ln);
        }
        for (i, op) in self.src_ops.iter().enumerate() {
            let b = 2368 + i * 24;
            tv_put_u16(&mut buf, b, op.kind);
            tv_put_u16(&mut buf, b + 2, op.bin_op);
            tv_put_u32(&mut buf, b + 4, op.dst);
            tv_put_u32(&mut buf, b + 8, op.lhs);
            tv_put_u32(&mut buf, b + 12, op.rhs);
            tv_put_u64(&mut buf, b + 16, op.imm);
        }
        for (i, op) in self.tgt_ops.iter().enumerate() {
            let b = 8512 + i * 24;
            tv_put_u16(&mut buf, b, op.kind);
            tv_put_u16(&mut buf, b + 2, op.bin_op);
            tv_put_u16(&mut buf, b + 4, op.dst_or_slot);
            tv_put_u16(&mut buf, b + 6, op.src1);
            tv_put_u16(&mut buf, b + 8, op.src2_or_dst2);
            tv_put_u16(&mut buf, b + 10, op.par_src2);
            tv_put_u32(&mut buf, b + 12, 0);
            tv_put_u64(&mut buf, b + 16, op.imm);
        }
        for (i, eq) in self.entry_eqs.iter().enumerate() {
            let b = 20_800 + i * 16;
            tv_put_u32(&mut buf, b, eq.loc_id);
            tv_put_u32(&mut buf, b + 4, eq.val_tag);
            tv_put_u64(&mut buf, b + 8, eq.val_data);
        }

        let witness = FastTvWitness {
            checker: FastTvCheckerKind::CfgRegAlloc,
            bytes: buf,
            witness_len: FAST_TV_WITNESS_BYTES as u64,
            ends_in_ret: true,
        };
        (
            witness,
            self.src_ops.len(),
            self.tgt_ops.len(),
            self.tgt_blocks.len(),
            self.covered_stmts,
        )
    }
}

fn encode_peep_batch_buf(host_isa_features: u64, rules: &[PeepRuleRec]) -> FastTvWitness {
    let mut buf = vec![0u8; FAST_TV_WITNESS_BYTES];
    tv_put_u64(&mut buf, 0, TV_PEEP_MAGIC);
    tv_put_u64(&mut buf, 8, rules.len() as u64);
    tv_put_u64(&mut buf, 16, host_isa_features);
    tv_put_u64(&mut buf, 24, 0);

    for (idx, r) in rules.iter().enumerate() {
        let rb = 32 + idx * 120;
        tv_put_u16(&mut buf, rb, r.rule_kind);
        tv_put_u16(&mut buf, rb + 2, r.subform);
        tv_put_u16(&mut buf, rb + 4, r.live_out_regs);
        tv_put_u8(&mut buf, rb + 6, r.flags_live_out);
        tv_put_u8(&mut buf, rb + 7, r.before.len() as u8);
        tv_put_u8(&mut buf, rb + 8, u8::from(r.after.is_some()));

        for (i, ins) in r.before.iter().enumerate() {
            let ib = rb + 16 + i * 16;
            tv_put_u16(&mut buf, ib, ins.opcode);
            tv_put_u8(&mut buf, ib + 2, ins.width);
            tv_put_u8(&mut buf, ib + 3, ins.dst);
            tv_put_u8(&mut buf, ib + 4, ins.src1);
            tv_put_u8(&mut buf, ib + 5, ins.src2);
            tv_put_u8(&mut buf, ib + 6, ins.scale);
            tv_put_u8(&mut buf, ib + 7, ins.pad);
            tv_put_u64(&mut buf, ib + 8, ins.imm);
        }
        if let Some(a) = r.after {
            let ab = rb + 96;
            tv_put_u16(&mut buf, ab, a.opcode);
            tv_put_u8(&mut buf, ab + 2, a.width);
            tv_put_u8(&mut buf, ab + 3, a.dst);
            tv_put_u8(&mut buf, ab + 4, a.src1);
            tv_put_u8(&mut buf, ab + 5, a.src2);
            tv_put_u8(&mut buf, ab + 6, a.scale);
            tv_put_u8(&mut buf, ab + 7, a.pad);
            tv_put_u64(&mut buf, ab + 8, a.imm);
        }
        tv_put_u64(&mut buf, rb + 112, r.rule_isa_req);
    }

    FastTvWitness {
        checker: FastTvCheckerKind::PeepholeEquiv,
        bytes: buf,
        witness_len: FAST_TV_WITNESS_BYTES as u64,
        ends_in_ret: false,
    }
}

/// Encode up to 255 structured [`AutoVecTvWitness`] records into the exact wire format expected
/// by `kernels/verify/tv_autovec_equiv.nssa`.
pub fn encode_autovec_tv_batch(
    host_isa_features: u64,
    records: &[AutoVecTvWitness],
) -> FastTvWitness {
    let clamped_len = records.len().min(TV_AUTOVEC_MAX_RECORDS_PER_BATCH);
    let mut buf = vec![0u8; FAST_TV_WITNESS_BYTES];
    tv_put_u64(&mut buf, 0, TV_AUTOVEC_MAGIC);
    tv_put_u64(&mut buf, 8, TV_AUTOVEC_VERSION);
    tv_put_u64(&mut buf, 16, clamped_len as u64);
    tv_put_u64(&mut buf, 24, host_isa_features);
    tv_put_u64(&mut buf, 32, 0);
    tv_put_u64(&mut buf, 40, 0);
    tv_put_u64(&mut buf, 48, 0);
    tv_put_u64(&mut buf, 56, 0);

    for (idx, r) in records.iter().take(clamped_len).enumerate() {
        let rb = TV_AUTOVEC_HEADER_BYTES + idx * TV_AUTOVEC_RECORD_BYTES;
        tv_put_u64(&mut buf, rb, r.kind);
        tv_put_u64(&mut buf, rb + 8, r.stride);
        tv_put_u64(&mut buf, rb + 16, r.lane_width);
        tv_put_u64(&mut buf, rb + 24, r.opcode);
        tv_put_u64(&mut buf, rb + 32, r.monoid_op);
        tv_put_u64(&mut buf, rb + 40, r.monoid_identity);
        tv_put_u64(&mut buf, rb + 48, r.monoid_assoc_flag);
        tv_put_u64(&mut buf, rb + 56, r.loop_carried_dep_flags);
        tv_put_u64(&mut buf, rb + 64, r.unsafe_cf_flags);
        tv_put_u64(&mut buf, rb + 72, r.tail_bound);
        tv_put_u64(&mut buf, rb + 80, r.in_buf_id);
        tv_put_u64(&mut buf, rb + 88, r.out_buf_id);
        let packed_meta = u64::from(r.stream_count)
            | (u64::from(r.swar_step) << 8)
            | (u64::from(r.has_scalar_tail) << 16)
            | (u64::from(r.vec_chunk_bytes) << 24)
            | (u64::from(r.trip_min_vec) << 32)
            | (u64::from(r.disjoint_flag) << 40)
            | (u64::from(r.store_count) << 48)
            | (u64::from(r.pre_break_count) << 56);
        tv_put_u64(&mut buf, rb + 96, packed_meta);
        tv_put_u64(&mut buf, rb + 104, r.record_isa_req);
        let slots_packed = u64::from(r.cursor_slot) | (u64::from(r.acc_slot) << 32);
        tv_put_u64(&mut buf, rb + 112, slots_packed);
        tv_put_u64(&mut buf, rb + 120, 0);
    }

    let active_len = TV_AUTOVEC_HEADER_BYTES + clamped_len * TV_AUTOVEC_RECORD_BYTES;
    FastTvWitness {
        checker: FastTvCheckerKind::AutoVecEquiv,
        bytes: buf,
        witness_len: active_len as u64,
        ends_in_ret: false,
    }
}

/// Evaluate a serialized [`FastTvWitness`] (`AutoVecEquiv`) against a parsed
/// `kernels/verify/tv_autovec_equiv.nssa` program using the reference `StoreWorld` interpreter.
///
/// Returns `Ok(1)` when valid and `Ok(negative_code)` when rejected.
pub fn verify_autovec_tv_witness_eval(
    checker_prog: &StoreWorldSsaProgram,
    witness: &FastTvWitness,
) -> Result<i64, CallError> {
    if witness.checker != FastTvCheckerKind::AutoVecEquiv {
        return Err(CallError::new(
            "E_AUTOVEC_TV_WRONG_CHECKER",
            "expected FastTvCheckerKind::AutoVecEquiv witness",
        ));
    }
    if witness.bytes.len() != FAST_TV_WITNESS_BYTES {
        return Err(CallError::new(
            "E_AUTOVEC_TV_BAD_BUF_LEN",
            "auto-vec TV witness buffer must be exactly 32768 bytes",
        ));
    }
    const WITNESS_BASE: u64 = 0x10_0000;
    const WORK_BASE: u64 = 0x20_0000;
    let mut mem = BTreeMap::new();
    for (i, &b) in witness.bytes.iter().enumerate() {
        mem.insert(WITNESS_BASE + i as u64, b);
    }
    for i in 0..4096u64 {
        mem.insert(WORK_BASE + i, 0xA5);
    }
    let rc = eval_store_world_ssa(
        checker_prog,
        [WITNESS_BASE, WORK_BASE, witness.witness_len, 0],
        &mut mem,
    )?;
    Ok(rc as i64)
}

fn collect_autovec_tv_records(stmts: &[FastStmt], out: &mut Vec<AutoVecTvWitness>) {
    for stmt in stmts {
        match stmt {
            FastStmt::IfNz {
                cond: _,
                then_body,
                else_body,
            } => {
                collect_autovec_tv_records(then_body, out);
                collect_autovec_tv_records(else_body, out);
            }
            FastStmt::ForLoop {
                count_slot: _,
                iter_slot: _,
                countdown_slot: _,
                autovec,
                body,
            } => {
                if let Some(plan) = autovec {
                    match plan {
                        AutoVecPlan::ByteScan {
                            cursor_slot,
                            stride,
                            pre_breaks,
                            bounds_guard: _,
                            streams,
                        } => {
                            let stream_count = u8::try_from(streams.len()).unwrap_or(u8::MAX);
                            let in_buf_id = streams
                                .first()
                                .map(|s| s.base as u64)
                                .unwrap_or(0);
                            let pre_break_count =
                                u8::try_from(pre_breaks.len()).unwrap_or(u8::MAX);
                            out.push(AutoVecTvWitness {
                                kind: 1,
                                stride: 1,
                                lane_width: 32,
                                opcode: u64::from(stream_count),
                                monoid_op: 0,
                                monoid_identity: 0,
                                monoid_assoc_flag: 0,
                                loop_carried_dep_flags: 0,
                                unsafe_cf_flags: 0,
                                tail_bound: 32,
                                in_buf_id,
                                out_buf_id: u64::MAX,
                                stream_count,
                                swar_step: *stride,
                                has_scalar_tail: 1,
                                vec_chunk_bytes: 32,
                                trip_min_vec: 32,
                                disjoint_flag: 1,
                                store_count: 0,
                                pre_break_count,
                                record_isa_req: TV_AUTOVEC_HOST_ISA_AVX2,
                                cursor_slot: u32::try_from(*cursor_slot).unwrap_or(u32::MAX),
                                acc_slot: u32::MAX,
                            });
                        }
                        AutoVecPlan::ByteSum {
                            cursor_slot,
                            base,
                            disp: _,
                            acc_slot,
                            is_u32,
                            weight_imm: _,
                            shift_imm: _,
                        } => {
                            let lane_width = if *is_u32 { 8 } else { 4 };
                            let opcode = if *is_u32 { 4 } else { 3 };
                            let monoid_op = if *is_u32 { 2 } else { 1 };
                            out.push(AutoVecTvWitness {
                                kind: 2,
                                stride: 1,
                                lane_width,
                                opcode,
                                monoid_op,
                                monoid_identity: 0,
                                monoid_assoc_flag: 1,
                                loop_carried_dep_flags: 0,
                                unsafe_cf_flags: 0,
                                tail_bound: lane_width,
                                in_buf_id: *base as u64,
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
                                cursor_slot: u32::try_from(*cursor_slot).unwrap_or(u32::MAX),
                                acc_slot: u32::try_from(*acc_slot).unwrap_or(u32::MAX),
                            });
                        }
                    }
                }
                collect_autovec_tv_records(body, out);
            }
            _ => {}
        }
    }
}

fn build_tv_witness_bundle(
    stmts: &[FastStmt],
    arity: usize,
    ret_slot: usize,
    entry_live: &BTreeSet<usize>,
    plan: &RegAllocPlan,
    peep_rules: &[PeepRuleRec],
    text_bytes: &[u8],
) -> Result<FastTvWitnessBundle, CallError> {
    if text_bytes.is_empty() {
        return Err(CallError::new(
            "E_FAST_TV_EMPTY_TEXT",
            "cannot build TV witness bundle for empty machine code bytes",
        ));
    }
    let text_bytes_len = text_bytes.len();
    let text_bytes_blake3 = blake3::hash(text_bytes).to_hex().to_string();
    let pcc_text_blake3 = hash_pcc_text_bytes(text_bytes);

    let max_slot = plan
        .homes
        .keys()
        .copied()
        .max()
        .unwrap_or(0)
        .max(ret_slot)
        .max(arity);
    let mut cfg_b = TvCfgBuilder::new(arity, plan, max_slot)?;
    cfg_b.emit_prologue(entry_live);
    cfg_b.walk_stmts(stmts);
    let (cfg_w, cfg_src_ops, cfg_tgt_ops, cfg_blocks, covered_stmts) = cfg_b.finish_ret(ret_slot);

    let mut autovec_records = Vec::new();
    collect_autovec_tv_records(stmts, &mut autovec_records);
    let mut autovec_byte_scans = 0usize;
    let mut autovec_vec_reductions = 0usize;
    for rec in &autovec_records {
        match rec.kind {
            1 => autovec_byte_scans += 1,
            2 => autovec_vec_reductions += 1,
            _ => {}
        }
    }
    let mut autovec = Vec::new();
    for chunk in autovec_records.chunks(TV_AUTOVEC_MAX_RECORDS_PER_BATCH) {
        if !chunk.is_empty() {
            autovec.push(encode_autovec_tv_batch(TV_AUTOVEC_HOST_ISA_AVX2, chunk));
        }
    }

    let mut stats = FastTvWitnessStats {
        cfg_windows: 1,
        cfg_ret_windows: 1,
        cfg_src_ops,
        cfg_tgt_ops,
        cfg_blocks,
        cfg_covered_stmts: covered_stmts,
        cfg_total_stmts: stmt_count_fast(stmts),
        peephole_batches: 0,
        peephole_rules: peep_rules.len(),
        peephole_mov0: 0,
        peephole_lea: 0,
        peephole_rot: 0,
        peephole_andn: 0,
        peephole_deadmov: 0,
        autovec_batches: autovec.len(),
        autovec_records: autovec_records.len(),
        autovec_byte_scans,
        autovec_vec_reductions,
    };

    for r in peep_rules {
        match r.rule_kind {
            1 => stats.peephole_mov0 += 1,
            2 => stats.peephole_lea += 1,
            3 => stats.peephole_rot += 1,
            4 => stats.peephole_andn += 1,
            5 => stats.peephole_deadmov += 1,
            _ => {}
        }
    }

    let mut peephole = Vec::new();
    // Host ISA bits: bit 0 = BMI1, bit 1 = BMI2 -> 0x3
    for chunk in peep_rules.chunks(256) {
        if !chunk.is_empty() {
            peephole.push(encode_peep_batch_buf(0x3, chunk));
        }
    }
    stats.peephole_batches = peephole.len();

    Ok(FastTvWitnessBundle {
        cfg_regalloc: vec![cfg_w],
        peephole,
        autovec,
        autovec_records,
        stats,
        text_bytes_len,
        text_bytes_blake3,
        pcc_text_blake3,
    })
}

/// Parse `.nssa` source and compile via [`compile_store_world_fast`].
pub fn compile_store_world_ssa_fast(
    src: &str,
    registry: &CalleeRegistry,
) -> Result<FastCompiledArtifact, CallError> {
    let prog = parse_store_world_ssa(src, registry)?;
    compile_store_world_fast(&prog)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn belady_stack_off_of_fails_closed_when_spill_slot_missing() {
        let mut homes = BTreeMap::new();
        homes.insert(0, Home::Stack(0));
        homes.insert(1, Home::Reg(Reg::Rax));
        let plan = RegAllocPlan {
            homes,
            belady_spill_slots: BTreeMap::new(),
            used_callee_regs: Vec::new(),
            frame_bytes: 16,
            allow_rbp: true,
        };
        let cache = BeladyCache::from_live_in(&BTreeSet::new(), &plan);
        assert_eq!(cache.stack_off_of(0, &plan).expect("stack home"), 0);
        let err_reg = cache
            .stack_off_of(1, &plan)
            .expect_err("Home::Reg without belady_spill_slots must fail closed, never alias [rsp+0]");
        assert_eq!(err_reg.code, "E_FAST_MISSING_BELADY_SPILL_SLOT");
        let err_none = cache
            .stack_off_of(99, &plan)
            .expect_err("unallocated slot must fail closed, never alias [rsp+0]");
        assert_eq!(err_none.code, "E_FAST_MISSING_BELADY_SPILL_SLOT");
    }

    #[test]
    fn tv_cfg_builder_rejects_unmodeled_rbp_and_over32_stack_slots_fail_closed() {
        // 1. Reg::Rbp in plan.homes must fail closed (never lied about as fake stack slot)
        let mut homes_rbp = BTreeMap::new();
        homes_rbp.insert(0, Home::Reg(Reg::Rbp));
        let plan_rbp = RegAllocPlan {
            homes: homes_rbp,
            belady_spill_slots: BTreeMap::new(),
            used_callee_regs: vec![Reg::Rbp],
            frame_bytes: 0,
            allow_rbp: true,
        };
        let err_rbp = match TvCfgBuilder::new(1, &plan_rbp, 1) {
            Ok(_) => panic!("Reg::Rbp must fail closed in TvCfgBuilder"),
            Err(e) => e,
        };
        assert_eq!(err_rbp.code, "E_FAST_TV_UNMODELED_REG");

        // 2. >32 unique stack offsets must fail closed (never silently aliased onto r11)
        let mut homes_33 = BTreeMap::new();
        for s in 0..33usize {
            homes_33.insert(s, Home::Stack((s as u32) * 8));
        }
        let plan_33 = RegAllocPlan {
            homes: homes_33,
            belady_spill_slots: BTreeMap::new(),
            used_callee_regs: Vec::new(),
            frame_bytes: 33 * 8,
            allow_rbp: false,
        };
        let err_33 = match TvCfgBuilder::new(1, &plan_33, 33) {
            Ok(_) => panic!(">32 stack slots must fail closed in TvCfgBuilder"),
            Err(e) => e,
        };
        assert_eq!(err_33.code, "E_FAST_TV_SPILL_BUDGET_EXCEEDED");
    }
}
