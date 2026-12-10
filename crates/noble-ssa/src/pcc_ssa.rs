//! Shared canonical Noble SSA memory+loop AST, parser, hashing, and PCC error types.
//!
//! Owned by `noble-ssa` so trusted `noble-pcc` and untrusted `noble-lower` share ONE canonical
//! SSA representation without creating a circular dependency.

use std::collections::{BTreeMap, BTreeSet};

use serde::{Deserialize, Serialize};

use crate::ir::blake3_domain;
use crate::ssa_surface::is_valid_noble_fn_ident;

pub const PCC_TEXT_DOMAIN: &str = "noble-pcc-text/v1";
pub const PCC_SSA_DOMAIN: &str = "noble-pcc-ssa/v1";
pub const MAX_PCC_SSA_BYTES: usize = 32_768;

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct PccElfError {
    pub code: String,
    pub message: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub lean_ms: Option<u64>,
    #[serde(default = "crate::serde_default_vec", skip_serializing_if = "Vec::is_empty")]
    pub axioms: Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub lean_output: Option<String>,
}

impl PccElfError {
    pub fn new(code: impl Into<String>, message: impl Into<String>) -> Self {
        Self {
            code: code.into(),
            message: message.into(),
            lean_ms: None,
            axioms: Vec::new(),
            lean_output: None,
        }
    }

    pub fn with_lean_details(
        mut self,
        lean_ms: u64,
        axioms: Vec<String>,
        lean_output: Option<String>,
    ) -> Self {
        self.lean_ms = Some(lean_ms);
        self.axioms = axioms;
        self.lean_output = lean_output;
        self
    }

    pub fn to_verify_json(
        &self,
        fn_name: &str,
        text_blake3: Option<&str>,
        ssa_blake3: Option<&str>,
    ) -> serde_json::Value {
        serde_json::json!({
            "status": "rejected",
            "verified": false,
            "error_code": self.code,
            "error": self.message,
            "fn_name": fn_name,
            "text_blake3": text_blake3,
            "ssa_blake3": ssa_blake3,
            "lean_ms": self.lean_ms.unwrap_or(0),
            "axioms": self.axioms,
            "lean_output": self.lean_output,
        })
    }
}

impl std::fmt::Display for PccElfError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}


pub fn bytes_to_hex(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut s = String::with_capacity((bytes.len()).saturating_mul(2));
    for &b in bytes {
        s.push(HEX[(b >> 4) as usize] as char);
        s.push(HEX[(b & 0x0f) as usize] as char);
    }
    s
}

pub fn hash_pcc_text_bytes(text_bytes: &[u8]) -> String {
    blake3_domain(PCC_TEXT_DOMAIN, text_bytes)
}

pub fn hash_pcc_ssa_source(ssa_source: &str) -> String {
    blake3_domain(PCC_SSA_DOMAIN, ssa_source.as_bytes())
}

/// Validates strict carrier grammar for function names (`^[A-Za-z_][A-Za-z0-9_]{0,63}$`).
pub fn validate_carrier_fn_name(fn_name: &str) -> Result<(), PccElfError> {
    let bytes = fn_name.as_bytes();
    if bytes.is_empty() || bytes.len() > 64 {
        return Err(PccElfError::new(
            "E_PCC_INVALID_CARRIER_SYNTAX",
            format!(
                "invalid fn_name `{fn_name}`: length {} must be in 1..=64",
                bytes.len()
            ),
        ));
    }
    let first = bytes[0];
    if !(first.is_ascii_alphabetic() || first == b'_') {
        return Err(PccElfError::new(
            "E_PCC_INVALID_CARRIER_SYNTAX",
            format!("invalid fn_name `{fn_name}`: must match ^[A-Za-z_][A-Za-z0-9_]{{0,63}}$"),
        ));
    }
    if !bytes
        .iter()
        .all(|&b| b.is_ascii_alphanumeric() || b == b'_')
    {
        return Err(PccElfError::new(
            "E_PCC_INVALID_CARRIER_SYNTAX",
            format!("invalid fn_name `{fn_name}`: must match ^[A-Za-z_][A-Za-z0-9_]{{0,63}}$"),
        ));
    }
    Ok(())
}

/// Validates strict carrier grammar for SSA identifiers (`^%[A-Za-z_][A-Za-z0-9_]{0,63}$`).
pub fn validate_carrier_ssa_ident(ident: &str) -> Result<(), PccElfError> {
    let Some(rest) = ident.strip_prefix('%') else {
        return Err(PccElfError::new(
            "E_PCC_INVALID_CARRIER_SYNTAX",
            format!("invalid SSA identifier `{ident}`: must start with `%`"),
        ));
    };
    let bytes = rest.as_bytes();
    if bytes.is_empty() || bytes.len() > 64 {
        return Err(PccElfError::new(
            "E_PCC_INVALID_CARRIER_SYNTAX",
            format!(
                "invalid SSA identifier `{ident}`: name length {} must be in 1..=64",
                bytes.len()
            ),
        ));
    }
    if !(bytes[0].is_ascii_alphabetic() || bytes[0] == b'_')
        || !bytes
            .iter()
            .all(|&b| b.is_ascii_alphanumeric() || b == b'_')
    {
        return Err(PccElfError::new(
            "E_PCC_INVALID_CARRIER_SYNTAX",
            format!("invalid SSA identifier `{ident}`: must match ^%[A-Za-z_][A-Za-z0-9_]{{0,63}}$"),
        ));
    }
    Ok(())
}


// ============================================================================
// Memory + Loop `noble-ssa` AST & Parser (`NobleMemSem`)
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PccMemParamKind {
    BufU8,
    BufWord64,
    I64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PccMemParam {
    pub id: usize,
    pub name: String,
    pub kind: PccMemParamKind,
    pub read: bool,
    pub written: bool,
    /// Largest static constant element index observed in `buf.load`/`buf.store` or constant-base
    /// `slice.load`/`slice.store` (unsigned 64-bit element index, including high-bit immediates).
    pub max_const_elem_idx: Option<u64>,
    /// True if any dynamic (non-constant) index or dynamic-base slice accesses this buffer.
    pub has_dynamic_idx: bool,
    /// Largest constant slice-base element displacement observed in `slice.view*` combined with a
    /// dynamic `slice.load*`/`slice.store*` index.
    pub max_const_slice_base_elems: u64,
    /// True if any constant `slice.view*` base offset + constant `slice.load*`/`slice.store*`
    /// element index overflowed `u64` (fails closed during checked extent derivation).
    pub const_idx_overflow: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PccMemOperand {
    Var(usize),
    Imm(i64),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PccMemBinOp {
    Add,
    Sub,
    Mul,
    Xor,
    And,
    Or,
    Shl,
    Shr,
    Lt,
    Eq,
    Ne,
    Le,
    Gt,
    Ge,
}

impl PccMemBinOp {
    pub fn lean_ctor(self) -> &'static str {
        match self {
            PccMemBinOp::Add => ".add",
            PccMemBinOp::Sub => ".sub",
            PccMemBinOp::Mul => ".mul",
            PccMemBinOp::Xor => ".xor",
            PccMemBinOp::And => ".and",
            PccMemBinOp::Or => ".or",
            PccMemBinOp::Shl => ".shl",
            PccMemBinOp::Shr => ".shr",
            PccMemBinOp::Lt => ".lt",
            PccMemBinOp::Eq => ".eq",
            PccMemBinOp::Ne => ".ne",
            PccMemBinOp::Le => ".le",
            PccMemBinOp::Gt => ".gt",
            PccMemBinOp::Ge => ".ge",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PccMemStmt {
    Bin {
        dst: usize,
        op: PccMemBinOp,
        lhs: PccMemOperand,
        rhs: PccMemOperand,
    },
    Neg {
        dst: usize,
        arg: PccMemOperand,
    },
    BufLoadU8 {
        dst: usize,
        base: PccMemOperand,
        idx: PccMemOperand,
    },
    BufStoreU8 {
        base: PccMemOperand,
        idx: PccMemOperand,
        val: PccMemOperand,
    },
    BufLoad {
        dst: usize,
        base: PccMemOperand,
        idx: PccMemOperand,
    },
    BufStore {
        base: PccMemOperand,
        idx: PccMemOperand,
        val: PccMemOperand,
    },
    SliceLoadU8 {
        dst: usize,
        base: PccMemOperand,
        len: PccMemOperand,
        idx: PccMemOperand,
    },
    SliceStoreU8 {
        base: PccMemOperand,
        len: PccMemOperand,
        idx: PccMemOperand,
        val: PccMemOperand,
    },
    SliceLoad {
        dst: usize,
        base: PccMemOperand,
        len: PccMemOperand,
        idx: PccMemOperand,
    },
    SliceStore {
        base: PccMemOperand,
        len: PccMemOperand,
        idx: PccMemOperand,
        val: PccMemOperand,
    },
    Ite {
        dst: usize,
        cond: PccMemOperand,
        then_stmts: Vec<PccMemStmt>,
        then_yield: PccMemOperand,
        else_stmts: Vec<PccMemStmt>,
        else_yield: PccMemOperand,
    },
    ForLoop {
        iter_var: usize,
        bound: PccMemOperand,
        acc_inits: Vec<(usize, PccMemOperand)>,
        body: Vec<PccMemStmt>,
        acc_yields: Vec<PccMemOperand>,
        final_dsts: Vec<usize>,
    },
}

/// Exact governing trip-count bound of a `ForLoop` (`R39-P1-3`).
///
/// Retained on every `LoopIv` and `MonotoneLoopAcc` access so literal-bound loops ALWAYS derive
/// their frame extents from `Literal(k)` and NEVER substitute another loop's `concrete_bound`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PccMemLoopBound {
    Literal(u64),
    Param(usize),
}

/// Exact provenance of an index expression used to access a buffer or slice (`R38-P1-3`, `R39-P1-3`).
///
/// Preserves parameter identity, governing loop bound (`Literal(u64)` vs `Param(usize)`), and
/// distinguishes loop-count parameters (`%n`, max index `n`, requiring `n + 1` elements) from loop
/// induction variables (`%iv < bound`, max index `bound - 1`, requiring `bound` elements) and
/// ordinary scalar `i64` parameters.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PccMemAccessOrigin {
    Const {
        elem_idx: u64,
    },
    ScalarParam {
        param_id: usize,
        offset_elems: u64,
    },
    LoopIv {
        bound: PccMemLoopBound,
        offset_elems: u64,
    },
    LoopBoundParam {
        param_id: usize,
        offset_elems: u64,
    },
    MonotoneLoopAcc {
        bound: PccMemLoopBound,
        offset_elems: u64,
    },
}

/// Exact per-access summary recorded for every `BufLoad*`, `BufStore*`, `SliceLoad*`, and
/// `SliceStore*` statement in a parsed [`PccMemFunction`] (`R38-P1-3`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PccMemAccessSummary {
    pub buf_param_id: usize,
    pub is_write: bool,
    pub elem_stride: u64,
    pub origin: PccMemAccessOrigin,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PccMemFunction {
    pub name: String,
    pub params: Vec<PccMemParam>,
    pub stmts: Vec<PccMemStmt>,
    pub ret: PccMemOperand,
    pub has_loop: bool,
    /// Optional parameter ID carrying the dynamic loop count (`iterate %n ...`).
    pub loop_bound_param: Option<usize>,
    /// Exact per-access provenance, stride, and displacement summaries for every buffer/slice
    /// load and store in `stmts` (`R38-P1-3`).
    pub accesses: Vec<PccMemAccessSummary>,
}

impl PccMemFunction {
    pub fn writable_buf_param_names(&self) -> Vec<String> {
        self.params
            .iter()
            .filter(|p| p.kind != PccMemParamKind::I64 && p.written)
            .map(|p| p.name.clone())
            .collect()
    }

    pub fn buffer_params(&self) -> Vec<&PccMemParam> {
        self.params
            .iter()
            .filter(|p| p.kind != PccMemParamKind::I64)
            .collect()
    }
}

#[derive(Clone, Debug)]
enum RawOperand {
    Var(String),
    Int(i64),
}

#[derive(Clone, Debug)]
struct SliceBinding {
    base: PccMemOperand,
    len: PccMemOperand,
    param_id: Option<usize>,
    is_u8: bool,
    /// Exact constant base offset in elements plus whether its defining constant expression wrapped `u64`.
    const_offset_elems: (u64, bool),
    /// True when `len` is dynamic (not statically known non-negative or already clamped to `Imm(0)`),
    /// so `slice.len*` must emit `Lt(len, 0)` + `Ite(..., 0, len)` matching `nssa_module.rs` (`R42-P1-E`).
    len_needs_nonneg_clamp: bool,
}

/// Statically provable index expression classification for `NobleMemSem` pre-wrap extent analysis (`R37-P1-3`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum BoundedIdxKind {
    /// Exact `BitVec 64` constant value plus whether any defining op wrapped mathematically beyond `u64`.
    Const { value: u64, wrapped: bool },
    /// Scalar `i64` parameter plus non-negative constant element offset.
    ParamOffset {
        param_id: usize,
        offset: u64,
        overflow: bool,
    },
    /// Loop induction variable plus non-negative constant element offset, carrying its governing
    /// loop bound (`R39-P1-3`).
    LoopIvOffset {
        bound: PccMemLoopBound,
        offset: u64,
        overflow: bool,
    },
    /// Candidate 0-initialized loop accumulator (`0 <= acc <= iv < bound`), verified monotone
    /// unit-step at loop close, carrying its governing loop bound (`R39-P1-3`).
    LoopAccCandidate {
        acc_id: usize,
        bound: PccMemLoopBound,
    },
}

/// Recursively determines whether a parsed `PccMemStmt` AST contains any `ForLoop`
/// (at top level or nested inside `Ite` / `ForLoop` bodies) (`R37-P2-5`).
pub fn ast_has_loop(stmts: &[PccMemStmt]) -> bool {
    stmts.iter().any(|stmt| match stmt {
        PccMemStmt::ForLoop { .. } => true,
        PccMemStmt::Ite {
            then_stmts,
            else_stmts,
            ..
        } => ast_has_loop(then_stmts) || ast_has_loop(else_stmts),
        PccMemStmt::Bin { .. }
        | PccMemStmt::Neg { .. }
        | PccMemStmt::BufLoadU8 { .. }
        | PccMemStmt::BufStoreU8 { .. }
        | PccMemStmt::BufLoad { .. }
        | PccMemStmt::BufStore { .. }
        | PccMemStmt::SliceLoadU8 { .. }
        | PccMemStmt::SliceStoreU8 { .. }
        | PccMemStmt::SliceLoad { .. }
        | PccMemStmt::SliceStore { .. } => false,
    })
}

/// Evaluates constant `PccMemBinOp` matching `NobleMemSem.evalMemBinOp` (`BitVec 64`) while also
/// reporting whether unsigned mathematical evaluation wrapped or shifted past 64 bits (`R37-P1-3`).
fn eval_const_binop(op: PccMemBinOp, a: u64, a_wrap: bool, b: u64, b_wrap: bool) -> (u64, bool) {
    match op {
        PccMemBinOp::Add => {
            let sum = (u128::from(a)).saturating_add(u128::from(b));
            (
                a.wrapping_add(b),
                a_wrap || b_wrap || sum > u128::from(u64::MAX),
            )
        }
        PccMemBinOp::Sub => (a.wrapping_sub(b), a_wrap || b_wrap || a < b),
        PccMemBinOp::Mul => {
            let prod = (u128::from(a)).saturating_mul(u128::from(b));
            (
                a.wrapping_mul(b),
                a_wrap || b_wrap || prod > u128::from(u64::MAX),
            )
        }
        PccMemBinOp::Shl => {
            let sh = u32::from((b & 63).to_le_bytes()[0]);
            let math_overflow =
                b >= 64 || (a != 0 && (u128::from(a) << sh) > u128::from(u64::MAX));
            (a.wrapping_shl(sh), a_wrap || b_wrap || math_overflow)
        }
        PccMemBinOp::Shr => {
            let sh = u32::from((b & 63).to_le_bytes()[0]);
            (a.wrapping_shr(sh), a_wrap || b_wrap || b >= 64)
        }
        PccMemBinOp::And => (a & b, a_wrap || b_wrap),
        PccMemBinOp::Or => (a | b, a_wrap || b_wrap),
        PccMemBinOp::Xor => (a ^ b, a_wrap || b_wrap),
        PccMemBinOp::Lt => (u64::from((a as i64) < (b as i64)), a_wrap || b_wrap),
        PccMemBinOp::Eq => (u64::from(a == b), a_wrap || b_wrap),
        PccMemBinOp::Ne => (u64::from(a != b), a_wrap || b_wrap),
        PccMemBinOp::Le => (u64::from((a as i64) <= (b as i64)), a_wrap || b_wrap),
        PccMemBinOp::Gt => (u64::from((a as i64) > (b as i64)), a_wrap || b_wrap),
        PccMemBinOp::Ge => (u64::from((a as i64) >= (b as i64)), a_wrap || b_wrap),
    }
}

fn eval_bounded_binop(
    op: PccMemBinOp,
    lhs: Option<BoundedIdxKind>,
    rhs: Option<BoundedIdxKind>,
) -> Option<BoundedIdxKind> {
    match (op, lhs, rhs) {
        (
            op,
            Some(BoundedIdxKind::Const {
                value: a,
                wrapped: aw,
            }),
            Some(BoundedIdxKind::Const {
                value: b,
                wrapped: bw,
            }),
        ) => {
            let (value, wrapped) = eval_const_binop(op, a, aw, b, bw);
            Some(BoundedIdxKind::Const { value, wrapped })
        }
        (
            PccMemBinOp::Add,
            Some(BoundedIdxKind::ParamOffset {
                param_id,
                offset,
                overflow,
            }),
            Some(BoundedIdxKind::Const {
                value: c,
                wrapped: cw,
            }),
        )
        | (
            PccMemBinOp::Add,
            Some(BoundedIdxKind::Const {
                value: c,
                wrapped: cw,
            }),
            Some(BoundedIdxKind::ParamOffset {
                param_id,
                offset,
                overflow,
            }),
        ) => Some(BoundedIdxKind::ParamOffset {
            param_id,
            offset: offset.wrapping_add(c),
            overflow: overflow || cw || offset.checked_add(c).is_none(),
        }),
        (
            PccMemBinOp::Add,
            Some(BoundedIdxKind::LoopIvOffset {
                bound,
                offset,
                overflow,
            }),
            Some(BoundedIdxKind::Const {
                value: c,
                wrapped: cw,
            }),
        )
        | (
            PccMemBinOp::Add,
            Some(BoundedIdxKind::Const {
                value: c,
                wrapped: cw,
            }),
            Some(BoundedIdxKind::LoopIvOffset {
                bound,
                offset,
                overflow,
            }),
        ) => Some(BoundedIdxKind::LoopIvOffset {
            bound,
            offset: offset.wrapping_add(c),
            overflow: overflow || cw || offset.checked_add(c).is_none(),
        }),
        (
            PccMemBinOp::Sub
            | PccMemBinOp::Or
            | PccMemBinOp::Xor
            | PccMemBinOp::Shl
            | PccMemBinOp::Shr,
            Some(
                k @ (BoundedIdxKind::ParamOffset { .. } | BoundedIdxKind::LoopIvOffset { .. }),
            ),
            Some(BoundedIdxKind::Const {
                value: 0,
                wrapped: false,
            }),
        ) => Some(k),
        (
            PccMemBinOp::Or | PccMemBinOp::Xor,
            Some(BoundedIdxKind::Const {
                value: 0,
                wrapped: false,
            }),
            Some(
                k @ (BoundedIdxKind::ParamOffset { .. } | BoundedIdxKind::LoopIvOffset { .. }),
            ),
        ) => Some(k),
        (
            PccMemBinOp::Mul,
            Some(
                k @ (BoundedIdxKind::ParamOffset { .. } | BoundedIdxKind::LoopIvOffset { .. }),
            ),
            Some(BoundedIdxKind::Const {
                value: 1,
                wrapped: false,
            }),
        )
        | (
            PccMemBinOp::Mul,
            Some(BoundedIdxKind::Const {
                value: 1,
                wrapped: false,
            }),
            Some(
                k @ (BoundedIdxKind::ParamOffset { .. } | BoundedIdxKind::LoopIvOffset { .. }),
            ),
        ) => Some(k),
        _ => None,
    }
}

/// Checks whether a 0-initialized loop accumulator `acc_id` is updated exclusively by `acc` or
/// `acc + 1` along every control-flow path of `body`, guaranteeing `0 <= acc <= iter_var < bound`.
fn is_monotone_unit_step_acc(
    body: &[PccMemStmt],
    acc_id: usize,
    yield_op: &PccMemOperand,
    const_env: &BTreeMap<usize, (u64, bool)>,
) -> bool {
    fn const_val(op: &PccMemOperand, const_env: &BTreeMap<usize, (u64, bool)>) -> Option<u64> {
        match op {
            PccMemOperand::Imm(v) => Some(*v as u64),
            PccMemOperand::Var(id) => const_env.get(id).and_then(|&(v, w)| (!w).then_some(v)),
        }
    }

    fn collect(
        stmts: &[PccMemStmt],
        same_as_acc: &mut BTreeSet<usize>,
        plus_one: &mut BTreeSet<usize>,
        const_env: &BTreeMap<usize, (u64, bool)>,
    ) {
        for s in stmts {
            match s {
                PccMemStmt::Bin {
                    dst,
                    op: PccMemBinOp::Add,
                    lhs,
                    rhs,
                } => {
                    let check_pair = |a: &PccMemOperand, b: &PccMemOperand| -> Option<bool> {
                        if let PccMemOperand::Var(id) = a {
                            if same_as_acc.contains(id) {
                                return match const_val(b, const_env) {
                                    Some(0) => Some(false),
                                    Some(1) => Some(true),
                                    Some(_) | None => None,
                                };
                            }
                        }
                        None
                    };
                    if let Some(inc) = check_pair(lhs, rhs).or_else(|| check_pair(rhs, lhs)) {
                        if inc {
                            plus_one.insert(*dst);
                        } else {
                            same_as_acc.insert(*dst);
                        }
                    }
                }
                PccMemStmt::Ite {
                    dst,
                    then_stmts,
                    then_yield,
                    else_stmts,
                    else_yield,
                    ..
                } => {
                    let mut t_same = same_as_acc.clone();
                    let mut t_plus = plus_one.clone();
                    collect(then_stmts, &mut t_same, &mut t_plus, const_env);
                    let mut e_same = same_as_acc.clone();
                    let mut e_plus = plus_one.clone();
                    collect(else_stmts, &mut e_same, &mut e_plus, const_env);

                    let classify = |op: &PccMemOperand,
                                    same: &BTreeSet<usize>,
                                    plus: &BTreeSet<usize>|
                     -> Option<bool> {
                        match op {
                            PccMemOperand::Var(id) if same.contains(id) => Some(false),
                            PccMemOperand::Var(id) if plus.contains(id) => Some(true),
                            PccMemOperand::Var(_) | PccMemOperand::Imm(_) => None,
                        }
                    };
                    if let (Some(t_inc), Some(e_inc)) = (
                        classify(then_yield, &t_same, &t_plus),
                        classify(else_yield, &e_same, &e_plus),
                    ) {
                        if !t_inc && !e_inc {
                            same_as_acc.insert(*dst);
                        } else {
                            plus_one.insert(*dst);
                        }
                    }
                }
                _ => {}
            }
        }
    }

    let mut same_as_acc = BTreeSet::new();
    same_as_acc.insert(acc_id);
    let mut plus_one = BTreeSet::new();
    collect(body, &mut same_as_acc, &mut plus_one, const_env);
    match yield_op {
        PccMemOperand::Var(id) => same_as_acc.contains(id) || plus_one.contains(id),
        PccMemOperand::Imm(_) => false,
    }
}

fn tokenize_pcc_mem_ssa(src: &str) -> Result<Vec<String>, PccElfError> {
    let mut toks = Vec::with_capacity(src.len().saturating_div(4).max(16));
    for (line_idx, line) in src.lines().enumerate() {
        let code = line.split("//").next().unwrap_or(line);
        let code = code.split('#').next().unwrap_or(code);
        let bytes = code.as_bytes();
        if let Some((col, &b)) = bytes.iter().enumerate().find(|(_, b)| !b.is_ascii()) {
            return Err(PccElfError::new(
                "E_PCC_SSA_PARSE",
                format!(
                    "non-ASCII byte 0x{b:02x} outside comment at line {}, byte offset {col}",
                    line_idx.saturating_add(1)
                ),
            ));
        }
        let mut i = 0;
        while i < bytes.len() {
            let b = bytes[i];
            if b.is_ascii_whitespace() {
                i = i.saturating_add(1);
                continue;
            }
            if i.saturating_add(1) < bytes.len() && (&bytes[i..i.saturating_add(2)] == b"->" || &bytes[i..i.saturating_add(2)] == b"..") {
                toks.push(code[i..i.saturating_add(2)].to_string());
                i = i.saturating_add(2);
                continue;
            }
            if matches!(b, b'(' | b')' | b'{' | b'}' | b',' | b':' | b'=' | b';') {
                toks.push((b as char).to_string());
                i = i.saturating_add(1);
                continue;
            }
            let start = i;
            while i < bytes.len() {
                let c = bytes[i];
                if c.is_ascii_whitespace()
                    || matches!(c, b'(' | b')' | b'{' | b'}' | b',' | b':' | b'=' | b';')
                {
                    break;
                }
                if i.saturating_add(1) < bytes.len() && (&bytes[i..i.saturating_add(2)] == b"->" || &bytes[i..i.saturating_add(2)] == b"..") {
                    break;
                }
                i = i.saturating_add(1);
            }
            toks.push(code[start..i].to_string());
        }
    }
    Ok(toks)
}

struct PccMemSsaParser<'a> {
    toks: &'a [String],
    pos: usize,
    defined: BTreeSet<String>,
    next_var_id: usize,
    params: Vec<PccMemParam>,
    buf_ids: BTreeMap<String, (usize, PccMemParamKind)>,
    has_loop: bool,
    loop_bound_params: BTreeSet<usize>,
    const_env: BTreeMap<usize, (u64, bool)>,
    bounded_idx: BTreeMap<usize, BoundedIdxKind>,
    used_loop_accs: BTreeSet<usize>,
    accesses: Vec<PccMemAccessSummary>,
}

impl<'a> PccMemSsaParser<'a> {
    fn peek(&self) -> Option<&str> {
        self.toks.get(self.pos).map(String::as_str)
    }

    fn next(&mut self) -> Result<String, PccElfError> {
        let t = self
            .toks
            .get(self.pos)
            .ok_or_else(|| {
                PccElfError::new("E_PCC_SSA_PARSE", "unexpected end of noble-ssa memory input")
            })?
            .clone();
        self.pos = self.pos.saturating_add(1);
        Ok(t)
    }

    fn expect(&mut self, expected: &str) -> Result<(), PccElfError> {
        let got = self.next()?;
        if got != expected {
            return Err(PccElfError::new(
                "E_PCC_SSA_PARSE",
                format!("expected `{expected}`, got `{got}`"),
            ));
        }
        Ok(())
    }

    fn skip_semis(&mut self) {
        while self.peek() == Some(";") {
            self.pos = self.pos.saturating_add(1);
        }
    }

    fn define_var(&mut self, name: &str) -> Result<usize, PccElfError> {
        validate_carrier_ssa_ident(name)?;
        if !self.defined.insert(name.to_string()) {
            return Err(PccElfError::new(
                "E_PCC_SSA_PARSE",
                format!("SSA variable `{name}` defined more than once"),
            ));
        }
        let id = self.next_var_id;
        self.next_var_id = self.next_var_id.saturating_add(1);
        Ok(id)
    }

    fn alloc_synth_id(&mut self) -> usize {
        let id = self.next_var_id;
        self.next_var_id = self.next_var_id.saturating_add(1);
        id
    }

    fn parse_operand(&mut self) -> Result<RawOperand, PccElfError> {
        let tok = self.next()?;
        if tok.starts_with('%') {
            return Ok(RawOperand::Var(tok));
        }
        if let Some(hex) = tok.strip_prefix("0x").or_else(|| tok.strip_prefix("0X")) {
            let u = u64::from_str_radix(hex, 16).map_err(|_| {
                PccElfError::new("E_PCC_SSA_PARSE", format!("invalid hex literal `{tok}`"))
            })?;
            return Ok(RawOperand::Int(u as i64));
        }
        if let Ok(v) = tok.parse::<i64>() {
            return Ok(RawOperand::Int(v));
        }
        Err(PccElfError::new(
            "E_PCC_SSA_PARSE",
            format!("unsupported or invalid i64 operand `{tok}`"),
        ))
    }

    fn resolve_operand(
        &self,
        op: &RawOperand,
        env: &BTreeMap<String, usize>,
    ) -> Result<PccMemOperand, PccElfError> {
        match op {
            RawOperand::Int(v) => Ok(PccMemOperand::Imm(*v)),
            RawOperand::Var(name) => {
                if self.buf_ids.contains_key(name) {
                    return Err(PccElfError::new(
                        "E_PCC_TYPE_MISMATCH",
                        format!("buffer parameter `{name}` cannot be used as a scalar i64 operand"),
                    ));
                }
                env.get(name)
                    .copied()
                    .map(PccMemOperand::Var)
                    .ok_or_else(|| {
                        PccElfError::new(
                            "E_PCC_SSA_PARSE",
                            format!("undefined SSA variable `{name}`"),
                        )
                    })
            }
        }
    }

    fn bounded_idx_of_operand(&self, op: &PccMemOperand) -> Option<BoundedIdxKind> {
        match op {
            PccMemOperand::Imm(v) => Some(BoundedIdxKind::Const {
                value: *v as u64,
                wrapped: false,
            }),
            PccMemOperand::Var(id) => self.bounded_idx.get(id).copied(),
        }
    }

    fn record_bounded_val(&mut self, dst_id: usize, kind: Option<BoundedIdxKind>) {
        if let Some(k) = kind {
            if let BoundedIdxKind::Const { value, wrapped } = k {
                self.const_env.insert(dst_id, (value, wrapped));
            }
            self.bounded_idx.insert(dst_id, k);
        }
    }

    fn record_buf_access(
        &mut self,
        param_id: usize,
        is_write: bool,
        idx: &PccMemOperand,
    ) -> Result<(), PccElfError> {
        let kind = self.bounded_idx_of_operand(idx).ok_or_else(|| {
            PccElfError::new(
                "E_PCC_MEM_UNBOUNDED_INDEX_EXPR",
                format!(
                    "buffer parameter `{}` indexed by unprovable computed SSA expression; only statically constant, scalar-param+const, or loop-IV+const indices are admitted",
                    self.params
                        .get(param_id)
                        .map(|p| p.name.as_str())
                        .unwrap_or("?")
                ),
            )
        })?;
        if let BoundedIdxKind::ParamOffset {
            param_id: idx_pid, ..
        } = kind
        {
            if idx_pid >= self.params.len() || self.params[idx_pid].kind != PccMemParamKind::I64 {
                return Err(PccElfError::new(
                    "E_PCC_MEM_UNBOUNDED_INDEX_EXPR",
                    "buffer index parameter is not a scalar `i64` parameter",
                ));
            }
        }
        if let BoundedIdxKind::LoopAccCandidate { acc_id, bound: _ } = kind {
            self.used_loop_accs.insert(acc_id);
        }
        let mut recorded_access: Option<PccMemAccessSummary> = None;
        if let Some(p) = self.params.get_mut(param_id) {
            if is_write {
                p.written = true;
            } else {
                p.read = true;
            }
            let elem_stride = match p.kind {
                PccMemParamKind::BufU8 => 1,
                PccMemParamKind::BufWord64 => 8,
                PccMemParamKind::I64 => 8,
            };
            let origin = match kind {
                BoundedIdxKind::Const { value, wrapped } => {
                    if wrapped {
                        p.const_idx_overflow = true;
                    }
                    p.max_const_elem_idx =
                        Some(p.max_const_elem_idx.map_or(value, |m| m.max(value)));
                    PccMemAccessOrigin::Const { elem_idx: value }
                }
                BoundedIdxKind::ParamOffset {
                    param_id: idx_pid,
                    offset,
                    overflow,
                } => {
                    p.has_dynamic_idx = true;
                    if overflow {
                        p.const_idx_overflow = true;
                    } else {
                        p.max_const_slice_base_elems = p.max_const_slice_base_elems.max(offset);
                    }
                    PccMemAccessOrigin::ScalarParam {
                        param_id: idx_pid,
                        offset_elems: offset,
                    }
                }
                BoundedIdxKind::LoopIvOffset {
                    bound,
                    offset,
                    overflow,
                } => {
                    p.has_dynamic_idx = true;
                    if overflow {
                        p.const_idx_overflow = true;
                    } else {
                        p.max_const_slice_base_elems = p.max_const_slice_base_elems.max(offset);
                    }
                    PccMemAccessOrigin::LoopIv {
                        bound,
                        offset_elems: offset,
                    }
                }
                BoundedIdxKind::LoopAccCandidate { acc_id: _, bound } => {
                    p.has_dynamic_idx = true;
                    PccMemAccessOrigin::MonotoneLoopAcc {
                        bound,
                        offset_elems: 0,
                    }
                }
            };
            recorded_access = Some(PccMemAccessSummary {
                buf_param_id: param_id,
                is_write,
                elem_stride,
                origin,
            });
        }
        if let Some(access) = recorded_access {
            self.accesses.push(access);
        }
        Ok(())
    }

    fn record_slice_access(
        &mut self,
        sb: &SliceBinding,
        is_write: bool,
        idx: &PccMemOperand,
    ) -> Result<(), PccElfError> {
        let Some(param_id) = sb.param_id else {
            return Ok(());
        };
        let kind = self.bounded_idx_of_operand(idx).ok_or_else(|| {
            PccElfError::new(
                "E_PCC_MEM_UNBOUNDED_INDEX_EXPR",
                format!(
                    "slice on buffer parameter `{}` indexed by unprovable computed SSA expression; only statically constant, scalar-param+const, or loop-IV+const indices are admitted",
                    self.params
                        .get(param_id)
                        .map(|p| p.name.as_str())
                        .unwrap_or("?")
                ),
            )
        })?;
        if let BoundedIdxKind::ParamOffset {
            param_id: idx_pid, ..
        } = kind
        {
            if idx_pid >= self.params.len() || self.params[idx_pid].kind != PccMemParamKind::I64 {
                return Err(PccElfError::new(
                    "E_PCC_MEM_UNBOUNDED_INDEX_EXPR",
                    "slice index parameter is not a scalar `i64` parameter",
                ));
            }
        }
        if let BoundedIdxKind::LoopAccCandidate { acc_id, bound: _ } = kind {
            self.used_loop_accs.insert(acc_id);
        }
        let elem_stride = if sb.is_u8 { 1 } else { 8 };
        let (off_u64, off_wrapped) = sb.const_offset_elems;
        let origin = {
            let Some(p) = self.params.get_mut(param_id) else {
                return Ok(());
            };
            if is_write {
                p.written = true;
            } else {
                p.read = true;
            }
            match kind {
                BoundedIdxKind::Const {
                    value: idx_u64,
                    wrapped: idx_wrapped,
                } => {
                    let eff = (u128::from(off_u64)).saturating_add(u128::from(idx_u64));
                    match u64::try_from(eff) {
                        Ok(eff_u64) if !off_wrapped && !idx_wrapped => {
                            p.max_const_elem_idx =
                                Some(p.max_const_elem_idx.map_or(eff_u64, |m| m.max(eff_u64)));
                            PccMemAccessOrigin::Const { elem_idx: eff_u64 }
                        }
                        Ok(eff_u64) => {
                            p.const_idx_overflow = true;
                            PccMemAccessOrigin::Const { elem_idx: eff_u64 }
                        }
                        Err(_) => {
                            p.const_idx_overflow = true;
                            PccMemAccessOrigin::Const { elem_idx: u64::MAX }
                        }
                    }
                }
                BoundedIdxKind::ParamOffset {
                    param_id: idx_pid,
                    offset,
                    overflow,
                } => {
                    p.has_dynamic_idx = true;
                    let eff_base = (u128::from(off_u64)).saturating_add(u128::from(offset));
                    match u64::try_from(eff_base) {
                        Ok(eff_u64) if !off_wrapped && !overflow => {
                            p.max_const_slice_base_elems = p.max_const_slice_base_elems.max(eff_u64);
                            PccMemAccessOrigin::ScalarParam {
                                param_id: idx_pid,
                                offset_elems: eff_u64,
                            }
                        }
                        Ok(eff_u64) => {
                            p.const_idx_overflow = true;
                            PccMemAccessOrigin::ScalarParam {
                                param_id: idx_pid,
                                offset_elems: eff_u64,
                            }
                        }
                        Err(_) => {
                            p.const_idx_overflow = true;
                            PccMemAccessOrigin::ScalarParam {
                                param_id: idx_pid,
                                offset_elems: u64::MAX,
                            }
                        }
                    }
                }
                BoundedIdxKind::LoopIvOffset {
                    bound,
                    offset,
                    overflow,
                } => {
                    p.has_dynamic_idx = true;
                    let eff_base = (u128::from(off_u64)).saturating_add(u128::from(offset));
                    match u64::try_from(eff_base) {
                        Ok(eff_u64) if !off_wrapped && !overflow => {
                            p.max_const_slice_base_elems = p.max_const_slice_base_elems.max(eff_u64);
                            PccMemAccessOrigin::LoopIv {
                                bound,
                                offset_elems: eff_u64,
                            }
                        }
                        Ok(eff_u64) => {
                            p.const_idx_overflow = true;
                            PccMemAccessOrigin::LoopIv {
                                bound,
                                offset_elems: eff_u64,
                            }
                        }
                        Err(_) => {
                            p.const_idx_overflow = true;
                            PccMemAccessOrigin::LoopIv {
                                bound,
                                offset_elems: u64::MAX,
                            }
                        }
                    }
                }
                BoundedIdxKind::LoopAccCandidate { acc_id: _, bound } => {
                    p.has_dynamic_idx = true;
                    if off_wrapped {
                        p.const_idx_overflow = true;
                    } else {
                        p.max_const_slice_base_elems = p.max_const_slice_base_elems.max(off_u64);
                    }
                    PccMemAccessOrigin::MonotoneLoopAcc {
                        bound,
                        offset_elems: off_u64,
                    }
                }
            }
        };
        self.accesses.push(PccMemAccessSummary {
            buf_param_id: param_id,
            is_write,
            elem_stride,
            origin,
        });
        Ok(())
    }

    fn resolve_buf(&self, name: &str, expected_u8: bool) -> Result<usize, PccElfError> {
        let (id, kind) = self.buf_ids.get(name).copied().ok_or_else(|| {
            PccElfError::new(
                "E_PCC_SSA_PARSE",
                format!("unknown buffer parameter `{name}`"),
            )
        })?;
        let ok = if expected_u8 {
            kind == PccMemParamKind::BufU8
        } else {
            kind == PccMemParamKind::BufWord64
        };
        if !ok {
            return Err(PccElfError::new(
                "E_PCC_UNSUPPORTED_SSA",
                format!(
                    "buffer `{name}` kind mismatch (expected {})",
                    if expected_u8 { "buf.u8" } else { "buf" }
                ),
            ));
        }
        Ok(id)
    }

    fn resolve_slice(
        slices: &BTreeMap<String, SliceBinding>,
        name: &str,
        expected_u8: bool,
    ) -> Result<SliceBinding, PccElfError> {
        let binding = slices.get(name).cloned().ok_or_else(|| {
            PccElfError::new(
                "E_PCC_SSA_PARSE",
                format!("unknown slice binding `{name}`"),
            )
        })?;
        if binding.is_u8 != expected_u8 {
            return Err(PccElfError::new(
                "E_PCC_UNSUPPORTED_SSA",
                format!(
                    "slice `{name}` element-width mismatch (expected {})",
                    if expected_u8 { "u8" } else { "i64" }
                ),
            ));
        }
        Ok(binding)
    }

    /// Resolves a `ForLoop` trip-count operand to its exact governing [`PccMemLoopBound`]
    /// (`Literal(k)` for non-negative `Imm` or unwrapped non-negative constant-folded `Const(k)`,
    /// or `Param(pid)` for a scalar `i64` parameter), failing closed with
    /// `E_PCC_MEM_UNBOUNDED_INDEX_EXPR` on negative values, mathematical wrap, or unprovable
    /// computed loop bounds (`R39-P1-3`).
    fn resolve_loop_bound(&self, bound: &PccMemOperand) -> Result<PccMemLoopBound, PccElfError> {
        match bound {
            PccMemOperand::Imm(v) => {
                if *v < 0 {
                    return Err(PccElfError::new(
                        "E_PCC_MEM_UNBOUNDED_INDEX_EXPR",
                        format!("loop bound immediate `{v}` is negative"),
                    ));
                }
                Ok(PccMemLoopBound::Literal(*v as u64))
            }
            PccMemOperand::Var(id) => {
                if *id < self.params.len() && self.params[*id].kind == PccMemParamKind::I64 {
                    return Ok(PccMemLoopBound::Param(*id));
                }
                if let Some(BoundedIdxKind::Const { value, wrapped }) = self.bounded_idx.get(id) {
                    if *wrapped {
                        return Err(PccElfError::new(
                            "E_PCC_MEM_UNBOUNDED_INDEX_EXPR",
                            "constant-folded loop bound wrapped mathematically beyond u64",
                        ));
                    }
                    if (*value as i64) < 0 {
                        return Err(PccElfError::new(
                            "E_PCC_MEM_UNBOUNDED_INDEX_EXPR",
                            format!(
                                "constant-folded loop bound `0x{value:x}` is negative as signed i64"
                            ),
                        ));
                    }
                    return Ok(PccMemLoopBound::Literal(*value));
                }
                Err(PccElfError::new(
                    "E_PCC_MEM_UNBOUNDED_INDEX_EXPR",
                    "loop bound must be a non-negative literal/constant or a scalar `i64` parameter; unprovable computed loop bounds are rejected fail-closed",
                ))
            }
        }
    }

    fn parse_iterate_stmt(
        &mut self,
        env: &BTreeMap<String, usize>,
        slices: &BTreeMap<String, SliceBinding>,
        dst_id: Option<usize>,
    ) -> Result<PccMemStmt, PccElfError> {
        self.expect("iterate")?;
        let count_raw = self.parse_operand()?;
        let bound = self.resolve_operand(&count_raw, env)?;
        let loop_bound = self.resolve_loop_bound(&bound)?;
        if let PccMemLoopBound::Param(pid) = loop_bound {
            self.loop_bound_params.insert(pid);
        }
        self.expect("(")?;
        let iter_name = self.next()?;
        let iter_var = self.define_var(&iter_name)?;

        let mut acc_inits = Vec::new();
        let mut body_env = env.clone();
        body_env.insert(iter_name, iter_var);
        self.record_bounded_val(
            iter_var,
            Some(BoundedIdxKind::LoopIvOffset {
                bound: loop_bound,
                offset: 0,
                overflow: false,
            }),
        );

        let mut acc_candidate: Option<usize> = None;
        if self.peek() == Some(",") {
            self.next()?;
            let acc_name = self.next()?;
            let acc_id = self.define_var(&acc_name)?;
            self.expect("=")?;
            let init_raw = self.parse_operand()?;
            let init_op = self.resolve_operand(&init_raw, env)?;
            if matches!(
                self.bounded_idx_of_operand(&init_op),
                Some(BoundedIdxKind::Const {
                    value: 0,
                    wrapped: false
                })
            ) {
                self.record_bounded_val(
                    acc_id,
                    Some(BoundedIdxKind::LoopAccCandidate {
                        acc_id,
                        bound: loop_bound,
                    }),
                );
                acc_candidate = Some(acc_id);
            }
            body_env.insert(acc_name, acc_id);
            acc_inits.push((acc_id, init_op));
        }
        self.expect(")")?;

        self.has_loop = true;
        if acc_inits.is_empty() {
            if dst_id.is_some() {
                return Err(PccElfError::new(
                    "E_PCC_SSA_PARSE",
                    "`iterate` binding result requires an accumulator argument",
                ));
            }
            let (body, _) = self.parse_block(&body_env, slices, BlockEnd::NoValue)?;
            Ok(PccMemStmt::ForLoop {
                iter_var,
                bound,
                acc_inits: Vec::new(),
                body,
                acc_yields: Vec::new(),
                final_dsts: Vec::new(),
            })
        } else {
            let final_dst = dst_id.ok_or_else(|| {
                PccElfError::new(
                    "E_PCC_SSA_PARSE",
                    "`iterate` with accumulator must bind its result to `%dst = iterate ...`",
                )
            })?;
            let (body, yield_op) = self.parse_block(&body_env, slices, BlockEnd::Yield)?;
            let y = yield_op.ok_or_else(|| {
                PccElfError::new("E_PCC_SSA_PARSE", "missing `yield` in `iterate` body")
            })?;
            if let Some(acc_id) = acc_candidate {
                if self.used_loop_accs.contains(&acc_id)
                    && !is_monotone_unit_step_acc(&body, acc_id, &y, &self.const_env)
                {
                    return Err(PccElfError::new(
                        "E_PCC_MEM_UNBOUNDED_INDEX_EXPR",
                        "loop accumulator used as buffer/slice index is not a provably monotone 0-based unit-step counter",
                    ));
                }
            }
            Ok(PccMemStmt::ForLoop {
                iter_var,
                bound,
                acc_inits,
                body,
                acc_yields: vec![y],
                final_dsts: vec![final_dst],
            })
        }
    }

    fn parse_for_stmt(
        &mut self,
        env: &BTreeMap<String, usize>,
        slices: &BTreeMap<String, SliceBinding>,
    ) -> Result<PccMemStmt, PccElfError> {
        // Supports `for %i = 0 .. %n { ... }`
        self.expect("for")?;
        let iter_name = self.next()?;
        let iter_var = self.define_var(&iter_name)?;
        self.expect("=")?;
        let start_raw = self.parse_operand()?;
        match start_raw {
            RawOperand::Int(0) => {}
            _ => {
                return Err(PccElfError::new(
                    "E_PCC_UNSUPPORTED_SSA",
                    "`for` loop must start at 0 (`for %i = 0 .. <bound>`)",
                ));
            }
        }
        self.expect("..")?;
        let bound_raw = self.parse_operand()?;
        let bound = self.resolve_operand(&bound_raw, env)?;
        let loop_bound = self.resolve_loop_bound(&bound)?;
        if let PccMemLoopBound::Param(pid) = loop_bound {
            self.loop_bound_params.insert(pid);
        }
        let mut body_env = env.clone();
        body_env.insert(iter_name, iter_var);
        self.record_bounded_val(
            iter_var,
            Some(BoundedIdxKind::LoopIvOffset {
                bound: loop_bound,
                offset: 0,
                overflow: false,
            }),
        );
        self.has_loop = true;
        let (body, _) = self.parse_block(&body_env, slices, BlockEnd::NoValue)?;
        Ok(PccMemStmt::ForLoop {
            iter_var,
            bound,
            acc_inits: Vec::new(),
            body,
            acc_yields: Vec::new(),
            final_dsts: Vec::new(),
        })
    }

    fn parse_block(
        &mut self,
        parent_env: &BTreeMap<String, usize>,
        parent_slices: &BTreeMap<String, SliceBinding>,
        end_mode: BlockEnd,
    ) -> Result<(Vec<PccMemStmt>, Option<PccMemOperand>), PccElfError> {
        self.expect("{")?;
        let mut env = parent_env.clone();
        let mut slices = parent_slices.clone();
        let mut stmts = Vec::with_capacity(16);
        let mut result: Option<PccMemOperand> = None;

        loop {
            self.skip_semis();
            match self.peek() {
                Some("}") => {
                    self.next()?;
                    break;
                }
                Some("yield") => {
                    if end_mode != BlockEnd::Yield {
                        return Err(PccElfError::new(
                            "E_PCC_SSA_PARSE",
                            "unexpected `yield` in this block",
                        ));
                    }
                    self.next()?;
                    let op = self.parse_operand()?;
                    result = Some(self.resolve_operand(&op, &env)?);
                    self.skip_semis();
                    self.expect("}")?;
                    break;
                }
                Some("ret") => {
                    if end_mode != BlockEnd::Ret {
                        return Err(PccElfError::new(
                            "E_PCC_SSA_PARSE",
                            "unexpected `ret` inside nested block",
                        ));
                    }
                    self.next()?;
                    let op = self.parse_operand()?;
                    result = Some(self.resolve_operand(&op, &env)?);
                    self.skip_semis();
                    self.expect("}")?;
                    break;
                }
                Some("buf.store.u8") => {
                    self.next()?;
                    let buf_name = self.next()?;
                    let buf_id = self.resolve_buf(&buf_name, true)?;
                    self.expect(",")?;
                    let idx_raw = self.parse_operand()?;
                    let idx = self.resolve_operand(&idx_raw, &env)?;
                    self.expect(",")?;
                    let val_raw = self.parse_operand()?;
                    let val = self.resolve_operand(&val_raw, &env)?;
                    self.record_buf_access(buf_id, true, &idx)?;
                    stmts.push(PccMemStmt::BufStoreU8 {
                        base: PccMemOperand::Var(buf_id),
                        idx,
                        val,
                    });
                }
                Some("buf.store") => {
                    self.next()?;
                    let buf_name = self.next()?;
                    let buf_id = self.resolve_buf(&buf_name, false)?;
                    self.expect(",")?;
                    let idx_raw = self.parse_operand()?;
                    let idx = self.resolve_operand(&idx_raw, &env)?;
                    self.expect(",")?;
                    let val_raw = self.parse_operand()?;
                    let val = self.resolve_operand(&val_raw, &env)?;
                    self.record_buf_access(buf_id, true, &idx)?;
                    stmts.push(PccMemStmt::BufStore {
                        base: PccMemOperand::Var(buf_id),
                        idx,
                        val,
                    });
                }
                Some("slice.store.u8") => {
                    self.next()?;
                    let slice_name = self.next()?;
                    let sb = Self::resolve_slice(&slices, &slice_name, true)?;
                    self.expect(",")?;
                    let idx_raw = self.parse_operand()?;
                    let idx = self.resolve_operand(&idx_raw, &env)?;
                    self.expect(",")?;
                    let val_raw = self.parse_operand()?;
                    let val = self.resolve_operand(&val_raw, &env)?;
                    self.record_slice_access(&sb, true, &idx)?;
                    stmts.push(PccMemStmt::SliceStoreU8 {
                        base: sb.base,
                        len: sb.len,
                        idx,
                        val,
                    });
                }
                Some("slice.store") => {
                    self.next()?;
                    let slice_name = self.next()?;
                    let sb = Self::resolve_slice(&slices, &slice_name, false)?;
                    self.expect(",")?;
                    let idx_raw = self.parse_operand()?;
                    let idx = self.resolve_operand(&idx_raw, &env)?;
                    self.expect(",")?;
                    let val_raw = self.parse_operand()?;
                    let val = self.resolve_operand(&val_raw, &env)?;
                    self.record_slice_access(&sb, true, &idx)?;
                    stmts.push(PccMemStmt::SliceStore {
                        base: sb.base,
                        len: sb.len,
                        idx,
                        val,
                    });
                }
                Some("iterate") => {
                    let loop_stmt = self.parse_iterate_stmt(&env, &slices, None)?;
                    stmts.push(loop_stmt);
                }
                Some("for") => {
                    let loop_stmt = self.parse_for_stmt(&env, &slices)?;
                    stmts.push(loop_stmt);
                }
                Some(tok) if tok.starts_with('%') => {
                    let dst = self.next()?;
                    self.expect("=")?;
                    match self.peek() {
                        Some("slice.view.u8") | Some("slice.view") => {
                            let op = self.next()?;
                            let is_u8 = op == "slice.view.u8";
                            let buf_name = self.next()?;
                            let buf_id = self.resolve_buf(&buf_name, is_u8)?;
                            self.expect(",")?;
                            let off_raw = self.parse_operand()?;
                            let off = self.resolve_operand(&off_raw, &env)?;
                            let const_offset_elems = match self.bounded_idx_of_operand(&off) {
                                Some(BoundedIdxKind::Const { value, wrapped }) => (value, wrapped),
                                Some(_) | None => {
                                    return Err(PccElfError::new(
                                        "E_PCC_MEM_UNBOUNDED_INDEX_EXPR",
                                        format!(
                                            "`{op}` on buffer `{buf_name}` requires a statically constant base offset (dynamic or unprovable base offset is rejected fail-closed)"
                                        ),
                                    ));
                                }
                            };
                            self.expect(",")?;
                            let len_raw = self.parse_operand()?;
                            let len = self.resolve_operand(&len_raw, &env)?;
                            let off_is_neg = (const_offset_elems.0 as i64) < 0;
                            let len_const_i64 = match self.bounded_idx_of_operand(&len) {
                                Some(BoundedIdxKind::Const { value, wrapped: _ }) => {
                                    Some(value as i64)
                                }
                                Some(_) | None => None,
                            };
                            let (safe_base, safe_len, len_needs_nonneg_clamp) = if off_is_neg
                                || matches!(len_const_i64, Some(k) if k < 0)
                            {
                                // R42-P1-E: Match `nssa_module.rs` fail-closed sanitization:
                                // `bad_view = (off <s 0) || (len <s 0)` clamps `(off, len) -> (0, 0)`.
                                // `const_offset_elems` is STILL recorded on `SliceBinding` so
                                // `record_slice_access` retains overflow detection (`r37_slice_const_over`).
                                (PccMemOperand::Var(buf_id), PccMemOperand::Imm(0), false)
                            } else {
                                let base_op = match off {
                                    PccMemOperand::Imm(0) => PccMemOperand::Var(buf_id),
                                    _ => {
                                        let byte_off = if is_u8 {
                                            off
                                        } else {
                                            let sh_id = self.alloc_synth_id();
                                            stmts.push(PccMemStmt::Bin {
                                                dst: sh_id,
                                                op: PccMemBinOp::Shl,
                                                lhs: off,
                                                rhs: PccMemOperand::Imm(3),
                                            });
                                            PccMemOperand::Var(sh_id)
                                        };
                                        let ptr_id = self.alloc_synth_id();
                                        stmts.push(PccMemStmt::Bin {
                                            dst: ptr_id,
                                            op: PccMemBinOp::Add,
                                            lhs: PccMemOperand::Var(buf_id),
                                            rhs: byte_off,
                                        });
                                        PccMemOperand::Var(ptr_id)
                                    }
                                };
                                match len_const_i64 {
                                    Some(_) => (base_op, len, false),
                                    None => {
                                        // R42-P1-E: `off >=s 0` and `len` is dynamic:
                                        // - `slice.load*`/`slice.store*` check `0 <=s idx && idx <s len`,
                                        //   which is already identically false whenever `len <s 0`
                                        //   (matching `len = 0` with zero preamble statements, preserving
                                        //   certified kernel recognizers like `fnv1a_hash_u8_slice`).
                                        // - `slice.len*` emits `Lt(len, 0)` + `Ite(neg, 0, len)` when
                                        //   `len_needs_nonneg_clamp` is true, matching `nssa_module.rs`
                                        //   for all 64-bit values!
                                        (base_op, len, true)
                                    }
                                }
                            };
                            validate_carrier_ssa_ident(&dst)?;
                            if !self.defined.insert(dst.clone()) {
                                return Err(PccElfError::new(
                                    "E_PCC_SSA_PARSE",
                                    format!("slice binding `{dst}` defined more than once"),
                                ));
                            }
                            slices.insert(
                                dst,
                                SliceBinding {
                                    base: safe_base,
                                    len: safe_len,
                                    param_id: Some(buf_id),
                                    is_u8,
                                    const_offset_elems,
                                    len_needs_nonneg_clamp,
                                },
                            );
                        }
                        Some("slice.len.u8") | Some("slice.len") => {
                            let op = self.next()?;
                            let is_u8 = op == "slice.len.u8";
                            let dst_id = self.define_var(&dst)?;
                            let slice_name = self.next()?;
                            let sb = Self::resolve_slice(&slices, &slice_name, is_u8)?;
                            if sb.len_needs_nonneg_clamp {
                                let neg_id = self.alloc_synth_id();
                                stmts.push(PccMemStmt::Bin {
                                    dst: neg_id,
                                    op: PccMemBinOp::Lt,
                                    lhs: sb.len.clone(),
                                    rhs: PccMemOperand::Imm(0),
                                });
                                stmts.push(PccMemStmt::Ite {
                                    dst: dst_id,
                                    cond: PccMemOperand::Var(neg_id),
                                    then_stmts: Vec::new(),
                                    then_yield: PccMemOperand::Imm(0),
                                    else_stmts: Vec::new(),
                                    else_yield: sb.len,
                                });
                            } else {
                                let len_kind = eval_bounded_binop(
                                    PccMemBinOp::Add,
                                    self.bounded_idx_of_operand(&sb.len),
                                    Some(BoundedIdxKind::Const {
                                        value: 0,
                                        wrapped: false,
                                    }),
                                );
                                self.record_bounded_val(dst_id, len_kind);
                                stmts.push(PccMemStmt::Bin {
                                    dst: dst_id,
                                    op: PccMemBinOp::Add,
                                    lhs: sb.len,
                                    rhs: PccMemOperand::Imm(0),
                                });
                            }
                            env.insert(dst, dst_id);
                        }
                        Some("buf.load.u8") => {
                            self.next()?;
                            let dst_id = self.define_var(&dst)?;
                            let buf_name = self.next()?;
                            let buf_id = self.resolve_buf(&buf_name, true)?;
                            self.expect(",")?;
                            let idx_raw = self.parse_operand()?;
                            let idx = self.resolve_operand(&idx_raw, &env)?;
                            self.record_buf_access(buf_id, false, &idx)?;
                            stmts.push(PccMemStmt::BufLoadU8 {
                                dst: dst_id,
                                base: PccMemOperand::Var(buf_id),
                                idx,
                            });
                            env.insert(dst, dst_id);
                        }
                        Some("buf.load") => {
                            self.next()?;
                            let dst_id = self.define_var(&dst)?;
                            let buf_name = self.next()?;
                            let buf_id = self.resolve_buf(&buf_name, false)?;
                            self.expect(",")?;
                            let idx_raw = self.parse_operand()?;
                            let idx = self.resolve_operand(&idx_raw, &env)?;
                            self.record_buf_access(buf_id, false, &idx)?;
                            stmts.push(PccMemStmt::BufLoad {
                                dst: dst_id,
                                base: PccMemOperand::Var(buf_id),
                                idx,
                            });
                            env.insert(dst, dst_id);
                        }
                        Some("slice.load.u8") => {
                            self.next()?;
                            let dst_id = self.define_var(&dst)?;
                            let slice_name = self.next()?;
                            let sb = Self::resolve_slice(&slices, &slice_name, true)?;
                            self.expect(",")?;
                            let idx_raw = self.parse_operand()?;
                            let idx = self.resolve_operand(&idx_raw, &env)?;
                            self.record_slice_access(&sb, false, &idx)?;
                            stmts.push(PccMemStmt::SliceLoadU8 {
                                dst: dst_id,
                                base: sb.base,
                                len: sb.len,
                                idx,
                            });
                            env.insert(dst, dst_id);
                        }
                        Some("slice.load") => {
                            self.next()?;
                            let dst_id = self.define_var(&dst)?;
                            let slice_name = self.next()?;
                            let sb = Self::resolve_slice(&slices, &slice_name, false)?;
                            self.expect(",")?;
                            let idx_raw = self.parse_operand()?;
                            let idx = self.resolve_operand(&idx_raw, &env)?;
                            self.record_slice_access(&sb, false, &idx)?;
                            stmts.push(PccMemStmt::SliceLoad {
                                dst: dst_id,
                                base: sb.base,
                                len: sb.len,
                                idx,
                            });
                            env.insert(dst, dst_id);
                        }
                        Some("if") => {
                            self.next()?;
                            let dst_id = self.define_var(&dst)?;
                            let cond_raw = self.parse_operand()?;
                            let cond = self.resolve_operand(&cond_raw, &env)?;
                            let (then_stmts, then_y) =
                                self.parse_block(&env, &slices, BlockEnd::Yield)?;
                            self.expect("else")?;
                            let (else_stmts, else_y) =
                                self.parse_block(&env, &slices, BlockEnd::Yield)?;
                            let then_yield = then_y.ok_or_else(|| {
                                PccElfError::new(
                                    "E_PCC_SSA_PARSE",
                                    "missing `yield` at end of `if` then-branch",
                                )
                            })?;
                            let else_yield = else_y.ok_or_else(|| {
                                PccElfError::new(
                                    "E_PCC_SSA_PARSE",
                                    "missing `yield` at end of `if` else-branch",
                                )
                            })?;
                            let tk = self.bounded_idx_of_operand(&then_yield);
                            let ek = self.bounded_idx_of_operand(&else_yield);
                            if tk.is_some()
                                && tk == ek
                                && !matches!(tk, Some(BoundedIdxKind::LoopAccCandidate { .. }))
                            {
                                self.record_bounded_val(dst_id, tk);
                            }
                            stmts.push(PccMemStmt::Ite {
                                dst: dst_id,
                                cond,
                                then_stmts,
                                then_yield,
                                else_stmts,
                                else_yield,
                            });
                            env.insert(dst, dst_id);
                        }
                        Some("iterate") => {
                            let dst_id = self.define_var(&dst)?;
                            let loop_stmt = self.parse_iterate_stmt(&env, &slices, Some(dst_id))?;
                            stmts.push(loop_stmt);
                            env.insert(dst, dst_id);
                        }
                        Some(_) => {
                            let dst_id = self.define_var(&dst)?;
                            let op = self.next()?;
                            let mut args = vec![self.parse_operand()?];
                            while self.peek() == Some(",") {
                                self.next()?;
                                args.push(self.parse_operand()?);
                            }
                            let stmt = match (op.as_str(), args.as_slice()) {
                                ("i64.neg", [a]) => {
                                    let arg = self.resolve_operand(a, &env)?;
                                    if let Some(BoundedIdxKind::Const { value, wrapped }) =
                                        self.bounded_idx_of_operand(&arg)
                                    {
                                        self.record_bounded_val(
                                            dst_id,
                                            Some(BoundedIdxKind::Const {
                                                value: 0u64.wrapping_sub(value),
                                                wrapped: wrapped || value != 0,
                                            }),
                                        );
                                    }
                                    PccMemStmt::Neg { dst: dst_id, arg }
                                }
                                (
                                    bin_name @ ("i64.add" | "i64.sub" | "i64.mul" | "i64.xor"
                                    | "i64.and" | "i64.or" | "i64.shl" | "i64.shr" | "i64.lt"
                                    | "i64.eq" | "i64.ne" | "i64.le" | "i64.gt" | "i64.ge"),
                                    [a, b],
                                ) => {
                                    let bin_op = match bin_name {
                                        "i64.add" => PccMemBinOp::Add,
                                        "i64.sub" => PccMemBinOp::Sub,
                                        "i64.mul" => PccMemBinOp::Mul,
                                        "i64.xor" => PccMemBinOp::Xor,
                                        "i64.and" => PccMemBinOp::And,
                                        "i64.or" => PccMemBinOp::Or,
                                        "i64.shl" => PccMemBinOp::Shl,
                                        "i64.shr" => PccMemBinOp::Shr,
                                        "i64.lt" => PccMemBinOp::Lt,
                                        "i64.eq" => PccMemBinOp::Eq,
                                        "i64.ne" => PccMemBinOp::Ne,
                                        "i64.le" => PccMemBinOp::Le,
                                        "i64.gt" => PccMemBinOp::Gt,
                                        _ => PccMemBinOp::Ge,
                                    };
                                    let lhs = self.resolve_operand(a, &env)?;
                                    let rhs = self.resolve_operand(b, &env)?;
                                    let folded = eval_bounded_binop(
                                        bin_op,
                                        self.bounded_idx_of_operand(&lhs),
                                        self.bounded_idx_of_operand(&rhs),
                                    );
                                    self.record_bounded_val(dst_id, folded);
                                    PccMemStmt::Bin {
                                        dst: dst_id,
                                        op: bin_op,
                                        lhs,
                                        rhs,
                                    }
                                }
                                _ => {
                                    return Err(PccElfError::new(
                                        "E_PCC_UNSUPPORTED_SSA",
                                        format!(
                                            "unsupported noble-ssa memory op `{op}` with {} arg(s)",
                                            args.len()
                                        ),
                                    ));
                                }
                            };
                            stmts.push(stmt);
                            env.insert(dst, dst_id);
                        }
                        None => {
                            return Err(PccElfError::new(
                                "E_PCC_SSA_PARSE",
                                "unexpected EOF after `=`",
                            ));
                        }
                    }
                }
                other => {
                    return Err(PccElfError::new(
                        "E_PCC_SSA_PARSE",
                        format!("unexpected token in noble-ssa memory block: {other:?}"),
                    ));
                }
            }
        }

        match end_mode {
            BlockEnd::Ret if result.is_none() => Err(PccElfError::new(
                "E_PCC_SSA_PARSE",
                "missing `ret` at end of function body",
            )),
            BlockEnd::Yield if result.is_none() => Err(PccElfError::new(
                "E_PCC_SSA_PARSE",
                "missing `yield` at end of block",
            )),
            _ => Ok((stmts, result)),
        }
    }

    fn parse_fn(&mut self) -> Result<PccMemFunction, PccElfError> {
        self.defined.clear();
        self.next_var_id = 0;
        self.params.clear();
        self.buf_ids.clear();
        self.has_loop = false;
        self.loop_bound_params.clear();
        self.const_env.clear();
        self.bounded_idx.clear();
        self.used_loop_accs.clear();
        self.accesses.clear();

        self.expect("fn")?;
        let name = self.next()?;
        if !is_valid_noble_fn_ident(&name) {
            return Err(PccElfError::new(
                "E_INVALID_FN_NAME",
                format!("invalid function name `{name}`: must match ^[A-Za-z_][A-Za-z0-9_]*$"),
            ));
        }
        validate_carrier_fn_name(&name)?;
        self.expect("(")?;
        let mut env = BTreeMap::new();
        let mut seen_non_buf = false;
        while self.peek() != Some(")") {
            let (pname, kind) = if self.peek() == Some("buf.u8") {
                if seen_non_buf {
                    return Err(PccElfError::new(
                        "E_ABI_INTERLEAVED_PARAMS",
                        format!(
                            "buffer parameter in function `{name}` must precede all scalar/value parameters"
                        ),
                    ));
                }
                self.next()?;
                let n = self.next()?;
                (n, PccMemParamKind::BufU8)
            } else if self.peek() == Some("buf") {
                if seen_non_buf {
                    return Err(PccElfError::new(
                        "E_ABI_INTERLEAVED_PARAMS",
                        format!(
                            "buffer parameter in function `{name}` must precede all scalar/value parameters"
                        ),
                    ));
                }
                self.next()?;
                let n = self.next()?;
                (n, PccMemParamKind::BufWord64)
            } else {
                seen_non_buf = true;
                let n = self.next()?;
                self.expect(":")?;
                let ty = self.next()?;
                if ty != "i64" {
                    return Err(PccElfError::new(
                        "E_PCC_UNSUPPORTED_SSA",
                        format!("unsupported parameter type `{ty}` (expected `i64`, `buf`, or `buf.u8`)"),
                    ));
                }
                (n, PccMemParamKind::I64)
            };

            let id = self.define_var(&pname)?;
            if id >= 4 {
                return Err(PccElfError::new(
                    "E_PCC_UNSUPPORTED_SSA",
                    "functions with >4 System V arguments are outside the 4-arg memory BTV subset",
                ));
            }
            if kind != PccMemParamKind::I64 {
                self.buf_ids.insert(pname.clone(), (id, kind));
            } else {
                self.record_bounded_val(
                    id,
                    Some(BoundedIdxKind::ParamOffset {
                        param_id: id,
                        offset: 0,
                        overflow: false,
                    }),
                );
                if env.len() >= 4 {
                    return Err(PccElfError::new(
                        "E_PCC_UNSUPPORTED_SSA",
                        "functions with >4 System V arguments are outside the 4-arg memory BTV subset",
                    ));
                }
                env.insert(pname.clone(), id);
            }
            self.params.push(PccMemParam {
                id,
                name: pname,
                kind,
                read: false,
                written: false,
                max_const_elem_idx: None,
                has_dynamic_idx: false,
                max_const_slice_base_elems: 0,
                const_idx_overflow: false,
            });
            if self.peek() == Some(",") {
                self.next()?;
            }
        }
        self.expect(")")?;
        self.expect("->")?;
        let ret_ty = self.next()?;
        if ret_ty != "i64" {
            return Err(PccElfError::new(
                "E_PCC_UNSUPPORTED_SSA",
                format!("unsupported return type `{ret_ty}` (expected `i64`)"),
            ));
        }
        let slices = BTreeMap::new();
        let (stmts, ret_opt) = self.parse_block(&env, &slices, BlockEnd::Ret)?;
        let ret = ret_opt.ok_or_else(|| {
            PccElfError::new("E_PCC_SSA_PARSE", "missing `ret` at end of function body")
        })?;
        // Finalize per-access provenance AFTER parsing the entire function body so accesses
        // indexed by a loop-count parameter BEFORE or AFTER the loop are both accurately
        // classified as `LoopBoundParam` rather than ordinary `ScalarParam` (`R38-P1-3`).
        let accesses: Vec<PccMemAccessSummary> = self
            .accesses
            .drain(..)
            .map(|mut acc| {
                if let PccMemAccessOrigin::ScalarParam {
                    param_id,
                    offset_elems,
                } = acc.origin
                {
                    if self.loop_bound_params.contains(&param_id) {
                        acc.origin = PccMemAccessOrigin::LoopBoundParam {
                            param_id,
                            offset_elems,
                        };
                    }
                }
                acc
            })
            .collect();
        // R39-P1-3: Only expose a unique quantified `loop_bound_param` when ALL parameter-bound
        // loops share a single scalar `i64` parameter; functions with two distinct parameter loop
        // bounds leave `loop_bound_param == None` so downstream extent derivation and loop
        // validation fail closed instead of substituting one parameter's bound for another.
        let unique_loop_bound_param = if self.loop_bound_params.len() == 1 {
            self.loop_bound_params.iter().next().copied()
        } else {
            None
        };
        Ok(PccMemFunction {
            name,
            params: self.params.clone(),
            stmts,
            ret,
            has_loop: self.has_loop,
            loop_bound_param: unique_loop_bound_param,
            accesses,
        })
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum BlockEnd {
    Ret,
    Yield,
    NoValue,
}

/// Parses a `noble-ssa` memory+loop source string and selects `<expected_fn_name>`,
/// enforcing `MAX_PCC_SSA_BYTES`.
pub fn parse_pcc_mem_ssa_function(
    ssa_source: &str,
    expected_fn_name: &str,
) -> Result<PccMemFunction, PccElfError> {
    if ssa_source.len() > MAX_PCC_SSA_BYTES {
        return Err(PccElfError::new(
            "E_PCC_SSA_TOO_LARGE",
            format!(
                "SSA source ({} bytes) exceeds maximum allowed {MAX_PCC_SSA_BYTES} bytes",
                ssa_source.len()
            ),
        ));
    }
    let toks = tokenize_pcc_mem_ssa(ssa_source)?;
    if toks.is_empty() {
        return Err(PccElfError::new(
            "E_PCC_SSA_PARSE",
            "empty noble-ssa memory source",
        ));
    }
    let mut parser = PccMemSsaParser {
        toks: &toks,
        pos: 0,
        defined: BTreeSet::new(),
        next_var_id: 0,
        params: Vec::new(),
        buf_ids: BTreeMap::new(),
        has_loop: false,
        loop_bound_params: BTreeSet::new(),
        const_env: BTreeMap::new(),
        bounded_idx: BTreeMap::new(),
        used_loop_accs: BTreeSet::new(),
        accesses: Vec::new(),
    };
    let mut found = Vec::with_capacity(4);
    while parser.peek().is_some() {
        parser.skip_semis();
        if parser.peek().is_none() {
            break;
        }
        found.push(parser.parse_fn()?);
    }
    let mut matches = found.into_iter().filter(|f| f.name == expected_fn_name);
    let Some(first) = matches.next() else {
        return Err(PccElfError::new(
            "E_PCC_SSA_FN_MISMATCH",
            format!("function `{expected_fn_name}` not found in noble-ssa source"),
        ));
    };
    if matches.next().is_some() {
        return Err(PccElfError::new(
            "E_PCC_SSA_PARSE",
            format!("duplicate function `{expected_fn_name}` in noble-ssa source"),
        ));
    }
    Ok(first)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn r17_p1_4_slice_bindings_are_lexically_scoped_across_if_else_and_loops() {
        // (a) Slice defined in `then` referenced in `else` via `slice.len` -> Err
        let then_to_else_len = r#"
fn f(buf %b, %c: i64) -> i64 {
  %r = if %c {
    %n_loc = i64.add %c, 1
    %s = slice.view %b, 0, %n_loc
    %v = slice.len %s
    yield %v
  } else {
    %leak = slice.len %s
    yield %leak
  }
  ret %r
}
"#;
        let err = parse_pcc_mem_ssa_function(then_to_else_len, "f")
            .expect_err("slice defined in then-branch MUST NOT leak into else-branch (slice.len)");
        assert_eq!(err.code, "E_PCC_SSA_PARSE");

        // (a2) Slice defined in `then` referenced in `else` via `slice.load` -> Err
        let then_to_else_load = r#"
fn f(buf %b, %c: i64) -> i64 {
  %r = if %c {
    %s = slice.view %b, 0, 4
    %v = slice.load %s, 0
    yield %v
  } else {
    %leak = slice.load %s, 0
    yield %leak
  }
  ret %r
}
"#;
        let err = parse_pcc_mem_ssa_function(then_to_else_load, "f")
            .expect_err("slice defined in then-branch MUST NOT leak into else-branch (slice.load)");
        assert_eq!(err.code, "E_PCC_SSA_PARSE");

        // (b1) Slice defined inside `then` referenced after `if/else` -> Err
        let then_after_if = r#"
fn f(buf %b, %c: i64) -> i64 {
  %r = if %c {
    %s = slice.view %b, 0, 4
    %v = slice.load %s, 0
    yield %v
  } else {
    yield 0
  }
  %after = slice.len %s
  %out = i64.add %r, %after
  ret %out
}
"#;
        let err = parse_pcc_mem_ssa_function(then_after_if, "f")
            .expect_err("slice defined in then-branch MUST NOT leak past if/else");
        assert_eq!(err.code, "E_PCC_SSA_PARSE");

        // (b2) Slice defined inside `else` referenced after `if/else` -> Err
        let else_after_if = r#"
fn f(buf.u8 %b, %c: i64) -> i64 {
  %r = if %c {
    yield 0
  } else {
    %s = slice.view.u8 %b, 0, 4
    %v = slice.load.u8 %s, 0
    yield %v
  }
  %after = slice.load.u8 %s, 0
  %out = i64.add %r, %after
  ret %out
}
"#;
        let err = parse_pcc_mem_ssa_function(else_after_if, "f")
            .expect_err("slice defined in else-branch MUST NOT leak past if/else");
        assert_eq!(err.code, "E_PCC_SSA_PARSE");

        // (b3) Slice defined inside a `for` loop referenced after the loop -> Err
        let loop_after = r#"
fn f(buf %b, %n: i64) -> i64 {
  for %i = 0 .. %n {
    %s = slice.view %b, 0, %n
    slice.store %s, %i, 1
  }
  %after = slice.len %s
  ret %after
}
"#;
        let err = parse_pcc_mem_ssa_function(loop_after, "f")
            .expect_err("slice defined inside loop body MUST NOT leak past loop");
        assert_eq!(err.code, "E_PCC_SSA_PARSE");

        // (c) Slice defined BEFORE `if/else` remains visible in both arms and after `if/else`
        let dominating_slice = r#"
fn f(buf %b, %c: i64, %n: i64) -> i64 {
  %s = slice.view %b, 0, %n
  %r = if %c {
    %v1 = slice.load %s, 0
    yield %v1
  } else {
    %v2 = slice.len %s
    yield %v2
  }
  %tail = slice.len %s
  %out = i64.add %r, %tail
  ret %out
}
"#;
        let parsed = parse_pcc_mem_ssa_function(dominating_slice, "f")
            .expect("dominating outer slice must remain visible in both arms and after if/else");
        assert_eq!(parsed.name, "f");
    }

    #[test]
    fn r17_p2_3_tokenizer_rejects_non_ascii_utf8_cleanly_without_panicking() {
        for bad_src in [
            "fn f(%x: i64) -> i64 { %a = i64.add %x, é\n ret %a }",
            "fn f(%x: i64) -> i64 { %a = i64.add %x, €1\n ret %a }",
            "fn f(%x: i64) -> i64 { %a = i64.add %x, 🚀->1\n ret %a }",
            "fn f(%é: i64) -> i64 { ret %é }",
        ] {
            let err = parse_pcc_mem_ssa_function(bad_src, "f")
                .expect_err("non-ASCII UTF-8 outside comments must fail closed without panicking");
            assert_eq!(err.code, "E_PCC_SSA_PARSE");
        }

        // Non-ASCII UTF-8 inside comments is stripped cleanly without error or panic.
        let commented = "// résumé — €100\nfn f(%x: i64) -> i64 {\n  # café\n  %a = i64.add %x, 1\n  ret %a\n}\n";
        let parsed = parse_pcc_mem_ssa_function(commented, "f")
            .expect("non-ASCII inside comments must be stripped cleanly");
        assert_eq!(parsed.name, "f");
    }

    #[test]
    fn r37_p1_1_tracks_high_bit_const_indices_and_slice_base_displacements() {
        // High-bit hex literal (`0x8000000000000000`) and negative literal (`-1`) MUST be
        // recorded as exact unsigned `u64` constant indices, NEVER as `has_dynamic_idx`.
        let hi_src = r#"
fn hi(buf.u8 %a, buf %b) -> i64 {
  %x = buf.load.u8 %a, 0x8000000000000000
  %y = buf.load %b, -1
  %r = i64.add %x, %y
  ret %r
}
"#;
        let hi_fn = parse_pcc_mem_ssa_function(hi_src, "hi").expect("parse hi");
        assert!(!hi_fn.params[0].has_dynamic_idx);
        assert_eq!(hi_fn.params[0].max_const_elem_idx, Some(0x8000_0000_0000_0000));
        assert!(!hi_fn.params[1].has_dynamic_idx);
        assert_eq!(hi_fn.params[1].max_const_elem_idx, Some(u64::MAX));

        // Constant slice base + constant index -> sum or overflow flag; constant base + dynamic
        // index -> `has_dynamic_idx` + `max_const_slice_base_elems`.
        let slice_src = r#"
fn sl(buf.u8 %a, buf.u8 %b, buf.u8 %c, %idx: i64) -> i64 {
  %sa = slice.view.u8 %a, 100, 16
  %va = slice.load.u8 %sa, 5
  %sb = slice.view.u8 %b, 0xfffffffffffffff0, 32
  %vb = slice.load.u8 %sb, 32
  %sc = slice.view.u8 %c, 0x100000, 16
  %vc = slice.load.u8 %sc, %idx
  %t = i64.add %va, %vb
  %r = i64.add %t, %vc
  ret %r
}
"#;
        let sl_fn = parse_pcc_mem_ssa_function(slice_src, "sl").expect("parse sl");
        assert_eq!(sl_fn.params[0].max_const_elem_idx, Some(105));
        assert!(!sl_fn.params[0].has_dynamic_idx);
        assert!(!sl_fn.params[0].const_idx_overflow);

        assert!(sl_fn.params[1].const_idx_overflow);
        assert!(!sl_fn.params[1].has_dynamic_idx);

        assert!(sl_fn.params[2].has_dynamic_idx);
        assert_eq!(sl_fn.params[2].max_const_slice_base_elems, 0x100000);
        assert!(!sl_fn.params[2].const_idx_overflow);
    }

    #[test]
    fn r37_p1_3_sound_constant_folding_and_unbounded_index_rejection() {
        // 1. Constant-folded `add 0x1000000000000000, 0x1000000000000000` and `shl 1, 61`
        //    MUST be tracked identically to literal `0x2000000000000000` (`1u64 << 61`).
        let folded_src = r#"
fn folded(buf %a, buf %b) -> i64 {
  %idx1 = i64.add 0x1000000000000000, 0x1000000000000000
  %va = buf.load %a, %idx1
  %idx2 = i64.shl 1, 61
  %vb = buf.load %b, %idx2
  %r = i64.add %va, %vb
  ret %r
}
"#;
        let folded_fn = parse_pcc_mem_ssa_function(folded_src, "folded").expect("parse folded");
        assert_eq!(folded_fn.params[0].max_const_elem_idx, Some(1u64 << 61));
        assert!(!folded_fn.params[0].has_dynamic_idx);
        assert!(!folded_fn.params[0].const_idx_overflow);
        assert_eq!(folded_fn.params[1].max_const_elem_idx, Some(1u64 << 61));
        assert!(!folded_fn.params[1].has_dynamic_idx);
        assert!(!folded_fn.params[1].const_idx_overflow);

        // 2. Mathematically wrapping constant arithmetic used as an index MUST set `const_idx_overflow`.
        let wrap_src = r#"
fn wrap_idx(buf.u8 %a, buf.u8 %b) -> i64 {
  %wa = i64.add 0xffffffffffffffff, 2
  %va = buf.load.u8 %a, %wa
  %wb = i64.shl 1, 64
  %vb = buf.load.u8 %b, %wb
  %r = i64.add %va, %vb
  ret %r
}
"#;
        let wrap_fn = parse_pcc_mem_ssa_function(wrap_src, "wrap_idx").expect("parse wrap_idx");
        assert!(wrap_fn.params[0].const_idx_overflow);
        assert!(wrap_fn.params[1].const_idx_overflow);

        // 3. `ParamOffset` and `LoopIvOffset` accumulate `max_const_slice_base_elems` (and overflow flag).
        let off_src = r#"
fn off_idx(buf.u8 %a, buf.u8 %b, %p: i64, %n: i64) -> i64 {
  %p_off = i64.add %p, 24
  %va = buf.load.u8 %a, %p_off
  %acc = iterate %n (%i, %s = %va) {
    %i_off = i64.add %i, 12
    %vb = buf.load.u8 %b, %i_off
    %ns = i64.add %s, %vb
    yield %ns
  }
  ret %acc
}
"#;
        let off_fn = parse_pcc_mem_ssa_function(off_src, "off_idx").expect("parse off_idx");
        assert!(off_fn.params[0].has_dynamic_idx);
        assert_eq!(off_fn.params[0].max_const_slice_base_elems, 24);
        assert!(off_fn.params[1].has_dynamic_idx);
        assert_eq!(off_fn.params[1].max_const_slice_base_elems, 12);

        // 4. Unprovable computed indices (`add %a, %b`, `xor %a, 1`, `shl %i, 1`, `sub %a, 1`,
        //    non-monotone loop accumulator) and dynamic `slice.view` base offset MUST fail closed
        //    with `E_PCC_MEM_UNBOUNDED_INDEX_EXPR`.
        for (label, bad_src) in [
            (
                "add two params",
                "fn f(buf %b, %a: i64, %c: i64) -> i64 {\n  %idx = i64.add %a, %c\n  %v = buf.load %b, %idx\n  ret %v\n}\n",
            ),
            (
                "xor param with 1",
                "fn f(buf %b, %a: i64) -> i64 {\n  %idx = i64.xor %a, 1\n  %v = buf.load %b, %idx\n  ret %v\n}\n",
            ),
            (
                "shl loop iv",
                "fn f(buf %b, %n: i64) -> i64 {\n  for %i = 0 .. %n {\n    %idx = i64.shl %i, 1\n    buf.store %b, %idx, 1\n  }\n  ret 0\n}\n",
            ),
            (
                "sub param by 1 (wraps at 0)",
                "fn f(buf %b, %a: i64) -> i64 {\n  %idx = i64.sub %a, 1\n  %v = buf.load %b, %idx\n  ret %v\n}\n",
            ),
            (
                "dynamic slice.view base offset",
                "fn f(buf %b, %off: i64) -> i64 {\n  %s = slice.view %b, %off, 16\n  %v = slice.load %s, 0\n  ret %v\n}\n",
            ),
            (
                "non-unit-step loop accumulator index",
                "fn f(buf %b, %n: i64) -> i64 {\n  %r = iterate %n (%i, %acc = 0) {\n    buf.store %b, %acc, %i\n    %next = i64.add %acc, 2\n    yield %next\n  }\n  ret %r\n}\n",
            ),
            (
                "ite hiding huge const behind cond",
                "fn f(buf %b, %c: i64) -> i64 {\n  %idx = if %c { yield 0x2000000000000000 } else { yield 0 }\n  %v = buf.load %b, %idx\n  ret %v\n}\n",
            ),
        ] {
            let err = parse_pcc_mem_ssa_function(bad_src, "f").expect_err(&format!(
                "{label} MUST fail closed with E_PCC_MEM_UNBOUNDED_INDEX_EXPR"
            ));
            assert_eq!(
                err.code, "E_PCC_MEM_UNBOUNDED_INDEX_EXPR",
                "wrong error code for {label}: {err}"
            );
        }

        // 5. `ast_has_loop` accurately detects top-level and `if`-nested loops vs loop-free ASTs.
        let loop_free = parse_pcc_mem_ssa_function(
            "fn lf(buf %b, %c: i64) -> i64 {\n  %r = if %c { yield 1 } else { yield 2 }\n  ret %r\n}\n",
            "lf",
        )
        .unwrap();
        assert!(!loop_free.has_loop);
        assert!(!ast_has_loop(&loop_free.stmts));

        let nested_loop = parse_pcc_mem_ssa_function(
            "fn nl(buf %b, %c: i64, %n: i64) -> i64 {\n  %r = if %c {\n    for %i = 0 .. %n {\n      buf.store %b, %i, 1\n    }\n    yield 1\n  } else {\n    yield 0\n  }\n  ret %r\n}\n",
            "nl",
        )
        .unwrap();
        assert!(nested_loop.has_loop);
        assert!(ast_has_loop(&nested_loop.stmts));
    }

    #[test]
    fn r38_p1_3_exact_per_access_provenance_stride_and_loop_bound_distinction() {
        // 1. `%j = add %p, 2; buf.load %b, %j` records `ScalarParam { param_id: p_id, offset_elems: 2 }`
        //    with exact `elem_stride: 8` and `is_write: false`.
        let src_param_off = r#"
fn param_off(buf %b, %p: i64) -> i64 {
  %j = i64.add %p, 2
  %v = buf.load %b, %j
  ret %v
}
"#;
        let f1 = parse_pcc_mem_ssa_function(src_param_off, "param_off").expect("parse param_off");
        assert_eq!(
            f1.accesses,
            vec![PccMemAccessSummary {
                buf_param_id: 0,
                is_write: false,
                elem_stride: 8,
                origin: PccMemAccessOrigin::ScalarParam {
                    param_id: 1,
                    offset_elems: 2,
                },
            }]
        );

        // 2. `slice.view %b, 3, %len; slice.load %s, %p` records `ScalarParam { param_id: p_id, offset_elems: 3 }`
        //    and combining slice base 3 + param offset 5 records `offset_elems: 8` (and u8 stride = 1).
        let src_slice_param = r#"
fn slice_param(buf %b, buf.u8 %u, %p: i64, %len: i64) -> i64 {
  %s = slice.view %b, 3, %len
  %v1 = slice.load %s, %p
  %su = slice.view.u8 %u, 3, %len
  %p5 = i64.add %p, 5
  slice.store.u8 %su, %p5, %v1
  ret %v1
}
"#;
        let f2 = parse_pcc_mem_ssa_function(src_slice_param, "slice_param")
            .expect("parse slice_param");
        assert_eq!(
            f2.accesses,
            vec![
                PccMemAccessSummary {
                    buf_param_id: 0,
                    is_write: false,
                    elem_stride: 8,
                    origin: PccMemAccessOrigin::ScalarParam {
                        param_id: 2,
                        offset_elems: 3,
                    },
                },
                PccMemAccessSummary {
                    buf_param_id: 1,
                    is_write: true,
                    elem_stride: 1,
                    origin: PccMemAccessOrigin::ScalarParam {
                        param_id: 2,
                        offset_elems: 8,
                    },
                },
            ]
        );

        // 3. `buf.load %b, %n` (where `%n` is `loop_bound_param`) records
        //    `LoopBoundParam { param_id: n_id, offset_elems: 0 }` — even when it appears BEFORE
        //    the `iterate` loop! — distinctly from `buf.load %b, %iv` (`LoopIv { offset_elems: 0 }`),
        //    ordinary scalar `%p` (`ScalarParam`), and monotone accumulator (`MonotoneLoopAcc`).
        let src_loop_vs_bound = r#"
fn loop_vs_bound(buf %b, buf.u8 %u, %p: i64, %n: i64) -> i64 {
  %pre = buf.load %b, %n
  %s = slice.view.u8 %u, 4, %n
  %acc_out = iterate %n (%iv, %acc = 0) {
    %v_iv = buf.load %b, %iv
    %v_p = buf.load %b, %p
    slice.store.u8 %s, %acc, %v_iv
    %next = i64.add %acc, 1
    %keep = i64.add %v_p, %pre
    %cond = i64.lt %keep, 0
    %y = if %cond { yield %acc } else { yield %next }
    yield %y
  }
  %n_plus_1 = i64.add %n, 1
  buf.store %b, %n_plus_1, %acc_out
  ret %acc_out
}
"#;
        let f3 = parse_pcc_mem_ssa_function(src_loop_vs_bound, "loop_vs_bound")
            .expect("parse loop_vs_bound");
        assert_eq!(f3.loop_bound_param, Some(3));
        assert_eq!(
            f3.accesses,
            vec![
                PccMemAccessSummary {
                    buf_param_id: 0,
                    is_write: false,
                    elem_stride: 8,
                    origin: PccMemAccessOrigin::LoopBoundParam {
                        param_id: 3,
                        offset_elems: 0,
                    },
                },
                PccMemAccessSummary {
                    buf_param_id: 0,
                    is_write: false,
                    elem_stride: 8,
                    origin: PccMemAccessOrigin::LoopIv {
                        bound: PccMemLoopBound::Param(3),
                        offset_elems: 0,
                    },
                },
                PccMemAccessSummary {
                    buf_param_id: 0,
                    is_write: false,
                    elem_stride: 8,
                    origin: PccMemAccessOrigin::ScalarParam {
                        param_id: 2,
                        offset_elems: 0,
                    },
                },
                PccMemAccessSummary {
                    buf_param_id: 1,
                    is_write: true,
                    elem_stride: 1,
                    origin: PccMemAccessOrigin::MonotoneLoopAcc {
                        bound: PccMemLoopBound::Param(3),
                        offset_elems: 4,
                    },
                },
                PccMemAccessSummary {
                    buf_param_id: 0,
                    is_write: true,
                    elem_stride: 8,
                    origin: PccMemAccessOrigin::LoopBoundParam {
                        param_id: 3,
                        offset_elems: 1,
                    },
                },
            ]
        );

        // 4. Overflow in slice base + ParamOffset sets `const_idx_overflow = true`.
        let src_ov = r#"
fn slice_ov(buf %b, %p: i64, %len: i64) -> i64 {
  %s = slice.view %b, 0xffffffffffffffff, %len
  %p1 = i64.add %p, 1
  %v = slice.load %s, %p1
  ret %v
}
"#;
        let f4 = parse_pcc_mem_ssa_function(src_ov, "slice_ov").expect("parse slice_ov");
        assert!(f4.params[0].const_idx_overflow);
        assert_eq!(f4.accesses.len(), 1);
    }

    #[test]
    fn r40_p1_3_retains_governing_loop_bound_and_rejects_unprovable_or_negative_loop_bounds() {
        // 1. Mixed parameter-bound loop and literal-bound loop preserve distinct `PccMemLoopBound`s
        //    on their `LoopIv` and `MonotoneLoopAcc` accesses.
        let mixed_src = r#"
fn mixed_loops(buf.u8 %buf_dyn, buf.u8 %buf_lit, %n: i64) -> i64 {
  %s1 = iterate %n (%i, %a1 = 0) {
    %v1 = buf.load.u8 %buf_dyn, %i
    %n1 = i64.add %a1, %v1
    yield %n1
  }
  %c2 = i64.add 1, 1
  %s2 = iterate %c2 (%j, %acc = 0) {
    %j3 = i64.add %j, 3
    %v2 = buf.load.u8 %buf_lit, %j3
    buf.store.u8 %buf_lit, %acc, %v2
    %next = i64.add %acc, 1
    yield %next
  }
  %out = i64.add %s1, %s2
  ret %out
}
"#;
        let parsed = parse_pcc_mem_ssa_function(mixed_src, "mixed_loops").expect("parse mixed");
        assert_eq!(parsed.loop_bound_param, Some(2));
        assert_eq!(
            parsed.accesses,
            vec![
                PccMemAccessSummary {
                    buf_param_id: 0,
                    is_write: false,
                    elem_stride: 1,
                    origin: PccMemAccessOrigin::LoopIv {
                        bound: PccMemLoopBound::Param(2),
                        offset_elems: 0,
                    },
                },
                PccMemAccessSummary {
                    buf_param_id: 1,
                    is_write: false,
                    elem_stride: 1,
                    origin: PccMemAccessOrigin::LoopIv {
                        bound: PccMemLoopBound::Literal(2),
                        offset_elems: 3,
                    },
                },
                PccMemAccessSummary {
                    buf_param_id: 1,
                    is_write: true,
                    elem_stride: 1,
                    origin: PccMemAccessOrigin::MonotoneLoopAcc {
                        bound: PccMemLoopBound::Literal(2),
                        offset_elems: 0,
                    },
                },
            ]
        );

        // 2. Two distinct parameter loop bounds clear `loop_bound_param` to `None` while retaining
        //    each loop's exact `Param(pid)` on its recorded accesses.
        let two_params_src = r#"
fn two_params(buf.u8 %a, buf.u8 %b, %n: i64, %m: i64) -> i64 {
  for %i = 0 .. %n {
    %v1 = buf.load.u8 %a, %i
  }
  for %j = 0 .. %m {
    %v2 = buf.load.u8 %b, %j
  }
  ret 0
}
"#;
        let two_fn = parse_pcc_mem_ssa_function(two_params_src, "two_params").expect("parse two");
        assert_eq!(two_fn.loop_bound_param, None);
        assert_eq!(
            two_fn.accesses[0].origin,
            PccMemAccessOrigin::LoopIv {
                bound: PccMemLoopBound::Param(2),
                offset_elems: 0,
            }
        );
        assert_eq!(
            two_fn.accesses[1].origin,
            PccMemAccessOrigin::LoopIv {
                bound: PccMemLoopBound::Param(3),
                offset_elems: 0,
            }
        );

        // 3. Negative immediate, negative constant-folded, mathematically wrapped constant-folded,
        //    and unprovable computed loop bounds MUST fail closed with `E_PCC_MEM_UNBOUNDED_INDEX_EXPR`.
        for (label, bad_src) in [
            (
                "negative imm for-loop bound",
                "fn f(buf.u8 %b) -> i64 {\n  for %i = 0 .. -1 {\n    %v = buf.load.u8 %b, %i\n  }\n  ret 0\n}\n",
            ),
            (
                "high-bit negative hex iterate bound",
                "fn f(buf.u8 %b) -> i64 {\n  %s = iterate 0x8000000000000000 (%i, %a = 0) {\n    %v = buf.load.u8 %b, %i\n    yield %v\n  }\n  ret %s\n}\n",
            ),
            (
                "negative constant-folded bound",
                "fn f(buf.u8 %b) -> i64 {\n  %k = i64.shl 1, 63\n  for %i = 0 .. %k {\n    %v = buf.load.u8 %b, %i\n  }\n  ret 0\n}\n",
            ),
            (
                "wrapped constant-folded bound",
                "fn f(buf.u8 %b) -> i64 {\n  %k = i64.add 0xffffffffffffffff, 2\n  for %i = 0 .. %k {\n    %v = buf.load.u8 %b, %i\n  }\n  ret 0\n}\n",
            ),
            (
                "computed param+1 loop bound",
                "fn f(buf.u8 %b, %n: i64) -> i64 {\n  %k = i64.add %n, 1\n  %s = iterate %k (%i, %a = 0) {\n    %v = buf.load.u8 %b, %i\n    %nxt = i64.add %a, %v\n    yield %nxt\n  }\n  ret %s\n}\n",
            ),
        ] {
            let err = parse_pcc_mem_ssa_function(bad_src, "f")
                .expect_err(&format!("{label} MUST fail closed"));
            assert_eq!(
                err.code, "E_PCC_MEM_UNBOUNDED_INDEX_EXPR",
                "wrong error code for {label}: {err}"
            );
        }
    }

    #[test]
    fn r42_p1_e_slice_view_and_slice_len_match_nssa_module_negative_clamping() {
        // 1. Constant negative length (`slice.view %b, 0, -1; slice.len`) MUST yield `Imm(0)`
        //    (matching `nssa_module.rs` fail-closed clamping!).
        let neg_len_src = r#"
fn neg_len(buf %b) -> i64 {
  %s = slice.view %b, 0, -1
  %l = slice.len %s
  ret %l
}
"#;
        let neg_len_fn = parse_pcc_mem_ssa_function(neg_len_src, "neg_len").unwrap();
        assert_eq!(
            neg_len_fn.stmts,
            vec![PccMemStmt::Bin {
                dst: 1,
                op: PccMemBinOp::Add,
                lhs: PccMemOperand::Imm(0),
                rhs: PccMemOperand::Imm(0),
            }]
        );
        assert_eq!(neg_len_fn.ret, PccMemOperand::Var(1));

        // 2. Constant-folded negative length (`%k = 0 - 5`) and negative offset (`-1`)
        //    MUST ALSO clamp `(base, len)` to `(Var(buf), Imm(0))`!
        let neg_off_src = r#"
fn neg_off(buf.u8 %b) -> i64 {
  %k = i64.sub 0, 5
  %s1 = slice.view.u8 %b, 0, %k
  %l1 = slice.len.u8 %s1
  %s2 = slice.view.u8 %b, -1, 16
  %l2 = slice.len.u8 %s2
  %out = i64.add %l1, %l2
  ret %out
}
"#;
        let neg_off_fn = parse_pcc_mem_ssa_function(neg_off_src, "neg_off").unwrap();
        assert!(neg_off_fn.stmts.contains(&PccMemStmt::Bin {
            dst: 2,
            op: PccMemBinOp::Add,
            lhs: PccMemOperand::Imm(0),
            rhs: PccMemOperand::Imm(0),
        }));
        assert!(neg_off_fn.stmts.contains(&PccMemStmt::Bin {
            dst: 3,
            op: PccMemBinOp::Add,
            lhs: PccMemOperand::Imm(0),
            rhs: PccMemOperand::Imm(0),
        }));

        // 3. Dynamic length (`slice.view %b, 0, %n; slice.len`) MUST emit exact
        //    `Lt(Var(n), 0)` + `Ite(Var(neg), [], Imm(0), [], Var(n))` clamping negative `%n` -> `0`.
        let dyn_len_src = r#"
fn dyn_len(buf %b, %n: i64) -> i64 {
  %s = slice.view %b, 0, %n
  %l = slice.len %s
  ret %l
}
"#;
        let dyn_len_fn = parse_pcc_mem_ssa_function(dyn_len_src, "dyn_len").unwrap();
        assert_eq!(
            dyn_len_fn.stmts,
            vec![
                PccMemStmt::Bin {
                    dst: 3,
                    op: PccMemBinOp::Lt,
                    lhs: PccMemOperand::Var(1),
                    rhs: PccMemOperand::Imm(0),
                },
                PccMemStmt::Ite {
                    dst: 2,
                    cond: PccMemOperand::Var(3),
                    then_stmts: Vec::new(),
                    then_yield: PccMemOperand::Imm(0),
                    else_stmts: Vec::new(),
                    else_yield: PccMemOperand::Var(1),
                },
            ]
        );
        assert_eq!(dyn_len_fn.ret, PccMemOperand::Var(2));

        // 4. Negative / high-bit constant offset (`0xfffffffffffffff0`) STILL records
        //    `const_idx_overflow = true` on `slice.load.u8 %s, 32` for `pcc_mem`, while clamping
        //    both `SliceLoadU8.len` and `slice.len.u8` to `Imm(0)`.
        let over_src = r#"
fn over_slice(buf.u8 %b) -> i64 {
  %s = slice.view.u8 %b, 0xfffffffffffffff0, 32
  %v = slice.load.u8 %s, 32
  %l = slice.len.u8 %s
  %r = i64.add %v, %l
  ret %r
}
"#;
        let over_fn = parse_pcc_mem_ssa_function(over_src, "over_slice").unwrap();
        assert!(over_fn.params[0].const_idx_overflow);
        assert_eq!(
            over_fn.stmts[0],
            PccMemStmt::SliceLoadU8 {
                dst: 1,
                base: PccMemOperand::Var(0),
                len: PccMemOperand::Imm(0),
                idx: PccMemOperand::Imm(32),
            }
        );
        assert_eq!(
            over_fn.stmts[1],
            PccMemStmt::Bin {
                dst: 2,
                op: PccMemBinOp::Add,
                lhs: PccMemOperand::Imm(0),
                rhs: PccMemOperand::Imm(0),
            }
        );
    }

    #[test]
    fn r44_p1_1_rejects_invalid_fn_names() {
        for (label, bad_src) in [
            ("quoted string", r#"fn "foo @bar("(%x: i64) -> i64 { ret %x }"#),
            ("at-prefix", "fn @evil(%x: i64) -> i64 { ret %x }"),
            ("at-infix", "fn foo@bar(%x: i64) -> i64 { ret %x }"),
            ("digit-start", "fn 1bad(%x: i64) -> i64 { ret %x }"),
            ("hyphen", "fn foo-bar(%x: i64) -> i64 { ret %x }"),
            ("dot", "fn foo.bar(%x: i64) -> i64 { ret %x }"),
            ("percent", "fn %f(%x: i64) -> i64 { ret %x }"),
        ] {
            let err = parse_pcc_mem_ssa_function(bad_src, "f")
                .expect_err(&format!("{label} MUST fail closed with E_INVALID_FN_NAME"));
            assert_eq!(
                err.code, "E_INVALID_FN_NAME",
                "expected E_INVALID_FN_NAME for {label}, got: {err}"
            );
        }
    }

    #[test]
    fn r44_p1_2_enforces_buffers_first_abi() {
        for (label, bad_src) in [
            (
                "scalar before buf",
                "fn f(%x: i64, buf %b) -> i64 { ret %x }",
            ),
            (
                "scalar before buf.u8",
                "fn f(%x: i64, buf.u8 %b) -> i64 { ret %x }",
            ),
            (
                "buf then scalar then buf.u8",
                "fn f(buf %a, %x: i64, buf.u8 %b) -> i64 { ret %x }",
            ),
        ] {
            let err = parse_pcc_mem_ssa_function(bad_src, "f").expect_err(&format!(
                "{label} MUST fail closed with E_ABI_INTERLEAVED_PARAMS"
            ));
            assert_eq!(
                err.code, "E_ABI_INTERLEAVED_PARAMS",
                "expected E_ABI_INTERLEAVED_PARAMS for {label}, got: {err}"
            );
        }

        let good_src = "fn f(buf.u8 %a, buf %b, %x: i64, %y: i64) -> i64 { %s = i64.add %x, %y\n ret %s }";
        let parsed = parse_pcc_mem_ssa_function(good_src, "f")
            .expect("valid buffers-first signature must parse cleanly");
        assert_eq!(parsed.params.len(), 4);
        assert_eq!(parsed.params[0].kind, PccMemParamKind::BufU8);
        assert_eq!(parsed.params[1].kind, PccMemParamKind::BufWord64);
        assert_eq!(parsed.params[2].kind, PccMemParamKind::I64);
        assert_eq!(parsed.params[3].kind, PccMemParamKind::I64);
    }

    #[test]
    fn r44_p1_3_forbids_buffer_handles_as_scalar_i64_operands() {
        for (label, bad_src) in [
            ("ret %b (buf)", "fn f(buf %b) -> i64 { ret %b }"),
            ("ret %b (buf.u8)", "fn f(buf.u8 %b) -> i64 { ret %b }"),
            (
                "buf.store value is buffer handle",
                "fn f(buf %dst, buf %src) -> i64 { buf.store %dst, 0, %src\n ret 0 }",
            ),
            (
                "buf.store.u8 value is buffer handle",
                "fn f(buf.u8 %dst, buf.u8 %src) -> i64 { buf.store.u8 %dst, 0, %src\n ret 0 }",
            ),
            (
                "buf.load idx is buffer handle",
                "fn f(buf %dst, buf %src) -> i64 { %v = buf.load %dst, %src\n ret %v }",
            ),
            (
                "i64.add buffer handle",
                "fn f(buf %b) -> i64 { %v = i64.add %b, 1\n ret %v }",
            ),
            (
                "i64.neg buffer handle",
                "fn f(buf.u8 %b) -> i64 { %v = i64.neg %b\n ret %v }",
            ),
            (
                "if condition is buffer handle",
                "fn f(buf %b) -> i64 { %r = if %b { yield 1 } else { yield 0 }\n ret %r }",
            ),
            (
                "iterate bound is buffer handle",
                "fn f(buf %b) -> i64 { iterate %b (%i) { %v = buf.load %b, %i }\n ret 0 }",
            ),
            (
                "for bound is buffer handle",
                "fn f(buf %b) -> i64 { for %i = 0 .. %b { %v = buf.load %b, %i }\n ret 0 }",
            ),
            (
                "slice.view length is buffer handle",
                "fn f(buf %b) -> i64 { %s = slice.view %b, 0, %b\n ret 0 }",
            ),
            (
                "yield buffer handle in if",
                "fn f(buf %b, %c: i64) -> i64 { %r = if %c { yield %b } else { yield 0 }\n ret %r }",
            ),
        ] {
            let err = parse_pcc_mem_ssa_function(bad_src, "f")
                .expect_err(&format!("{label} MUST fail closed with E_PCC_TYPE_MISMATCH"));
            assert_eq!(
                err.code, "E_PCC_TYPE_MISMATCH",
                "expected E_PCC_TYPE_MISMATCH for {label}, got: {err}"
            );
        }

        // Valid buffer/slice operations continue resolving buffer handles via `buf_ids`.
        let valid_src = r#"
fn ok(buf %w, buf.u8 %b, %n: i64) -> i64 {
  %sw = slice.view %w, 0, %n
  %sb = slice.view.u8 %b, 0, %n
  %v0 = buf.load %w, 0
  %v1 = buf.load.u8 %b, 0
  buf.store %w, 1, %v0
  buf.store.u8 %b, 1, %v1
  %l0 = slice.load %sw, 0
  %l1 = slice.load.u8 %sb, 0
  %r = i64.add %l0, %l1
  ret %r
}
"#;
        let parsed = parse_pcc_mem_ssa_function(valid_src, "ok")
            .expect("valid buffer and slice ops must still parse cleanly");
        assert_eq!(parsed.name, "ok");
    }
}


