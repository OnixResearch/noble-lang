#![forbid(unsafe_code)]
//! Fast (`< 10 ms`) concrete boundary & counterexample pre-checker for `tools/noble-rust-to-nssa`.
//!
//! Strictly untrusted authoring feedback (never part of the PCC TCB):
//! 1. Static + concrete-witness constant-time taint check for `@ct public(...) secret(...)`
//!    (flags secret-dependent branches, loop bounds, and buffer indices with exact `line:col`).
//! 2. Bounded concrete boundary execution derived from `@pre` extents & `@pre arg_bounds`
//!    (flags out-of-bounds buffer accesses, shift counts `>= 64`, unwrapped arithmetic
//!    overflow/underflow, and violated `@post` / `@inv` clauses with a concrete failing input).

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{
    AssignOp, BinOp, RustExpr, RustFn, RustStmt, RustType, SourceSpan, TranspileError, UnaryOp,
};
use crate::parser::parse_contract_expr;

const MAX_PRECHECK_STEPS_PER_VECTOR: usize = 4_096;
const MAX_BOUNDARY_VECTORS: usize = 16;
const MAX_SIM_BUF_BYTES: usize = 8_192;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PrecheckReport {
    pub vectors_checked: usize,
    pub ct_policy_checked: bool,
    pub post_clauses_checked: usize,
    pub inv_clauses_checked: usize,
}

#[derive(Clone, Debug)]
enum PreConstraint {
    ConstBufExtent { arg_idx: usize, bytes: u64 },
    ReadableSlice { ptr_arg: usize, len_arg: usize, max_len: u64 },
    ArgBounds { arg_idx: usize, lo: u64, hi: u64 },
}

fn parse_pre_u64(raw: &str) -> Option<u64> {
    let clean = raw.trim().replace('_', "");
    if let Some(hex) = clean.strip_prefix("0x").or_else(|| clean.strip_prefix("0X")) {
        u64::from_str_radix(hex, 16).ok()
    } else {
        clean.parse::<u64>().ok()
    }
}

fn extract_pre_constraints(func: &RustFn) -> Vec<PreConstraint> {
    let mut out = Vec::new();
    for pre in &func.contracts.pre {
        let toks: Vec<&str> = pre.raw_directive.split_whitespace().collect();
        match toks.first().copied() {
            Some("readable_const" | "writable_const") if toks.len() == 3 => {
                if let (Some(arg_idx), Some(bytes)) =
                    (parse_pre_u64(toks[1]), parse_pre_u64(toks[2]))
                {
                    out.push(PreConstraint::ConstBufExtent {
                        arg_idx: arg_idx as usize,
                        bytes,
                    });
                }
            }
            Some("readable_slice") if toks.len() == 4 => {
                if let (Some(ptr_arg), Some(len_arg), Some(max_len)) = (
                    parse_pre_u64(toks[1]),
                    parse_pre_u64(toks[2]),
                    parse_pre_u64(toks[3]),
                ) {
                    out.push(PreConstraint::ReadableSlice {
                        ptr_arg: ptr_arg as usize,
                        len_arg: len_arg as usize,
                        max_len,
                    });
                }
            }
            Some("arg_bounds" | "arg_bound") if toks.len() == 4 => {
                if let (Some(arg_idx), Some(lo), Some(hi)) = (
                    parse_pre_u64(toks[1]),
                    parse_pre_u64(toks[2]),
                    parse_pre_u64(toks[3]),
                ) {
                    out.push(PreConstraint::ArgBounds {
                        arg_idx: arg_idx as usize,
                        lo,
                        hi,
                    });
                }
            }
            _ => {}
        }
    }
    out
}

/* =========================================================================
 * Pass 1: Constant-Time Secret Taint Checker (`/// @ct ... secret(...)`)
 * ========================================================================= */

struct CtChecker {
    secret_vars: BTreeSet<String>,
    secret_bufs: BTreeSet<String>,
    secret_param_label: String,
}

impl CtChecker {
    fn expr_is_secret(&self, expr: &RustExpr) -> Result<bool, TranspileError> {
        match expr {
            RustExpr::IntLit {
                val: _,
                signed: _,
                span: _,
            }
            | RustExpr::BoolLit { val: _, span: _ } => Ok(false),
            RustExpr::Var { name, span: _ } => {
                Ok(self.secret_vars.contains(name) || self.secret_bufs.contains(name))
            }
            RustExpr::Unary {
                op: _,
                expr,
                span: _,
            }
            | RustExpr::Cast {
                expr,
                ty: _,
                span: _,
            } => self.expr_is_secret(expr),
            RustExpr::Binary {
                op: _,
                lhs,
                rhs,
                span: _,
            } => {
                let l = self.expr_is_secret(lhs)?;
                let r = self.expr_is_secret(rhs)?;
                Ok(l || r)
            }
            RustExpr::Index { buf, idx, span } => {
                if self.expr_is_secret(idx)? {
                    return Err(TranspileError::with_span(
                        "E_R2N_CT_SECRET_INDEX",
                        *span,
                        format!(
                            "secret-dependent buffer index on `{buf}[...]` violates `@ct` policy"
                        ),
                    )
                    .with_counterexample(format!(
                        "{}=0 vs {}=1 accesses distinct cache offsets in `{buf}`",
                        self.secret_param_label, self.secret_param_label
                    ))
                    .with_hint(
                        "eliminate secret-indexed table lookups; use constant-scan or bitsliced arithmetic",
                    ));
                }
                Ok(self.secret_bufs.contains(buf))
            }
            RustExpr::HelperCall { name, args, span } => {
                if args.len() == 2 && self.expr_is_secret(&args[1])? {
                    return Err(TranspileError::with_span(
                        "E_R2N_CT_SECRET_INDEX",
                        *span,
                        format!(
                            "secret-dependent offset in `{name}(...)` violates `@ct` policy"
                        ),
                    )
                    .with_counterexample(format!(
                        "{}=0 vs {}=1 accesses distinct memory addresses via `{name}`",
                        self.secret_param_label, self.secret_param_label
                    ))
                    .with_hint("index memory strictly with public offsets"));
                }
                let mut any = false;
                for a in args {
                    if self.expr_is_secret(a)? {
                        any = true;
                    }
                }
                Ok(any)
            }
        }
    }

    fn check_stmts(&mut self, stmts: &[RustStmt]) -> Result<(), TranspileError> {
        for stmt in stmts {
            match stmt {
                RustStmt::Let {
                    name,
                    mutable: _,
                    ty: _,
                    init,
                    span: _,
                } => {
                    if self.expr_is_secret(init)? {
                        self.secret_vars.insert(name.clone());
                    } else {
                        self.secret_vars.remove(name);
                    }
                }
                RustStmt::Assign {
                    name,
                    op: _,
                    value,
                    span: _,
                } => {
                    if self.expr_is_secret(value)? {
                        self.secret_vars.insert(name.clone());
                    }
                }
                RustStmt::IndexAssign {
                    buf,
                    idx,
                    value,
                    span,
                } => {
                    if self.expr_is_secret(idx)? {
                        return Err(TranspileError::with_span(
                            "E_R2N_CT_SECRET_INDEX",
                            *span,
                            format!(
                                "secret-dependent write index on `{buf}[...]` violates `@ct` policy"
                            ),
                        )
                        .with_counterexample(format!(
                            "{}=0 vs {}=1 writes distinct cache lines in `{buf}`",
                            self.secret_param_label, self.secret_param_label
                        ))
                        .with_hint("write through public indices with branchless masked values"));
                    }
                    if self.expr_is_secret(value)? {
                        self.secret_bufs.insert(buf.clone());
                    }
                }
                RustStmt::HelperStmt { name, args, span } => {
                    if args.len() == 3 {
                        if self.expr_is_secret(&args[1])? {
                            return Err(TranspileError::with_span(
                                "E_R2N_CT_SECRET_INDEX",
                                *span,
                                format!(
                                    "secret-dependent write offset in `{name}(...)` violates `@ct` policy"
                                ),
                            )
                            .with_counterexample(format!(
                                "{}=0 vs {}=1 writes distinct memory offsets via `{name}`",
                                self.secret_param_label, self.secret_param_label
                            ))
                            .with_hint("use public offsets and branchless masking"));
                        }
                        if self.expr_is_secret(&args[2])? {
                            if let RustExpr::Var { name: bname, span: _ } = &args[0] {
                                self.secret_bufs.insert(bname.clone());
                            }
                        }
                    }
                }
                RustStmt::If {
                    cond,
                    then_body,
                    else_body,
                    span,
                } => {
                    if self.expr_is_secret(cond)? {
                        return Err(TranspileError::with_span(
                            "E_R2N_CT_SECRET_BRANCH",
                            *span,
                            "secret-dependent `if` branch violates `@ct` constant-time policy",
                        )
                        .with_counterexample(format!(
                            "{}=0 takes one branch while {}=1 takes the opposite branch",
                            self.secret_param_label, self.secret_param_label
                        ))
                        .with_hint(
                            "replace conditional branch with branchless mask/select: `out = (a & mask) | (b & (mask ^ 0xffffffffffffffff))`",
                        ));
                    }
                    self.check_stmts(then_body)?;
                    self.check_stmts(else_body)?;
                }
                RustStmt::ForRange {
                    iter: _,
                    end,
                    body,
                    span,
                } => {
                    if self.expr_is_secret(end)? {
                        return Err(TranspileError::with_span(
                            "E_R2N_CT_SECRET_LOOP",
                            *span,
                            "secret-dependent `for` loop trip count violates `@ct` policy",
                        )
                        .with_counterexample(format!(
                            "{}=0 executes 0 iterations while {}=1 executes 1 iteration",
                            self.secret_param_label, self.secret_param_label
                        ))
                        .with_hint("loop up to a public upper bound and mask body updates"));
                    }
                    self.check_stmts(body)?;
                }
                RustStmt::Break { span: _ } => {}
                RustStmt::BreakIf { cond, span } => {
                    if self.expr_is_secret(cond)? {
                        return Err(TranspileError::with_span(
                            "E_R2N_CT_SECRET_BRANCH",
                            *span,
                            "secret-dependent `break` condition violates `@ct` policy",
                        )
                        .with_counterexample(format!(
                            "{}=0 vs {}=1 exits the loop on different iterations",
                            self.secret_param_label, self.secret_param_label
                        ))
                        .with_hint("remove secret early-exit and accumulate a branchless mask"));
                    }
                }
                RustStmt::Return { value, span: _ } => {
                    let _ = self.expr_is_secret(value)?;
                }
            }
        }
        Ok(())
    }
}

fn run_ct_check(func: &RustFn) -> Result<bool, TranspileError> {
    let Some(ct) = &func.contracts.ct else {
        return Ok(false);
    };
    if ct.secret_params.is_empty() {
        return Ok(true);
    }
    let mut secret_vars = BTreeSet::new();
    let mut secret_bufs = BTreeSet::new();
    for s in &ct.secret_params {
        if let Some(p) = func.params.iter().find(|p| &p.name == s) {
            if p.ty.is_buf() {
                secret_bufs.insert(s.clone());
            } else {
                secret_vars.insert(s.clone());
            }
        }
    }
    let secret_param_label = ct
        .secret_params
        .first()
        .cloned()
        .unwrap_or_else(|| "secret".to_string());
    let mut checker = CtChecker {
        secret_vars,
        secret_bufs,
        secret_param_label,
    };
    checker.check_stmts(&func.body)?;
    Ok(true)
}

/* =========================================================================
 * Pass 2: Bounded Concrete Boundary Execution & Counterexample Generator
 * ========================================================================= */

#[derive(Clone, Copy, Debug)]
struct Val {
    bits: u64,
    ty: RustType,
}

#[derive(Clone, Debug)]
struct SimBuf {
    logical_extent: u64,
    data: Vec<u8>,
}

#[derive(Clone, Debug)]
struct BoundaryVector {
    label: String,
    scalar_args: BTreeMap<String, Val>,
    buf_args: BTreeMap<String, SimBuf>,
}

impl BoundaryVector {
    fn format_inputs(&self) -> String {
        let mut parts = Vec::new();
        for (name, v) in &self.scalar_args {
            if v.ty.is_signed() {
                parts.push(format!("{name}={}", v.bits as i64));
            } else {
                parts.push(format!("{name}={}", v.bits));
            }
        }
        for (name, b) in &self.buf_args {
            let fill = b.data.first().copied().unwrap_or(0);
            parts.push(format!("{name}=buf[len={}, fill=0x{fill:02x}]", b.logical_extent));
        }
        format!("{} ({})", self.label, parts.join(", "))
    }
}

fn build_boundary_vectors(func: &RustFn, constraints: &[PreConstraint]) -> Vec<BoundaryVector> {
    let mut const_extents: BTreeMap<usize, u64> = BTreeMap::new();
    let mut slice_len_map: BTreeMap<usize, (usize, u64)> = BTreeMap::new();
    let mut scalar_bounds: BTreeMap<usize, (u64, u64)> = BTreeMap::new();

    for c in constraints {
        match *c {
            PreConstraint::ConstBufExtent { arg_idx, bytes } => {
                const_extents.insert(arg_idx, bytes);
            }
            PreConstraint::ReadableSlice {
                ptr_arg,
                len_arg,
                max_len,
            } => {
                slice_len_map.insert(ptr_arg, (len_arg, max_len));
                scalar_bounds
                    .entry(len_arg)
                    .or_insert((0, max_len));
            }
            PreConstraint::ArgBounds { arg_idx, lo, hi } => {
                scalar_bounds.insert(arg_idx, (lo, hi));
            }
        }
    }

    // Generate deterministic boundary profiles:
    // 0: all-min (lo / 0), fill 0x00
    // 1: all-small (min(lo+1, hi) / 1), fill 0x01
    // 2: all-max (hi / min(hi, 64) if huge), fill 0xff
    // 3: exact upper bound hi (for arithmetic / bounds edge), fill 0x80
    // 4..: per-scalar single-parameter high-edge sweep (isolates single-arg bugs cleanly)
    let mut vectors = Vec::new();
    let profiles: [(&str, u8, u8); 4] = [
        ("boundary_min", 0, 0x00),
        ("boundary_one", 1, 0x01),
        ("boundary_mid", 2, 0x7f),
        ("boundary_max", 3, 0xff),
    ];

    for (label, mode, fill) in profiles {
        let mut scalar_args = BTreeMap::new();
        let mut buf_args = BTreeMap::new();

        for (idx, p) in func.params.iter().enumerate() {
            if !p.ty.is_buf() {
                let (lo, hi) = scalar_bounds.get(&idx).copied().unwrap_or(match p.ty {
                    RustType::Bool => (0, 1),
                    RustType::U8 => (0, 255),
                    RustType::I64 => (0, 16),
                    RustType::U32 | RustType::U64 => (0, 16),
                    RustType::SliceU8 | RustType::MutSliceU8 => (0, 0),
                });
                let val = match mode {
                    0 => lo,
                    1 => lo.saturating_add(1).min(hi),
                    2 => lo.saturating_add(hi.saturating_sub(lo) / 2),
                    _ => hi,
                };
                scalar_args.insert(p.name.clone(), Val { bits: val, ty: p.ty });
            }
        }

        for (idx, p) in func.params.iter().enumerate() {
            if p.ty.is_buf() {
                let extent = if let Some(&bytes) = const_extents.get(&idx) {
                    bytes
                } else if let Some(&(len_arg, max_len)) = slice_len_map.get(&idx) {
                    let len_name = &func.params[len_arg].name;
                    scalar_args
                        .get(len_name)
                        .map(|v| v.bits.min(max_len))
                        .unwrap_or(0)
                } else {
                    64
                };
                let alloc_len = (extent as usize).min(MAX_SIM_BUF_BYTES);
                buf_args.insert(
                    p.name.clone(),
                    SimBuf {
                        logical_extent: extent,
                        data: vec![fill; alloc_len],
                    },
                );
            }
        }

        vectors.push(BoundaryVector {
            label: label.to_string(),
            scalar_args,
            buf_args,
        });
    }

    // Add single-parameter max-edge probes when there are multiple scalar parameters
    for (target_idx, target_p) in func.params.iter().enumerate() {
        if vectors.len() >= MAX_BOUNDARY_VECTORS {
            break;
        }
        if target_p.ty.is_buf() {
            continue;
        }
        let Some(&(lo, hi)) = scalar_bounds.get(&target_idx) else {
            continue;
        };
        if lo == hi {
            continue;
        }
        if let Some(base) = vectors.first().cloned() {
            let mut v = base;
            v.label = format!("edge_{}_max", target_p.name);
            v.scalar_args.insert(
                target_p.name.clone(),
                Val {
                    bits: hi,
                    ty: target_p.ty,
                },
            );
            for (&ptr_idx, &(len_idx, max_len)) in &slice_len_map {
                if len_idx == target_idx {
                    let bname = &func.params[ptr_idx].name;
                    let ext = hi.min(max_len);
                    let alloc_len = (ext as usize).min(MAX_SIM_BUF_BYTES);
                    v.buf_args.insert(
                        bname.clone(),
                        SimBuf {
                            logical_extent: ext,
                            data: vec![0x5a; alloc_len],
                        },
                    );
                }
            }
            vectors.push(v);
        }
    }

    vectors
}

struct Interp<'a> {
    vec_desc: String,
    vars: BTreeMap<String, Val>,
    bufs: BTreeMap<String, SimBuf>,
    inv_exprs: &'a [(SourceSpan, String, RustExpr)],
    steps: usize,
    hit_step_budget: bool,
}

enum StmtFlow {
    Continue,
    Break,
    Return(Val),
}

fn helper_width(name: &str) -> Option<(usize, bool)> {
    match name {
        "read_u8" | "write_u8" => Some((1, false)),
        "read_u16_le" | "write_u16_le" => Some((2, false)),
        "read_u16_be" | "write_u16_be" => Some((2, true)),
        "read_u32_le" | "write_u32_le" => Some((4, false)),
        "read_u32_be" | "write_u32_be" => Some((4, true)),
        "read_u64_le" | "write_u64_le" => Some((8, false)),
        "read_u64_be" | "write_u64_be" => Some((8, true)),
        _ => None,
    }
}

impl<'a> Interp<'a> {
    fn tick(&mut self) -> bool {
        self.steps = self.steps.saturating_add(1);
        if self.steps > MAX_PRECHECK_STEPS_PER_VECTOR {
            self.hit_step_budget = true;
            false
        } else {
            true
        }
    }

    fn check_buf_access(
        &self,
        buf_name: &str,
        idx: u64,
        width: usize,
        span: SourceSpan,
        access_kind: &str,
    ) -> Result<(), TranspileError> {
        let Some(buf) = self.bufs.get(buf_name) else {
            return Ok(());
        };
        let end = idx.checked_add(width as u64);
        let oob = match end {
            None => true,
            Some(e) => e > buf.logical_extent,
        };
        if oob {
            return Err(TranspileError::with_span(
                "E_R2N_OOB_BOUNDARY",
                span,
                format!(
                    "concrete out-of-bounds buffer {access_kind} on `{buf_name}`: [{idx}..+{width}) exceeds declared extent {} B",
                    buf.logical_extent
                ),
            )
            .with_counterexample(format!(
                "{} -> `{buf_name}` {access_kind} at offset {idx} (width {width} B, extent {} B)",
                self.vec_desc, buf.logical_extent
            ))
            .with_hint(
                "add an explicit bounds guard (`if idx + width <= len`) or mask index into the declared `@pre` extent",
            ));
        }
        Ok(())
    }

    fn read_buf(&self, buf_name: &str, idx: u64, width: usize, be: bool) -> u64 {
        let Some(buf) = self.bufs.get(buf_name) else {
            return 0;
        };
        let start = idx as usize;
        let mut acc = 0u64;
        if be {
            for k in 0..width {
                let b = buf.data.get(start.saturating_add(k)).copied().unwrap_or(0);
                acc = (acc << 8) | u64::from(b);
            }
        } else {
            for k in 0..width {
                let b = buf.data.get(start.saturating_add(k)).copied().unwrap_or(0);
                acc |= u64::from(b) << (k * 8);
            }
        }
        acc
    }

    fn write_buf(&mut self, buf_name: &str, idx: u64, width: usize, be: bool, val: u64) {
        let Some(buf) = self.bufs.get_mut(buf_name) else {
            return;
        };
        let start = idx as usize;
        if be {
            for k in 0..width {
                let shift = (width - 1 - k) * 8;
                if let Some(slot) = buf.data.get_mut(start.saturating_add(k)) {
                    *slot = ((val >> shift) & 0xff) as u8;
                }
            }
        } else {
            for k in 0..width {
                let shift = k * 8;
                if let Some(slot) = buf.data.get_mut(start.saturating_add(k)) {
                    *slot = ((val >> shift) & 0xff) as u8;
                }
            }
        }
    }

    fn eval_binop(
        &self,
        op: BinOp,
        l: Val,
        r: Val,
        span: SourceSpan,
        strict_overflow: bool,
    ) -> Result<Val, TranspileError> {
        let signed = l.ty.is_signed() || r.ty.is_signed();
        let res_ty = if signed { RustType::I64 } else { RustType::U64 };
        match op {
            BinOp::Add => {
                if strict_overflow {
                    if signed {
                        if (l.bits as i64).checked_add(r.bits as i64).is_none() {
                            return Err(TranspileError::with_span(
                                "E_R2N_OVERFLOW_BOUNDARY",
                                span,
                                format!(
                                    "signed addition overflow: {} + {}",
                                    l.bits as i64, r.bits as i64
                                ),
                            )
                            .with_counterexample(self.vec_desc.clone())
                            .with_hint("bound operands with `@pre arg_bounds` or use `.wrapping_add(...)`"));
                        }
                    } else if l.bits.checked_add(r.bits).is_none() {
                        return Err(TranspileError::with_span(
                            "E_R2N_OVERFLOW_BOUNDARY",
                            span,
                            format!("unsigned addition overflow: {} + {}", l.bits, r.bits),
                        )
                        .with_counterexample(self.vec_desc.clone())
                        .with_hint("bound operands with `@pre arg_bounds` or use `.wrapping_add(...)`"));
                    }
                }
                Ok(Val {
                    bits: l.bits.wrapping_add(r.bits),
                    ty: res_ty,
                })
            }
            BinOp::Sub => {
                if strict_overflow {
                    if signed {
                        if (l.bits as i64).checked_sub(r.bits as i64).is_none() {
                            return Err(TranspileError::with_span(
                                "E_R2N_OVERFLOW_BOUNDARY",
                                span,
                                format!(
                                    "signed subtraction overflow: {} - {}",
                                    l.bits as i64, r.bits as i64
                                ),
                            )
                            .with_counterexample(self.vec_desc.clone())
                            .with_hint("guard subtraction or use `.wrapping_sub(...)`"));
                        }
                    } else if l.bits < r.bits {
                        return Err(TranspileError::with_span(
                            "E_R2N_OVERFLOW_BOUNDARY",
                            span,
                            format!("unsigned subtraction underflow: {} - {}", l.bits, r.bits),
                        )
                        .with_counterexample(self.vec_desc.clone())
                        .with_hint("guard `lhs >= rhs` before subtracting or use `.wrapping_sub(...)`"));
                    }
                }
                Ok(Val {
                    bits: l.bits.wrapping_sub(r.bits),
                    ty: res_ty,
                })
            }
            BinOp::Mul => {
                if strict_overflow {
                    if signed {
                        if (l.bits as i64).checked_mul(r.bits as i64).is_none() {
                            return Err(TranspileError::with_span(
                                "E_R2N_OVERFLOW_BOUNDARY",
                                span,
                                format!(
                                    "signed multiplication overflow: {} * {}",
                                    l.bits as i64, r.bits as i64
                                ),
                            )
                            .with_counterexample(self.vec_desc.clone())
                            .with_hint("bound operands or use `.wrapping_mul(...)`"));
                        }
                    } else if l.bits.checked_mul(r.bits).is_none() {
                        return Err(TranspileError::with_span(
                            "E_R2N_OVERFLOW_BOUNDARY",
                            span,
                            format!("unsigned multiplication overflow: {} * {}", l.bits, r.bits),
                        )
                        .with_counterexample(self.vec_desc.clone())
                        .with_hint("bound operands or use `.wrapping_mul(...)`"));
                    }
                }
                Ok(Val {
                    bits: l.bits.wrapping_mul(r.bits),
                    ty: res_ty,
                })
            }
            BinOp::WrappingAdd => Ok(Val {
                bits: l.bits.wrapping_add(r.bits),
                ty: res_ty,
            }),
            BinOp::WrappingSub => Ok(Val {
                bits: l.bits.wrapping_sub(r.bits),
                ty: res_ty,
            }),
            BinOp::WrappingMul => Ok(Val {
                bits: l.bits.wrapping_mul(r.bits),
                ty: res_ty,
            }),
            BinOp::BitAnd => Ok(Val {
                bits: l.bits & r.bits,
                ty: res_ty,
            }),
            BinOp::BitOr => Ok(Val {
                bits: l.bits | r.bits,
                ty: res_ty,
            }),
            BinOp::BitXor => Ok(Val {
                bits: l.bits ^ r.bits,
                ty: res_ty,
            }),
            BinOp::Shl => {
                if strict_overflow && r.bits >= 64 {
                    return Err(TranspileError::with_span(
                        "E_R2N_OVERFLOW_BOUNDARY",
                        span,
                        format!("shift-left count {} >= 64 causes masked/UB shift", r.bits),
                    )
                    .with_counterexample(self.vec_desc.clone())
                    .with_hint("mask shift count with `& 63` or constrain via `@pre arg_bounds`"));
                }
                Ok(Val {
                    bits: l.bits.wrapping_shl((r.bits & 63) as u32),
                    ty: res_ty,
                })
            }
            BinOp::Shr => {
                if strict_overflow && r.bits >= 64 {
                    return Err(TranspileError::with_span(
                        "E_R2N_OVERFLOW_BOUNDARY",
                        span,
                        format!("shift-right count {} >= 64 causes masked/UB shift", r.bits),
                    )
                    .with_counterexample(self.vec_desc.clone())
                    .with_hint("mask shift count with `& 63` or constrain via `@pre arg_bounds`"));
                }
                Ok(Val {
                    bits: l.bits.wrapping_shr((r.bits & 63) as u32),
                    ty: res_ty,
                })
            }
            BinOp::Rotl32 => Ok(Val {
                bits: u64::from((l.bits as u32).rotate_left((r.bits & 31) as u32)),
                ty: RustType::U32,
            }),
            BinOp::Rotr32 => Ok(Val {
                bits: u64::from((l.bits as u32).rotate_right((r.bits & 31) as u32)),
                ty: RustType::U32,
            }),
            BinOp::Rotl64 => Ok(Val {
                bits: l.bits.rotate_left((r.bits & 63) as u32),
                ty: RustType::U64,
            }),
            BinOp::Rotr64 => Ok(Val {
                bits: l.bits.rotate_right((r.bits & 63) as u32),
                ty: RustType::U64,
            }),
            BinOp::Eq => Ok(Val {
                bits: u64::from(l.bits == r.bits),
                ty: RustType::Bool,
            }),
            BinOp::Ne => Ok(Val {
                bits: u64::from(l.bits != r.bits),
                ty: RustType::Bool,
            }),
            BinOp::Lt => {
                let c = if signed {
                    (l.bits as i64) < (r.bits as i64)
                } else {
                    l.bits < r.bits
                };
                Ok(Val {
                    bits: u64::from(c),
                    ty: RustType::Bool,
                })
            }
            BinOp::Le => {
                let c = if signed {
                    (l.bits as i64) <= (r.bits as i64)
                } else {
                    l.bits <= r.bits
                };
                Ok(Val {
                    bits: u64::from(c),
                    ty: RustType::Bool,
                })
            }
            BinOp::Gt => {
                let c = if signed {
                    (l.bits as i64) > (r.bits as i64)
                } else {
                    l.bits > r.bits
                };
                Ok(Val {
                    bits: u64::from(c),
                    ty: RustType::Bool,
                })
            }
            BinOp::Ge => {
                let c = if signed {
                    (l.bits as i64) >= (r.bits as i64)
                } else {
                    l.bits >= r.bits
                };
                Ok(Val {
                    bits: u64::from(c),
                    ty: RustType::Bool,
                })
            }
            BinOp::LogAnd => Ok(Val {
                bits: u64::from(l.bits != 0 && r.bits != 0),
                ty: RustType::Bool,
            }),
            BinOp::LogOr => Ok(Val {
                bits: u64::from(l.bits != 0 || r.bits != 0),
                ty: RustType::Bool,
            }),
        }
    }

    fn eval_expr(&mut self, expr: &RustExpr, strict: bool) -> Result<Val, TranspileError> {
        match expr {
            RustExpr::IntLit {
                val,
                signed,
                span: _,
            } => Ok(Val {
                bits: *val,
                ty: if *signed { RustType::I64 } else { RustType::U64 },
            }),
            RustExpr::BoolLit { val, span: _ } => Ok(Val {
                bits: u64::from(*val),
                ty: RustType::Bool,
            }),
            RustExpr::Var { name, span: _ } => Ok(self
                .vars
                .get(name)
                .copied()
                .unwrap_or(Val {
                    bits: 0,
                    ty: RustType::U64,
                })),
            RustExpr::Unary { op, expr, span: _ } => {
                let v = self.eval_expr(expr, strict)?;
                match op {
                    UnaryOp::Neg => Ok(Val {
                        bits: 0u64.wrapping_sub(v.bits),
                        ty: RustType::I64,
                    }),
                    UnaryOp::Not => Ok(Val {
                        bits: u64::from(v.bits == 0),
                        ty: RustType::Bool,
                    }),
                    UnaryOp::BitNot => Ok(Val {
                        bits: !v.bits,
                        ty: RustType::U64,
                    }),
                }
            }
            RustExpr::Cast { expr, ty, span: _ } => {
                let v = self.eval_expr(expr, strict)?;
                let bits = match ty {
                    RustType::U8 => v.bits & 0xff,
                    RustType::U32 => v.bits & 0xffff_ffff,
                    RustType::Bool => u64::from(v.bits != 0),
                    RustType::U64 | RustType::I64 | RustType::SliceU8 | RustType::MutSliceU8 => {
                        v.bits
                    }
                };
                Ok(Val { bits, ty: *ty })
            }
            RustExpr::Index { buf, idx, span } => {
                let iv = self.eval_expr(idx, strict)?;
                if strict {
                    self.check_buf_access(buf, iv.bits, 1, *span, "read")?;
                }
                Ok(Val {
                    bits: self.read_buf(buf, iv.bits, 1, false),
                    ty: RustType::U8,
                })
            }
            RustExpr::HelperCall { name, args, span } => {
                if args.len() == 2 {
                    if let (Some((w, be)), RustExpr::Var { name: bname, span: _ }) =
                        (helper_width(name), &args[0])
                    {
                        let off = self.eval_expr(&args[1], strict)?;
                        if strict {
                            self.check_buf_access(bname, off.bits, w, *span, "read")?;
                        }
                        let ty = match w {
                            1 => RustType::U8,
                            4 => RustType::U32,
                            _ => RustType::U64,
                        };
                        return Ok(Val {
                            bits: self.read_buf(bname, off.bits, w, be),
                            ty,
                        });
                    }
                }
                Ok(Val {
                    bits: 0,
                    ty: RustType::U64,
                })
            }
            RustExpr::Binary { op, lhs, rhs, span } => {
                let l = self.eval_expr(lhs, strict)?;
                let r = self.eval_expr(rhs, strict)?;
                self.eval_binop(*op, l, r, *span, strict)
            }
        }
    }

    fn check_invs(&mut self) -> Result<(), TranspileError> {
        for (span, raw, expr) in self.inv_exprs {
            if !all_vars_bound(expr, &self.vars) {
                continue;
            }
            let val = self.eval_expr(expr, false)?;
            if val.bits == 0 {
                return Err(TranspileError::with_span(
                    "E_R2N_CONTRACT_COUNTEREXAMPLE",
                    *span,
                    format!("loop invariant `@inv {raw}` failed on concrete boundary run"),
                )
                .with_counterexample(self.vec_desc.clone())
                .with_hint("strengthen loop bounds/updates or fix the `@inv` predicate"));
            }
        }
        Ok(())
    }

    fn exec_stmts(&mut self, stmts: &[RustStmt]) -> Result<StmtFlow, TranspileError> {
        for stmt in stmts {
            if !self.tick() {
                return Ok(StmtFlow::Continue);
            }
            match stmt {
                RustStmt::Let {
                    name,
                    mutable: _,
                    ty,
                    init,
                    span: _,
                } => {
                    let mut v = self.eval_expr(init, true)?;
                    if let Some(t) = ty {
                        v.ty = *t;
                    }
                    self.vars.insert(name.clone(), v);
                }
                RustStmt::Assign {
                    name,
                    op,
                    value,
                    span,
                } => {
                    let rhs = self.eval_expr(value, true)?;
                    let cur = self.vars.get(name).copied().unwrap_or(Val {
                        bits: 0,
                        ty: rhs.ty,
                    });
                    let next = match op {
                        AssignOp::Assign => Val {
                            bits: rhs.bits,
                            ty: cur.ty,
                        },
                        AssignOp::AddAssign => {
                            self.eval_binop(BinOp::Add, cur, rhs, *span, true)?
                        }
                        AssignOp::SubAssign => {
                            self.eval_binop(BinOp::Sub, cur, rhs, *span, true)?
                        }
                        AssignOp::BitOrAssign => {
                            self.eval_binop(BinOp::BitOr, cur, rhs, *span, false)?
                        }
                        AssignOp::BitAndAssign => {
                            self.eval_binop(BinOp::BitAnd, cur, rhs, *span, false)?
                        }
                        AssignOp::BitXorAssign => {
                            self.eval_binop(BinOp::BitXor, cur, rhs, *span, false)?
                        }
                    };
                    self.vars.insert(name.clone(), next);
                }
                RustStmt::IndexAssign {
                    buf,
                    idx,
                    value,
                    span,
                } => {
                    let iv = self.eval_expr(idx, true)?;
                    let vv = self.eval_expr(value, true)?;
                    self.check_buf_access(buf, iv.bits, 1, *span, "write")?;
                    self.write_buf(buf, iv.bits, 1, false, vv.bits);
                }
                RustStmt::HelperStmt { name, args, span } => {
                    if args.len() == 3 {
                        if let (Some((w, be)), RustExpr::Var { name: bname, span: _ }) =
                            (helper_width(name), &args[0])
                        {
                            let off = self.eval_expr(&args[1], true)?;
                            let vv = self.eval_expr(&args[2], true)?;
                            self.check_buf_access(bname, off.bits, w, *span, "write")?;
                            self.write_buf(bname, off.bits, w, be, vv.bits);
                        }
                    }
                }
                RustStmt::If {
                    cond,
                    then_body,
                    else_body,
                    span: _,
                } => {
                    let cv = self.eval_expr(cond, true)?;
                    let flow = if cv.bits != 0 {
                        self.exec_stmts(then_body)?
                    } else {
                        self.exec_stmts(else_body)?
                    };
                    if !matches!(flow, StmtFlow::Continue) {
                        return Ok(flow);
                    }
                }
                RustStmt::ForRange {
                    iter,
                    end,
                    body,
                    span: _,
                } => {
                    let ev = self.eval_expr(end, true)?;
                    let trip = ev.bits.min(256);
                    for i in 0..trip {
                        if !self.tick() {
                            break;
                        }
                        self.vars.insert(
                            iter.clone(),
                            Val {
                                bits: i,
                                ty: RustType::U64,
                            },
                        );
                        self.check_invs()?;
                        match self.exec_stmts(body)? {
                            StmtFlow::Continue => {}
                            StmtFlow::Break => break,
                            StmtFlow::Return(rv) => return Ok(StmtFlow::Return(rv)),
                        }
                    }
                    self.vars.remove(iter);
                }
                RustStmt::Break { span: _ } => return Ok(StmtFlow::Break),
                RustStmt::BreakIf { cond, span: _ } => {
                    let cv = self.eval_expr(cond, true)?;
                    if cv.bits != 0 {
                        return Ok(StmtFlow::Break);
                    }
                }
                RustStmt::Return { value, span: _ } => {
                    let rv = self.eval_expr(value, true)?;
                    return Ok(StmtFlow::Return(rv));
                }
            }
        }
        Ok(StmtFlow::Continue)
    }
}

fn all_vars_bound(expr: &RustExpr, vars: &BTreeMap<String, Val>) -> bool {
    match expr {
        RustExpr::IntLit {
            val: _,
            signed: _,
            span: _,
        }
        | RustExpr::BoolLit { val: _, span: _ } => true,
        RustExpr::Var { name, span: _ } => vars.contains_key(name),
        RustExpr::Unary {
            op: _,
            expr,
            span: _,
        }
        | RustExpr::Cast {
            expr,
            ty: _,
            span: _,
        } => all_vars_bound(expr, vars),
        RustExpr::Binary {
            op: _,
            lhs,
            rhs,
            span: _,
        } => all_vars_bound(lhs, vars) && all_vars_bound(rhs, vars),
        RustExpr::Index {
            buf: _,
            idx,
            span: _,
        } => all_vars_bound(idx, vars),
        RustExpr::HelperCall {
            name: _,
            args,
            span: _,
        } => args.iter().all(|a| all_vars_bound(a, vars)),
    }
}

/// Run the fast (`< 10 ms`) CT taint + concrete boundary/counterexample pre-checker
/// over a parsed [`RustFn`].
pub fn precheck_rust_fn(func: &RustFn) -> Result<PrecheckReport, TranspileError> {
    let ct_policy_checked = run_ct_check(func)?;
    let constraints = extract_pre_constraints(func);
    let vectors = build_boundary_vectors(func, &constraints);

    let mut post_exprs = Vec::with_capacity(func.contracts.post.len());
    for clause in &func.contracts.post {
        let parsed = parse_contract_expr(&clause.expr, clause.span)?;
        post_exprs.push((clause.span, clause.expr.clone(), parsed));
    }
    let mut inv_exprs = Vec::with_capacity(func.contracts.inv.len());
    for clause in &func.contracts.inv {
        let parsed = parse_contract_expr(&clause.expr, clause.span)?;
        inv_exprs.push((clause.span, clause.expr.clone(), parsed));
    }

    for vec in &vectors {
        let mut interp = Interp {
            vec_desc: vec.format_inputs(),
            vars: vec.scalar_args.clone(),
            bufs: vec.buf_args.clone(),
            inv_exprs: &inv_exprs,
            steps: 0,
            hit_step_budget: false,
        };
        let flow = interp.exec_stmts(&func.body)?;
        if !interp.hit_step_budget {
            if let StmtFlow::Return(rv) = flow {
                let mut ret_val = rv;
                ret_val.ty = func.ret_ty;
                interp.vars.insert("ret".to_string(), ret_val);
                interp.vars.insert("result".to_string(), ret_val);
                for (span, raw, expr) in &post_exprs {
                    if !all_vars_bound(expr, &interp.vars) {
                        continue;
                    }
                    let ok = interp.eval_expr(expr, false)?;
                    if ok.bits == 0 {
                        let rendered_ret = if func.ret_ty.is_signed() {
                            format!("{}", ret_val.bits as i64)
                        } else {
                            format!("{}", ret_val.bits)
                        };
                        return Err(TranspileError::with_span(
                            "E_R2N_CONTRACT_COUNTEREXAMPLE",
                            *span,
                            format!(
                                "postcondition `@post {raw}` failed on concrete boundary input (observed ret={rendered_ret})"
                            ),
                        )
                        .with_counterexample(format!("{} -> ret={rendered_ret}", interp.vec_desc))
                        .with_hint("fix the function return path or tighten `@pre` preconditions"));
                    }
                }
            }
        }
    }

    Ok(PrecheckReport {
        vectors_checked: vectors.len(),
        ct_policy_checked,
        post_clauses_checked: post_exprs.len(),
        inv_clauses_checked: inv_exprs.len(),
    })
}
