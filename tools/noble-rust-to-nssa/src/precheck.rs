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
    AssignOp, BinOp, LoweringDialect, MatchArmExpr, MatchArmStmt, MatchPattern, RustExpr, RustFn,
    RustStmt, RustStructDef, RustType, SourceLang, SourceSpan, TranspileError, UnaryOp, VarType,
    CHECKED_ERR_ARITH_OVERFLOW, CHECKED_ERR_INDEX_OOB,
};
use crate::contracts::extract_requires_bounds;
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
    secret_fields: BTreeMap<String, BTreeSet<String>>,
    secret_param_label: String,
}

impl CtChecker {
    fn struct_lit_secret_fields(
        &self,
        fields: &[(String, RustExpr, SourceSpan)],
    ) -> Result<BTreeSet<String>, TranspileError> {
        let mut sfields = BTreeSet::new();
        for (fname, fexpr, _) in fields {
            if self.expr_is_secret(fexpr)? {
                sfields.insert(fname.clone());
            }
        }
        Ok(sfields)
    }

    fn expr_is_secret(&self, expr: &RustExpr) -> Result<bool, TranspileError> {
        match expr {
            RustExpr::IntLit {
                val: _,
                signed: _,
                ty: _,
                span: _,
            }
            | RustExpr::BoolLit { val: _, span: _ } => Ok(false),
            RustExpr::Var { name, span: _ } => Ok(self.secret_vars.contains(name)
                || self.secret_bufs.contains(name)
                || self
                    .secret_fields
                    .get(name)
                    .is_some_and(|fs| !fs.is_empty())),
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
            RustExpr::IfExpr {
                cond,
                then_expr,
                else_expr,
                span,
            } => {
                if self.expr_is_secret(cond)? {
                    return Err(TranspileError::with_span(
                        "E_R2N_CT_SECRET_BRANCH",
                        *span,
                        "secret-dependent `if` expression violates `@ct` constant-time policy",
                    )
                    .with_counterexample(format!(
                        "{}=0 takes one branch while {}=1 takes the other",
                        self.secret_param_label, self.secret_param_label
                    ))
                    .with_hint("replace secret `if` expression with branchless bitmasking"));
                }
                let t_sec = self.expr_is_secret(then_expr)?;
                let e_sec = self.expr_is_secret(else_expr)?;
                Ok(t_sec || e_sec)
            }
            RustExpr::StructLit {
                struct_name: _,
                fields,
                span: _,
            } => {
                let mut any = false;
                for (_, fexpr, _) in fields {
                    if self.expr_is_secret(fexpr)? {
                        any = true;
                    }
                }
                Ok(any)
            }
            RustExpr::FieldAccess {
                base,
                field,
                span: _,
            } => match base.as_ref() {
                RustExpr::Var { name, span: _ } => Ok(self
                    .secret_fields
                    .get(name)
                    .is_some_and(|fs| fs.contains(field))
                    || self.secret_vars.contains(name)),
                RustExpr::StructLit {
                    struct_name: _,
                    fields,
                    span: _,
                } => {
                    for (fname, fexpr, _) in fields {
                        if fname == field {
                            return self.expr_is_secret(fexpr);
                        }
                    }
                    Ok(false)
                }
                other => self.expr_is_secret(other),
            },
            RustExpr::MatchExpr {
                scrutinee,
                arms,
                span,
            } => {
                if self.expr_is_secret(scrutinee)? {
                    return Err(TranspileError::with_span(
                        "E_R2N_CT_SECRET_BRANCH",
                        *span,
                        "secret-dependent `match` scrutinee violates `@ct` constant-time policy",
                    )
                    .with_counterexample(format!(
                        "{}=0 vs {}=1 dispatches distinct `match` arms",
                        self.secret_param_label, self.secret_param_label
                    ))
                    .with_hint("replace secret `match` with branchless constant-time selection"));
                }
                let mut any = false;
                for MatchArmExpr {
                    pattern: _,
                    body,
                    span: _,
                } in arms
                {
                    if self.expr_is_secret(body)? {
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
                } => match init {
                    RustExpr::StructLit {
                        struct_name: _,
                        fields,
                        span: _,
                    } => {
                        let sfields = self.struct_lit_secret_fields(fields)?;
                        self.secret_vars.remove(name);
                        self.secret_fields.insert(name.clone(), sfields);
                    }
                    RustExpr::Var {
                        name: src_name,
                        span: _,
                    } if self.secret_fields.contains_key(src_name) => {
                        let copied = self
                            .secret_fields
                            .get(src_name)
                            .cloned()
                            .unwrap_or_default();
                        self.secret_vars.remove(name);
                        self.secret_fields.insert(name.clone(), copied);
                    }
                    other => {
                        self.secret_fields.remove(name);
                        if self.expr_is_secret(other)? {
                            self.secret_vars.insert(name.clone());
                        } else {
                            self.secret_vars.remove(name);
                        }
                    }
                },
                RustStmt::LetUninit {
                    name,
                    mutable: _,
                    ty: _,
                    span: _,
                } => {
                    self.secret_vars.remove(name);
                    self.secret_fields.remove(name);
                }
                RustStmt::Assign {
                    name,
                    op: _,
                    value,
                    span: _,
                } => match value {
                    RustExpr::StructLit {
                        struct_name: _,
                        fields,
                        span: _,
                    } => {
                        let sfields = self.struct_lit_secret_fields(fields)?;
                        self.secret_fields.insert(name.clone(), sfields);
                    }
                    RustExpr::Var {
                        name: src_name,
                        span: _,
                    } if self.secret_fields.contains_key(src_name) => {
                        let copied = self
                            .secret_fields
                            .get(src_name)
                            .cloned()
                            .unwrap_or_default();
                        self.secret_fields.insert(name.clone(), copied);
                    }
                    other => {
                        if self.expr_is_secret(other)? {
                            self.secret_vars.insert(name.clone());
                        }
                    }
                },
                RustStmt::FieldAssign {
                    base,
                    field,
                    op: _,
                    value,
                    span: _,
                } => {
                    if self.expr_is_secret(value)? {
                        self.secret_fields
                            .entry(base.clone())
                            .or_default()
                            .insert(field.clone());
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
                RustStmt::Match {
                    scrutinee,
                    arms,
                    span,
                } => {
                    if self.expr_is_secret(scrutinee)? {
                        return Err(TranspileError::with_span(
                            "E_R2N_CT_SECRET_BRANCH",
                            *span,
                            "secret-dependent `match` branch violates `@ct` constant-time policy",
                        )
                        .with_counterexample(format!(
                            "{}=0 vs {}=1 dispatches distinct `match` arms",
                            self.secret_param_label, self.secret_param_label
                        ))
                        .with_hint("replace secret `match` with branchless bitmasking"));
                    }
                    for MatchArmStmt {
                        pattern: _,
                        body,
                        span: _,
                    } in arms
                    {
                        self.check_stmts(body)?;
                    }
                }
                RustStmt::ForRange {
                    iter: _,
                    iter_ty: _,
                    end,
                    end_source: _,
                    invariants: _,
                    body,
                    span,
                    end_line: _,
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
        secret_fields: BTreeMap::new(),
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
    untyped: bool,
}

impl Val {
    const fn concrete(bits: u64, ty: RustType) -> Self {
        let masked = match ty.width_mask() {
            Some(m) => bits & m,
            None => bits,
        };
        Self {
            bits: masked,
            ty,
            untyped: false,
        }
    }

    const fn untyped_int(bits: u64) -> Self {
        Self {
            bits,
            ty: RustType::U64,
            untyped: true,
        }
    }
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

fn build_boundary_vectors(
    func: &RustFn,
    constraints: &[PreConstraint],
    requires_bounds: &BTreeMap<usize, (u64, u64)>,
) -> Vec<BoundaryVector> {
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

    for (&arg_idx, &(req_lo, req_hi)) in requires_bounds {
        let entry = scalar_bounds.entry(arg_idx).or_insert((req_lo, req_hi));
        entry.0 = entry.0.max(req_lo);
        entry.1 = entry.1.min(req_hi);
        if entry.0 > entry.1 {
            entry.1 = entry.0;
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
                scalar_args.insert(p.name.clone(), Val::concrete(val, p.ty));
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
                Val::concrete(hi, target_p.ty),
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

    // For C functions with unbounded `int64_t` parameters (no `@pre arg_bounds`),
    // add signed extreme probes (`i64::MAX`, `i64::MIN`, `-1`) so C signed-overflow UB
    // and negative `for (int64_t i = 0; i < n; i++)` edge cases are exercised fail-closed.
    if func.source_lang == SourceLang::C {
        let has_unbounded_i64 = func
            .params
            .iter()
            .enumerate()
            .any(|(idx, p)| p.ty == RustType::I64 && !scalar_bounds.contains_key(&idx));
        if has_unbounded_i64 {
            let signed_edges: [(&str, i64); 3] = [
                ("c_signed_neg1", -1i64),
                ("c_signed_max", i64::MAX),
                ("c_signed_min", i64::MIN),
            ];
            for (label, edge_val) in signed_edges {
                if vectors.len() >= MAX_BOUNDARY_VECTORS {
                    break;
                }
                if let Some(base) = vectors.first().cloned() {
                    let mut v = base;
                    v.label = label.to_string();
                    for (idx, p) in func.params.iter().enumerate() {
                        if p.ty == RustType::I64 && !scalar_bounds.contains_key(&idx) {
                            v.scalar_args
                                .insert(p.name.clone(), Val::concrete(edge_val as u64, RustType::I64));
                        }
                    }
                    vectors.push(v);
                }
            }
        }
    }

    vectors
}

struct Interp<'a> {
    source_lang: SourceLang,
    dialect: LoweringDialect,
    trapped: Option<i64>,
    vec_desc: String,
    structs: BTreeMap<String, &'a RustStructDef>,
    vars: BTreeMap<String, Val>,
    struct_vars: BTreeMap<String, BTreeMap<String, Val>>,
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
        &mut self,
        buf_name: &str,
        idx: u64,
        width: usize,
        span: SourceSpan,
        access_kind: &str,
    ) -> Result<bool, TranspileError> {
        let Some(buf) = self.bufs.get(buf_name) else {
            return Ok(true);
        };
        let end = idx.checked_add(width as u64);
        let oob = match end {
            None => true,
            Some(e) => e > buf.logical_extent,
        };
        if oob {
            if matches!(self.dialect, LoweringDialect::CheckedScaffolding) {
                self.trapped.get_or_insert(CHECKED_ERR_INDEX_OOB);
                return Ok(false);
            }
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
        Ok(true)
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

    fn resolve_val_type(
        &self,
        l: Val,
        r: Val,
        span: SourceSpan,
        strict: bool,
    ) -> Result<RustType, TranspileError> {
        if !l.untyped
            && !r.untyped
            && l.ty.is_signed() != r.ty.is_signed()
            && !matches!(l.ty, RustType::Bool)
            && !matches!(r.ty, RustType::Bool)
        {
            if strict {
                return Err(TranspileError::with_span(
                    "E_R2N_MIXED_SIGNEDNESS",
                    span,
                    format!(
                        "mixed signed/unsigned operation between `{:?}` and `{:?}` is forbidden",
                        l.ty, r.ty
                    ),
                )
                .with_hint("insert an explicit cast so both operands share signedness"));
            }
        }
        if l.untyped && r.untyped {
            Ok(RustType::U64)
        } else if l.untyped {
            Ok(r.ty)
        } else if r.untyped {
            Ok(l.ty)
        } else if l.ty == r.ty {
            Ok(l.ty)
        } else if l.ty.is_signed() || r.ty.is_signed() {
            Ok(RustType::I64)
        } else if l.ty == RustType::U64 || r.ty == RustType::U64 {
            Ok(RustType::U64)
        } else if l.ty == RustType::U32 || r.ty == RustType::U32 {
            Ok(RustType::U32)
        } else {
            Ok(l.ty)
        }
    }

    fn eval_binop(
        &mut self,
        op: BinOp,
        l: Val,
        r: Val,
        span: SourceSpan,
        strict_overflow: bool,
    ) -> Result<Val, TranspileError> {
        // Shifts and rotations: dispatch on LHS type; reject signed shift counts fail-closed.
        match op {
            BinOp::Rotl32 => {
                return Ok(Val::concrete(
                    u64::from((l.bits as u32).rotate_left((r.bits & 31) as u32)),
                    RustType::U32,
                ));
            }
            BinOp::Rotr32 => {
                return Ok(Val::concrete(
                    u64::from((l.bits as u32).rotate_right((r.bits & 31) as u32)),
                    RustType::U32,
                ));
            }
            BinOp::Rotl64 => {
                return Ok(Val::concrete(
                    l.bits.rotate_left((r.bits & 63) as u32),
                    RustType::U64,
                ));
            }
            BinOp::Rotr64 => {
                return Ok(Val::concrete(
                    l.bits.rotate_right((r.bits & 63) as u32),
                    RustType::U64,
                ));
            }
            BinOp::RotateLeft | BinOp::RotateRight => {
                let is_left = matches!(op, BinOp::RotateLeft);
                let lty = if l.untyped { RustType::U64 } else { l.ty };
                let bits = match lty {
                    RustType::U8 => {
                        let s = (r.bits & 7) as u32;
                        let v = l.bits as u8;
                        u64::from(if is_left { v.rotate_left(s) } else { v.rotate_right(s) })
                    }
                    RustType::U32 => {
                        let s = (r.bits & 31) as u32;
                        let v = l.bits as u32;
                        u64::from(if is_left { v.rotate_left(s) } else { v.rotate_right(s) })
                    }
                    RustType::U64 | RustType::I64 => {
                        let s = (r.bits & 63) as u32;
                        if is_left {
                            l.bits.rotate_left(s)
                        } else {
                            l.bits.rotate_right(s)
                        }
                    }
                    _ => l.bits,
                };
                return Ok(Val::concrete(bits, lty));
            }
            BinOp::Shl => {
                if strict_overflow && !r.untyped && r.ty.is_signed() {
                    return Err(TranspileError::with_span(
                        "E_R2N_MIXED_SIGNEDNESS",
                        span,
                        "shift-left count cannot be signed `i64`",
                    ));
                }
                let lty = if l.untyped { RustType::U64 } else { l.ty };
                let width = lty.bit_width().unwrap_or(64);
                if strict_overflow && r.bits >= u64::from(width) {
                    if matches!(self.dialect, LoweringDialect::CheckedScaffolding) {
                        self.trapped.get_or_insert(CHECKED_ERR_ARITH_OVERFLOW);
                        return Ok(Val::concrete(0, lty));
                    }
                    return Err(TranspileError::with_span(
                        "E_R2N_OVERFLOW_BOUNDARY",
                        span,
                        format!("shift-left count {} >= {width} causes masked/UB shift", r.bits),
                    )
                    .with_counterexample(self.vec_desc.clone())
                    .with_hint(format!(
                        "mask shift count with `& {}` or constrain via `@pre arg_bounds`",
                        width - 1
                    )));
                }
                let shifted = l.bits.wrapping_shl((r.bits & u64::from(width - 1)) as u32);
                return Ok(Val::concrete(shifted, lty));
            }
            BinOp::Shr => {
                if strict_overflow && !r.untyped && r.ty.is_signed() {
                    return Err(TranspileError::with_span(
                        "E_R2N_MIXED_SIGNEDNESS",
                        span,
                        "shift-right count cannot be signed `i64`",
                    ));
                }
                let lty = if l.untyped { RustType::U64 } else { l.ty };
                let width = lty.bit_width().unwrap_or(64);
                if strict_overflow && lty.is_signed() {
                    return Err(TranspileError::with_span(
                        "E_R2N_SIGNED_SHR_UNSUPPORTED",
                        span,
                        "signed arithmetic right shift (`i64 >> k`) is rejected fail-closed because Noble SSA `i64.shr` is unsigned logical shift",
                    )
                    .with_hint("cast explicitly to `u64` (`(x as u64) >> k`) if logical shift is intended"));
                }
                if strict_overflow && r.bits >= u64::from(width) {
                    if matches!(self.dialect, LoweringDialect::CheckedScaffolding) {
                        self.trapped.get_or_insert(CHECKED_ERR_ARITH_OVERFLOW);
                        return Ok(Val::concrete(0, lty));
                    }
                    return Err(TranspileError::with_span(
                        "E_R2N_OVERFLOW_BOUNDARY",
                        span,
                        format!("shift-right count {} >= {width} causes masked/UB shift", r.bits),
                    )
                    .with_counterexample(self.vec_desc.clone())
                    .with_hint(format!(
                        "mask shift count with `& {}` or constrain via `@pre arg_bounds`",
                        width - 1
                    )));
                }
                let sh = (r.bits & u64::from(width - 1)) as u32;
                let shifted = if lty.is_signed() {
                    ((l.bits as i64).wrapping_shr(sh)) as u64
                } else {
                    let masked_l = match lty.width_mask() {
                        Some(m) => l.bits & m,
                        None => l.bits,
                    };
                    masked_l.wrapping_shr(sh)
                };
                return Ok(Val::concrete(shifted, lty));
            }
            _ => {}
        }

        let res_ty = self.resolve_val_type(l, r, span, strict_overflow)?;
        let signed = res_ty.is_signed();
        // In Strict mode: C unsigned `+`/`-`/`*` wraps modulo 2^N, whereas signed overflow is UB.
        // In CheckedScaffolding mode: BOTH Rust and C plain `+`/`-`/`*` desugar to checked traps.
        let is_checked_scaffolding = matches!(self.dialect, LoweringDialect::CheckedScaffolding);
        let check_unsigned_overflow =
            strict_overflow && (self.source_lang == SourceLang::Rust || is_checked_scaffolding);
        let check_signed_overflow = strict_overflow;

        match op {
            BinOp::Add => {
                if signed {
                    if check_signed_overflow && (l.bits as i64).checked_add(r.bits as i64).is_none()
                    {
                        if is_checked_scaffolding {
                            self.trapped.get_or_insert(CHECKED_ERR_ARITH_OVERFLOW);
                            return Ok(Val::concrete(0, res_ty));
                        }
                        return Err(TranspileError::with_span(
                            "E_R2N_OVERFLOW_BOUNDARY",
                            span,
                            format!(
                                "signed addition overflow: {} + {}",
                                l.bits as i64, r.bits as i64
                            ),
                        )
                        .with_counterexample(self.vec_desc.clone())
                        .with_hint("bound operands with `@pre arg_bounds` or use unsigned modular arithmetic"));
                    }
                } else if check_unsigned_overflow {
                    let ovf = match res_ty {
                        RustType::U8 => (l.bits as u8).checked_add(r.bits as u8).is_none(),
                        RustType::U32 => (l.bits as u32).checked_add(r.bits as u32).is_none(),
                        _ => l.bits.checked_add(r.bits).is_none(),
                    };
                    if ovf {
                        if is_checked_scaffolding {
                            self.trapped.get_or_insert(CHECKED_ERR_ARITH_OVERFLOW);
                            return Ok(Val::concrete(0, res_ty));
                        }
                        return Err(TranspileError::with_span(
                            "E_R2N_OVERFLOW_BOUNDARY",
                            span,
                            format!("unsigned addition overflow: {} + {}", l.bits, r.bits),
                        )
                        .with_counterexample(self.vec_desc.clone())
                        .with_hint("bound operands with `@pre arg_bounds` or use `.wrapping_add(...)`"));
                    }
                }
                Ok(Val::concrete(l.bits.wrapping_add(r.bits), res_ty))
            }
            BinOp::Sub => {
                if signed {
                    if check_signed_overflow && (l.bits as i64).checked_sub(r.bits as i64).is_none()
                    {
                        if is_checked_scaffolding {
                            self.trapped.get_or_insert(CHECKED_ERR_ARITH_OVERFLOW);
                            return Ok(Val::concrete(0, res_ty));
                        }
                        return Err(TranspileError::with_span(
                            "E_R2N_OVERFLOW_BOUNDARY",
                            span,
                            format!(
                                "signed subtraction overflow: {} - {}",
                                l.bits as i64, r.bits as i64
                            ),
                        )
                        .with_counterexample(self.vec_desc.clone())
                        .with_hint("guard subtraction or bound operands with `@pre arg_bounds`"));
                    }
                } else if check_unsigned_overflow {
                    let lb = match res_ty.width_mask() {
                        Some(m) => l.bits & m,
                        None => l.bits,
                    };
                    let rb = match res_ty.width_mask() {
                        Some(m) => r.bits & m,
                        None => r.bits,
                    };
                    if lb < rb {
                        if is_checked_scaffolding {
                            self.trapped.get_or_insert(CHECKED_ERR_ARITH_OVERFLOW);
                            return Ok(Val::concrete(0, res_ty));
                        }
                        return Err(TranspileError::with_span(
                            "E_R2N_OVERFLOW_BOUNDARY",
                            span,
                            format!("unsigned subtraction underflow: {lb} - {rb}"),
                        )
                        .with_counterexample(self.vec_desc.clone())
                        .with_hint("guard `lhs >= rhs` before subtracting or use `.wrapping_sub(...)`"));
                    }
                }
                Ok(Val::concrete(l.bits.wrapping_sub(r.bits), res_ty))
            }
            BinOp::Mul => {
                if signed {
                    if check_signed_overflow && (l.bits as i64).checked_mul(r.bits as i64).is_none()
                    {
                        if is_checked_scaffolding {
                            self.trapped.get_or_insert(CHECKED_ERR_ARITH_OVERFLOW);
                            return Ok(Val::concrete(0, res_ty));
                        }
                        return Err(TranspileError::with_span(
                            "E_R2N_OVERFLOW_BOUNDARY",
                            span,
                            format!(
                                "signed multiplication overflow: {} * {}",
                                l.bits as i64, r.bits as i64
                            ),
                        )
                        .with_counterexample(self.vec_desc.clone())
                        .with_hint("bound operands with `@pre arg_bounds` or use unsigned modular arithmetic"));
                    }
                } else if check_unsigned_overflow {
                    let ovf = match res_ty {
                        RustType::U8 => (l.bits as u8).checked_mul(r.bits as u8).is_none(),
                        RustType::U32 => (l.bits as u32).checked_mul(r.bits as u32).is_none(),
                        _ => l.bits.checked_mul(r.bits).is_none(),
                    };
                    if ovf {
                        if is_checked_scaffolding {
                            self.trapped.get_or_insert(CHECKED_ERR_ARITH_OVERFLOW);
                            return Ok(Val::concrete(0, res_ty));
                        }
                        return Err(TranspileError::with_span(
                            "E_R2N_OVERFLOW_BOUNDARY",
                            span,
                            format!("unsigned multiplication overflow: {} * {}", l.bits, r.bits),
                        )
                        .with_counterexample(self.vec_desc.clone())
                        .with_hint("bound operands or use `.wrapping_mul(...)`"));
                    }
                }
                Ok(Val::concrete(l.bits.wrapping_mul(r.bits), res_ty))
            }
            BinOp::WrappingAdd => Ok(Val::concrete(l.bits.wrapping_add(r.bits), res_ty)),
            BinOp::WrappingSub => Ok(Val::concrete(l.bits.wrapping_sub(r.bits), res_ty)),
            BinOp::WrappingMul => Ok(Val::concrete(l.bits.wrapping_mul(r.bits), res_ty)),
            BinOp::BitAnd => Ok(Val::concrete(l.bits & r.bits, res_ty)),
            BinOp::BitOr => Ok(Val::concrete(l.bits | r.bits, res_ty)),
            BinOp::BitXor => Ok(Val::concrete(l.bits ^ r.bits, res_ty)),
            BinOp::Eq => Ok(Val::concrete(u64::from(l.bits == r.bits), RustType::Bool)),
            BinOp::Ne => Ok(Val::concrete(u64::from(l.bits != r.bits), RustType::Bool)),
            BinOp::Lt => {
                let c = if signed {
                    (l.bits as i64) < (r.bits as i64)
                } else {
                    l.bits < r.bits
                };
                Ok(Val::concrete(u64::from(c), RustType::Bool))
            }
            BinOp::Le => {
                let c = if signed {
                    (l.bits as i64) <= (r.bits as i64)
                } else {
                    l.bits <= r.bits
                };
                Ok(Val::concrete(u64::from(c), RustType::Bool))
            }
            BinOp::Gt => {
                let c = if signed {
                    (l.bits as i64) > (r.bits as i64)
                } else {
                    l.bits > r.bits
                };
                Ok(Val::concrete(u64::from(c), RustType::Bool))
            }
            BinOp::Ge => {
                let c = if signed {
                    (l.bits as i64) >= (r.bits as i64)
                } else {
                    l.bits >= r.bits
                };
                Ok(Val::concrete(u64::from(c), RustType::Bool))
            }
            BinOp::LogAnd => Ok(Val::concrete(
                u64::from(l.bits != 0 && r.bits != 0),
                RustType::Bool,
            )),
            BinOp::LogOr => Ok(Val::concrete(
                u64::from(l.bits != 0 || r.bits != 0),
                RustType::Bool,
            )),
            BinOp::Shl
            | BinOp::Shr
            | BinOp::Rotl32
            | BinOp::Rotr32
            | BinOp::Rotl64
            | BinOp::Rotr64
            | BinOp::RotateLeft
            | BinOp::RotateRight => unreachable!("handled above"),
        }
    }

    fn eval_expr(&mut self, expr: &RustExpr, strict: bool) -> Result<Val, TranspileError> {
        match expr {
            RustExpr::IntLit {
                val,
                signed: _,
                ty,
                span: _,
            } => match ty {
                Some(concrete) => Ok(Val::concrete(*val, *concrete)),
                None => Ok(Val::untyped_int(*val)),
            },
            RustExpr::BoolLit { val, span: _ } => Ok(Val::concrete(u64::from(*val), RustType::Bool)),
            RustExpr::Var { name, span: _ } => Ok(self
                .vars
                .get(name)
                .copied()
                .unwrap_or(Val::concrete(0, RustType::U64))),
            RustExpr::Unary { op, expr, span } => {
                let v = self.eval_expr(expr, strict)?;
                match op {
                    UnaryOp::Neg => {
                        if strict && !v.untyped && v.ty.is_signed() && (v.bits as i64).checked_neg().is_none() {
                            if matches!(self.dialect, LoweringDialect::CheckedScaffolding) {
                                self.trapped.get_or_insert(CHECKED_ERR_ARITH_OVERFLOW);
                                return Ok(Val::concrete(0, RustType::I64));
                            }
                            return Err(TranspileError::with_span(
                                "E_R2N_OVERFLOW_BOUNDARY",
                                *span,
                                format!("signed negation overflow: -({})", v.bits as i64),
                            )
                            .with_counterexample(self.vec_desc.clone())
                            .with_hint("bound signed operand away from i64::MIN via `@pre arg_bounds`"));
                        }
                        Ok(Val::concrete(0u64.wrapping_sub(v.bits), RustType::I64))
                    }
                    UnaryOp::Not => Ok(Val::concrete(u64::from(v.bits == 0), RustType::Bool)),
                    UnaryOp::RustNot => {
                        if !v.untyped && v.ty == RustType::Bool {
                            Ok(Val::concrete(u64::from(v.bits == 0), RustType::Bool))
                        } else {
                            let out_ty = if v.untyped { RustType::U64 } else { v.ty };
                            let mask = out_ty.width_mask().unwrap_or(u64::MAX);
                            Ok(Val::concrete((!v.bits) & mask, out_ty))
                        }
                    }
                    UnaryOp::BitNot => {
                        let out_ty = if v.untyped { RustType::U64 } else { v.ty };
                        let mask = out_ty.width_mask().unwrap_or(u64::MAX);
                        Ok(Val::concrete((!v.bits) & mask, out_ty))
                    }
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
                Ok(Val::concrete(bits, *ty))
            }
            RustExpr::Index { buf, idx, span } => {
                let iv = self.eval_expr(idx, strict)?;
                if strict && !self.check_buf_access(buf, iv.bits, 1, *span, "read")? {
                    return Ok(Val::concrete(0, RustType::U8));
                }
                Ok(Val::concrete(
                    self.read_buf(buf, iv.bits, 1, false),
                    RustType::U8,
                ))
            }
            RustExpr::HelperCall { name, args, span } => {
                if args.len() == 2 {
                    if let (Some((w, be)), RustExpr::Var { name: bname, span: _ }) =
                        (helper_width(name), &args[0])
                    {
                        let off = self.eval_expr(&args[1], strict)?;
                        let ty = match w {
                            1 => RustType::U8,
                            4 => RustType::U32,
                            _ => RustType::U64,
                        };
                        if strict && !self.check_buf_access(bname, off.bits, w, *span, "read")? {
                            return Ok(Val::concrete(0, ty));
                        }
                        return Ok(Val::concrete(
                            self.read_buf(bname, off.bits, w, be),
                            ty,
                        ));
                    }
                }
                Ok(Val::concrete(0, RustType::U64))
            }
            RustExpr::IfExpr {
                cond,
                then_expr,
                else_expr,
                span: _,
            } => {
                let cv = self.eval_expr(cond, strict)?;
                if cv.bits != 0 {
                    self.eval_expr(then_expr, strict)
                } else {
                    self.eval_expr(else_expr, strict)
                }
            }
            RustExpr::Binary { op, lhs, rhs, span } => {
                // True short-circuit evaluation for `&&` and `||` (matches lowered control flow!)
                if matches!(op, BinOp::LogAnd) {
                    let l = self.eval_expr(lhs, strict)?;
                    if l.bits == 0 {
                        return Ok(Val::concrete(0, RustType::Bool));
                    }
                    let r = self.eval_expr(rhs, strict)?;
                    return Ok(Val::concrete(u64::from(r.bits != 0), RustType::Bool));
                }
                if matches!(op, BinOp::LogOr) {
                    let l = self.eval_expr(lhs, strict)?;
                    if l.bits != 0 {
                        return Ok(Val::concrete(1, RustType::Bool));
                    }
                    let r = self.eval_expr(rhs, strict)?;
                    return Ok(Val::concrete(u64::from(r.bits != 0), RustType::Bool));
                }
                let l = self.eval_expr(lhs, strict)?;
                let r = self.eval_expr(rhs, strict)?;
                self.eval_binop(*op, l, r, *span, strict)
            }
            RustExpr::StructLit {
                struct_name: _,
                fields: _,
                span,
            } => Err(TranspileError::with_span(
                "E_R2N_TYPE",
                *span,
                "POD struct literal cannot be evaluated as a scalar directly",
            )),
            RustExpr::FieldAccess { base, field, span } => match base.as_ref() {
                RustExpr::Var { name, span: _ } => {
                    let svals = self.struct_vars.get(name).ok_or_else(|| {
                        TranspileError::with_span(
                            "E_R2N_TYPE",
                            *span,
                            format!("variable `{name}` is not a POD struct"),
                        )
                    })?;
                    svals.get(field).copied().ok_or_else(|| {
                        TranspileError::with_span(
                            "E_R2N_UNKNOWN_FIELD",
                            *span,
                            format!("struct variable `{name}` has no field `{field}`"),
                        )
                    })
                }
                RustExpr::StructLit {
                    struct_name,
                    fields,
                    span: _,
                } => {
                    let def = self.structs.get(struct_name).copied().ok_or_else(|| {
                        TranspileError::with_span(
                            "E_R2N_UNKNOWN_STRUCT",
                            *span,
                            format!("unknown POD struct `{struct_name}`"),
                        )
                    })?;
                    let mut target = None;
                    for (fname, fexpr, _) in fields {
                        let fv = self.eval_expr(fexpr, strict)?;
                        if fname == field {
                            let fty = def.field(fname).map(|f| f.ty).unwrap_or(fv.ty);
                            target = Some(Val::concrete(fv.bits, fty));
                        }
                    }
                    target.ok_or_else(|| {
                        TranspileError::with_span(
                            "E_R2N_UNKNOWN_FIELD",
                            *span,
                            format!("struct `{struct_name}` has no field `{field}`"),
                        )
                    })
                }
                _ => Err(TranspileError::with_span(
                    "E_R2N_TYPE",
                    *span,
                    "field access base must be a POD struct variable or struct literal",
                )),
            },
            RustExpr::MatchExpr {
                scrutinee,
                arms,
                span,
            } => {
                let sv = self.eval_expr(scrutinee, strict)?;
                for MatchArmExpr {
                    pattern,
                    body,
                    span: _,
                } in arms
                {
                    if Self::pattern_matches(pattern, sv.bits) {
                        return self.eval_expr(body, strict);
                    }
                }
                Err(TranspileError::with_span(
                    "E_R2N_MATCH_NON_EXHAUSTIVE",
                    *span,
                    "non-exhaustive `match` expression",
                ))
            }
        }
    }

    fn pattern_matches(pattern: &MatchPattern, bits: u64) -> bool {
        match pattern {
            MatchPattern::Wildcard { span: _ } => true,
            MatchPattern::Ints(atoms) => atoms.iter().any(|a| a.bits == bits),
        }
    }

    fn eval_struct_lit(
        &mut self,
        struct_name: &str,
        fields: &[(String, RustExpr, SourceSpan)],
        span: SourceSpan,
        strict: bool,
    ) -> Result<BTreeMap<String, Val>, TranspileError> {
        let def = self.structs.get(struct_name).copied().ok_or_else(|| {
            TranspileError::with_span(
                "E_R2N_UNKNOWN_STRUCT",
                span,
                format!("unknown POD struct `{struct_name}`"),
            )
        })?;
        let mut out = BTreeMap::new();
        for (fname, fexpr, fspan) in fields {
            let fdef = def.field(fname).ok_or_else(|| {
                TranspileError::with_span(
                    "E_R2N_UNKNOWN_FIELD",
                    *fspan,
                    format!("struct `{struct_name}` has no field `{fname}`"),
                )
            })?;
            let fv = self.eval_expr(fexpr, strict)?;
            if strict
                && !fv.untyped
                && fv.ty.is_signed() != fdef.ty.is_signed()
                && !matches!(fv.ty, RustType::Bool)
                && !matches!(fdef.ty, RustType::Bool)
            {
                return Err(TranspileError::with_span(
                    "E_R2N_MIXED_SIGNEDNESS",
                    *fspan,
                    format!(
                        "mixed signed/unsigned initializer for field `{struct_name}.{fname}` ({:?} vs {:?})",
                        fdef.ty, fv.ty
                    ),
                ));
            }
            out.insert(fname.clone(), Val::concrete(fv.bits, fdef.ty));
        }
        Ok(out)
    }

    fn check_inv_list(
        &mut self,
        invs: &[(SourceSpan, String, RustExpr)],
    ) -> Result<(), TranspileError> {
        for (span, raw, expr) in invs {
            if !all_vars_bound(expr, &self.vars, &self.struct_vars) {
                continue;
            }
            let val = self.eval_expr(expr, false)?;
            if val.bits == 0 {
                return Err(TranspileError::with_span(
                    "E_R2N_CONTRACT_COUNTEREXAMPLE",
                    *span,
                    format!("loop invariant `{raw}` failed on concrete boundary run"),
                )
                .with_counterexample(self.vec_desc.clone())
                .with_hint("strengthen loop bounds/updates or fix the loop invariant predicate"));
            }
        }
        Ok(())
    }

    fn check_invs(&mut self) -> Result<(), TranspileError> {
        self.check_inv_list(self.inv_exprs)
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
                    span,
                } => match init {
                    RustExpr::StructLit {
                        struct_name,
                        fields,
                        span: lit_span,
                    } => {
                        let svals = self.eval_struct_lit(struct_name, fields, *lit_span, true)?;
                        self.vars.remove(name);
                        self.struct_vars.insert(name.clone(), svals);
                    }
                    RustExpr::Var {
                        name: src_name,
                        span: _,
                    } if self.struct_vars.contains_key(src_name) => {
                        let copied = self
                            .struct_vars
                            .get(src_name)
                            .cloned()
                            .unwrap_or_default();
                        self.vars.remove(name);
                        self.struct_vars.insert(name.clone(), copied);
                    }
                    _ => {
                        let v = self.eval_expr(init, true)?;
                        let final_ty = match ty {
                            Some(VarType::Prim(declared)) => {
                                if !v.untyped
                                    && v.ty.is_signed() != declared.is_signed()
                                    && !matches!(v.ty, RustType::Bool)
                                    && !matches!(declared, RustType::Bool)
                                {
                                    return Err(TranspileError::with_span(
                                        "E_R2N_MIXED_SIGNEDNESS",
                                        *span,
                                        format!(
                                            "mixed signed/unsigned initialization of `{name}` ({declared:?} vs {:?})",
                                            v.ty
                                        ),
                                    ));
                                }
                                *declared
                            }
                            Some(VarType::Struct(sname)) => {
                                return Err(TranspileError::with_span(
                                    "E_R2N_TYPE",
                                    *span,
                                    format!("expected struct `{sname}` initializer for `{name}`"),
                                ));
                            }
                            None => v.ty,
                        };
                        self.struct_vars.remove(name);
                        self.vars
                            .insert(name.clone(), Val::concrete(v.bits, final_ty));
                    }
                },
                RustStmt::LetUninit {
                    name,
                    mutable: _,
                    ty,
                    span: _,
                } => match ty {
                    VarType::Prim(pt) => {
                        self.struct_vars.remove(name);
                        self.vars.insert(name.clone(), Val::concrete(0, *pt));
                    }
                    VarType::Struct(sname) => {
                        self.vars.remove(name);
                        let mut fields = BTreeMap::new();
                        if let Some(def) = self.structs.get(sname) {
                            for f in &def.fields {
                                fields.insert(f.name.clone(), Val::concrete(0, f.ty));
                            }
                        }
                        self.struct_vars.insert(name.clone(), fields);
                    }
                },
                RustStmt::Assign {
                    name,
                    op,
                    value,
                    span,
                } => {
                    if let RustExpr::StructLit {
                        struct_name,
                        fields,
                        span: lit_span,
                    } = value
                    {
                        let svals = self.eval_struct_lit(struct_name, fields, *lit_span, true)?;
                        self.struct_vars.insert(name.clone(), svals);
                    } else if let RustExpr::Var {
                        name: src_name,
                        span: _,
                    } = value
                    {
                        if let Some(copied) = self.struct_vars.get(src_name).cloned() {
                            self.struct_vars.insert(name.clone(), copied);
                            continue;
                        }
                        let rhs = self.eval_expr(value, true)?;
                        let cur = self
                            .vars
                            .get(name)
                            .copied()
                            .unwrap_or(Val::concrete(0, rhs.ty));
                        let next = self.apply_assign_op(name, *op, cur, rhs, *span)?;
                        self.vars.insert(name.clone(), next);
                    } else {
                        let rhs = self.eval_expr(value, true)?;
                        let cur = self
                            .vars
                            .get(name)
                            .copied()
                            .unwrap_or(Val::concrete(0, rhs.ty));
                        let next = self.apply_assign_op(name, *op, cur, rhs, *span)?;
                        self.vars.insert(name.clone(), next);
                    }
                }
                RustStmt::FieldAssign {
                    base,
                    field,
                    op,
                    value,
                    span,
                } => {
                    let rhs = self.eval_expr(value, true)?;
                    let cur = self
                        .struct_vars
                        .get(base)
                        .and_then(|m| m.get(field))
                        .copied()
                        .ok_or_else(|| {
                            TranspileError::with_span(
                                "E_R2N_UNKNOWN_FIELD",
                                *span,
                                format!("struct variable `{base}` has no field `{field}`"),
                            )
                        })?;
                    let label = format!("{base}.{field}");
                    let next = self.apply_assign_op(&label, *op, cur, rhs, *span)?;
                    if let Some(smap) = self.struct_vars.get_mut(base) {
                        smap.insert(field.clone(), next);
                    }
                }
                RustStmt::IndexAssign {
                    buf,
                    idx,
                    value,
                    span,
                } => {
                    let iv = self.eval_expr(idx, true)?;
                    let vv = self.eval_expr(value, true)?;
                    if self.check_buf_access(buf, iv.bits, 1, *span, "write")? {
                        self.write_buf(buf, iv.bits, 1, false, vv.bits);
                    }
                }
                RustStmt::HelperStmt { name, args, span } => {
                    if args.len() == 3 {
                        if let (Some((w, be)), RustExpr::Var { name: bname, span: _ }) =
                            (helper_width(name), &args[0])
                        {
                            let off = self.eval_expr(&args[1], true)?;
                            let vv = self.eval_expr(&args[2], true)?;
                            if self.check_buf_access(bname, off.bits, w, *span, "write")? {
                                self.write_buf(bname, off.bits, w, be, vv.bits);
                            }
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
                RustStmt::Match {
                    scrutinee,
                    arms,
                    span: _,
                } => {
                    let sv = self.eval_expr(scrutinee, true)?;
                    for MatchArmStmt {
                        pattern,
                        body,
                        span: _,
                    } in arms
                    {
                        if Self::pattern_matches(pattern, sv.bits) {
                            let flow = self.exec_stmts(body)?;
                            if !matches!(flow, StmtFlow::Continue) {
                                return Ok(flow);
                            }
                            break;
                        }
                    }
                }
                RustStmt::ForRange {
                    iter,
                    iter_ty,
                    end,
                    end_source: _,
                    invariants,
                    body,
                    span,
                    end_line: _,
                } => {
                    let mut loop_invs = Vec::with_capacity(invariants.len());
                    for clause in invariants {
                        let parsed = parse_contract_expr(&clause.expr, clause.span)?;
                        loop_invs.push((clause.span, clause.expr.clone(), parsed));
                    }
                    let ev = self.eval_expr(end, true)?;
                    let resolved_iter_ty = match iter_ty {
                        Some(it) => {
                            if !ev.untyped && it.is_signed() != ev.ty.is_signed() {
                                return Err(TranspileError::with_span(
                                    "E_R2N_MIXED_SIGNEDNESS",
                                    *span,
                                    format!(
                                        "mixed signed/unsigned for-loop bound ({it:?} vs {:?})",
                                        ev.ty
                                    ),
                                ));
                            }
                            *it
                        }
                        None => {
                            if ev.untyped {
                                RustType::U64
                            } else {
                                ev.ty
                            }
                        }
                    };
                    let trip = if resolved_iter_ty.is_signed() {
                        if (ev.bits as i64) <= 0 {
                            0
                        } else {
                            ev.bits.min(256)
                        }
                    } else {
                        ev.bits.min(256)
                    };
                    for i in 0..trip {
                        if !self.tick() {
                            break;
                        }
                        self.vars
                            .insert(iter.clone(), Val::concrete(i, resolved_iter_ty));
                        self.check_invs()?;
                        self.check_inv_list(&loop_invs)?;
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
                    if let Some(err_code) = self.trapped {
                        return Ok(StmtFlow::Return(Val::concrete(
                            err_code as u64,
                            RustType::I64,
                        )));
                    }
                    return Ok(StmtFlow::Return(rv));
                }
            }
            if let Some(err_code) = self.trapped {
                return Ok(StmtFlow::Return(Val::concrete(
                    err_code as u64,
                    RustType::I64,
                )));
            }
        }
        Ok(StmtFlow::Continue)
    }

    fn apply_assign_op(
        &mut self,
        name: &str,
        op: AssignOp,
        cur: Val,
        rhs: Val,
        span: SourceSpan,
    ) -> Result<Val, TranspileError> {
        match op {
            AssignOp::Assign => {
                if !rhs.untyped
                    && rhs.ty.is_signed() != cur.ty.is_signed()
                    && !matches!(rhs.ty, RustType::Bool)
                    && !matches!(cur.ty, RustType::Bool)
                {
                    return Err(TranspileError::with_span(
                        "E_R2N_MIXED_SIGNEDNESS",
                        span,
                        format!(
                            "mixed signed/unsigned assignment to `{name}` ({:?} vs {:?})",
                            cur.ty, rhs.ty
                        ),
                    ));
                }
                Ok(Val::concrete(rhs.bits, cur.ty))
            }
            AssignOp::AddAssign => self.eval_binop(BinOp::Add, cur, rhs, span, true),
            AssignOp::SubAssign => self.eval_binop(BinOp::Sub, cur, rhs, span, true),
            AssignOp::BitOrAssign => self.eval_binop(BinOp::BitOr, cur, rhs, span, false),
            AssignOp::BitAndAssign => self.eval_binop(BinOp::BitAnd, cur, rhs, span, false),
            AssignOp::BitXorAssign => self.eval_binop(BinOp::BitXor, cur, rhs, span, false),
        }
    }
}

fn all_vars_bound(
    expr: &RustExpr,
    vars: &BTreeMap<String, Val>,
    struct_vars: &BTreeMap<String, BTreeMap<String, Val>>,
) -> bool {
    match expr {
        RustExpr::IntLit {
            val: _,
            signed: _,
            ty: _,
            span: _,
        }
        | RustExpr::BoolLit { val: _, span: _ } => true,
        RustExpr::Var { name, span: _ } => {
            vars.contains_key(name) || struct_vars.contains_key(name)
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
        } => all_vars_bound(expr, vars, struct_vars),
        RustExpr::Binary {
            op: _,
            lhs,
            rhs,
            span: _,
        } => all_vars_bound(lhs, vars, struct_vars) && all_vars_bound(rhs, vars, struct_vars),
        RustExpr::Index {
            buf: _,
            idx,
            span: _,
        } => all_vars_bound(idx, vars, struct_vars),
        RustExpr::HelperCall {
            name: _,
            args,
            span: _,
        } => args.iter().all(|a| all_vars_bound(a, vars, struct_vars)),
        RustExpr::IfExpr {
            cond,
            then_expr,
            else_expr,
            span: _,
        } => {
            all_vars_bound(cond, vars, struct_vars)
                && all_vars_bound(then_expr, vars, struct_vars)
                && all_vars_bound(else_expr, vars, struct_vars)
        }
        RustExpr::StructLit {
            struct_name: _,
            fields,
            span: _,
        } => fields
            .iter()
            .all(|(_, e, _)| all_vars_bound(e, vars, struct_vars)),
        RustExpr::FieldAccess {
            base,
            field,
            span: _,
        } => match base.as_ref() {
            RustExpr::Var { name, span: _ } => struct_vars
                .get(name)
                .is_some_and(|m| m.contains_key(field)),
            other => all_vars_bound(other, vars, struct_vars),
        },
        RustExpr::MatchExpr {
            scrutinee,
            arms,
            span: _,
        } => {
            all_vars_bound(scrutinee, vars, struct_vars)
                && arms
                    .iter()
                    .all(|a| all_vars_bound(&a.body, vars, struct_vars))
        }
    }
}

/// Run the fast (`< 10 ms`) CT taint + concrete boundary/counterexample pre-checker
/// over a parsed [`RustFn`] using [`LoweringDialect::Strict`].
pub fn precheck_rust_fn(func: &RustFn) -> Result<PrecheckReport, TranspileError> {
    precheck_rust_fn_with_dialect(func, LoweringDialect::Strict)
}

/// Run the fast (`< 10 ms`) CT taint + concrete boundary/counterexample pre-checker
/// over a parsed [`RustFn`] under an explicit [`LoweringDialect`].
pub fn precheck_rust_fn_with_dialect(
    func: &RustFn,
    dialect: LoweringDialect,
) -> Result<PrecheckReport, TranspileError> {
    let ct_policy_checked = run_ct_check(func)?;
    let constraints = extract_pre_constraints(func);
    let requires_bounds = extract_requires_bounds(func)?;
    let vectors = build_boundary_vectors(func, &constraints, &requires_bounds);

    let mut req_exprs = Vec::with_capacity(func.contracts.requires.len());
    for clause in &func.contracts.requires {
        let parsed = parse_contract_expr(&clause.expr, clause.span)?;
        req_exprs.push((clause.span, clause.expr.clone(), parsed));
    }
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
    let mut struct_map: BTreeMap<String, &RustStructDef> = BTreeMap::new();
    for s in &func.structs {
        struct_map.insert(s.name.clone(), s);
    }

    let mut vectors_checked: usize = 0;
    for vec in &vectors {
        let mut interp = Interp {
            source_lang: func.source_lang,
            dialect,
            trapped: None,
            vec_desc: vec.format_inputs(),
            structs: struct_map.clone(),
            vars: vec.scalar_args.clone(),
            struct_vars: BTreeMap::new(),
            bufs: vec.buf_args.clone(),
            inv_exprs: &inv_exprs,
            steps: 0,
            hit_step_budget: false,
        };
        let mut req_satisfied = true;
        for (_, _, req_expr) in &req_exprs {
            if all_vars_bound(req_expr, &interp.vars, &interp.struct_vars) {
                let ok = interp.eval_expr(req_expr, false)?;
                if ok.bits == 0 {
                    req_satisfied = false;
                    break;
                }
            }
        }
        if !req_satisfied {
            continue;
        }
        vectors_checked = vectors_checked.saturating_add(1);
        let flow = interp.exec_stmts(&func.body)?;
        if !interp.hit_step_budget {
            if let StmtFlow::Return(rv) = flow {
                let mut ret_val = rv;
                ret_val.ty = func.ret_ty;
                interp.vars.insert("ret".to_string(), ret_val);
                interp.vars.insert("result".to_string(), ret_val);
                for (span, raw, expr) in &post_exprs {
                    if !all_vars_bound(expr, &interp.vars, &interp.struct_vars) {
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
        vectors_checked,
        ct_policy_checked,
        post_clauses_checked: post_exprs.len(),
        inv_clauses_checked: inv_exprs.len(),
    })
}
