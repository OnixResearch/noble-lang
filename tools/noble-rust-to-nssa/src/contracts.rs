#![forbid(unsafe_code)]
//! Contract analysis, definite-assignment verification, pre-wrap loop bounds hoisting analysis,
//! and LSP contract summaries for `tools/noble-rust-to-nssa`.
//!
//! Strictly untrusted developer-ergonomics layer (`execution_admitted: false`):
//! canonical PCC admission always verifies ONLY the emitted `.nssa` through `noble-pcc`.

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{
    AssignOp, BinOp, MatchArmExpr, MatchArmStmt, ProofHintKind, RustExpr, RustFn, RustStmt,
    RustStructDef, RustType, SourceSpan, TranspileError, UnaryOp, VarType,
};
use crate::parser::parse_contract_expr;

/* =========================================================================
 * 1. Contract Identifier Validation & Scalar Bound Extraction (`#[requires]`)
 * ========================================================================= */

fn collect_expr_idents(expr: &RustExpr, out: &mut Vec<(String, SourceSpan)>) {
    match expr {
        RustExpr::Var { name, span } => out.push((name.clone(), *span)),
        RustExpr::IntLit {
            val: _,
            signed: _,
            ty: _,
            span: _,
        }
        | RustExpr::BoolLit { val: _, span: _ } => {}
        RustExpr::Unary {
            op: _,
            expr,
            span: _,
        }
        | RustExpr::Cast {
            expr,
            ty: _,
            span: _,
        } => collect_expr_idents(expr, out),
        RustExpr::Binary {
            op: _,
            lhs,
            rhs,
            span: _,
        } => {
            collect_expr_idents(lhs, out);
            collect_expr_idents(rhs, out);
        }
        RustExpr::Index { buf, idx, span } => {
            out.push((buf.clone(), *span));
            collect_expr_idents(idx, out);
        }
        RustExpr::HelperCall {
            name: _,
            args,
            span: _,
        } => {
            for a in args {
                collect_expr_idents(a, out);
            }
        }
        RustExpr::IfExpr {
            cond,
            then_expr,
            else_expr,
            span: _,
        } => {
            collect_expr_idents(cond, out);
            collect_expr_idents(then_expr, out);
            collect_expr_idents(else_expr, out);
        }
        RustExpr::StructLit {
            struct_name: _,
            fields,
            span: _,
        } => {
            for (_, fexpr, _) in fields {
                collect_expr_idents(fexpr, out);
            }
        }
        RustExpr::FieldAccess {
            base,
            field: _,
            span: _,
        } => collect_expr_idents(base, out),
        RustExpr::MatchExpr {
            scrutinee,
            arms,
            span: _,
        } => {
            collect_expr_idents(scrutinee, out);
            for arm in arms {
                collect_expr_idents(&arm.body, out);
            }
        }
    }
}

fn eval_const_u64(expr: &RustExpr) -> Option<u64> {
    match expr {
        RustExpr::IntLit {
            val,
            signed: false,
            ty: _,
            span: _,
        } => Some(*val),
        RustExpr::IntLit {
            val,
            signed: true,
            ty: _,
            span: _,
        } if (*val as i64) >= 0 => Some(*val),
        RustExpr::Cast {
            expr,
            ty: _,
            span: _,
        } => eval_const_u64(expr),
        _ => None,
    }
}

fn eval_const_is_negative(expr: &RustExpr) -> bool {
    match expr {
        RustExpr::Unary {
            op: UnaryOp::Neg,
            expr,
            span: _,
        } => matches!(
            expr.as_ref(),
            RustExpr::IntLit {
                val,
                signed: _,
                ty: _,
                span: _
            } if *val > 0
        ),
        _ => false,
    }
}

#[derive(Clone, Copy, Debug)]
struct RangeBound {
    lo: u64,
    hi: u64,
    empty: bool,
}

impl RangeBound {
    fn for_type(ty: RustType) -> Self {
        let hi = match ty {
            RustType::Bool => 1,
            RustType::U8 => u64::from(u8::MAX),
            RustType::U32 => u64::from(u32::MAX),
            RustType::U64 => u64::MAX,
            RustType::I64 => i64::MAX as u64,
            RustType::SliceU8 | RustType::MutSliceU8 => 0,
        };
        Self {
            lo: 0,
            hi,
            empty: false,
        }
    }

    fn intersect_le(&mut self, c: u64) {
        self.hi = self.hi.min(c);
        if self.lo > self.hi {
            self.empty = true;
        }
    }

    fn intersect_lt(&mut self, c: u64) {
        if c == 0 {
            self.empty = true;
        } else {
            self.intersect_le(c - 1);
        }
    }

    fn intersect_ge(&mut self, c: u64) {
        self.lo = self.lo.max(c);
        if self.lo > self.hi {
            self.empty = true;
        }
    }

    fn intersect_gt(&mut self, c: u64) {
        if c == u64::MAX {
            self.empty = true;
        } else {
            self.intersect_ge(c + 1);
        }
    }
}

fn narrow_from_requires_expr(
    expr: &RustExpr,
    clause_span: SourceSpan,
    param_indices: &BTreeMap<String, (usize, RustType)>,
    bounds: &mut BTreeMap<usize, RangeBound>,
) -> Result<(), TranspileError> {
    let RustExpr::Binary {
        op,
        lhs,
        rhs,
        span: _,
    } = expr
    else {
        return Ok(());
    };
    if matches!(op, BinOp::LogAnd) {
        narrow_from_requires_expr(lhs, clause_span, param_indices, bounds)?;
        narrow_from_requires_expr(rhs, clause_span, param_indices, bounds)?;
        return Ok(());
    }
    let apply_var_cmp = |var_name: &str,
                         cmp: BinOp,
                         rhs_expr: &RustExpr,
                         bounds: &mut BTreeMap<usize, RangeBound>|
     -> Result<(), TranspileError> {
        let Some(&(idx, ty)) = param_indices.get(var_name) else {
            return Ok(());
        };
        if ty.is_buf() {
            return Ok(());
        }
        if ty.is_unsigned_int() && eval_const_is_negative(rhs_expr) {
            if matches!(cmp, BinOp::Lt | BinOp::Le | BinOp::Eq) {
                return Err(TranspileError::with_span(
                    "E_R2N_CONTRACT_UNSAT",
                    clause_span,
                    format!(
                        "`#[requires]` constraint on unsigned parameter `{var_name}` cannot be satisfied by a negative bound"
                    ),
                )
                .with_hint("unsigned integer parameters are always >= 0; remove the impossible negative bound"));
            }
            return Ok(());
        }
        let Some(c) = eval_const_u64(rhs_expr) else {
            return Ok(());
        };
        let entry = bounds
            .entry(idx)
            .or_insert_with(|| RangeBound::for_type(ty));
        match cmp {
            BinOp::Le => entry.intersect_le(c),
            BinOp::Lt => entry.intersect_lt(c),
            BinOp::Ge => entry.intersect_ge(c),
            BinOp::Gt => entry.intersect_gt(c),
            BinOp::Eq => {
                entry.intersect_ge(c);
                entry.intersect_le(c);
            }
            _ => {}
        }
        if entry.empty {
            return Err(TranspileError::with_span(
                "E_R2N_CONTRACT_UNSAT",
                clause_span,
                format!(
                    "`#[requires]` constraints on parameter `{var_name}` are unsatisfiable (contradictory range)"
                ),
            )
            .with_hint("fix contradictory lower/upper bounds in `#[requires(...)]`"));
        }
        Ok(())
    };

    if let RustExpr::Var { name, span: _ } = lhs.as_ref() {
        apply_var_cmp(name, *op, rhs, bounds)?;
    } else if let RustExpr::Var { name, span: _ } = rhs.as_ref() {
        let flipped = match op {
            BinOp::Lt => Some(BinOp::Gt),
            BinOp::Le => Some(BinOp::Ge),
            BinOp::Gt => Some(BinOp::Lt),
            BinOp::Ge => Some(BinOp::Le),
            BinOp::Eq => Some(BinOp::Eq),
            _ => None,
        };
        if let Some(fcmp) = flipped {
            apply_var_cmp(name, fcmp, lhs, bounds)?;
        }
    }
    Ok(())
}

/// Validates identifier references in `#[requires(...)]` / `#[ensures(...)]` clauses and
/// extracts tightened scalar `(lo, hi)` bounds per parameter index from `requires`.
pub fn extract_requires_bounds(
    func: &RustFn,
) -> Result<BTreeMap<usize, (u64, u64)>, TranspileError> {
    let mut param_indices: BTreeMap<String, (usize, RustType)> = BTreeMap::new();
    for (idx, p) in func.params.iter().enumerate() {
        param_indices.insert(p.name.clone(), (idx, p.ty));
    }

    let mut range_bounds: BTreeMap<usize, RangeBound> = BTreeMap::new();
    for req in &func.contracts.requires {
        let parsed = parse_contract_expr(&req.expr, req.span)?;
        let mut idents = Vec::new();
        collect_expr_idents(&parsed, &mut idents);
        for (ident, _) in idents {
            if !param_indices.contains_key(&ident) {
                return Err(TranspileError::with_span(
                    "E_R2N_CONTRACT_UNKNOWN_PARAM",
                    req.span,
                    format!(
                        "`#[requires]` references undeclared parameter `{ident}` of `{}`",
                        func.name
                    ),
                )
                .with_hint("`#[requires(...)]` may only reference declared function parameters"));
            }
        }
        narrow_from_requires_expr(&parsed, req.span, &param_indices, &mut range_bounds)?;
    }

    for post in &func.contracts.post {
        let parsed = parse_contract_expr(&post.expr, post.span)?;
        let mut idents = Vec::new();
        collect_expr_idents(&parsed, &mut idents);
        for (ident, _) in idents {
            if ident != "ret" && ident != "result" && !param_indices.contains_key(&ident) {
                return Err(TranspileError::with_span(
                    "E_R2N_CONTRACT_UNKNOWN_PARAM",
                    post.span,
                    format!(
                        "`#[ensures]`/`@post` references undeclared identifier `{ident}` of `{}`",
                        func.name
                    ),
                )
                .with_hint("`#[ensures(...)]` may reference function parameters and `ret`/`result`"));
            }
        }
    }

    let mut out = BTreeMap::new();
    for (idx, rb) in range_bounds {
        out.insert(idx, (rb.lo, rb.hi));
    }
    Ok(out)
}

/* =========================================================================
 * 2. Definite-Assignment, POD Struct, and Mutability Static Checker
 * ========================================================================= */

#[derive(Clone, Debug)]
struct VarDefState {
    ty: VarType,
    mutable: bool,
    initialized: bool,
    decl_span: SourceSpan,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum FlowOutcome {
    Normal,
    AlwaysExits,
}

struct DefInitChecker<'a> {
    structs: BTreeMap<String, &'a RustStructDef>,
    vars: BTreeMap<String, VarDefState>,
}

impl<'a> DefInitChecker<'a> {
    fn new(func: &'a RustFn) -> Self {
        let mut structs = BTreeMap::new();
        for s in &func.structs {
            structs.insert(s.name.clone(), s);
        }
        let mut vars = BTreeMap::new();
        for p in &func.params {
            vars.insert(
                p.name.clone(),
                VarDefState {
                    ty: VarType::Prim(p.ty),
                    mutable: false,
                    initialized: true,
                    decl_span: p.span(),
                },
            );
        }
        Self { structs, vars }
    }

    fn lookup_initialized_var(
        &self,
        name: &str,
        span: SourceSpan,
    ) -> Result<&VarDefState, TranspileError> {
        let state = self.vars.get(name).ok_or_else(|| {
            TranspileError::with_span(
                "E_R2N_UNDEF_VAR",
                span,
                format!("undefined variable `{name}`"),
            )
        })?;
        if !state.initialized {
            return Err(TranspileError::with_span(
                "E_R2N_UNINIT_VAR",
                span,
                format!(
                    "read of possibly-uninitialized variable `{name}` (declared at {})",
                    state.decl_span
                ),
            )
            .with_hint(format!(
                "initialize `{name}` at declaration (`let mut {name} = 0u64;`) or assign it on every control-flow branch before reading"
            )));
        }
        Ok(state)
    }

    fn check_expr(&self, expr: &RustExpr) -> Result<Option<VarType>, TranspileError> {
        match expr {
            RustExpr::IntLit {
                val: _,
                signed: _,
                ty,
                span: _,
            } => Ok(ty.map(VarType::Prim)),
            RustExpr::BoolLit { val: _, span: _ } => Ok(Some(VarType::Prim(RustType::Bool))),
            RustExpr::Var { name, span } => {
                let state = self.lookup_initialized_var(name, *span)?;
                Ok(Some(state.ty.clone()))
            }
            RustExpr::Unary {
                op: _,
                expr,
                span,
            } => {
                let inner = self.check_expr(expr)?;
                if matches!(inner, Some(VarType::Struct(_))) {
                    return Err(TranspileError::with_span(
                        "E_R2N_TYPE",
                        *span,
                        "unary operator cannot be applied to a POD struct value",
                    ));
                }
                Ok(inner)
            }
            RustExpr::Cast { expr, ty, span } => {
                let inner = self.check_expr(expr)?;
                if matches!(inner, Some(VarType::Struct(_))) {
                    return Err(TranspileError::with_span(
                        "E_R2N_TYPE",
                        *span,
                        "cannot cast a POD struct directly; access a scalar field first",
                    ));
                }
                Ok(Some(VarType::Prim(*ty)))
            }
            RustExpr::Binary {
                op: _,
                lhs,
                rhs,
                span,
            } => {
                let lt = self.check_expr(lhs)?;
                let rt = self.check_expr(rhs)?;
                if matches!(lt, Some(VarType::Struct(_))) || matches!(rt, Some(VarType::Struct(_))) {
                    return Err(TranspileError::with_span(
                        "E_R2N_TYPE",
                        *span,
                        "binary operator cannot be applied directly to POD struct values; access scalar fields",
                    ));
                }
                Ok(lt.or(rt))
            }
            RustExpr::Index { buf, idx, span } => {
                let bstate = self.lookup_initialized_var(buf, *span)?;
                if !matches!(
                    bstate.ty,
                    VarType::Prim(RustType::SliceU8 | RustType::MutSliceU8)
                ) {
                    return Err(TranspileError::with_span(
                        "E_R2N_TYPE",
                        *span,
                        format!("cannot index non-slice variable `{buf}`"),
                    ));
                }
                let _ = self.check_expr(idx)?;
                Ok(Some(VarType::Prim(RustType::U8)))
            }
            RustExpr::HelperCall {
                name: _,
                args,
                span: _,
            } => {
                for a in args {
                    let _ = self.check_expr(a)?;
                }
                Ok(None)
            }
            RustExpr::IfExpr {
                cond,
                then_expr,
                else_expr,
                span: _,
            } => {
                let _ = self.check_expr(cond)?;
                let tt = self.check_expr(then_expr)?;
                let et = self.check_expr(else_expr)?;
                Ok(tt.or(et))
            }
            RustExpr::StructLit {
                struct_name,
                fields,
                span,
            } => {
                let def = self.structs.get(struct_name).copied().ok_or_else(|| {
                    TranspileError::with_span(
                        "E_R2N_UNKNOWN_STRUCT",
                        *span,
                        format!("unknown POD struct `{struct_name}`"),
                    )
                })?;
                let mut seen: BTreeSet<&str> = BTreeSet::new();
                for (fname, fexpr, fspan) in fields {
                    let Some(_fdef) = def.field(fname) else {
                        return Err(TranspileError::with_span(
                            "E_R2N_UNKNOWN_FIELD",
                            *fspan,
                            format!("struct `{struct_name}` has no field `{fname}`"),
                        ));
                    };
                    if !seen.insert(fname.as_str()) {
                        return Err(TranspileError::with_span(
                            "E_R2N_STRUCT_LIT",
                            *fspan,
                            format!("duplicate field `{fname}` in `{struct_name}` literal"),
                        ));
                    }
                    let fty = self.check_expr(fexpr)?;
                    if matches!(fty, Some(VarType::Struct(_))) {
                        return Err(TranspileError::with_span(
                            "E_R2N_TYPE",
                            *fspan,
                            format!("POD struct field `{struct_name}.{fname}` must be a scalar value"),
                        ));
                    }
                }
                for fdef in &def.fields {
                    if !seen.contains(fdef.name.as_str()) {
                        return Err(TranspileError::with_span(
                            "E_R2N_STRUCT_LIT",
                            *span,
                            format!(
                                "missing field `{}` in `{struct_name}` struct initializer",
                                fdef.name
                            ),
                        ));
                    }
                }
                Ok(Some(VarType::Struct(struct_name.clone())))
            }
            RustExpr::FieldAccess { base, field, span } => {
                let base_ty = self.check_expr(base)?;
                let Some(VarType::Struct(sname)) = base_ty else {
                    return Err(TranspileError::with_span(
                        "E_R2N_TYPE",
                        *span,
                        format!("field access `.{field}` requires a POD struct value"),
                    ));
                };
                let def = self.structs.get(&sname).copied().ok_or_else(|| {
                    TranspileError::with_span(
                        "E_R2N_UNKNOWN_STRUCT",
                        *span,
                        format!("unknown POD struct `{sname}`"),
                    )
                })?;
                let fdef = def.field(field).ok_or_else(|| {
                    TranspileError::with_span(
                        "E_R2N_UNKNOWN_FIELD",
                        *span,
                        format!("struct `{sname}` has no field `{field}`"),
                    )
                })?;
                Ok(Some(VarType::Prim(fdef.ty)))
            }
            RustExpr::MatchExpr {
                scrutinee,
                arms,
                span,
            } => {
                let sty = self.check_expr(scrutinee)?;
                if matches!(sty, Some(VarType::Struct(_)))
                    || matches!(
                        sty,
                        Some(VarType::Prim(RustType::SliceU8 | RustType::MutSliceU8))
                    )
                {
                    return Err(TranspileError::with_span(
                        "E_R2N_TYPE",
                        *span,
                        "`match` scrutinee must be an integer scalar",
                    ));
                }
                let mut out_ty = None;
                for MatchArmExpr {
                    pattern: _,
                    body,
                    span: _,
                } in arms
                {
                    let aty = self.check_expr(body)?;
                    if out_ty.is_none() {
                        out_ty = aty;
                    }
                }
                Ok(out_ty)
            }
        }
    }

    fn check_stmts(&mut self, stmts: &[RustStmt]) -> Result<FlowOutcome, TranspileError> {
        let mut exited = false;
        for stmt in stmts {
            match stmt {
                RustStmt::Let {
                    name,
                    mutable,
                    ty,
                    init,
                    span,
                } => {
                    let inferred = self.check_expr(init)?;
                    let resolved_ty = match (ty, inferred) {
                        (Some(VarType::Struct(declared)), Some(VarType::Struct(got))) => {
                            if declared != &got {
                                return Err(TranspileError::with_span(
                                    "E_R2N_TYPE",
                                    *span,
                                    format!(
                                        "struct type mismatch on `{name}`: expected `{declared}`, got `{got}`"
                                    ),
                                ));
                            }
                            VarType::Struct(declared.clone())
                        }
                        (Some(VarType::Struct(declared)), _) => {
                            return Err(TranspileError::with_span(
                                "E_R2N_TYPE",
                                *span,
                                format!("expected POD struct `{declared}` initializer for `{name}`"),
                            ));
                        }
                        (Some(VarType::Prim(_)), Some(VarType::Struct(got))) => {
                            return Err(TranspileError::with_span(
                                "E_R2N_TYPE",
                                *span,
                                format!("cannot assign POD struct `{got}` to scalar variable `{name}`"),
                            ));
                        }
                        (Some(declared), _) => declared.clone(),
                        (None, Some(inf)) => inf,
                        (None, None) => VarType::Prim(RustType::U64),
                    };
                    self.vars.insert(
                        name.clone(),
                        VarDefState {
                            ty: resolved_ty,
                            mutable: *mutable,
                            initialized: true,
                            decl_span: *span,
                        },
                    );
                }
                RustStmt::LetUninit {
                    name,
                    mutable,
                    ty,
                    span,
                } => {
                    if let VarType::Struct(sname) = ty {
                        if !self.structs.contains_key(sname) {
                            return Err(TranspileError::with_span(
                                "E_R2N_UNKNOWN_STRUCT",
                                *span,
                                format!("unknown POD struct `{sname}` in `let` declaration"),
                            ));
                        }
                    }
                    self.vars.insert(
                        name.clone(),
                        VarDefState {
                            ty: ty.clone(),
                            mutable: *mutable,
                            initialized: false,
                            decl_span: *span,
                        },
                    );
                }
                RustStmt::Assign {
                    name,
                    op,
                    value,
                    span,
                } => {
                    let existing = self.vars.get(name).cloned().ok_or_else(|| {
                        TranspileError::with_span(
                            "E_R2N_UNDEF_VAR",
                            *span,
                            format!("undefined variable `{name}`"),
                        )
                    })?;
                    if !matches!(op, AssignOp::Assign) {
                        if !existing.initialized {
                            return Err(TranspileError::with_span(
                                "E_R2N_UNINIT_VAR",
                                *span,
                                format!(
                                    "compound assignment to possibly-uninitialized variable `{name}` (declared at {})",
                                    existing.decl_span
                                ),
                            )
                            .with_hint(format!(
                                "initialize `{name}` before applying compound assignment"
                            )));
                        }
                        if matches!(existing.ty, VarType::Struct(_)) {
                            return Err(TranspileError::with_span(
                                "E_R2N_TYPE",
                                *span,
                                format!("compound assignment is unsupported on POD struct `{name}`"),
                            ));
                        }
                    }
                    if !existing.mutable && existing.initialized {
                        return Err(TranspileError::with_span(
                            "E_R2N_IMMUTABLE",
                            *span,
                            format!("cannot assign to immutable variable `{name}`"),
                        ));
                    }
                    let val_ty = self.check_expr(value)?;
                    match (&existing.ty, val_ty) {
                        (VarType::Struct(expected), Some(VarType::Struct(got)))
                            if expected != &got =>
                        {
                            return Err(TranspileError::with_span(
                                "E_R2N_TYPE",
                                *span,
                                format!(
                                    "cannot assign struct `{got}` to `{name}` of type `{expected}`"
                                ),
                            ));
                        }
                        (VarType::Struct(expected), Some(VarType::Prim(_)))
                        | (VarType::Struct(expected), None) => {
                            return Err(TranspileError::with_span(
                                "E_R2N_TYPE",
                                *span,
                                format!("expected `{expected}` value when assigning to `{name}`"),
                            ));
                        }
                        (VarType::Prim(_), Some(VarType::Struct(got))) => {
                            return Err(TranspileError::with_span(
                                "E_R2N_TYPE",
                                *span,
                                format!("cannot assign POD struct `{got}` to scalar `{name}`"),
                            ));
                        }
                        _ => {}
                    }
                    if let Some(slot) = self.vars.get_mut(name) {
                        slot.initialized = true;
                    }
                }
                RustStmt::FieldAssign {
                    base,
                    field,
                    op: _,
                    value,
                    span,
                } => {
                    let bstate = self.lookup_initialized_var(base, *span)?.clone();
                    if !bstate.mutable {
                        return Err(TranspileError::with_span(
                            "E_R2N_IMMUTABLE",
                            *span,
                            format!("cannot mutate field `{base}.{field}` on immutable struct `{base}`"),
                        ));
                    }
                    let VarType::Struct(sname) = &bstate.ty else {
                        return Err(TranspileError::with_span(
                            "E_R2N_TYPE",
                            *span,
                            format!("field assignment `{base}.{field}` requires a POD struct variable"),
                        ));
                    };
                    let def = self.structs.get(sname).copied().ok_or_else(|| {
                        TranspileError::with_span(
                            "E_R2N_UNKNOWN_STRUCT",
                            *span,
                            format!("unknown POD struct `{sname}`"),
                        )
                    })?;
                    if def.field(field).is_none() {
                        return Err(TranspileError::with_span(
                            "E_R2N_UNKNOWN_FIELD",
                            *span,
                            format!("struct `{sname}` has no field `{field}`"),
                        ));
                    }
                    let vty = self.check_expr(value)?;
                    if matches!(vty, Some(VarType::Struct(_))) {
                        return Err(TranspileError::with_span(
                            "E_R2N_TYPE",
                            *span,
                            format!("cannot assign a POD struct value to scalar field `{base}.{field}`"),
                        ));
                    }
                }
                RustStmt::IndexAssign {
                    buf,
                    idx,
                    value,
                    span,
                } => {
                    let bstate = self.lookup_initialized_var(buf, *span)?;
                    if bstate.ty != VarType::Prim(RustType::MutSliceU8) {
                        return Err(TranspileError::with_span(
                            "E_R2N_IMMUTABLE_BUF",
                            *span,
                            format!("cannot write to read-only buffer `{buf}`"),
                        ));
                    }
                    let _ = self.check_expr(idx)?;
                    let _ = self.check_expr(value)?;
                }
                RustStmt::HelperStmt {
                    name: _,
                    args,
                    span: _,
                } => {
                    for a in args {
                        let _ = self.check_expr(a)?;
                    }
                }
                RustStmt::If {
                    cond,
                    then_body,
                    else_body,
                    span: _,
                } => {
                    let _ = self.check_expr(cond)?;
                    let outer_keys: Vec<String> = self.vars.keys().cloned().collect();
                    let saved = self.vars.clone();

                    let then_out = self.check_stmts(then_body)?;
                    let then_vars = self.vars.clone();

                    self.vars = saved.clone();
                    let else_out = self.check_stmts(else_body)?;
                    let else_vars = self.vars.clone();

                    self.vars = saved;
                    match (then_out, else_out) {
                        (FlowOutcome::AlwaysExits, FlowOutcome::AlwaysExits) => {
                            exited = true;
                        }
                        (FlowOutcome::AlwaysExits, FlowOutcome::Normal) => {
                            for k in &outer_keys {
                                if let (Some(slot), Some(ev)) =
                                    (self.vars.get_mut(k), else_vars.get(k))
                                {
                                    slot.initialized = ev.initialized;
                                }
                            }
                        }
                        (FlowOutcome::Normal, FlowOutcome::AlwaysExits) => {
                            for k in &outer_keys {
                                if let (Some(slot), Some(tv)) =
                                    (self.vars.get_mut(k), then_vars.get(k))
                                {
                                    slot.initialized = tv.initialized;
                                }
                            }
                        }
                        (FlowOutcome::Normal, FlowOutcome::Normal) => {
                            for k in &outer_keys {
                                if let (Some(slot), Some(tv), Some(ev)) =
                                    (self.vars.get_mut(k), then_vars.get(k), else_vars.get(k))
                                {
                                    slot.initialized = tv.initialized && ev.initialized;
                                }
                            }
                        }
                    }
                }
                RustStmt::Match {
                    scrutinee,
                    arms,
                    span,
                } => {
                    let sty = self.check_expr(scrutinee)?;
                    if matches!(sty, Some(VarType::Struct(_)))
                        || matches!(
                            sty,
                            Some(VarType::Prim(RustType::SliceU8 | RustType::MutSliceU8))
                        )
                    {
                        return Err(TranspileError::with_span(
                            "E_R2N_TYPE",
                            *span,
                            "`match` scrutinee must be an integer scalar",
                        ));
                    }
                    let outer_keys: Vec<String> = self.vars.keys().cloned().collect();
                    let saved = self.vars.clone();
                    let mut normal_arms: Vec<BTreeMap<String, VarDefState>> = Vec::new();
                    for MatchArmStmt {
                        pattern: _,
                        body,
                        span: _,
                    } in arms
                    {
                        self.vars = saved.clone();
                        let out = self.check_stmts(body)?;
                        if out == FlowOutcome::Normal {
                            normal_arms.push(self.vars.clone());
                        }
                    }
                    self.vars = saved;
                    if normal_arms.is_empty() {
                        exited = true;
                    } else {
                        for k in &outer_keys {
                            if let Some(slot) = self.vars.get_mut(k) {
                                slot.initialized = normal_arms
                                    .iter()
                                    .all(|m| m.get(k).is_some_and(|v| v.initialized));
                            }
                        }
                    }
                }
                RustStmt::ForRange {
                    iter,
                    iter_ty,
                    end,
                    end_source: _,
                    invariants: _,
                    body,
                    span,
                    end_line: _,
                } => {
                    let _ = self.check_expr(end)?;
                    let saved = self.vars.clone();
                    self.vars.insert(
                        iter.clone(),
                        VarDefState {
                            ty: VarType::Prim(iter_ty.unwrap_or(RustType::U64)),
                            mutable: false,
                            initialized: true,
                            decl_span: *span,
                        },
                    );
                    let _ = self.check_stmts(body)?;
                    // A `for i in 0..end` loop may execute 0 times, so assignments inside the loop
                    // never guarantee definite assignment after the loop.
                    self.vars = saved;
                }
                RustStmt::Break { span: _ } => {
                    exited = true;
                }
                RustStmt::BreakIf { cond, span: _ } => {
                    let _ = self.check_expr(cond)?;
                }
                RustStmt::Return { value, span: _ } => {
                    let rty = self.check_expr(value)?;
                    if matches!(rty, Some(VarType::Struct(_))) {
                        return Err(TranspileError::with_span(
                            "E_R2N_TYPE",
                            stmt.span(),
                            "function return value must be a scalar `i64`/`u64`, not a POD struct",
                        ));
                    }
                    exited = true;
                }
            }
        }
        Ok(if exited {
            FlowOutcome::AlwaysExits
        } else {
            FlowOutcome::Normal
        })
    }
}

/// Checks definite assignment, POD struct field validity, and mutability before lowering.
pub fn check_definite_assignment(func: &RustFn) -> Result<(), TranspileError> {
    let mut checker = DefInitChecker::new(func);
    let _ = checker.check_stmts(&func.body)?;
    Ok(())
}

/* =========================================================================
 * 3. Pre-Wrap Mathematical Loop Bounds Hoisting Analysis (`for i in 0..end`)
 * ========================================================================= */

/// A slice access `buf[iter]` or `read_u*(buf, iter)` inside `for iter in 0..end`
/// eligible for pre-wrap mathematical bounds hoisting.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HoistableSliceAccess {
    pub buf_name: String,
    pub width: u64,
    /// Maximum byte width unconditionally executed on every iteration (`0` if only conditional).
    pub unconditional_width: u64,
    pub is_write: bool,
    pub unconditional: bool,
}

#[derive(Clone, Copy, Debug)]
struct HoistWidthState {
    max_width: u64,
    unconditional_max_width: u64,
}

#[derive(Clone, Debug)]
pub struct ForLoopHoistPlan {
    pub accesses: Vec<HoistableSliceAccess>,
    /// True iff `!hoisted_ok` is guaranteed to trap with `CHECKED_ERR_INDEX_OOB` before any
    /// observable write, early exit, or checked arithmetic trap.
    pub can_fast_trap_directly: bool,
}

fn helper_load_width(name: &str) -> Option<u64> {
    match name {
        "read_u8" => Some(1),
        "read_u16_le" | "read_u16_be" => Some(2),
        "read_u32_le" | "read_u32_be" => Some(4),
        "read_u64_le" | "read_u64_be" => Some(8),
        _ => None,
    }
}

fn helper_store_width(name: &str) -> Option<u64> {
    match name {
        "write_u8" => Some(1),
        "write_u16_le" | "write_u16_be" => Some(2),
        "write_u32_le" | "write_u32_be" => Some(4),
        "write_u64_le" | "write_u64_be" => Some(8),
        _ => None,
    }
}

struct HoistScanner<'a> {
    iter_name: &'a str,
    read_bounds: &'a BTreeSet<String>,
    write_bounds: &'a BTreeSet<String>,
    /// Map `(buf_name, is_write)` -> tracked overall vs unconditional max widths.
    found: BTreeMap<(String, bool), HoistWidthState>,
    has_early_exit: bool,
    has_buf_write: bool,
    has_checked_arith_trap: bool,
}

impl<'a> HoistScanner<'a> {
    fn record(&mut self, buf: &str, width: u64, is_write: bool, unconditional: bool) {
        let allowed = if is_write {
            self.write_bounds.contains(buf)
        } else {
            self.read_bounds.contains(buf)
        };
        if !allowed {
            return;
        }
        let key = (buf.to_string(), is_write);
        match self.found.get_mut(&key) {
            Some(state) => {
                state.max_width = state.max_width.max(width);
                if unconditional {
                    state.unconditional_max_width = state.unconditional_max_width.max(width);
                }
            }
            None => {
                self.found.insert(
                    key,
                    HoistWidthState {
                        max_width: width,
                        unconditional_max_width: if unconditional { width } else { 0 },
                    },
                );
            }
        }
    }

    fn scan_expr(&mut self, expr: &RustExpr, unconditional: bool) {
        match expr {
            RustExpr::IntLit {
                val: _,
                signed: _,
                ty: _,
                span: _,
            }
            | RustExpr::BoolLit { val: _, span: _ }
            | RustExpr::Var { name: _, span: _ } => {}
            RustExpr::Unary { op, expr, span: _ } => {
                if matches!(op, UnaryOp::Neg) {
                    self.has_checked_arith_trap = true;
                }
                self.scan_expr(expr, unconditional);
            }
            RustExpr::Cast {
                expr,
                ty: _,
                span: _,
            } => self.scan_expr(expr, unconditional),
            RustExpr::Binary {
                op,
                lhs,
                rhs,
                span: _,
            } => {
                if matches!(
                    op,
                    BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Shl | BinOp::Shr
                ) {
                    self.has_checked_arith_trap = true;
                }
                self.scan_expr(lhs, unconditional);
                // Short-circuit RHS is conditional
                let rhs_uncond = unconditional && !matches!(op, BinOp::LogAnd | BinOp::LogOr);
                self.scan_expr(rhs, rhs_uncond);
            }
            RustExpr::Index { buf, idx, span: _ } => {
                if let RustExpr::Var { name, span: _ } = idx.as_ref() {
                    if name == self.iter_name {
                        self.record(buf, 1, false, unconditional);
                    }
                }
                self.scan_expr(idx, unconditional);
            }
            RustExpr::HelperCall {
                name,
                args,
                span: _,
            } => {
                if let (Some(w), [RustExpr::Var { name: bname, span: _ }, RustExpr::Var { name: iname, span: _ }]) =
                    (helper_load_width(name), args.as_slice())
                {
                    if iname == self.iter_name {
                        self.record(bname, w, false, unconditional);
                    }
                }
                for a in args {
                    self.scan_expr(a, unconditional);
                }
            }
            RustExpr::IfExpr {
                cond,
                then_expr,
                else_expr,
                span: _,
            } => {
                self.scan_expr(cond, unconditional);
                self.scan_expr(then_expr, false);
                self.scan_expr(else_expr, false);
            }
            RustExpr::StructLit {
                struct_name: _,
                fields,
                span: _,
            } => {
                for (_, fexpr, _) in fields {
                    self.scan_expr(fexpr, unconditional);
                }
            }
            RustExpr::FieldAccess {
                base,
                field: _,
                span: _,
            } => self.scan_expr(base, unconditional),
            RustExpr::MatchExpr {
                scrutinee,
                arms,
                span: _,
            } => {
                self.scan_expr(scrutinee, unconditional);
                for arm in arms {
                    self.scan_expr(&arm.body, false);
                }
            }
        }
    }

    fn scan_stmts(&mut self, stmts: &[RustStmt], unconditional: bool) {
        let mut uncond_now = unconditional;
        for stmt in stmts {
            match stmt {
                RustStmt::Let {
                    name,
                    mutable: _,
                    ty: _,
                    init,
                    span: _,
                } => {
                    self.scan_expr(init, uncond_now);
                    if name == self.iter_name {
                        // Shadowed in remaining scope: stop scanning this block for outer iter
                        break;
                    }
                }
                RustStmt::LetUninit {
                    name,
                    mutable: _,
                    ty: _,
                    span: _,
                } => {
                    if name == self.iter_name {
                        break;
                    }
                }
                RustStmt::Assign {
                    name: _,
                    op,
                    value,
                    span: _,
                } => {
                    if matches!(op, AssignOp::AddAssign | AssignOp::SubAssign) {
                        self.has_checked_arith_trap = true;
                    }
                    self.scan_expr(value, uncond_now);
                }
                RustStmt::FieldAssign {
                    base: _,
                    field: _,
                    op,
                    value,
                    span: _,
                } => {
                    if matches!(op, AssignOp::AddAssign | AssignOp::SubAssign) {
                        self.has_checked_arith_trap = true;
                    }
                    self.scan_expr(value, uncond_now);
                }
                RustStmt::IndexAssign {
                    buf,
                    idx,
                    value,
                    span: _,
                } => {
                    self.has_buf_write = true;
                    if let RustExpr::Var { name, span: _ } = idx {
                        if name == self.iter_name {
                            self.record(buf, 1, true, uncond_now);
                        }
                    }
                    self.scan_expr(idx, uncond_now);
                    self.scan_expr(value, uncond_now);
                }
                RustStmt::HelperStmt {
                    name,
                    args,
                    span: _,
                } => {
                    self.has_buf_write = true;
                    if let (Some(w), [RustExpr::Var { name: bname, span: _ }, RustExpr::Var { name: iname, span: _ }, _]) =
                        (helper_store_width(name), args.as_slice())
                    {
                        if iname == self.iter_name {
                            self.record(bname, w, true, uncond_now);
                        }
                    }
                    for a in args {
                        self.scan_expr(a, uncond_now);
                    }
                }
                RustStmt::If {
                    cond,
                    then_body,
                    else_body,
                    span: _,
                } => {
                    self.scan_expr(cond, uncond_now);
                    self.scan_stmts(then_body, false);
                    self.scan_stmts(else_body, false);
                }
                RustStmt::Match {
                    scrutinee,
                    arms,
                    span: _,
                } => {
                    self.scan_expr(scrutinee, uncond_now);
                    for arm in arms {
                        self.scan_stmts(&arm.body, false);
                    }
                }
                RustStmt::ForRange {
                    iter,
                    iter_ty: _,
                    end,
                    end_source: _,
                    invariants: _,
                    body,
                    span: _,
                    end_line: _,
                } => {
                    self.scan_expr(end, uncond_now);
                    if iter != self.iter_name {
                        self.scan_stmts(body, false);
                    }
                }
                RustStmt::Break { span: _ } => {
                    self.has_early_exit = true;
                    uncond_now = false;
                }
                RustStmt::BreakIf { cond, span: _ } => {
                    self.scan_expr(cond, uncond_now);
                    self.has_early_exit = true;
                    uncond_now = false;
                }
                RustStmt::Return { value, span: _ } => {
                    self.scan_expr(value, uncond_now);
                    self.has_early_exit = true;
                    uncond_now = false;
                }
            }
        }
    }
}

/// Analyzes a `for iter in 0..end` loop to determine which checked slice accesses can be
/// hoisted out of the loop as pre-wrap mathematical bounds checks.
pub fn analyze_for_loop_hoistable_accesses(
    iter_name: &str,
    body: &[RustStmt],
    read_bounds: &BTreeSet<String>,
    write_bounds: &BTreeSet<String>,
) -> ForLoopHoistPlan {
    let mut scanner = HoistScanner {
        iter_name,
        read_bounds,
        write_bounds,
        found: BTreeMap::new(),
        has_early_exit: false,
        has_buf_write: false,
        has_checked_arith_trap: false,
    };
    scanner.scan_stmts(body, true);

    let accesses: Vec<HoistableSliceAccess> = scanner
        .found
        .into_iter()
        .map(|((buf_name, is_write), state)| HoistableSliceAccess {
            buf_name,
            width: state.max_width,
            unconditional_width: state.unconditional_max_width,
            is_write,
            unconditional: state.unconditional_max_width == state.max_width
                && state.max_width > 0,
        })
        .collect();
    let all_unconditional_exact = !accesses.is_empty()
        && accesses
            .iter()
            .all(|a| a.unconditional && a.unconditional_width == a.width);
    let can_fast_trap_directly = all_unconditional_exact
        && !scanner.has_early_exit
        && !scanner.has_buf_write
        && !scanner.has_checked_arith_trap;

    ForLoopHoistPlan {
        accesses,
        can_fast_trap_directly,
    }
}

/* =========================================================================
 * 4. Loop Annotation Audit & LSP Contract Summary
 * ========================================================================= */

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LoopAnnotationInfo {
    pub span: SourceSpan,
    pub end_line: usize,
    pub iter: String,
    pub end_source: String,
    pub has_cut: bool,
    pub has_invariant: bool,
}

fn collect_loops_in_stmts(
    stmts: &[RustStmt],
    cut_lines: &BTreeSet<usize>,
    has_fn_inv: bool,
    out: &mut Vec<LoopAnnotationInfo>,
) {
    for stmt in stmts {
        match stmt {
            RustStmt::ForRange {
                iter,
                iter_ty: _,
                end: _,
                end_source,
                invariants,
                body,
                span,
                end_line,
            } => {
                let has_cut = cut_lines
                    .iter()
                    .any(|&line| line >= span.line && line <= *end_line);
                let has_invariant = !invariants.is_empty() || has_fn_inv;
                out.push(LoopAnnotationInfo {
                    span: *span,
                    end_line: *end_line,
                    iter: iter.clone(),
                    end_source: end_source.clone(),
                    has_cut,
                    has_invariant,
                });
                collect_loops_in_stmts(body, cut_lines, has_fn_inv, out);
            }
            RustStmt::If {
                cond: _,
                then_body,
                else_body,
                span: _,
            } => {
                collect_loops_in_stmts(then_body, cut_lines, has_fn_inv, out);
                collect_loops_in_stmts(else_body, cut_lines, has_fn_inv, out);
            }
            RustStmt::Match {
                scrutinee: _,
                arms,
                span: _,
            } => {
                for arm in arms {
                    collect_loops_in_stmts(&arm.body, cut_lines, has_fn_inv, out);
                }
            }
            RustStmt::Let { .. }
            | RustStmt::LetUninit { .. }
            | RustStmt::Assign { .. }
            | RustStmt::FieldAssign { .. }
            | RustStmt::IndexAssign { .. }
            | RustStmt::HelperStmt { .. }
            | RustStmt::Break { .. }
            | RustStmt::BreakIf { .. }
            | RustStmt::Return { .. } => {}
        }
    }
}

/// Returns annotation status for every `for` loop in `func` so LSP `codeAction` can offer
/// concrete `// @cut` and `#[invariant(...)]` insertions.
pub fn audit_loop_annotations(func: &RustFn) -> Vec<LoopAnnotationInfo> {
    let cut_lines: BTreeSet<usize> = func
        .proof_hints
        .iter()
        .filter(|h| h.kind() == ProofHintKind::Cut)
        .map(|h| h.span().line)
        .collect();
    let has_fn_inv = !func.contracts.inv.is_empty();
    let mut out = Vec::new();
    collect_loops_in_stmts(&func.body, &cut_lines, has_fn_inv, &mut out);
    out
}

/// Concise contract summary rendered in LSP `hover` tooltips.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ContractSummary {
    pub pre_directives: Vec<String>,
    pub requires: Vec<String>,
    pub ensures: Vec<String>,
    pub invariants: Vec<String>,
    pub ct_policy: Option<String>,
    pub cut_hint_count: usize,
    pub model_hint_count: usize,
    pub struct_names: Vec<String>,
}

fn collect_loop_invariants_text(stmts: &[RustStmt], out: &mut Vec<String>) {
    for stmt in stmts {
        match stmt {
            RustStmt::ForRange {
                invariants, body, ..
            } => {
                for inv in invariants {
                    out.push(inv.expr.clone());
                }
                collect_loop_invariants_text(body, out);
            }
            RustStmt::If {
                then_body,
                else_body,
                ..
            } => {
                collect_loop_invariants_text(then_body, out);
                collect_loop_invariants_text(else_body, out);
            }
            RustStmt::Match { arms, .. } => {
                for arm in arms {
                    collect_loop_invariants_text(&arm.body, out);
                }
            }
            RustStmt::Let { .. }
            | RustStmt::LetUninit { .. }
            | RustStmt::Assign { .. }
            | RustStmt::FieldAssign { .. }
            | RustStmt::IndexAssign { .. }
            | RustStmt::HelperStmt { .. }
            | RustStmt::Break { .. }
            | RustStmt::BreakIf { .. }
            | RustStmt::Return { .. } => {}
        }
    }
}

pub fn summarize_contracts(func: &RustFn) -> ContractSummary {
    let mut invariants: Vec<String> = func
        .contracts
        .inv
        .iter()
        .map(|c| c.expr.clone())
        .collect();
    collect_loop_invariants_text(&func.body, &mut invariants);
    let ct_policy = func.contracts.ct.as_ref().map(|ct| {
        let mut parts = Vec::new();
        if !ct.public_params.is_empty() {
            parts.push(format!("public({})", ct.public_params.join(", ")));
        }
        if !ct.secret_params.is_empty() {
            parts.push(format!("secret({})", ct.secret_params.join(", ")));
        }
        parts.join(" ")
    });
    let cut_hint_count = func
        .proof_hints
        .iter()
        .filter(|h| h.kind() == ProofHintKind::Cut)
        .count();
    let model_hint_count = func
        .proof_hints
        .iter()
        .filter(|h| h.kind() == ProofHintKind::Model)
        .count();
    ContractSummary {
        pre_directives: func
            .contracts
            .pre
            .iter()
            .map(|p| p.raw_directive.clone())
            .collect(),
        requires: func
            .contracts
            .requires
            .iter()
            .map(|c| c.expr.clone())
            .collect(),
        ensures: func.contracts.post.iter().map(|c| c.expr.clone()).collect(),
        invariants,
        ct_policy,
        cut_hint_count,
        model_hint_count,
        struct_names: func.structs.iter().map(|s| s.name.clone()).collect(),
    }
}

impl ContractSummary {
    pub fn render_markdown(&self) -> String {
        let mut lines = Vec::new();
        if !self.struct_names.is_empty() {
            lines.push(format!("- **POD structs:** `{}`", self.struct_names.join("`, `")));
        }
        if !self.pre_directives.is_empty() {
            lines.push(format!(
                "- **@pre:** `{}`",
                self.pre_directives.join("`, `")
            ));
        }
        if !self.requires.is_empty() {
            lines.push(format!(
                "- **#[requires]:** `{}`",
                self.requires.join("`, `")
            ));
        }
        if !self.ensures.is_empty() {
            lines.push(format!(
                "- **#[ensures]:** `{}`",
                self.ensures.join("`, `")
            ));
        }
        if !self.invariants.is_empty() {
            lines.push(format!(
                "- **#[invariant]:** `{}`",
                self.invariants.join("`, `")
            ));
        }
        if let Some(ct) = &self.ct_policy {
            lines.push(format!("- **@ct:** `{ct}`"));
        }
        if self.cut_hint_count > 0 || self.model_hint_count > 0 {
            lines.push(format!(
                "- **Erased solver hints:** {} `@cut`, {} `@model` (100% stripped from `.nssa`)",
                self.cut_hint_count, self.model_hint_count
            ));
        }
        if lines.is_empty() {
            "- *No inline contracts declared.*".to_string()
        } else {
            lines.join("\n")
        }
    }
}
