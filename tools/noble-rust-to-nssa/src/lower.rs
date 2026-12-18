#![forbid(unsafe_code)]
//! Deterministic Rust-subset AST -> canonical Noble SSA (`.nssa`) emitter,
//! pre-checked for inline contracts & boundary counterexamples and immediately
//! verified through the TCB `noble-ssa-ast` parser (`ssa_blake3`).

use std::collections::{BTreeMap, BTreeSet};

use noble_ssa_ast::{parse_store_world_ssa, Blake3Hex};

use crate::ast::{
    AssignOp, BinOp, RustExpr, RustFn, RustStmt, RustType, SourceSpan, TranspileError,
    TranspileOutput, UnaryOp,
};
use crate::parser::parse_rust_subset;
use crate::precheck::precheck_rust_fn;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ExprType {
    Concrete(RustType),
    UntypedInt,
}

impl ExprType {
    const fn default_concrete(self) -> RustType {
        match self {
            Self::Concrete(t) => t,
            Self::UntypedInt => RustType::U64,
        }
    }
}

fn check_compatible_signedness(
    a: RustType,
    b: RustType,
    span: SourceSpan,
    context: &str,
) -> Result<(), TranspileError> {
    if a.is_buf() || b.is_buf() {
        return Err(TranspileError::with_span(
            "E_R2N_TYPE",
            span,
            format!("cannot apply scalar {context} to buffer slice type"),
        ));
    }
    if a.is_signed() != b.is_signed() && !matches!(a, RustType::Bool) && !matches!(b, RustType::Bool)
    {
        return Err(TranspileError::with_span(
            "E_R2N_MIXED_SIGNEDNESS",
            span,
            format!("mixed signed/unsigned {context} between `{a:?}` and `{b:?}` is forbidden"),
        )
        .with_hint("add an explicit cast (`as u64` / `as i64` or `(uint64_t)` / `(int64_t)`) so signedness is unambiguous"));
    }
    Ok(())
}

fn resolve_binary_scalar_type(
    lhs: ExprType,
    rhs: ExprType,
    span: SourceSpan,
    context: &str,
) -> Result<RustType, TranspileError> {
    match (lhs, rhs) {
        (ExprType::Concrete(a), ExprType::Concrete(b)) => {
            check_compatible_signedness(a, b, span, context)?;
            if a == b {
                Ok(a)
            } else if a == RustType::U64 || b == RustType::U64 {
                Ok(RustType::U64)
            } else if a == RustType::U32 || b == RustType::U32 {
                Ok(RustType::U32)
            } else {
                Ok(a)
            }
        }
        (ExprType::Concrete(a), ExprType::UntypedInt)
        | (ExprType::UntypedInt, ExprType::Concrete(a)) => {
            if a.is_buf() {
                return Err(TranspileError::with_span(
                    "E_R2N_TYPE",
                    span,
                    format!("cannot apply scalar {context} to buffer slice type"),
                ));
            }
            Ok(a)
        }
        (ExprType::UntypedInt, ExprType::UntypedInt) => Ok(RustType::U64),
    }
}

#[derive(Clone)]
struct VarInfo {
    ssa_name: String,
    ty: RustType,
    mutable: bool,
}

fn stmt_contains_return(stmt: &RustStmt) -> bool {
    match stmt {
        RustStmt::Return { .. } => true,
        RustStmt::If {
            then_body,
            else_body,
            ..
        } => then_body.iter().any(stmt_contains_return) || else_body.iter().any(stmt_contains_return),
        RustStmt::ForRange { body, .. } => body.iter().any(stmt_contains_return),
        RustStmt::Let { .. }
        | RustStmt::Assign { .. }
        | RustStmt::IndexAssign { .. }
        | RustStmt::HelperStmt { .. }
        | RustStmt::Break { .. }
        | RustStmt::BreakIf { .. } => false,
    }
}

fn body_needs_early_return_lowering(stmts: &[RustStmt]) -> bool {
    for (idx, stmt) in stmts.iter().enumerate() {
        let is_last = idx + 1 == stmts.len();
        match stmt {
            RustStmt::Return { .. } if !is_last => return true,
            RustStmt::Return { .. } => {}
            other if stmt_contains_return(other) => return true,
            _ => {}
        }
    }
    false
}

struct Lowerer {
    lines: Vec<String>,
    vars: BTreeMap<String, VarInfo>,
    used_ssa_names: BTreeSet<String>,
    next_tmp: usize,
    indent: usize,
    loop_depth: usize,
    early_ret_mode: bool,
    ret_flag_ssa: String,
    ret_val_ssa: String,
    ret_zero_ssa: String,
}

impl Lowerer {
    fn new() -> Self {
        Self {
            lines: Vec::new(),
            vars: BTreeMap::new(),
            used_ssa_names: BTreeSet::new(),
            next_tmp: 0,
            indent: 0,
            loop_depth: 0,
            early_ret_mode: false,
            ret_flag_ssa: String::new(),
            ret_val_ssa: String::new(),
            ret_zero_ssa: String::new(),
        }
    }

    fn alloc_var_ssa(&mut self, name: &str) -> String {
        let base = format!("%{name}");
        if self.used_ssa_names.insert(base.clone()) {
            return base;
        }
        let mut idx: usize = 1;
        loop {
            let cand = format!("%{name}_s{idx}");
            if self.used_ssa_names.insert(cand.clone()) {
                return cand;
            }
            idx = idx.saturating_add(1);
        }
    }

    fn emit(&mut self, line: impl AsRef<str>) {
        let pad = "  ".repeat(self.indent);
        self.lines.push(format!("{pad}{}", line.as_ref()));
    }

    fn fresh_tmp(&mut self) -> String {
        let id = self.next_tmp;
        self.next_tmp = self.next_tmp.saturating_add(1);
        format!("%t{id}")
    }

    fn emit_const(&mut self, val: u64) -> String {
        let t = self.fresh_tmp();
        self.emit(format!("{t} = const {val}"));
        t
    }

    fn emit_mask_for_type(&mut self, val_ssa: String, ty: RustType) -> String {
        if let Some(mask) = ty.width_mask() {
            let m = self.emit_const(mask);
            let dst = self.fresh_tmp();
            self.emit(format!("{dst} = i64.and {val_ssa}, {m}"));
            dst
        } else {
            val_ssa
        }
    }

    fn emit_rotate(&mut self, l_ssa: &str, r_ssa: &str, bits: u32, is_left: bool) -> String {
        let dst = self.fresh_tmp();
        if bits == 64 {
            let mask63 = self.emit_const(63);
            let sh = self.fresh_tmp();
            self.emit(format!("{sh} = i64.and {r_ssa}, {mask63}"));
            let c64 = self.emit_const(64);
            let inv_raw = self.fresh_tmp();
            self.emit(format!("{inv_raw} = i64.sub {c64}, {sh}"));
            let inv = self.fresh_tmp();
            self.emit(format!("{inv} = i64.and {inv_raw}, {mask63}"));
            let p1 = self.fresh_tmp();
            let p2 = self.fresh_tmp();
            if is_left {
                self.emit(format!("{p1} = i64.shl {l_ssa}, {sh}"));
                self.emit(format!("{p2} = i64.shr {l_ssa}, {inv}"));
            } else {
                self.emit(format!("{p1} = i64.shr {l_ssa}, {sh}"));
                self.emit(format!("{p2} = i64.shl {l_ssa}, {inv}"));
            }
            self.emit(format!("{dst} = i64.or {p1}, {p2}"));
            return dst;
        }
        let val_mask = if bits == 8 { 0xffu64 } else { 0xffff_ffffu64 };
        let sh_mask = u64::from(bits - 1);
        let vm = self.emit_const(val_mask);
        let val_n = self.fresh_tmp();
        self.emit(format!("{val_n} = i64.and {l_ssa}, {vm}"));
        let sm = self.emit_const(sh_mask);
        let sh = self.fresh_tmp();
        self.emit(format!("{sh} = i64.and {r_ssa}, {sm}"));
        let cb = self.emit_const(u64::from(bits));
        let inv_raw = self.fresh_tmp();
        self.emit(format!("{inv_raw} = i64.sub {cb}, {sh}"));
        let inv = self.fresh_tmp();
        self.emit(format!("{inv} = i64.and {inv_raw}, {sm}"));
        let p1 = self.fresh_tmp();
        let p2 = self.fresh_tmp();
        if is_left {
            self.emit(format!("{p1} = i64.shl {val_n}, {sh}"));
            self.emit(format!("{p2} = i64.shr {val_n}, {inv}"));
        } else {
            self.emit(format!("{p1} = i64.shr {val_n}, {sh}"));
            self.emit(format!("{p2} = i64.shl {val_n}, {inv}"));
        }
        let joined = self.fresh_tmp();
        self.emit(format!("{joined} = i64.or {p1}, {p2}"));
        self.emit(format!("{dst} = i64.and {joined}, {vm}"));
        dst
    }

    fn lookup_var(&self, name: &str, span: SourceSpan) -> Result<&VarInfo, TranspileError> {
        self.vars.get(name).ok_or_else(|| {
            TranspileError::with_span(
                "E_R2N_UNDEF_VAR",
                span,
                format!("undefined variable `{name}`"),
            )
        })
    }

    fn lower_expr(&mut self, expr: &RustExpr) -> Result<(String, ExprType), TranspileError> {
        match expr {
            RustExpr::IntLit {
                val,
                signed: _,
                ty,
                span: _,
            } => {
                let t = self.emit_const(*val);
                let ety = match ty {
                    Some(concrete) => ExprType::Concrete(*concrete),
                    None => ExprType::UntypedInt,
                };
                Ok((t, ety))
            }
            RustExpr::BoolLit { val, span: _ } => {
                let t = self.emit_const(if *val { 1 } else { 0 });
                Ok((t, ExprType::Concrete(RustType::Bool)))
            }
            RustExpr::Var { name, span } => {
                let info = self.lookup_var(name, *span)?;
                Ok((info.ssa_name.clone(), ExprType::Concrete(info.ty)))
            }
            RustExpr::Unary { op, expr, span } => {
                let (v, ety) = self.lower_expr(expr)?;
                match op {
                    UnaryOp::Neg => {
                        if let ExprType::Concrete(ct) = ety {
                            if ct.is_unsigned_int() || ct.is_buf() || ct == RustType::Bool {
                                return Err(TranspileError::with_span(
                                    "E_R2N_TYPE",
                                    *span,
                                    format!("unary negation `-` is forbidden on non-signed type `{ct:?}`"),
                                ));
                            }
                        }
                        let z = self.emit_const(0);
                        let dst = self.fresh_tmp();
                        self.emit(format!("{dst} = i64.sub {z}, {v}"));
                        Ok((dst, ExprType::Concrete(RustType::I64)))
                    }
                    UnaryOp::Not => {
                        let z = self.emit_const(0);
                        let dst = self.fresh_tmp();
                        self.emit(format!("{dst} = i64.eq {v}, {z}"));
                        Ok((dst, ExprType::Concrete(RustType::Bool)))
                    }
                    UnaryOp::RustNot => match ety {
                        ExprType::Concrete(RustType::Bool) => {
                            let z = self.emit_const(0);
                            let dst = self.fresh_tmp();
                            self.emit(format!("{dst} = i64.eq {v}, {z}"));
                            Ok((dst, ExprType::Concrete(RustType::Bool)))
                        }
                        ExprType::Concrete(RustType::U8)
                        | ExprType::Concrete(RustType::U32)
                        | ExprType::Concrete(RustType::U64)
                        | ExprType::Concrete(RustType::I64)
                        | ExprType::UntypedInt => {
                            let out_ty = match ety {
                                ExprType::Concrete(t) => t,
                                ExprType::UntypedInt => RustType::U64,
                            };
                            let masked_v = self.emit_mask_for_type(v, out_ty);
                            let mask_bits = out_ty.width_mask().unwrap_or(u64::MAX);
                            let all_ones = self.emit_const(mask_bits);
                            let dst = self.fresh_tmp();
                            self.emit(format!("{dst} = i64.xor {masked_v}, {all_ones}"));
                            Ok((dst, ExprType::Concrete(out_ty)))
                        }
                        ExprType::Concrete(other) => Err(TranspileError::with_span(
                            "E_R2N_TYPE",
                            *span,
                            format!("unary `!` is unsupported on `{other:?}`"),
                        )),
                    },
                    UnaryOp::BitNot => {
                        let out_ty = match ety {
                            ExprType::Concrete(RustType::U8) => RustType::U8,
                            ExprType::Concrete(RustType::U32) => RustType::U32,
                            ExprType::Concrete(RustType::U64) | ExprType::UntypedInt => {
                                RustType::U64
                            }
                            ExprType::Concrete(RustType::I64) => RustType::I64,
                            ExprType::Concrete(other) => {
                                return Err(TranspileError::with_span(
                                    "E_R2N_TYPE",
                                    *span,
                                    format!("bitwise NOT `~` is unsupported on `{other:?}`"),
                                ));
                            }
                        };
                        let masked_v = self.emit_mask_for_type(v, out_ty);
                        let mask_bits = out_ty.width_mask().unwrap_or(u64::MAX);
                        let all_ones = self.emit_const(mask_bits);
                        let dst = self.fresh_tmp();
                        self.emit(format!("{dst} = i64.xor {masked_v}, {all_ones}"));
                        Ok((dst, ExprType::Concrete(out_ty)))
                    }
                }
            }
            RustExpr::Cast { expr, ty, span } => {
                let (v, _) = self.lower_expr(expr)?;
                match ty {
                    RustType::U8 => {
                        let dst = self.emit_mask_for_type(v, RustType::U8);
                        Ok((dst, ExprType::Concrete(RustType::U8)))
                    }
                    RustType::U32 => {
                        let dst = self.emit_mask_for_type(v, RustType::U32);
                        Ok((dst, ExprType::Concrete(RustType::U32)))
                    }
                    RustType::U64 => Ok((v, ExprType::Concrete(RustType::U64))),
                    RustType::I64 => Ok((v, ExprType::Concrete(RustType::I64))),
                    RustType::Bool => {
                        let z = self.emit_const(0);
                        let dst = self.fresh_tmp();
                        self.emit(format!("{dst} = i64.ne {v}, {z}"));
                        Ok((dst, ExprType::Concrete(RustType::Bool)))
                    }
                    RustType::SliceU8 | RustType::MutSliceU8 => Err(TranspileError::with_span(
                        "E_R2N_UNSUPPORTED",
                        *span,
                        "cannot cast scalar to slice type",
                    )),
                }
            }
            RustExpr::Index { buf, idx, span } => {
                let buf_info = self.lookup_var(buf, *span)?;
                if !buf_info.ty.is_buf() {
                    return Err(TranspileError::with_span(
                        "E_R2N_TYPE",
                        *span,
                        format!("cannot index non-slice variable `{buf}`"),
                    ));
                }
                let buf_ssa = buf_info.ssa_name.clone();
                let (idx_ssa, _) = self.lower_expr(idx)?;
                let dst = self.fresh_tmp();
                self.emit(format!("{dst} = buf.load.u8 {buf_ssa}, {idx_ssa}"));
                Ok((dst, ExprType::Concrete(RustType::U8)))
            }
            RustExpr::HelperCall { name, args, span } => {
                let (load_op, out_ty) = match name.as_str() {
                    "read_u8" => ("buf.load.u8", RustType::U8),
                    "read_u16_le" => ("buf.load.u16", RustType::U64),
                    "read_u16_be" => ("buf.load_be.u16", RustType::U64),
                    "read_u32_le" => ("buf.load.u32", RustType::U32),
                    "read_u32_be" => ("buf.load_be.u32", RustType::U32),
                    "read_u64_le" => ("buf.load.u64", RustType::U64),
                    "read_u64_be" => ("buf.load_be.u64", RustType::U64),
                    other => {
                        return Err(TranspileError::with_span(
                            "E_R2N_UNSUPPORTED",
                            *span,
                            format!("unsupported expression helper `{other}`"),
                        ));
                    }
                };
                if args.len() != 2 {
                    return Err(TranspileError::with_span(
                        "E_R2N_PARSE",
                        *span,
                        format!(
                            "helper `{name}` expects 2 arguments (buf, offset), got {}",
                            args.len()
                        ),
                    ));
                }
                let buf_ssa = match &args[0] {
                    RustExpr::Var {
                        name: bname,
                        span: bspan,
                    } => {
                        let binfo = self.lookup_var(bname, *bspan)?;
                        if !binfo.ty.is_buf() {
                            return Err(TranspileError::with_span(
                                "E_R2N_TYPE",
                                *bspan,
                                format!("helper `{name}` arg 0 `{bname}` must be a slice"),
                            ));
                        }
                        binfo.ssa_name.clone()
                    }
                    _ => {
                        return Err(TranspileError::with_span(
                            "E_R2N_TYPE",
                            *span,
                            format!("helper `{name}` arg 0 must be a buffer parameter"),
                        ));
                    }
                };
                let (off_ssa, _) = self.lower_expr(&args[1])?;
                let dst = self.fresh_tmp();
                self.emit(format!("{dst} = {load_op} {buf_ssa}, {off_ssa}"));
                Ok((dst, ExprType::Concrete(out_ty)))
            }
            RustExpr::Binary { op, lhs, rhs, span } => {
                // True short-circuit control flow for `&&` and `||`: NEVER evaluate RHS
                // when LHS already determines the result (e.g. `i < len && buf[i] == 0`).
                if matches!(op, BinOp::LogAnd) {
                    let (l_ssa, _) = self.lower_expr(lhs)?;
                    let z = self.emit_const(0);
                    let lb = self.fresh_tmp();
                    self.emit(format!("{lb} = i64.ne {l_ssa}, {z}"));
                    let dst = self.fresh_tmp();
                    self.emit(format!("let mut {dst} = copy {z}"));
                    self.emit(format!("if {lb} {{"));
                    self.indent = self.indent.saturating_add(1);
                    let (r_ssa, _) = self.lower_expr(rhs)?;
                    let rz = self.emit_const(0);
                    let rb = self.fresh_tmp();
                    self.emit(format!("{rb} = i64.ne {r_ssa}, {rz}"));
                    self.emit(format!("{dst} = copy {rb}"));
                    self.indent = self.indent.saturating_sub(1);
                    self.emit("}");
                    return Ok((dst, ExprType::Concrete(RustType::Bool)));
                }
                if matches!(op, BinOp::LogOr) {
                    let (l_ssa, _) = self.lower_expr(lhs)?;
                    let z = self.emit_const(0);
                    let one = self.emit_const(1);
                    let l_false = self.fresh_tmp();
                    self.emit(format!("{l_false} = i64.eq {l_ssa}, {z}"));
                    let dst = self.fresh_tmp();
                    self.emit(format!("let mut {dst} = copy {one}"));
                    self.emit(format!("if {l_false} {{"));
                    self.indent = self.indent.saturating_add(1);
                    let (r_ssa, _) = self.lower_expr(rhs)?;
                    let rz = self.emit_const(0);
                    let rb = self.fresh_tmp();
                    self.emit(format!("{rb} = i64.ne {r_ssa}, {rz}"));
                    self.emit(format!("{dst} = copy {rb}"));
                    self.indent = self.indent.saturating_sub(1);
                    self.emit("}");
                    return Ok((dst, ExprType::Concrete(RustType::Bool)));
                }

                let (l_ssa, l_ety) = self.lower_expr(lhs)?;
                let (r_ssa, r_ety) = self.lower_expr(rhs)?;

                // Rotations: explicit 32/64-bit helpers OR type-directed `.rotate_left`/`.rotate_right`
                match op {
                    BinOp::Rotl32 | BinOp::Rotr32 => {
                        if matches!(r_ety, ExprType::Concrete(RustType::I64)) {
                            return Err(TranspileError::with_span(
                                "E_R2N_MIXED_SIGNEDNESS",
                                *span,
                                "rotate count cannot be signed `i64`",
                            ));
                        }
                        let dst = self.emit_rotate(&l_ssa, &r_ssa, 32, matches!(op, BinOp::Rotl32));
                        return Ok((dst, ExprType::Concrete(RustType::U32)));
                    }
                    BinOp::Rotl64 | BinOp::Rotr64 => {
                        if matches!(r_ety, ExprType::Concrete(RustType::I64)) {
                            return Err(TranspileError::with_span(
                                "E_R2N_MIXED_SIGNEDNESS",
                                *span,
                                "rotate count cannot be signed `i64`",
                            ));
                        }
                        let dst = self.emit_rotate(&l_ssa, &r_ssa, 64, matches!(op, BinOp::Rotl64));
                        return Ok((dst, ExprType::Concrete(RustType::U64)));
                    }
                    BinOp::RotateLeft | BinOp::RotateRight => {
                        if matches!(r_ety, ExprType::Concrete(RustType::I64)) {
                            return Err(TranspileError::with_span(
                                "E_R2N_MIXED_SIGNEDNESS",
                                *span,
                                "rotate count cannot be signed `i64`",
                            ));
                        }
                        let is_left = matches!(op, BinOp::RotateLeft);
                        let l_ty = l_ety.default_concrete();
                        let bits = l_ty.bit_width().ok_or_else(|| {
                            TranspileError::with_span(
                                "E_R2N_TYPE",
                                *span,
                                format!("`.rotate_*` is unsupported on `{l_ty:?}`"),
                            )
                        })?;
                        let dst = self.emit_rotate(&l_ssa, &r_ssa, bits, is_left);
                        return Ok((dst, ExprType::Concrete(l_ty)));
                    }
                    BinOp::Shl => {
                        if matches!(r_ety, ExprType::Concrete(RustType::I64)) {
                            return Err(TranspileError::with_span(
                                "E_R2N_MIXED_SIGNEDNESS",
                                *span,
                                "shift-left count cannot be signed `i64`; cast to unsigned",
                            ));
                        }
                        let l_ty = l_ety.default_concrete();
                        let bits = l_ty.bit_width().ok_or_else(|| {
                            TranspileError::with_span(
                                "E_R2N_TYPE",
                                *span,
                                format!("`<<` is unsupported on `{l_ty:?}`"),
                            )
                        })?;
                        let eff_r = if bits < 64 {
                            let sm = self.emit_const(u64::from(bits - 1));
                            let t = self.fresh_tmp();
                            self.emit(format!("{t} = i64.and {r_ssa}, {sm}"));
                            t
                        } else {
                            r_ssa
                        };
                        let raw = self.fresh_tmp();
                        self.emit(format!("{raw} = i64.shl {l_ssa}, {eff_r}"));
                        let masked = self.emit_mask_for_type(raw, l_ty);
                        return Ok((masked, ExprType::Concrete(l_ty)));
                    }
                    BinOp::Shr => {
                        if matches!(r_ety, ExprType::Concrete(RustType::I64)) {
                            return Err(TranspileError::with_span(
                                "E_R2N_MIXED_SIGNEDNESS",
                                *span,
                                "shift-right count cannot be signed `i64`; cast to unsigned",
                            ));
                        }
                        let l_ty = l_ety.default_concrete();
                        if l_ty.is_signed() {
                            return Err(TranspileError::with_span(
                                "E_R2N_SIGNED_SHR_UNSUPPORTED",
                                *span,
                                "signed arithmetic right shift (`i64 >> k`) is rejected fail-closed because Noble SSA `i64.shr` is unsigned logical shift",
                            )
                            .with_hint(
                                "cast explicitly to `u64` (`(x as u64) >> k`) if unsigned logical shift is intended",
                            ));
                        }
                        let bits = l_ty.bit_width().ok_or_else(|| {
                            TranspileError::with_span(
                                "E_R2N_TYPE",
                                *span,
                                format!("`>>` is unsupported on `{l_ty:?}`"),
                            )
                        })?;
                        let eff_l = self.emit_mask_for_type(l_ssa, l_ty);
                        let eff_r = if bits < 64 {
                            let sm = self.emit_const(u64::from(bits - 1));
                            let t = self.fresh_tmp();
                            self.emit(format!("{t} = i64.and {r_ssa}, {sm}"));
                            t
                        } else {
                            r_ssa
                        };
                        let dst = self.fresh_tmp();
                        self.emit(format!("{dst} = i64.shr {eff_l}, {eff_r}"));
                        return Ok((dst, ExprType::Concrete(l_ty)));
                    }
                    _ => {}
                }

                let common_ty = resolve_binary_scalar_type(l_ety, r_ety, *span, "binary operation")?;
                let signed = common_ty.is_signed();
                let dst = self.fresh_tmp();
                let (op_str, out_ty, needs_narrow_mask) = match op {
                    BinOp::Add | BinOp::WrappingAdd => ("i64.add", common_ty, true),
                    BinOp::Sub | BinOp::WrappingSub => ("i64.sub", common_ty, true),
                    BinOp::Mul | BinOp::WrappingMul => ("i64.mul", common_ty, true),
                    BinOp::BitAnd => ("i64.and", common_ty, true),
                    BinOp::BitOr => ("i64.or", common_ty, true),
                    BinOp::BitXor => ("i64.xor", common_ty, true),
                    BinOp::Eq => ("i64.eq", RustType::Bool, false),
                    BinOp::Ne => ("i64.ne", RustType::Bool, false),
                    BinOp::Lt => (if signed { "i64.slt" } else { "i64.ult" }, RustType::Bool, false),
                    BinOp::Le => (if signed { "i64.sle" } else { "i64.ule" }, RustType::Bool, false),
                    BinOp::Gt => (if signed { "i64.sgt" } else { "i64.ugt" }, RustType::Bool, false),
                    BinOp::Ge => (if signed { "i64.sge" } else { "i64.uge" }, RustType::Bool, false),
                    BinOp::Shl
                    | BinOp::Shr
                    | BinOp::Rotl32
                    | BinOp::Rotr32
                    | BinOp::Rotl64
                    | BinOp::Rotr64
                    | BinOp::RotateLeft
                    | BinOp::RotateRight
                    | BinOp::LogAnd
                    | BinOp::LogOr => unreachable!("handled above"),
                };
                self.emit(format!("{dst} = {op_str} {l_ssa}, {r_ssa}"));
                let final_ssa = if needs_narrow_mask {
                    self.emit_mask_for_type(dst, out_ty)
                } else {
                    dst
                };
                Ok((final_ssa, ExprType::Concrete(out_ty)))
            }
            RustExpr::IfExpr {
                cond,
                then_expr,
                else_expr,
                span,
            } => {
                let (cond_ssa, _) = self.lower_expr(cond)?;
                let zero = self.emit_const(0);
                let dst = self.fresh_tmp();
                self.emit(format!("let mut {dst} = copy {zero}"));
                self.emit(format!("if {cond_ssa} {{"));
                self.indent = self.indent.saturating_add(1);
                let (t_ssa, t_ty) = self.lower_expr(then_expr)?;
                self.emit(format!("{dst} = copy {t_ssa}"));
                self.indent = self.indent.saturating_sub(1);
                self.emit("} else {");
                self.indent = self.indent.saturating_add(1);
                let (e_ssa, e_ty) = self.lower_expr(else_expr)?;
                self.emit(format!("{dst} = copy {e_ssa}"));
                self.indent = self.indent.saturating_sub(1);
                self.emit("}");
                let unified = resolve_binary_scalar_type(t_ty, e_ty, *span, "if-expression branches")?;
                Ok((dst, ExprType::Concrete(unified)))
            }
        }
    }

    fn lower_stmts(
        &mut self,
        stmts: &[RustStmt],
        is_top_level: bool,
    ) -> Result<Option<String>, TranspileError> {
        let mut ret_ssa: Option<String> = None;
        for (stmt_idx, stmt) in stmts.iter().enumerate() {
            if ret_ssa.is_some() {
                return Err(TranspileError::with_span(
                    "E_R2N_UNREACHABLE_AFTER_RET",
                    stmt.span(),
                    "unreachable statement after top-level `return`",
                ));
            }
            let stmt_has_ret = self.early_ret_mode && stmt_contains_return(stmt);
            match stmt {
                RustStmt::Let {
                    name,
                    mutable,
                    ty,
                    init,
                    span,
                } => {
                    let (raw_ssa, inferred_ety) = self.lower_expr(init)?;
                    let final_ty = match (*ty, inferred_ety) {
                        (Some(declared), ExprType::Concrete(inferred)) => {
                            check_compatible_signedness(declared, inferred, *span, "variable initialization")?;
                            declared
                        }
                        (Some(declared), ExprType::UntypedInt) => declared,
                        (None, inferred) => inferred.default_concrete(),
                    };
                    let val_ssa = self.emit_mask_for_type(raw_ssa, final_ty);
                    let ssa_name = self.alloc_var_ssa(name);
                    if *mutable {
                        self.emit(format!("let mut {ssa_name} = copy {val_ssa}"));
                    } else {
                        self.emit(format!("{ssa_name} = copy {val_ssa}"));
                    }
                    self.vars.insert(
                        name.clone(),
                        VarInfo {
                            ssa_name,
                            ty: final_ty,
                            mutable: *mutable,
                        },
                    );
                }
                RustStmt::Assign {
                    name,
                    op,
                    value,
                    span,
                } => {
                    let info = self.lookup_var(name, *span)?;
                    if !info.mutable {
                        return Err(TranspileError::with_span(
                            "E_R2N_IMMUTABLE",
                            *span,
                            format!("cannot assign to immutable variable `{name}`"),
                        ));
                    }
                    let target_ssa = info.ssa_name.clone();
                    let target_ty = info.ty;
                    let (val_ssa, val_ety) = self.lower_expr(value)?;
                    if let ExprType::Concrete(vt) = val_ety {
                        check_compatible_signedness(target_ty, vt, *span, "assignment")?;
                    }
                    match op {
                        AssignOp::Assign => {
                            let masked = self.emit_mask_for_type(val_ssa, target_ty);
                            self.emit(format!("{target_ssa} = copy {masked}"));
                        }
                        AssignOp::AddAssign => {
                            let tmp = self.fresh_tmp();
                            self.emit(format!("{tmp} = i64.add {target_ssa}, {val_ssa}"));
                            let masked = self.emit_mask_for_type(tmp, target_ty);
                            self.emit(format!("{target_ssa} = copy {masked}"));
                        }
                        AssignOp::SubAssign => {
                            let tmp = self.fresh_tmp();
                            self.emit(format!("{tmp} = i64.sub {target_ssa}, {val_ssa}"));
                            let masked = self.emit_mask_for_type(tmp, target_ty);
                            self.emit(format!("{target_ssa} = copy {masked}"));
                        }
                        AssignOp::BitOrAssign => {
                            let tmp = self.fresh_tmp();
                            self.emit(format!("{tmp} = i64.or {target_ssa}, {val_ssa}"));
                            let masked = self.emit_mask_for_type(tmp, target_ty);
                            self.emit(format!("{target_ssa} = copy {masked}"));
                        }
                        AssignOp::BitAndAssign => {
                            let tmp = self.fresh_tmp();
                            self.emit(format!("{tmp} = i64.and {target_ssa}, {val_ssa}"));
                            let masked = self.emit_mask_for_type(tmp, target_ty);
                            self.emit(format!("{target_ssa} = copy {masked}"));
                        }
                        AssignOp::BitXorAssign => {
                            let tmp = self.fresh_tmp();
                            self.emit(format!("{tmp} = i64.xor {target_ssa}, {val_ssa}"));
                            let masked = self.emit_mask_for_type(tmp, target_ty);
                            self.emit(format!("{target_ssa} = copy {masked}"));
                        }
                    }
                }
                RustStmt::IndexAssign {
                    buf,
                    idx,
                    value,
                    span,
                } => {
                    let binfo = self.lookup_var(buf, *span)?;
                    if binfo.ty != RustType::MutSliceU8 {
                        return Err(TranspileError::with_span(
                            "E_R2N_IMMUTABLE_BUF",
                            *span,
                            format!("cannot write to read-only buffer `{buf}`"),
                        ));
                    }
                    let buf_ssa = binfo.ssa_name.clone();
                    let (idx_ssa, _) = self.lower_expr(idx)?;
                    let (val_ssa, _) = self.lower_expr(value)?;
                    self.emit(format!("buf.store.u8 {buf_ssa}, {idx_ssa}, {val_ssa}"));
                }
                RustStmt::HelperStmt { name, args, span } => {
                    let store_op = match name.as_str() {
                        "write_u8" => "buf.store.u8",
                        "write_u16_le" => "buf.store.u16",
                        "write_u16_be" => "buf.store_be.u16",
                        "write_u32_le" => "buf.store.u32",
                        "write_u32_be" => "buf.store_be.u32",
                        "write_u64_le" => "buf.store.u64",
                        "write_u64_be" => "buf.store_be.u64",
                        other => {
                            return Err(TranspileError::with_span(
                                "E_R2N_UNSUPPORTED",
                                *span,
                                format!("unsupported statement helper `{other}`"),
                            ));
                        }
                    };
                    if args.len() != 3 {
                        return Err(TranspileError::with_span(
                            "E_R2N_PARSE",
                            *span,
                            format!(
                                "helper `{name}` expects 3 arguments (buf, offset, val), got {}",
                                args.len()
                            ),
                        ));
                    }
                    let buf_ssa = match &args[0] {
                        RustExpr::Var {
                            name: bname,
                            span: bspan,
                        } => {
                            let binfo = self.lookup_var(bname, *bspan)?;
                            if binfo.ty != RustType::MutSliceU8 {
                                return Err(TranspileError::with_span(
                                    "E_R2N_IMMUTABLE_BUF",
                                    *bspan,
                                    format!("helper `{name}` target `{bname}` must be `&mut [u8]`"),
                                ));
                            }
                            binfo.ssa_name.clone()
                        }
                        _ => {
                            return Err(TranspileError::with_span(
                                "E_R2N_TYPE",
                                *span,
                                format!("helper `{name}` arg 0 must be a mutable buffer parameter"),
                            ));
                        }
                    };
                    let (off_ssa, _) = self.lower_expr(&args[1])?;
                    let (val_ssa, _) = self.lower_expr(&args[2])?;
                    self.emit(format!("{store_op} {buf_ssa}, {off_ssa}, {val_ssa}"));
                }
                RustStmt::If {
                    cond,
                    then_body,
                    else_body,
                    span: _,
                } => {
                    let (cond_ssa, _) = self.lower_expr(cond)?;
                    self.emit(format!("if {cond_ssa} {{"));
                    self.indent = self.indent.saturating_add(1);
                    let saved_vars = self.vars.clone();
                    let _ = self.lower_stmts(then_body, false)?;
                    self.vars = saved_vars.clone();
                    self.indent = self.indent.saturating_sub(1);
                    if else_body.is_empty() {
                        self.emit("}");
                    } else {
                        self.emit("} else {");
                        self.indent = self.indent.saturating_add(1);
                        let _ = self.lower_stmts(else_body, false)?;
                        self.vars = saved_vars;
                        self.indent = self.indent.saturating_sub(1);
                        self.emit("}");
                    }
                }
                RustStmt::ForRange {
                    iter,
                    iter_ty,
                    end,
                    body,
                    span,
                } => {
                    let (end_ssa, end_ety) = self.lower_expr(end)?;
                    let resolved_iter_ty = match (*iter_ty, end_ety) {
                        (Some(it), ExprType::Concrete(et)) => {
                            check_compatible_signedness(it, et, *span, "for-loop bound")?;
                            it
                        }
                        (Some(it), ExprType::UntypedInt) => it,
                        (None, ExprType::Concrete(et)) => et,
                        (None, ExprType::UntypedInt) => RustType::U64,
                    };
                    let iter_ssa = self.alloc_var_ssa(iter);
                    let is_signed_bound = resolved_iter_ty.is_signed();
                    if is_signed_bound {
                        // Guard signed loops (`for (int64_t i = 0; i < n; i++)`) with `n > 0`
                        // so negative `n` executes 0 iterations instead of wrapping to unsigned u64!
                        let zero = self.emit_const(0);
                        let pos = self.fresh_tmp();
                        self.emit(format!("{pos} = i64.sgt {end_ssa}, {zero}"));
                        self.emit(format!("if {pos} {{"));
                        self.indent = self.indent.saturating_add(1);
                    }
                    self.emit(format!("for {iter_ssa} in 0..{end_ssa} {{"));
                    self.indent = self.indent.saturating_add(1);
                    self.loop_depth = self.loop_depth.saturating_add(1);
                    let saved_vars = self.vars.clone();
                    self.vars.insert(
                        iter.clone(),
                        VarInfo {
                            ssa_name: iter_ssa,
                            ty: resolved_iter_ty,
                            mutable: false,
                        },
                    );
                    let _ = self.lower_stmts(body, false)?;
                    self.vars = saved_vars;
                    self.loop_depth = self.loop_depth.saturating_sub(1);
                    self.indent = self.indent.saturating_sub(1);
                    self.emit("}");
                    if is_signed_bound {
                        self.indent = self.indent.saturating_sub(1);
                        self.emit("}");
                    }
                }
                RustStmt::Break { span } => {
                    if self.loop_depth == 0 {
                        return Err(TranspileError::with_span(
                            "E_R2N_BREAK_OUTSIDE_LOOP",
                            *span,
                            "`break` is only permitted inside a `for` loop",
                        ));
                    }
                    let one = self.emit_const(1);
                    self.emit(format!("break_if {one}"));
                }
                RustStmt::BreakIf { cond, span } => {
                    if self.loop_depth == 0 {
                        return Err(TranspileError::with_span(
                            "E_R2N_BREAK_OUTSIDE_LOOP",
                            *span,
                            "`break` is only permitted inside a `for` loop",
                        ));
                    }
                    let (cond_ssa, _) = self.lower_expr(cond)?;
                    self.emit(format!("break_if {cond_ssa}"));
                }
                RustStmt::Return { value, span } => {
                    if self.early_ret_mode {
                        let (val_ssa, _) = self.lower_expr(value)?;
                        let rv = self.ret_val_ssa.clone();
                        let rf = self.ret_flag_ssa.clone();
                        self.emit(format!("{rv} = copy {val_ssa}"));
                        let one = self.emit_const(1);
                        self.emit(format!("{rf} = copy {one}"));
                        if self.loop_depth > 0 {
                            self.emit(format!("break_if {one}"));
                        }
                        if is_top_level && stmt_idx + 1 < stmts.len() {
                            return Err(TranspileError::with_span(
                                "E_R2N_UNREACHABLE_AFTER_RET",
                                stmts[stmt_idx + 1].span(),
                                "unreachable statement after top-level `return`",
                            ));
                        }
                        break;
                    }
                    if !is_top_level {
                        return Err(TranspileError::with_span(
                            "E_R2N_NON_TOPLEVEL_RETURN",
                            *span,
                            "`return` is only permitted as the terminal top-level statement; assign a `let mut rc` variable inside branches/loops",
                        ));
                    }
                    let (val_ssa, _) = self.lower_expr(value)?;
                    ret_ssa = Some(val_ssa);
                }
            }
            if stmt_has_ret && !matches!(stmt, RustStmt::Return { .. }) {
                if self.loop_depth > 0 {
                    let rf = self.ret_flag_ssa.clone();
                    self.emit(format!("break_if {rf}"));
                }
                let remaining = &stmts[stmt_idx + 1..];
                if !remaining.is_empty() {
                    let not_ret = self.fresh_tmp();
                    let rf = self.ret_flag_ssa.clone();
                    let rz = self.ret_zero_ssa.clone();
                    self.emit(format!("{not_ret} = i64.eq {rf}, {rz}"));
                    self.emit(format!("if {not_ret} {{"));
                    self.indent = self.indent.saturating_add(1);
                    let saved_vars = self.vars.clone();
                    let _ = self.lower_stmts(remaining, false)?;
                    self.vars = saved_vars;
                    self.indent = self.indent.saturating_sub(1);
                    self.emit("}");
                    break;
                }
            }
        }
        Ok(ret_ssa)
    }

    fn lower_fn(mut self, func: &RustFn) -> Result<String, TranspileError> {
        self.lines.push(format!(
            "// Generated deterministically by tools/noble-rust-to-nssa from `{}` (UNTRUSTED transpiler; TCB verifies ONLY this .nssa + frozen spec_id).",
            func.name
        ));
        for req in &func.contracts.requires {
            self.lines.push(format!("// @requires {}", req.expr));
        }
        for post in &func.contracts.post {
            self.lines.push(format!("// @contract.post {}", post.expr));
            self.lines.push(format!("// @ensures {}", post.expr));
        }
        for inv in &func.contracts.inv {
            self.lines.push(format!("// @contract.inv {}", inv.expr));
            self.lines.push(format!("// @invariant {}", inv.expr));
        }
        if let Some(ct) = &func.contracts.ct {
            let mut parts = Vec::new();
            if !ct.public_params.is_empty() {
                parts.push(format!("public({})", ct.public_params.join(", ")));
            }
            if !ct.secret_params.is_empty() {
                parts.push(format!("secret({})", ct.secret_params.join(", ")));
            }
            self.lines
                .push(format!("// @contract.ct {}", parts.join(" ")));
        }
        for pre in &func.contracts.pre {
            self.lines.push(format!("@pre {}", pre.raw_directive));
        }

        let mut param_sigs = Vec::with_capacity(func.params.len());
        for p in &func.params {
            let ssa_name = format!("%{}", p.name);
            self.used_ssa_names.insert(ssa_name.clone());
            let sig = if p.ty.is_buf() {
                format!("buf.u8 {ssa_name}")
            } else {
                format!("{ssa_name}: i64")
            };
            param_sigs.push(sig);
            self.vars.insert(
                p.name.clone(),
                VarInfo {
                    ssa_name,
                    ty: p.ty,
                    mutable: false,
                },
            );
        }

        self.lines.push(format!(
            "fn {}({}) -> i64 {{",
            func.name,
            param_sigs.join(", ")
        ));
        self.indent = 1;
        // Mask narrow unsigned parameters (u8 / u32) on entry so upper bits from ABI registers
        // can never leak into narrow arithmetic, rotations, or bitwise NOT.
        for p in &func.params {
            if p.ty.is_narrow_unsigned() {
                let raw_ssa = format!("%{}", p.name);
                let masked_ssa = self.emit_mask_for_type(raw_ssa, p.ty);
                if let Some(info) = self.vars.get_mut(&p.name) {
                    info.ssa_name = masked_ssa;
                }
            }
        }
        let needs_early = body_needs_early_return_lowering(&func.body);
        if needs_early {
            let rz = "%__r2n_ret_zero".to_string();
            let rf = "%__r2n_ret_flag".to_string();
            let rv = "%__r2n_ret_val".to_string();
            self.emit(format!("{rz} = const 0"));
            self.emit(format!("let mut {rf} = copy {rz}"));
            self.emit(format!("let mut {rv} = copy {rz}"));
            self.early_ret_mode = true;
            self.ret_zero_ssa = rz;
            self.ret_flag_ssa = rf;
            self.ret_val_ssa = rv.clone();
            let _ = self.lower_stmts(&func.body, true)?;
            self.emit(format!("ret {rv}"));
        } else {
            let ret_ssa = self.lower_stmts(&func.body, true)?.ok_or_else(|| {
                TranspileError::with_span(
                    "E_R2N_MISSING_RETURN",
                    func.span(),
                    "function body missing terminal `return <expr>;`",
                )
            })?;
            self.emit(format!("ret {ret_ssa}"));
        }
        self.indent = 0;
        self.lines.push("}".to_string());
        Ok(format!("{}\n", self.lines.join("\n")))
    }
}

/// Transpile a pre-parsed [`RustFn`] (from Rust-subset or C-subset frontend) into canonical
/// `.nssa`, run the fast contract & boundary pre-checker, and verify immediately via `noble-ssa-ast`.
pub fn lower_parsed_fn_to_nssa(func: RustFn) -> Result<TranspileOutput, TranspileError> {
    let report = precheck_rust_fn(&func)?;
    let nssa_source = Lowerer::new().lower_fn(&func)?;
    let parsed = parse_store_world_ssa(&nssa_source).map_err(|e| {
        TranspileError::with_span(
            "E_R2N_NSSA_VERIFY_FAILED",
            func.span(),
            format!(
                "emitted .nssa failed noble-ssa-ast validation ({}): {}",
                e.code, e.message
            ),
        )
    })?;
    let ssa_blake3 = Blake3Hex::parse(parsed.ssa_blake3()).map_err(|e| {
        TranspileError::with_span(
            "E_R2N_NSSA_VERIFY_FAILED",
            func.span(),
            format!("invalid ssa_blake3: {e}"),
        )
    })?;
    Ok(TranspileOutput {
        fn_name: parsed.fn_name().to_string(),
        nssa_source,
        ssa_blake3,
        arity: parsed.arity(),
        num_slots: parsed.num_slots(),
        frame_bytes: parsed.frame_bytes(),
        contracts: func.contracts,
        precheck_vectors_run: report.vectors_checked,
    })
}

/// Transpile a clean pure Rust-subset function into canonical `.nssa`, run the fast
/// contract & concrete boundary/counterexample pre-checker, and verify the emitted `.nssa`
/// immediately through the TCB `noble-ssa-ast` parser to obtain its exact `ssa_blake3`.
pub fn transpile_rust_to_nssa(rust_src: &str) -> Result<TranspileOutput, TranspileError> {
    let func = parse_rust_subset(rust_src)?;
    lower_parsed_fn_to_nssa(func)
}
