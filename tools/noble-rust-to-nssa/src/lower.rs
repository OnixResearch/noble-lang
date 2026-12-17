#![forbid(unsafe_code)]
//! Deterministic Rust-subset AST -> canonical Noble SSA (`.nssa`) emitter,
//! pre-checked for inline contracts & boundary counterexamples and immediately
//! verified through the TCB `noble-ssa-ast` parser (`ssa_blake3`).

use std::collections::BTreeMap;

use noble_ssa_ast::{parse_store_world_ssa, Blake3Hex};

use crate::ast::{
    AssignOp, BinOp, RustExpr, RustFn, RustStmt, RustType, SourceSpan, TranspileError,
    TranspileOutput, UnaryOp,
};
use crate::parser::parse_rust_subset;
use crate::precheck::precheck_rust_fn;

struct VarInfo {
    ssa_name: String,
    ty: RustType,
    mutable: bool,
}

struct Lowerer {
    lines: Vec<String>,
    vars: BTreeMap<String, VarInfo>,
    next_tmp: usize,
    indent: usize,
    loop_depth: usize,
}

impl Lowerer {
    fn new() -> Self {
        Self {
            lines: Vec::new(),
            vars: BTreeMap::new(),
            next_tmp: 0,
            indent: 0,
            loop_depth: 0,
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

    fn lookup_var(&self, name: &str, span: SourceSpan) -> Result<&VarInfo, TranspileError> {
        self.vars.get(name).ok_or_else(|| {
            TranspileError::with_span(
                "E_R2N_UNDEF_VAR",
                span,
                format!("undefined variable `{name}`"),
            )
        })
    }

    fn lower_expr(&mut self, expr: &RustExpr) -> Result<(String, RustType), TranspileError> {
        match expr {
            RustExpr::IntLit {
                val,
                signed,
                span: _,
            } => {
                let t = self.emit_const(*val);
                let ty = if *signed { RustType::I64 } else { RustType::U64 };
                Ok((t, ty))
            }
            RustExpr::BoolLit { val, span: _ } => {
                let t = self.emit_const(if *val { 1 } else { 0 });
                Ok((t, RustType::Bool))
            }
            RustExpr::Var { name, span } => {
                let info = self.lookup_var(name, *span)?;
                Ok((info.ssa_name.clone(), info.ty))
            }
            RustExpr::Unary {
                op,
                expr,
                span: _,
            } => {
                let (v, _ty) = self.lower_expr(expr)?;
                match op {
                    UnaryOp::Neg => {
                        let z = self.emit_const(0);
                        let dst = self.fresh_tmp();
                        self.emit(format!("{dst} = i64.sub {z}, {v}"));
                        Ok((dst, RustType::I64))
                    }
                    UnaryOp::Not => {
                        let z = self.emit_const(0);
                        let dst = self.fresh_tmp();
                        self.emit(format!("{dst} = i64.eq {v}, {z}"));
                        Ok((dst, RustType::Bool))
                    }
                    UnaryOp::BitNot => {
                        let all_ones = self.emit_const(u64::MAX);
                        let dst = self.fresh_tmp();
                        self.emit(format!("{dst} = i64.xor {v}, {all_ones}"));
                        Ok((dst, RustType::U64))
                    }
                }
            }
            RustExpr::Cast { expr, ty, span } => {
                let (v, _) = self.lower_expr(expr)?;
                match ty {
                    RustType::U8 => {
                        let m = self.emit_const(0xff);
                        let dst = self.fresh_tmp();
                        self.emit(format!("{dst} = i64.and {v}, {m}"));
                        Ok((dst, RustType::U8))
                    }
                    RustType::U32 => {
                        let m = self.emit_const(0xffff_ffff);
                        let dst = self.fresh_tmp();
                        self.emit(format!("{dst} = i64.and {v}, {m}"));
                        Ok((dst, RustType::U32))
                    }
                    RustType::U64 => Ok((v, RustType::U64)),
                    RustType::I64 => Ok((v, RustType::I64)),
                    RustType::Bool => {
                        let z = self.emit_const(0);
                        let dst = self.fresh_tmp();
                        self.emit(format!("{dst} = i64.ne {v}, {z}"));
                        Ok((dst, RustType::Bool))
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
                Ok((dst, RustType::U8))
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
                Ok((dst, out_ty))
            }
            RustExpr::Binary {
                op,
                lhs,
                rhs,
                span: _,
            } => {
                let (l_ssa, l_ty) = self.lower_expr(lhs)?;
                let (r_ssa, r_ty) = self.lower_expr(rhs)?;
                let signed = l_ty.is_signed() || r_ty.is_signed();
                let dst = self.fresh_tmp();
                let (op_str, out_ty) = match op {
                    BinOp::Add | BinOp::WrappingAdd => (
                        "i64.add",
                        if signed { RustType::I64 } else { RustType::U64 },
                    ),
                    BinOp::Sub | BinOp::WrappingSub => (
                        "i64.sub",
                        if signed { RustType::I64 } else { RustType::U64 },
                    ),
                    BinOp::Mul | BinOp::WrappingMul => (
                        "i64.mul",
                        if signed { RustType::I64 } else { RustType::U64 },
                    ),
                    BinOp::BitAnd => (
                        "i64.and",
                        if signed { RustType::I64 } else { RustType::U64 },
                    ),
                    BinOp::BitOr => (
                        "i64.or",
                        if signed { RustType::I64 } else { RustType::U64 },
                    ),
                    BinOp::BitXor => (
                        "i64.xor",
                        if signed { RustType::I64 } else { RustType::U64 },
                    ),
                    BinOp::Shl => (
                        "i64.shl",
                        if signed { RustType::I64 } else { RustType::U64 },
                    ),
                    BinOp::Shr => (
                        "i64.shr",
                        if signed { RustType::I64 } else { RustType::U64 },
                    ),
                    BinOp::Rotl32 | BinOp::Rotr32 => {
                        let mask32 = self.emit_const(0xffff_ffff);
                        let val32 = self.fresh_tmp();
                        self.emit(format!("{val32} = i64.and {l_ssa}, {mask32}"));
                        let mask31 = self.emit_const(31);
                        let sh = self.fresh_tmp();
                        self.emit(format!("{sh} = i64.and {r_ssa}, {mask31}"));
                        let c32 = self.emit_const(32);
                        let inv_raw = self.fresh_tmp();
                        self.emit(format!("{inv_raw} = i64.sub {c32}, {sh}"));
                        let inv = self.fresh_tmp();
                        self.emit(format!("{inv} = i64.and {inv_raw}, {mask31}"));
                        let p1 = self.fresh_tmp();
                        let p2 = self.fresh_tmp();
                        if matches!(op, BinOp::Rotl32) {
                            self.emit(format!("{p1} = i64.shl {val32}, {sh}"));
                            self.emit(format!("{p2} = i64.shr {val32}, {inv}"));
                        } else {
                            self.emit(format!("{p1} = i64.shr {val32}, {sh}"));
                            self.emit(format!("{p2} = i64.shl {val32}, {inv}"));
                        }
                        let joined = self.fresh_tmp();
                        self.emit(format!("{joined} = i64.or {p1}, {p2}"));
                        self.emit(format!("{dst} = i64.and {joined}, {mask32}"));
                        return Ok((dst, RustType::U32));
                    }
                    BinOp::Rotl64 | BinOp::Rotr64 => {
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
                        if matches!(op, BinOp::Rotl64) {
                            self.emit(format!("{p1} = i64.shl {l_ssa}, {sh}"));
                            self.emit(format!("{p2} = i64.shr {l_ssa}, {inv}"));
                        } else {
                            self.emit(format!("{p1} = i64.shr {l_ssa}, {sh}"));
                            self.emit(format!("{p2} = i64.shl {l_ssa}, {inv}"));
                        }
                        self.emit(format!("{dst} = i64.or {p1}, {p2}"));
                        return Ok((dst, RustType::U64));
                    }
                    BinOp::Eq => ("i64.eq", RustType::Bool),
                    BinOp::Ne => ("i64.ne", RustType::Bool),
                    BinOp::Lt => (if signed { "i64.slt" } else { "i64.ult" }, RustType::Bool),
                    BinOp::Le => (if signed { "i64.sle" } else { "i64.ule" }, RustType::Bool),
                    BinOp::Gt => (if signed { "i64.sgt" } else { "i64.ugt" }, RustType::Bool),
                    BinOp::Ge => (if signed { "i64.sge" } else { "i64.uge" }, RustType::Bool),
                    BinOp::LogAnd => {
                        let z = self.emit_const(0);
                        let lb = self.fresh_tmp();
                        self.emit(format!("{lb} = i64.ne {l_ssa}, {z}"));
                        let rb = self.fresh_tmp();
                        self.emit(format!("{rb} = i64.ne {r_ssa}, {z}"));
                        self.emit(format!("{dst} = i64.and {lb}, {rb}"));
                        return Ok((dst, RustType::Bool));
                    }
                    BinOp::LogOr => {
                        let z = self.emit_const(0);
                        let lb = self.fresh_tmp();
                        self.emit(format!("{lb} = i64.ne {l_ssa}, {z}"));
                        let rb = self.fresh_tmp();
                        self.emit(format!("{rb} = i64.ne {r_ssa}, {z}"));
                        self.emit(format!("{dst} = i64.or {lb}, {rb}"));
                        return Ok((dst, RustType::Bool));
                    }
                };
                self.emit(format!("{dst} = {op_str} {l_ssa}, {r_ssa}"));
                Ok((dst, out_ty))
            }
        }
    }

    fn lower_stmts(
        &mut self,
        stmts: &[RustStmt],
        is_top_level: bool,
    ) -> Result<Option<String>, TranspileError> {
        let mut ret_ssa: Option<String> = None;
        for stmt in stmts {
            if ret_ssa.is_some() {
                return Err(TranspileError::with_span(
                    "E_R2N_UNREACHABLE_AFTER_RET",
                    stmt.span(),
                    "unreachable statement after top-level `return`",
                ));
            }
            match stmt {
                RustStmt::Let {
                    name,
                    mutable,
                    ty,
                    init,
                    span,
                } => {
                    let (val_ssa, inferred_ty) = self.lower_expr(init)?;
                    let final_ty = ty.unwrap_or(inferred_ty);
                    let ssa_name = format!("%{name}");
                    if *mutable {
                        self.emit(format!("let mut {ssa_name} = copy {val_ssa}"));
                    } else {
                        self.emit(format!("{ssa_name} = copy {val_ssa}"));
                    }
                    if self.vars.contains_key(name) && !is_top_level {
                        return Err(TranspileError::with_span(
                            "E_R2N_SHADOW",
                            *span,
                            format!(
                                "variable `{name}` shadows an outer variable; use assignment or distinct name"
                            ),
                        ));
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
                    let (val_ssa, _) = self.lower_expr(value)?;
                    match op {
                        AssignOp::Assign => {
                            self.emit(format!("{target_ssa} = copy {val_ssa}"));
                        }
                        AssignOp::AddAssign => {
                            let tmp = self.fresh_tmp();
                            self.emit(format!("{tmp} = i64.add {target_ssa}, {val_ssa}"));
                            self.emit(format!("{target_ssa} = copy {tmp}"));
                        }
                        AssignOp::SubAssign => {
                            let tmp = self.fresh_tmp();
                            self.emit(format!("{tmp} = i64.sub {target_ssa}, {val_ssa}"));
                            self.emit(format!("{target_ssa} = copy {tmp}"));
                        }
                        AssignOp::BitOrAssign => {
                            let tmp = self.fresh_tmp();
                            self.emit(format!("{tmp} = i64.or {target_ssa}, {val_ssa}"));
                            self.emit(format!("{target_ssa} = copy {tmp}"));
                        }
                        AssignOp::BitAndAssign => {
                            let tmp = self.fresh_tmp();
                            self.emit(format!("{tmp} = i64.and {target_ssa}, {val_ssa}"));
                            self.emit(format!("{target_ssa} = copy {tmp}"));
                        }
                        AssignOp::BitXorAssign => {
                            let tmp = self.fresh_tmp();
                            self.emit(format!("{tmp} = i64.xor {target_ssa}, {val_ssa}"));
                            self.emit(format!("{target_ssa} = copy {tmp}"));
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
                    let saved_vars: Vec<String> = self.vars.keys().cloned().collect();
                    let _ = self.lower_stmts(then_body, false)?;
                    self.vars.retain(|k, _| saved_vars.contains(k));
                    self.indent = self.indent.saturating_sub(1);
                    if else_body.is_empty() {
                        self.emit("}");
                    } else {
                        self.emit("} else {");
                        self.indent = self.indent.saturating_add(1);
                        let _ = self.lower_stmts(else_body, false)?;
                        self.vars.retain(|k, _| saved_vars.contains(k));
                        self.indent = self.indent.saturating_sub(1);
                        self.emit("}");
                    }
                }
                RustStmt::ForRange {
                    iter,
                    end,
                    body,
                    span,
                } => {
                    let (end_ssa, _) = self.lower_expr(end)?;
                    let iter_ssa = format!("%{iter}");
                    if self.vars.contains_key(iter) {
                        return Err(TranspileError::with_span(
                            "E_R2N_SHADOW",
                            *span,
                            format!("loop variable `{iter}` shadows an existing variable"),
                        ));
                    }
                    self.emit(format!("for {iter_ssa} in 0..{end_ssa} {{"));
                    self.indent = self.indent.saturating_add(1);
                    self.loop_depth = self.loop_depth.saturating_add(1);
                    let saved_vars: Vec<String> = self.vars.keys().cloned().collect();
                    self.vars.insert(
                        iter.clone(),
                        VarInfo {
                            ssa_name: iter_ssa,
                            ty: RustType::U64,
                            mutable: false,
                        },
                    );
                    let _ = self.lower_stmts(body, false)?;
                    self.vars.retain(|k, _| saved_vars.contains(k));
                    self.loop_depth = self.loop_depth.saturating_sub(1);
                    self.indent = self.indent.saturating_sub(1);
                    self.emit("}");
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
        let ret_ssa = self.lower_stmts(&func.body, true)?.ok_or_else(|| {
            TranspileError::with_span(
                "E_R2N_MISSING_RETURN",
                func.span(),
                "function body missing terminal `return <expr>;`",
            )
        })?;
        self.emit(format!("ret {ret_ssa}"));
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
