#![forbid(unsafe_code)]
//! Deterministic Rust-subset AST -> canonical Noble SSA (`.nssa`) emitter,
//! immediately verified through the TCB `noble-ssa-ast` parser (`ssa_blake3`).

use std::collections::BTreeMap;

use noble_ssa_ast::{parse_store_world_ssa, Blake3Hex};

use crate::ast::{
    AssignOp, BinOp, RustExpr, RustFn, RustStmt, RustType, TranspileError, TranspileOutput,
    UnaryOp,
};
use crate::parser::parse_rust_subset;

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

    fn lookup_var(&self, name: &str, line: usize) -> Result<&VarInfo, TranspileError> {
        self.vars.get(name).ok_or_else(|| {
            TranspileError::new("E_R2N_UNDEF_VAR", line, format!("undefined variable `{name}`"))
        })
    }

    fn lower_expr(&mut self, expr: &RustExpr) -> Result<(String, RustType), TranspileError> {
        match expr {
            RustExpr::IntLit { val, signed, .. } => {
                let t = self.emit_const(*val);
                let ty = if *signed { RustType::I64 } else { RustType::U64 };
                Ok((t, ty))
            }
            RustExpr::BoolLit { val, .. } => {
                let t = self.emit_const(if *val { 1 } else { 0 });
                Ok((t, RustType::Bool))
            }
            RustExpr::Var { name, line } => {
                let info = self.lookup_var(name, *line)?;
                Ok((info.ssa_name.clone(), info.ty))
            }
            RustExpr::Unary { op, expr, .. } => {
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
                }
            }
            RustExpr::Cast { expr, ty, .. } => {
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
                    RustType::SliceU8 | RustType::MutSliceU8 => Err(TranspileError::new(
                        "E_R2N_UNSUPPORTED",
                        expr.line(),
                        "cannot cast scalar to slice type",
                    )),
                }
            }
            RustExpr::Index { buf, idx, line } => {
                let buf_info = self.lookup_var(buf, *line)?;
                if !buf_info.ty.is_buf() {
                    return Err(TranspileError::new(
                        "E_R2N_TYPE",
                        *line,
                        format!("cannot index non-slice variable `{buf}`"),
                    ));
                }
                let buf_ssa = buf_info.ssa_name.clone();
                let (idx_ssa, _) = self.lower_expr(idx)?;
                let dst = self.fresh_tmp();
                self.emit(format!("{dst} = buf.load.u8 {buf_ssa}, {idx_ssa}"));
                Ok((dst, RustType::U8))
            }
            RustExpr::HelperCall { name, args, line } => {
                let (load_op, out_ty) = match name.as_str() {
                    "read_u8" => ("buf.load.u8", RustType::U8),
                    "read_u16_le" => ("buf.load.u16", RustType::U64),
                    "read_u16_be" => ("buf.load_be.u16", RustType::U64),
                    "read_u32_le" => ("buf.load.u32", RustType::U32),
                    "read_u32_be" => ("buf.load_be.u32", RustType::U32),
                    "read_u64_le" => ("buf.load.u64", RustType::U64),
                    "read_u64_be" => ("buf.load_be.u64", RustType::U64),
                    other => {
                        return Err(TranspileError::new(
                            "E_R2N_UNSUPPORTED",
                            *line,
                            format!("unsupported expression helper `{other}`"),
                        ));
                    }
                };
                if args.len() != 2 {
                    return Err(TranspileError::new(
                        "E_R2N_PARSE",
                        *line,
                        format!("helper `{name}` expects 2 arguments (buf, offset), got {}", args.len()),
                    ));
                }
                let buf_ssa = match &args[0] {
                    RustExpr::Var { name: bname, line: bline } => {
                        let binfo = self.lookup_var(bname, *bline)?;
                        if !binfo.ty.is_buf() {
                            return Err(TranspileError::new(
                                "E_R2N_TYPE",
                                *bline,
                                format!("helper `{name}` arg 0 `{bname}` must be a slice"),
                            ));
                        }
                        binfo.ssa_name.clone()
                    }
                    _ => {
                        return Err(TranspileError::new(
                            "E_R2N_TYPE",
                            *line,
                            format!("helper `{name}` arg 0 must be a buffer parameter"),
                        ));
                    }
                };
                let (off_ssa, _) = self.lower_expr(&args[1])?;
                let dst = self.fresh_tmp();
                self.emit(format!("{dst} = {load_op} {buf_ssa}, {off_ssa}"));
                Ok((dst, out_ty))
            }
            RustExpr::Binary { op, lhs, rhs, .. } => {
                let (l_ssa, l_ty) = self.lower_expr(lhs)?;
                let (r_ssa, r_ty) = self.lower_expr(rhs)?;
                let signed = l_ty.is_signed() || r_ty.is_signed();
                let dst = self.fresh_tmp();
                let (op_str, out_ty) = match op {
                    BinOp::Add => ("i64.add", if signed { RustType::I64 } else { RustType::U64 }),
                    BinOp::Sub => ("i64.sub", if signed { RustType::I64 } else { RustType::U64 }),
                    BinOp::Mul => ("i64.mul", if signed { RustType::I64 } else { RustType::U64 }),
                    BinOp::BitAnd => ("i64.and", if signed { RustType::I64 } else { RustType::U64 }),
                    BinOp::BitOr => ("i64.or", if signed { RustType::I64 } else { RustType::U64 }),
                    BinOp::BitXor => ("i64.xor", if signed { RustType::I64 } else { RustType::U64 }),
                    BinOp::Shl => ("i64.shl", if signed { RustType::I64 } else { RustType::U64 }),
                    BinOp::Shr => ("i64.shr", if signed { RustType::I64 } else { RustType::U64 }),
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
                return Err(TranspileError::new(
                    "E_R2N_UNREACHABLE_AFTER_RET",
                    0,
                    "unreachable statement after top-level `return`",
                ));
            }
            match stmt {
                RustStmt::Let {
                    name,
                    mutable,
                    ty,
                    init,
                    line,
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
                        return Err(TranspileError::new(
                            "E_R2N_SHADOW",
                            *line,
                            format!("variable `{name}` shadows an outer variable; use assignment or distinct name"),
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
                    line,
                } => {
                    let info = self.lookup_var(name, *line)?;
                    if !info.mutable {
                        return Err(TranspileError::new(
                            "E_R2N_IMMUTABLE",
                            *line,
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
                    line,
                } => {
                    let binfo = self.lookup_var(buf, *line)?;
                    if binfo.ty != RustType::MutSliceU8 {
                        return Err(TranspileError::new(
                            "E_R2N_IMMUTABLE_BUF",
                            *line,
                            format!("cannot write to read-only buffer `{buf}`"),
                        ));
                    }
                    let buf_ssa = binfo.ssa_name.clone();
                    let (idx_ssa, _) = self.lower_expr(idx)?;
                    let (val_ssa, _) = self.lower_expr(value)?;
                    self.emit(format!("buf.store.u8 {buf_ssa}, {idx_ssa}, {val_ssa}"));
                }
                RustStmt::HelperStmt { name, args, line } => {
                    let store_op = match name.as_str() {
                        "write_u8" => "buf.store.u8",
                        "write_u16_le" => "buf.store.u16",
                        "write_u16_be" => "buf.store_be.u16",
                        "write_u32_le" => "buf.store.u32",
                        "write_u32_be" => "buf.store_be.u32",
                        "write_u64_le" => "buf.store.u64",
                        "write_u64_be" => "buf.store_be.u64",
                        other => {
                            return Err(TranspileError::new(
                                "E_R2N_UNSUPPORTED",
                                *line,
                                format!("unsupported statement helper `{other}`"),
                            ));
                        }
                    };
                    if args.len() != 3 {
                        return Err(TranspileError::new(
                            "E_R2N_PARSE",
                            *line,
                            format!("helper `{name}` expects 3 arguments (buf, offset, val), got {}", args.len()),
                        ));
                    }
                    let buf_ssa = match &args[0] {
                        RustExpr::Var { name: bname, line: bline } => {
                            let binfo = self.lookup_var(bname, *bline)?;
                            if binfo.ty != RustType::MutSliceU8 {
                                return Err(TranspileError::new(
                                    "E_R2N_IMMUTABLE_BUF",
                                    *bline,
                                    format!("helper `{name}` target `{bname}` must be `&mut [u8]`"),
                                ));
                            }
                            binfo.ssa_name.clone()
                        }
                        _ => {
                            return Err(TranspileError::new(
                                "E_R2N_TYPE",
                                *line,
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
                    ..
                } => {
                    let (cond_ssa, _) = self.lower_expr(cond)?;
                    self.emit(format!("if {cond_ssa} {{"));
                    self.indent = self.indent.saturating_add(1);
                    let saved_vars: Vec<String> = self.vars.keys().cloned().collect();
                    let _ = self.lower_stmts(then_body, false)?;
                    // Restore scope to outer variables so `noble-ssa-ast` definite-assignment matches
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
                    line,
                } => {
                    let (end_ssa, _) = self.lower_expr(end)?;
                    let iter_ssa = format!("%{iter}");
                    if self.vars.contains_key(iter) {
                        return Err(TranspileError::new(
                            "E_R2N_SHADOW",
                            *line,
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
                RustStmt::Break { line } => {
                    if self.loop_depth == 0 {
                        return Err(TranspileError::new(
                            "E_R2N_BREAK_OUTSIDE_LOOP",
                            *line,
                            "`break` is only permitted inside a `for` loop",
                        ));
                    }
                    let one = self.emit_const(1);
                    self.emit(format!("break_if {one}"));
                }
                RustStmt::BreakIf { cond, line } => {
                    if self.loop_depth == 0 {
                        return Err(TranspileError::new(
                            "E_R2N_BREAK_OUTSIDE_LOOP",
                            *line,
                            "`break` is only permitted inside a `for` loop",
                        ));
                    }
                    let (cond_ssa, _) = self.lower_expr(cond)?;
                    self.emit(format!("break_if {cond_ssa}"));
                }
                RustStmt::Return { value, line } => {
                    if !is_top_level {
                        return Err(TranspileError::new(
                            "E_R2N_NON_TOPLEVEL_RETURN",
                            *line,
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
        for pre in &func.pre_directives {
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
            TranspileError::new(
                "E_R2N_MISSING_RETURN",
                func.line,
                "function body missing terminal `return <expr>;`",
            )
        })?;
        self.emit(format!("ret {ret_ssa}"));
        self.indent = 0;
        self.lines.push("}".to_string());
        Ok(format!("{}\n", self.lines.join("\n")))
    }
}

/// Transpile a clean pure Rust-subset function into canonical `.nssa` and verify it
/// immediately through the TCB `noble-ssa-ast` parser to obtain its exact `ssa_blake3`.
pub fn transpile_rust_to_nssa(rust_src: &str) -> Result<TranspileOutput, TranspileError> {
    let func = parse_rust_subset(rust_src)?;
    let nssa_source = Lowerer::new().lower_fn(&func)?;
    let parsed = parse_store_world_ssa(&nssa_source).map_err(|e| {
        TranspileError::new(
            "E_R2N_NSSA_VERIFY_FAILED",
            0,
            format!("emitted .nssa failed noble-ssa-ast validation ({}): {}", e.code, e.message),
        )
    })?;
    let ssa_blake3 = Blake3Hex::parse(parsed.ssa_blake3()).map_err(|e| {
        TranspileError::new("E_R2N_NSSA_VERIFY_FAILED", 0, format!("invalid ssa_blake3: {e}"))
    })?;
    Ok(TranspileOutput {
        fn_name: parsed.fn_name().to_string(),
        nssa_source,
        ssa_blake3,
        arity: parsed.arity(),
        num_slots: parsed.num_slots(),
        frame_bytes: parsed.frame_bytes(),
    })
}
