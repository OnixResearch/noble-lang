#![forbid(unsafe_code)]
//! Deterministic Rust-subset AST -> canonical Noble SSA (`.nssa`) emitter,
//! pre-checked for inline contracts & boundary counterexamples and immediately
//! verified through the TCB `noble-ssa-ast` parser (`ssa_blake3`).

use std::collections::{BTreeMap, BTreeSet};

use noble_ssa_ast::{parse_store_world_ssa, Blake3Hex};

use crate::ast::{
    AssignOp, AuthoringMetadata, BinOp, LoweringDialect, MatchArmExpr, MatchArmStmt, MatchPattern,
    RustExpr, RustFn, RustStmt, RustStructDef, RustType, SourceSpan, TranspileError,
    TranspileOutput, UnaryOp, VarType, CHECKED_ERR_ARITH_OVERFLOW, CHECKED_ERR_INDEX_OOB,
};
use crate::contracts::analyze_for_loop_hoistable_accesses;
use crate::parser::parse_rust_subset;
use crate::precheck::precheck_rust_fn_with_dialect;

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

#[derive(Clone)]
struct StructVarInfo {
    struct_name: String,
    mutable: bool,
    fields: BTreeMap<String, VarInfo>,
}

fn stmt_contains_return(stmt: &RustStmt) -> bool {
    match stmt {
        RustStmt::Return { value: _, span: _ } => true,
        RustStmt::If {
            cond: _,
            then_body,
            else_body,
            span: _,
        } => then_body.iter().any(stmt_contains_return) || else_body.iter().any(stmt_contains_return),
        RustStmt::Match {
            scrutinee: _,
            arms,
            span: _,
        } => arms
            .iter()
            .any(|arm| arm.body.iter().any(stmt_contains_return)),
        RustStmt::ForRange {
            iter: _,
            iter_ty: _,
            end: _,
            end_source: _,
            invariants: _,
            body,
            span: _,
            end_line: _,
        } => body.iter().any(stmt_contains_return),
        RustStmt::Let { .. }
        | RustStmt::LetUninit { .. }
        | RustStmt::Assign { .. }
        | RustStmt::FieldAssign { .. }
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

#[derive(Clone, Copy)]
struct CheckedBufAccess<'a> {
    buf_name: &'a str,
    buf_ssa: &'a str,
    idx_ssa: &'a str,
    op_name: &'a str,
    width: u64,
    span: SourceSpan,
}

#[derive(Clone, Debug)]
enum CheckedBufBound {
    ConstBytes(u64),
    SliceParam {
        len_ssa: String,
        max_len: u64,
    },
    WritableTable {
        cap_ssa: String,
        stride: u64,
        max_cap: u64,
    },
}

fn parse_bound_u64(raw: &str) -> Option<u64> {
    let clean = raw.trim().replace('_', "");
    if let Some(hex) = clean.strip_prefix("0x").or_else(|| clean.strip_prefix("0X")) {
        u64::from_str_radix(hex, 16).ok()
    } else {
        clean.parse::<u64>().ok()
    }
}

struct Lowerer {
    dialect: LoweringDialect,
    lines: Vec<String>,
    struct_defs: BTreeMap<String, RustStructDef>,
    vars: BTreeMap<String, VarInfo>,
    struct_vars: BTreeMap<String, StructVarInfo>,
    read_bounds: BTreeMap<String, CheckedBufBound>,
    write_bounds: BTreeMap<String, CheckedBufBound>,
    /// Active pre-wrap hoisted bounds for `(buf_name, idx_ssa)` -> max proved byte width.
    hoisted_reads: BTreeMap<(String, String), u64>,
    hoisted_writes: BTreeMap<(String, String), u64>,
    hoisted_bounds_count: usize,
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
    fn new(dialect: LoweringDialect) -> Self {
        Self {
            dialect,
            lines: Vec::new(),
            struct_defs: BTreeMap::new(),
            vars: BTreeMap::new(),
            struct_vars: BTreeMap::new(),
            read_bounds: BTreeMap::new(),
            write_bounds: BTreeMap::new(),
            hoisted_reads: BTreeMap::new(),
            hoisted_writes: BTreeMap::new(),
            hoisted_bounds_count: 0,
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

    const fn is_checked(&self) -> bool {
        matches!(self.dialect, LoweringDialect::CheckedScaffolding)
    }

    fn populate_checked_buf_bounds(&mut self, func: &RustFn) -> Result<(), TranspileError> {
        for pre in &func.contracts.pre {
            let toks: Vec<&str> = pre.raw_directive.split_whitespace().collect();
            match toks.first().copied() {
                Some("readable_const") if toks.len() == 3 => {
                    if let (Some(arg_idx), Some(bytes)) =
                        (parse_bound_u64(toks[1]), parse_bound_u64(toks[2]))
                    {
                        if let Some(p) = func.params.get(arg_idx as usize) {
                            let bound = match self.read_bounds.get(&p.name) {
                                Some(CheckedBufBound::ConstBytes(prev)) => {
                                    CheckedBufBound::ConstBytes((*prev).min(bytes))
                                }
                                _ => CheckedBufBound::ConstBytes(bytes),
                            };
                            self.read_bounds.insert(p.name.clone(), bound);
                        }
                    }
                }
                Some("writable_const") if toks.len() == 3 => {
                    if let (Some(arg_idx), Some(bytes)) =
                        (parse_bound_u64(toks[1]), parse_bound_u64(toks[2]))
                    {
                        if let Some(p) = func.params.get(arg_idx as usize) {
                            let wbound = match self.write_bounds.get(&p.name) {
                                Some(CheckedBufBound::ConstBytes(prev)) => {
                                    CheckedBufBound::ConstBytes((*prev).min(bytes))
                                }
                                _ => CheckedBufBound::ConstBytes(bytes),
                            };
                            self.write_bounds.insert(p.name.clone(), wbound.clone());
                            self.read_bounds.entry(p.name.clone()).or_insert(wbound);
                        }
                    }
                }
                Some("readable_slice") if toks.len() == 4 => {
                    if let (Some(ptr_arg), Some(len_arg), Some(max_len)) = (
                        parse_bound_u64(toks[1]),
                        parse_bound_u64(toks[2]),
                        parse_bound_u64(toks[3]),
                    ) {
                        if let (Some(ptr_p), Some(len_p)) = (
                            func.params.get(ptr_arg as usize),
                            func.params.get(len_arg as usize),
                        ) {
                            if let Some(len_info) = self.vars.get(&len_p.name) {
                                self.read_bounds.insert(
                                    ptr_p.name.clone(),
                                    CheckedBufBound::SliceParam {
                                        len_ssa: len_info.ssa_name.clone(),
                                        max_len,
                                    },
                                );
                            }
                        }
                    }
                }
                Some("writable_table") if toks.len() == 5 => {
                    if let (Some(ptr_arg), Some(cap_arg), Some(stride), Some(max_cap)) = (
                        parse_bound_u64(toks[1]),
                        parse_bound_u64(toks[2]),
                        parse_bound_u64(toks[3]),
                        parse_bound_u64(toks[4]),
                    ) {
                        if max_cap.checked_mul(stride).is_none() {
                            return Err(TranspileError::with_span(
                                "E_R2N_CHECKED_BOUND_OVERFLOW",
                                pre.span(),
                                format!(
                                    "`@pre writable_table` max_cap ({max_cap}) * stride ({stride}) overflows u64"
                                ),
                            ));
                        }
                        if let (Some(ptr_p), Some(cap_p)) = (
                            func.params.get(ptr_arg as usize),
                            func.params.get(cap_arg as usize),
                        ) {
                            if let Some(cap_info) = self.vars.get(&cap_p.name) {
                                let bound = CheckedBufBound::WritableTable {
                                    cap_ssa: cap_info.ssa_name.clone(),
                                    stride,
                                    max_cap,
                                };
                                self.write_bounds.insert(ptr_p.name.clone(), bound.clone());
                                self.read_bounds.entry(ptr_p.name.clone()).or_insert(bound);
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }

    fn emit_not_trapped(&mut self) -> String {
        let rf = self.ret_flag_ssa.clone();
        let rz = self.ret_zero_ssa.clone();
        let not_ret = self.fresh_tmp();
        self.emit(format!("{not_ret} = i64.eq {rf}, {rz}"));
        not_ret
    }

    fn emit_trap_if(&mut self, cond_ssa: &str, err_code: i64) {
        let not_trapped = self.emit_not_trapped();
        let fire = self.fresh_tmp();
        self.emit(format!("{fire} = i64.and {not_trapped}, {cond_ssa}"));
        self.emit(format!("if {fire} {{"));
        self.indent = self.indent.saturating_add(1);
        let err_ssa = self.emit_const(err_code as u64);
        let one = self.emit_const(1);
        let rv = self.ret_val_ssa.clone();
        let rf = self.ret_flag_ssa.clone();
        self.emit(format!("{rv} = copy {err_ssa}"));
        self.emit(format!("{rf} = copy {one}"));
        self.indent = self.indent.saturating_sub(1);
        self.emit("}");
    }

    /// Exact pre-wrap 64x64 -> 128-bit unsigned multiplication overflow test using 32-bit limbs
    /// (zero loops, zero division, zero overflow in intermediate operations).
    fn emit_u64_mul_overflow(&mut self, l_ssa: &str, r_ssa: &str) -> String {
        let c32 = self.emit_const(32);
        let m32 = self.emit_const(0xffff_ffff);
        let z = self.emit_const(0);

        let a_hi = self.fresh_tmp();
        self.emit(format!("{a_hi} = i64.shr {l_ssa}, {c32}"));
        let a_lo = self.fresh_tmp();
        self.emit(format!("{a_lo} = i64.and {l_ssa}, {m32}"));
        let b_hi = self.fresh_tmp();
        self.emit(format!("{b_hi} = i64.shr {r_ssa}, {c32}"));
        let b_lo = self.fresh_tmp();
        self.emit(format!("{b_lo} = i64.and {r_ssa}, {m32}"));

        let a_hi_nz = self.fresh_tmp();
        self.emit(format!("{a_hi_nz} = i64.ne {a_hi}, {z}"));
        let b_hi_nz = self.fresh_tmp();
        self.emit(format!("{b_hi_nz} = i64.ne {b_hi}, {z}"));
        let both_hi = self.fresh_tmp();
        self.emit(format!("{both_hi} = i64.and {a_hi_nz}, {b_hi_nz}"));

        let t_ab = self.fresh_tmp();
        self.emit(format!("{t_ab} = i64.mul {a_hi}, {b_lo}"));
        let t_ba = self.fresh_tmp();
        self.emit(format!("{t_ba} = i64.mul {a_lo}, {b_hi}"));
        let mid = self.fresh_tmp();
        self.emit(format!("{mid} = i64.add {t_ab}, {t_ba}"));

        let p_lo = self.fresh_tmp();
        self.emit(format!("{p_lo} = i64.mul {a_lo}, {b_lo}"));
        let p_lo_hi = self.fresh_tmp();
        self.emit(format!("{p_lo_hi} = i64.shr {p_lo}, {c32}"));
        let hi_sum = self.fresh_tmp();
        self.emit(format!("{hi_sum} = i64.add {mid}, {p_lo_hi}"));
        let hi_ovf = self.fresh_tmp();
        self.emit(format!("{hi_ovf} = i64.ugt {hi_sum}, {m32}"));

        let ovf = self.fresh_tmp();
        self.emit(format!("{ovf} = i64.or {both_hi}, {hi_ovf}"));
        ovf
    }

    fn emit_checked_add(&mut self, l_ssa: &str, r_ssa: &str, ty: RustType) -> String {
        match ty {
            RustType::U8 | RustType::U32 => {
                let max_val = ty.width_mask().unwrap_or(u64::MAX);
                let max_c = self.emit_const(max_val);
                let sum = self.fresh_tmp();
                self.emit(format!("{sum} = i64.add {l_ssa}, {r_ssa}"));
                let ovf = self.fresh_tmp();
                self.emit(format!("{ovf} = i64.ugt {sum}, {max_c}"));
                self.emit_trap_if(&ovf, CHECKED_ERR_ARITH_OVERFLOW);
                self.emit_mask_for_type(sum, ty)
            }
            RustType::I64 => {
                let z = self.emit_const(0);
                let r_nonneg = self.fresh_tmp();
                self.emit(format!("{r_nonneg} = i64.sge {r_ssa}, {z}"));
                let ovf = self.fresh_tmp();
                self.emit(format!("let mut {ovf} = copy {z}"));
                self.emit(format!("if {r_nonneg} {{"));
                self.indent = self.indent.saturating_add(1);
                let imax = self.emit_const(i64::MAX as u64);
                let lim_hi = self.fresh_tmp();
                self.emit(format!("{lim_hi} = i64.sub {imax}, {r_ssa}"));
                let o1 = self.fresh_tmp();
                self.emit(format!("{o1} = i64.sgt {l_ssa}, {lim_hi}"));
                self.emit(format!("{ovf} = copy {o1}"));
                self.indent = self.indent.saturating_sub(1);
                self.emit("} else {");
                self.indent = self.indent.saturating_add(1);
                let imin = self.emit_const(i64::MIN as u64);
                let lim_lo = self.fresh_tmp();
                self.emit(format!("{lim_lo} = i64.sub {imin}, {r_ssa}"));
                let o2 = self.fresh_tmp();
                self.emit(format!("{o2} = i64.slt {l_ssa}, {lim_lo}"));
                self.emit(format!("{ovf} = copy {o2}"));
                self.indent = self.indent.saturating_sub(1);
                self.emit("}");
                self.emit_trap_if(&ovf, CHECKED_ERR_ARITH_OVERFLOW);
                let sum = self.fresh_tmp();
                self.emit(format!("{sum} = i64.add {l_ssa}, {r_ssa}"));
                sum
            }
            RustType::U64 | RustType::Bool | RustType::SliceU8 | RustType::MutSliceU8 => {
                let umax = self.emit_const(u64::MAX);
                let rem = self.fresh_tmp();
                self.emit(format!("{rem} = i64.sub {umax}, {l_ssa}"));
                let ovf = self.fresh_tmp();
                self.emit(format!("{ovf} = i64.ugt {r_ssa}, {rem}"));
                self.emit_trap_if(&ovf, CHECKED_ERR_ARITH_OVERFLOW);
                let sum = self.fresh_tmp();
                self.emit(format!("{sum} = i64.add {l_ssa}, {r_ssa}"));
                sum
            }
        }
    }

    fn emit_checked_sub(&mut self, l_ssa: &str, r_ssa: &str, ty: RustType) -> String {
        if ty.is_signed() {
            let z = self.emit_const(0);
            let r_nonneg = self.fresh_tmp();
            self.emit(format!("{r_nonneg} = i64.sge {r_ssa}, {z}"));
            let ovf = self.fresh_tmp();
            self.emit(format!("let mut {ovf} = copy {z}"));
            self.emit(format!("if {r_nonneg} {{"));
            self.indent = self.indent.saturating_add(1);
            let imin = self.emit_const(i64::MIN as u64);
            let lim_lo = self.fresh_tmp();
            self.emit(format!("{lim_lo} = i64.add {imin}, {r_ssa}"));
            let o1 = self.fresh_tmp();
            self.emit(format!("{o1} = i64.slt {l_ssa}, {lim_lo}"));
            self.emit(format!("{ovf} = copy {o1}"));
            self.indent = self.indent.saturating_sub(1);
            self.emit("} else {");
            self.indent = self.indent.saturating_add(1);
            let imax = self.emit_const(i64::MAX as u64);
            let lim_hi = self.fresh_tmp();
            self.emit(format!("{lim_hi} = i64.add {imax}, {r_ssa}"));
            let o2 = self.fresh_tmp();
            self.emit(format!("{o2} = i64.sgt {l_ssa}, {lim_hi}"));
            self.emit(format!("{ovf} = copy {o2}"));
            self.indent = self.indent.saturating_sub(1);
            self.emit("}");
            self.emit_trap_if(&ovf, CHECKED_ERR_ARITH_OVERFLOW);
            let diff = self.fresh_tmp();
            self.emit(format!("{diff} = i64.sub {l_ssa}, {r_ssa}"));
            diff
        } else {
            let ovf = self.fresh_tmp();
            self.emit(format!("{ovf} = i64.ult {l_ssa}, {r_ssa}"));
            self.emit_trap_if(&ovf, CHECKED_ERR_ARITH_OVERFLOW);
            let diff = self.fresh_tmp();
            self.emit(format!("{diff} = i64.sub {l_ssa}, {r_ssa}"));
            self.emit_mask_for_type(diff, ty)
        }
    }

    fn emit_checked_mul(&mut self, l_ssa: &str, r_ssa: &str, ty: RustType) -> String {
        match ty {
            RustType::U8 | RustType::U32 => {
                let max_val = ty.width_mask().unwrap_or(u64::MAX);
                let max_c = self.emit_const(max_val);
                let prod = self.fresh_tmp();
                self.emit(format!("{prod} = i64.mul {l_ssa}, {r_ssa}"));
                let ovf = self.fresh_tmp();
                self.emit(format!("{ovf} = i64.ugt {prod}, {max_c}"));
                self.emit_trap_if(&ovf, CHECKED_ERR_ARITH_OVERFLOW);
                self.emit_mask_for_type(prod, ty)
            }
            RustType::I64 => {
                let z = self.emit_const(0);
                let a_neg = self.fresh_tmp();
                self.emit(format!("{a_neg} = i64.slt {l_ssa}, {z}"));
                let b_neg = self.fresh_tmp();
                self.emit(format!("{b_neg} = i64.slt {r_ssa}, {z}"));
                let res_neg = self.fresh_tmp();
                self.emit(format!("{res_neg} = i64.xor {a_neg}, {b_neg}"));

                let mag_a = self.fresh_tmp();
                self.emit(format!("let mut {mag_a} = copy {l_ssa}"));
                self.emit(format!("if {a_neg} {{"));
                self.indent = self.indent.saturating_add(1);
                let na = self.fresh_tmp();
                self.emit(format!("{na} = i64.sub {z}, {l_ssa}"));
                self.emit(format!("{mag_a} = copy {na}"));
                self.indent = self.indent.saturating_sub(1);
                self.emit("}");

                let mag_b = self.fresh_tmp();
                self.emit(format!("let mut {mag_b} = copy {r_ssa}"));
                self.emit(format!("if {b_neg} {{"));
                self.indent = self.indent.saturating_add(1);
                let nb = self.fresh_tmp();
                self.emit(format!("{nb} = i64.sub {z}, {r_ssa}"));
                self.emit(format!("{mag_b} = copy {nb}"));
                self.indent = self.indent.saturating_sub(1);
                self.emit("}");

                let u64_ovf = self.emit_u64_mul_overflow(&mag_a, &mag_b);
                let mag_prod = self.fresh_tmp();
                self.emit(format!("{mag_prod} = i64.mul {mag_a}, {mag_b}"));

                let imax_c = self.emit_const(i64::MAX as u64);
                let limit = self.fresh_tmp();
                self.emit(format!("let mut {limit} = copy {imax_c}"));
                self.emit(format!("if {res_neg} {{"));
                self.indent = self.indent.saturating_add(1);
                let imin_mag = self.emit_const(i64::MIN as u64);
                self.emit(format!("{limit} = copy {imin_mag}"));
                self.indent = self.indent.saturating_sub(1);
                self.emit("}");

                let sign_ovf = self.fresh_tmp();
                self.emit(format!("{sign_ovf} = i64.ugt {mag_prod}, {limit}"));
                let ovf = self.fresh_tmp();
                self.emit(format!("{ovf} = i64.or {u64_ovf}, {sign_ovf}"));
                self.emit_trap_if(&ovf, CHECKED_ERR_ARITH_OVERFLOW);

                let prod = self.fresh_tmp();
                self.emit(format!("{prod} = i64.mul {l_ssa}, {r_ssa}"));
                prod
            }
            RustType::U64 | RustType::Bool | RustType::SliceU8 | RustType::MutSliceU8 => {
                let ovf = self.emit_u64_mul_overflow(l_ssa, r_ssa);
                self.emit_trap_if(&ovf, CHECKED_ERR_ARITH_OVERFLOW);
                let prod = self.fresh_tmp();
                self.emit(format!("{prod} = i64.mul {l_ssa}, {r_ssa}"));
                prod
            }
        }
    }

    /// Emits a pre-wrap mathematical bounds check `idx + width <= extent` returning `1` iff in bounds.
    fn emit_checked_in_bounds(
        &mut self,
        bound: &CheckedBufBound,
        idx_ssa: &str,
        width: u64,
    ) -> String {
        match bound {
            CheckedBufBound::ConstBytes(ext) => {
                if *ext < width {
                    self.emit_const(0)
                } else if width == 1 {
                    let ext_c = self.emit_const(*ext);
                    let ok = self.fresh_tmp();
                    self.emit(format!("{ok} = i64.ult {idx_ssa}, {ext_c}"));
                    ok
                } else {
                    let max_off = self.emit_const(ext.saturating_sub(width));
                    let ok = self.fresh_tmp();
                    self.emit(format!("{ok} = i64.ule {idx_ssa}, {max_off}"));
                    ok
                }
            }
            CheckedBufBound::SliceParam { len_ssa, max_len } => {
                let max_c = self.emit_const(*max_len);
                let len_ok = self.fresh_tmp();
                self.emit(format!("{len_ok} = i64.ule {len_ssa}, {max_c}"));
                if width == 1 {
                    let off_ok = self.fresh_tmp();
                    self.emit(format!("{off_ok} = i64.ult {idx_ssa}, {len_ssa}"));
                    let ok = self.fresh_tmp();
                    self.emit(format!("{ok} = i64.and {len_ok}, {off_ok}"));
                    ok
                } else {
                    let w_c = self.emit_const(width);
                    let has_room = self.fresh_tmp();
                    self.emit(format!("{has_room} = i64.uge {len_ssa}, {w_c}"));
                    let rem = self.fresh_tmp();
                    self.emit(format!("{rem} = i64.sub {len_ssa}, {w_c}"));
                    let off_ok = self.fresh_tmp();
                    self.emit(format!("{off_ok} = i64.ule {idx_ssa}, {rem}"));
                    let t1 = self.fresh_tmp();
                    self.emit(format!("{t1} = i64.and {len_ok}, {has_room}"));
                    let ok = self.fresh_tmp();
                    self.emit(format!("{ok} = i64.and {t1}, {off_ok}"));
                    ok
                }
            }
            CheckedBufBound::WritableTable {
                cap_ssa,
                stride,
                max_cap,
            } => {
                let max_c = self.emit_const(*max_cap);
                let cap_ok = self.fresh_tmp();
                self.emit(format!("{cap_ok} = i64.ule {cap_ssa}, {max_c}"));
                let stride_c = self.emit_const(*stride);
                let ext = self.fresh_tmp();
                self.emit(format!("{ext} = i64.mul {cap_ssa}, {stride_c}"));
                if width == 1 {
                    let off_ok = self.fresh_tmp();
                    self.emit(format!("{off_ok} = i64.ult {idx_ssa}, {ext}"));
                    let ok = self.fresh_tmp();
                    self.emit(format!("{ok} = i64.and {cap_ok}, {off_ok}"));
                    ok
                } else {
                    let w_c = self.emit_const(width);
                    let has_room = self.fresh_tmp();
                    self.emit(format!("{has_room} = i64.uge {ext}, {w_c}"));
                    let rem = self.fresh_tmp();
                    self.emit(format!("{rem} = i64.sub {ext}, {w_c}"));
                    let off_ok = self.fresh_tmp();
                    self.emit(format!("{off_ok} = i64.ule {idx_ssa}, {rem}"));
                    let t1 = self.fresh_tmp();
                    self.emit(format!("{t1} = i64.and {cap_ok}, {has_room}"));
                    let ok = self.fresh_tmp();
                    self.emit(format!("{ok} = i64.and {t1}, {off_ok}"));
                    ok
                }
            }
        }
    }

    /// Emits a pre-wrap mathematical loop-hoisted bounds predicate guaranteeing that
    /// for EVERY `0 <= i < end_ssa`, `i + width <= extent` holds without overflow.
    fn emit_hoisted_for_bound_ok(
        &mut self,
        bound: &CheckedBufBound,
        end_ssa: &str,
        width: u64,
    ) -> String {
        match bound {
            CheckedBufBound::ConstBytes(ext) => {
                if *ext < width {
                    let z = self.emit_const(0);
                    let ok = self.fresh_tmp();
                    self.emit(format!("{ok} = i64.eq {end_ssa}, {z}"));
                    ok
                } else if width == 1 {
                    let ext_c = self.emit_const(*ext);
                    let ok = self.fresh_tmp();
                    self.emit(format!("{ok} = i64.ule {end_ssa}, {ext_c}"));
                    ok
                } else {
                    // Since ext >= width and ext < 2^62, ext - width + 1 never overflows:
                    // end == 0 => 0 <= ext - width + 1 (true);
                    // end >= 1 => end - 1 <= ext - width iff end <= ext - width + 1.
                    let max_end = ext.saturating_sub(width).saturating_add(1);
                    let max_c = self.emit_const(max_end);
                    let ok = self.fresh_tmp();
                    self.emit(format!("{ok} = i64.ule {end_ssa}, {max_c}"));
                    ok
                }
            }
            CheckedBufBound::SliceParam { len_ssa, max_len } => {
                let z = self.emit_const(0);
                let end_zero = self.fresh_tmp();
                self.emit(format!("{end_zero} = i64.eq {end_ssa}, {z}"));
                let max_c = self.emit_const(*max_len);
                let len_ok = self.fresh_tmp();
                self.emit(format!("{len_ok} = i64.ule {len_ssa}, {max_c}"));
                if width == 1 {
                    let end_ok = self.fresh_tmp();
                    self.emit(format!("{end_ok} = i64.ule {end_ssa}, {len_ssa}"));
                    let nonempty_ok = self.fresh_tmp();
                    self.emit(format!("{nonempty_ok} = i64.and {len_ok}, {end_ok}"));
                    let ok = self.fresh_tmp();
                    self.emit(format!("{ok} = i64.or {end_zero}, {nonempty_ok}"));
                    ok
                } else {
                    let one = self.emit_const(1);
                    let w_c = self.emit_const(width);
                    let has_room = self.fresh_tmp();
                    self.emit(format!("{has_room} = i64.uge {len_ssa}, {w_c}"));
                    let rem = self.fresh_tmp();
                    self.emit(format!("{rem} = i64.sub {len_ssa}, {w_c}"));
                    let end_m1 = self.fresh_tmp();
                    self.emit(format!("{end_m1} = i64.sub {end_ssa}, {one}"));
                    let fits = self.fresh_tmp();
                    self.emit(format!("{fits} = i64.ule {end_m1}, {rem}"));
                    let t1 = self.fresh_tmp();
                    self.emit(format!("{t1} = i64.and {len_ok}, {has_room}"));
                    let nonempty_ok = self.fresh_tmp();
                    self.emit(format!("{nonempty_ok} = i64.and {t1}, {fits}"));
                    let ok = self.fresh_tmp();
                    self.emit(format!("{ok} = i64.or {end_zero}, {nonempty_ok}"));
                    ok
                }
            }
            CheckedBufBound::WritableTable {
                cap_ssa,
                stride,
                max_cap,
            } => {
                let z = self.emit_const(0);
                let end_zero = self.fresh_tmp();
                self.emit(format!("{end_zero} = i64.eq {end_ssa}, {z}"));
                let max_c = self.emit_const(*max_cap);
                let cap_ok = self.fresh_tmp();
                self.emit(format!("{cap_ok} = i64.ule {cap_ssa}, {max_c}"));
                let stride_c = self.emit_const(*stride);
                let ext = self.fresh_tmp();
                self.emit(format!("{ext} = i64.mul {cap_ssa}, {stride_c}"));
                if width == 1 {
                    let end_ok = self.fresh_tmp();
                    self.emit(format!("{end_ok} = i64.ule {end_ssa}, {ext}"));
                    let nonempty_ok = self.fresh_tmp();
                    self.emit(format!("{nonempty_ok} = i64.and {cap_ok}, {end_ok}"));
                    let ok = self.fresh_tmp();
                    self.emit(format!("{ok} = i64.or {end_zero}, {nonempty_ok}"));
                    ok
                } else {
                    let one = self.emit_const(1);
                    let w_c = self.emit_const(width);
                    let has_room = self.fresh_tmp();
                    self.emit(format!("{has_room} = i64.uge {ext}, {w_c}"));
                    let rem = self.fresh_tmp();
                    self.emit(format!("{rem} = i64.sub {ext}, {w_c}"));
                    let end_m1 = self.fresh_tmp();
                    self.emit(format!("{end_m1} = i64.sub {end_ssa}, {one}"));
                    let fits = self.fresh_tmp();
                    self.emit(format!("{fits} = i64.ule {end_m1}, {rem}"));
                    let t1 = self.fresh_tmp();
                    self.emit(format!("{t1} = i64.and {cap_ok}, {has_room}"));
                    let nonempty_ok = self.fresh_tmp();
                    self.emit(format!("{nonempty_ok} = i64.and {t1}, {fits}"));
                    let ok = self.fresh_tmp();
                    self.emit(format!("{ok} = i64.or {end_zero}, {nonempty_ok}"));
                    ok
                }
            }
        }
    }

    fn emit_checked_buf_load(
        &mut self,
        access: CheckedBufAccess<'_>,
    ) -> Result<String, TranspileError> {
        let CheckedBufAccess {
            buf_name,
            buf_ssa,
            idx_ssa,
            op_name: load_op,
            width,
            span,
        } = access;
        if self
            .hoisted_reads
            .get(&(buf_name.to_string(), idx_ssa.to_string()))
            .is_some_and(|&max_w| width <= max_w)
        {
            let dst = self.fresh_tmp();
            self.emit(format!("{dst} = {load_op} {buf_ssa}, {idx_ssa}"));
            return Ok(dst);
        }
        let bound = self.read_bounds.get(buf_name).cloned().ok_or_else(|| {
            TranspileError::with_span(
                "E_R2N_CHECKED_MISSING_BUF_BOUND",
                span,
                format!(
                    "`--dialect=checked` requires an explicit `@pre` extent for buffer `{buf_name}`"
                ),
            )
            .with_hint(
                "add `@pre readable_const <arg_idx> <bytes>`, `@pre writable_const <arg_idx> <bytes>`, or `@pre readable_slice <ptr_arg> <len_arg> <max_len>`",
            )
        })?;
        let in_bounds = self.emit_checked_in_bounds(&bound, idx_ssa, width);
        let not_trapped = self.emit_not_trapped();
        let do_load = self.fresh_tmp();
        self.emit(format!("{do_load} = i64.and {not_trapped}, {in_bounds}"));
        let rz = self.ret_zero_ssa.clone();
        let dst = self.fresh_tmp();
        self.emit(format!("let mut {dst} = copy {rz}"));
        self.emit(format!("if {do_load} {{"));
        self.indent = self.indent.saturating_add(1);
        let loaded = self.fresh_tmp();
        self.emit(format!("{loaded} = {load_op} {buf_ssa}, {idx_ssa}"));
        self.emit(format!("{dst} = copy {loaded}"));
        self.indent = self.indent.saturating_sub(1);
        self.emit("} else {");
        self.indent = self.indent.saturating_add(1);
        self.emit(format!("if {not_trapped} {{"));
        self.indent = self.indent.saturating_add(1);
        let err_ssa = self.emit_const(CHECKED_ERR_INDEX_OOB as u64);
        let one = self.emit_const(1);
        let rv = self.ret_val_ssa.clone();
        let rf = self.ret_flag_ssa.clone();
        self.emit(format!("{rv} = copy {err_ssa}"));
        self.emit(format!("{rf} = copy {one}"));
        self.indent = self.indent.saturating_sub(1);
        self.emit("}");
        self.indent = self.indent.saturating_sub(1);
        self.emit("}");
        Ok(dst)
    }

    fn emit_checked_buf_store(
        &mut self,
        access: CheckedBufAccess<'_>,
        val_ssa: &str,
    ) -> Result<(), TranspileError> {
        let CheckedBufAccess {
            buf_name,
            buf_ssa,
            idx_ssa,
            op_name: store_op,
            width,
            span,
        } = access;
        if self
            .hoisted_writes
            .get(&(buf_name.to_string(), idx_ssa.to_string()))
            .is_some_and(|&max_w| width <= max_w)
        {
            self.emit(format!("{store_op} {buf_ssa}, {idx_ssa}, {val_ssa}"));
            return Ok(());
        }
        let bound = self.write_bounds.get(buf_name).cloned().ok_or_else(|| {
            TranspileError::with_span(
                "E_R2N_CHECKED_MISSING_BUF_BOUND",
                span,
                format!(
                    "`--dialect=checked` requires an explicit writable `@pre` extent for buffer `{buf_name}`"
                ),
            )
            .with_hint(
                "add `@pre writable_const <arg_idx> <bytes>` or `@pre writable_table <ptr_arg> <cap_arg> <stride> <max_cap>`",
            )
        })?;
        let in_bounds = self.emit_checked_in_bounds(&bound, idx_ssa, width);
        let not_trapped = self.emit_not_trapped();
        let do_store = self.fresh_tmp();
        self.emit(format!("{do_store} = i64.and {not_trapped}, {in_bounds}"));
        self.emit(format!("if {do_store} {{"));
        self.indent = self.indent.saturating_add(1);
        self.emit(format!("{store_op} {buf_ssa}, {idx_ssa}, {val_ssa}"));
        self.indent = self.indent.saturating_sub(1);
        self.emit("} else {");
        self.indent = self.indent.saturating_add(1);
        self.emit(format!("if {not_trapped} {{"));
        self.indent = self.indent.saturating_add(1);
        let err_ssa = self.emit_const(CHECKED_ERR_INDEX_OOB as u64);
        let one = self.emit_const(1);
        let rv = self.ret_val_ssa.clone();
        let rf = self.ret_flag_ssa.clone();
        self.emit(format!("{rv} = copy {err_ssa}"));
        self.emit(format!("{rf} = copy {one}"));
        self.indent = self.indent.saturating_sub(1);
        self.emit("}");
        self.indent = self.indent.saturating_sub(1);
        self.emit("}");
        Ok(())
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
                        if self.is_checked() {
                            let imin = self.emit_const(i64::MIN as u64);
                            let ovf = self.fresh_tmp();
                            self.emit(format!("{ovf} = i64.eq {v}, {imin}"));
                            self.emit_trap_if(&ovf, CHECKED_ERR_ARITH_OVERFLOW);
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
                if self.is_checked() {
                    let dst = self.emit_checked_buf_load(CheckedBufAccess {
                        buf_name: buf,
                        buf_ssa: &buf_ssa,
                        idx_ssa: &idx_ssa,
                        op_name: "buf.load.u8",
                        width: 1,
                        span: *span,
                    })?;
                    return Ok((dst, ExprType::Concrete(RustType::U8)));
                }
                let dst = self.fresh_tmp();
                self.emit(format!("{dst} = buf.load.u8 {buf_ssa}, {idx_ssa}"));
                Ok((dst, ExprType::Concrete(RustType::U8)))
            }
            RustExpr::HelperCall { name, args, span } => {
                let (load_op, out_ty, width) = match name.as_str() {
                    "read_u8" => ("buf.load.u8", RustType::U8, 1u64),
                    "read_u16_le" => ("buf.load.u16", RustType::U64, 2u64),
                    "read_u16_be" => ("buf.load_be.u16", RustType::U64, 2u64),
                    "read_u32_le" => ("buf.load.u32", RustType::U32, 4u64),
                    "read_u32_be" => ("buf.load_be.u32", RustType::U32, 4u64),
                    "read_u64_le" => ("buf.load.u64", RustType::U64, 8u64),
                    "read_u64_be" => ("buf.load_be.u64", RustType::U64, 8u64),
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
                let (buf_name, buf_ssa) = match &args[0] {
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
                        (bname.clone(), binfo.ssa_name.clone())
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
                if self.is_checked() {
                    let dst = self.emit_checked_buf_load(CheckedBufAccess {
                        buf_name: &buf_name,
                        buf_ssa: &buf_ssa,
                        idx_ssa: &off_ssa,
                        op_name: load_op,
                        width,
                        span: *span,
                    })?;
                    return Ok((dst, ExprType::Concrete(out_ty)));
                }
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
                    let eval_rhs = if self.is_checked() {
                        let nt = self.emit_not_trapped();
                        let g = self.fresh_tmp();
                        self.emit(format!("{g} = i64.and {lb}, {nt}"));
                        g
                    } else {
                        lb
                    };
                    self.emit(format!("if {eval_rhs} {{"));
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
                    let eval_rhs = if self.is_checked() {
                        let nt = self.emit_not_trapped();
                        let g = self.fresh_tmp();
                        self.emit(format!("{g} = i64.and {l_false}, {nt}"));
                        g
                    } else {
                        l_false
                    };
                    self.emit(format!("if {eval_rhs} {{"));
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
                        if self.is_checked() {
                            let w_c = self.emit_const(u64::from(bits));
                            let ovf = self.fresh_tmp();
                            self.emit(format!("{ovf} = i64.uge {r_ssa}, {w_c}"));
                            self.emit_trap_if(&ovf, CHECKED_ERR_ARITH_OVERFLOW);
                        }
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
                        if self.is_checked() {
                            let w_c = self.emit_const(u64::from(bits));
                            let ovf = self.fresh_tmp();
                            self.emit(format!("{ovf} = i64.uge {r_ssa}, {w_c}"));
                            self.emit_trap_if(&ovf, CHECKED_ERR_ARITH_OVERFLOW);
                        }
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
                if self.is_checked() {
                    match op {
                        BinOp::Add => {
                            let res = self.emit_checked_add(&l_ssa, &r_ssa, common_ty);
                            return Ok((res, ExprType::Concrete(common_ty)));
                        }
                        BinOp::Sub => {
                            let res = self.emit_checked_sub(&l_ssa, &r_ssa, common_ty);
                            return Ok((res, ExprType::Concrete(common_ty)));
                        }
                        BinOp::Mul => {
                            let res = self.emit_checked_mul(&l_ssa, &r_ssa, common_ty);
                            return Ok((res, ExprType::Concrete(common_ty)));
                        }
                        _ => {}
                    }
                }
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
                let checked = self.is_checked();
                if checked {
                    let nt = self.emit_not_trapped();
                    self.emit(format!("if {nt} {{"));
                    self.indent = self.indent.saturating_add(1);
                }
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
                if checked {
                    self.indent = self.indent.saturating_sub(1);
                    self.emit("}");
                }
                let unified = resolve_binary_scalar_type(t_ty, e_ty, *span, "if-expression branches")?;
                Ok((dst, ExprType::Concrete(unified)))
            }
            RustExpr::StructLit {
                struct_name: _,
                fields: _,
                span,
            } => Err(TranspileError::with_span(
                "E_R2N_TYPE",
                *span,
                "POD struct literal cannot be used directly as a scalar expression; bind it to a local or access a field",
            )),
            RustExpr::FieldAccess { base, field, span } => match base.as_ref() {
                RustExpr::Var { name, span: bspan } => {
                    let sinfo = self.struct_vars.get(name).ok_or_else(|| {
                        TranspileError::with_span(
                            "E_R2N_TYPE",
                            *bspan,
                            format!("variable `{name}` is not a POD struct"),
                        )
                    })?;
                    let finfo = sinfo.fields.get(field).ok_or_else(|| {
                        TranspileError::with_span(
                            "E_R2N_UNKNOWN_FIELD",
                            *span,
                            format!("struct `{}` has no field `{field}`", sinfo.struct_name),
                        )
                    })?;
                    Ok((finfo.ssa_name.clone(), ExprType::Concrete(finfo.ty)))
                }
                RustExpr::StructLit {
                    struct_name,
                    fields,
                    span: lit_span,
                } => {
                    let field_map = self.lower_struct_lit_values(struct_name, fields, *lit_span)?;
                    let (fssa, fty) = field_map.get(field).cloned().ok_or_else(|| {
                        TranspileError::with_span(
                            "E_R2N_UNKNOWN_FIELD",
                            *span,
                            format!("struct `{struct_name}` has no field `{field}`"),
                        )
                    })?;
                    Ok((fssa, ExprType::Concrete(fty)))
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
                let (scrut_ssa, _) = self.lower_expr(scrutinee)?;
                let zero = self.emit_const(0);
                let dst = self.fresh_tmp();
                self.emit(format!("let mut {dst} = copy {zero}"));
                let checked = self.is_checked();
                if checked {
                    let nt = self.emit_not_trapped();
                    self.emit(format!("if {nt} {{"));
                    self.indent = self.indent.saturating_add(1);
                }
                let out_ty = self.lower_match_expr_arms(&scrut_ssa, arms, &dst, *span)?;
                if checked {
                    self.indent = self.indent.saturating_sub(1);
                    self.emit("}");
                }
                Ok((dst, ExprType::Concrete(out_ty)))
            }
        }
    }

    fn emit_pattern_cond(&mut self, scrut_ssa: &str, pattern: &MatchPattern) -> Option<String> {
        match pattern {
            MatchPattern::Wildcard { span: _ } => None,
            MatchPattern::Ints(atoms) => {
                let mut acc: Option<String> = None;
                for atom in atoms {
                    let c = self.emit_const(atom.bits);
                    let eq = self.fresh_tmp();
                    self.emit(format!("{eq} = i64.eq {scrut_ssa}, {c}"));
                    acc = match acc {
                        None => Some(eq),
                        Some(prev) => {
                            let joined = self.fresh_tmp();
                            self.emit(format!("{joined} = i64.or {prev}, {eq}"));
                            Some(joined)
                        }
                    };
                }
                acc
            }
        }
    }

    fn lower_match_expr_arms(
        &mut self,
        scrut_ssa: &str,
        arms: &[MatchArmExpr],
        dst: &str,
        span: SourceSpan,
    ) -> Result<RustType, TranspileError> {
        let Some((first, rest)) = arms.split_first() else {
            return Err(TranspileError::with_span(
                "E_R2N_MATCH_NON_EXHAUSTIVE",
                span,
                "non-exhaustive `match` expression",
            ));
        };
        if let Some(cond_ssa) = self.emit_pattern_cond(scrut_ssa, &first.pattern) {
            self.emit(format!("if {cond_ssa} {{"));
            self.indent = self.indent.saturating_add(1);
            let (b_ssa, b_ty) = self.lower_expr(&first.body)?;
            self.emit(format!("{dst} = copy {b_ssa}"));
            self.indent = self.indent.saturating_sub(1);
            self.emit("} else {");
            self.indent = self.indent.saturating_add(1);
            let r_ty = self.lower_match_expr_arms(scrut_ssa, rest, dst, span)?;
            self.indent = self.indent.saturating_sub(1);
            self.emit("}");
            resolve_binary_scalar_type(
                b_ty,
                ExprType::Concrete(r_ty),
                span,
                "match-expression arms",
            )
        } else {
            let (b_ssa, b_ty) = self.lower_expr(&first.body)?;
            self.emit(format!("{dst} = copy {b_ssa}"));
            Ok(b_ty.default_concrete())
        }
    }

    fn lower_match_stmt_arms(
        &mut self,
        scrut_ssa: &str,
        arms: &[MatchArmStmt],
    ) -> Result<(), TranspileError> {
        let Some((first, rest)) = arms.split_first() else {
            return Ok(());
        };
        if let Some(cond_ssa) = self.emit_pattern_cond(scrut_ssa, &first.pattern) {
            self.emit(format!("if {cond_ssa} {{"));
            self.indent = self.indent.saturating_add(1);
            let saved_vars = self.vars.clone();
            let saved_structs = self.struct_vars.clone();
            let _ = self.lower_stmts(&first.body, false)?;
            self.vars = saved_vars.clone();
            self.struct_vars = saved_structs.clone();
            self.indent = self.indent.saturating_sub(1);
            self.emit("} else {");
            self.indent = self.indent.saturating_add(1);
            self.lower_match_stmt_arms(scrut_ssa, rest)?;
            self.vars = saved_vars;
            self.struct_vars = saved_structs;
            self.indent = self.indent.saturating_sub(1);
            self.emit("}");
        } else {
            let saved_vars = self.vars.clone();
            let saved_structs = self.struct_vars.clone();
            let _ = self.lower_stmts(&first.body, false)?;
            self.vars = saved_vars;
            self.struct_vars = saved_structs;
        }
        Ok(())
    }

    fn lower_struct_lit_values(
        &mut self,
        struct_name: &str,
        fields: &[(String, RustExpr, SourceSpan)],
        span: SourceSpan,
    ) -> Result<BTreeMap<String, (String, RustType)>, TranspileError> {
        let def = self.struct_defs.get(struct_name).cloned().ok_or_else(|| {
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
            let (raw_ssa, inferred_ety) = self.lower_expr(fexpr)?;
            if let ExprType::Concrete(inferred) = inferred_ety {
                check_compatible_signedness(
                    fdef.ty,
                    inferred,
                    *fspan,
                    "struct field initialization",
                )?;
            }
            let masked = self.emit_mask_for_type(raw_ssa, fdef.ty);
            out.insert(fname.clone(), (masked, fdef.ty));
        }
        Ok(out)
    }

    fn emit_assign_scalar(
        &mut self,
        target_ssa: &str,
        target_ty: RustType,
        op: AssignOp,
        val_ssa: String,
    ) {
        let checked = self.is_checked();
        match op {
            AssignOp::Assign => {
                let masked = self.emit_mask_for_type(val_ssa, target_ty);
                self.emit(format!("{target_ssa} = copy {masked}"));
            }
            AssignOp::AddAssign => {
                if checked {
                    let res = self.emit_checked_add(target_ssa, &val_ssa, target_ty);
                    self.emit(format!("{target_ssa} = copy {res}"));
                } else {
                    let tmp = self.fresh_tmp();
                    self.emit(format!("{tmp} = i64.add {target_ssa}, {val_ssa}"));
                    let masked = self.emit_mask_for_type(tmp, target_ty);
                    self.emit(format!("{target_ssa} = copy {masked}"));
                }
            }
            AssignOp::SubAssign => {
                if checked {
                    let res = self.emit_checked_sub(target_ssa, &val_ssa, target_ty);
                    self.emit(format!("{target_ssa} = copy {res}"));
                } else {
                    let tmp = self.fresh_tmp();
                    self.emit(format!("{tmp} = i64.sub {target_ssa}, {val_ssa}"));
                    let masked = self.emit_mask_for_type(tmp, target_ty);
                    self.emit(format!("{target_ssa} = copy {masked}"));
                }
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

    fn lower_stmts(
        &mut self,
        stmts: &[RustStmt],
        is_top_level: bool,
    ) -> Result<Option<String>, TranspileError> {
        let mut ret_ssa: Option<String> = None;
        let checked = self.is_checked();
        for (stmt_idx, stmt) in stmts.iter().enumerate() {
            if ret_ssa.is_some() {
                return Err(TranspileError::with_span(
                    "E_R2N_UNREACHABLE_AFTER_RET",
                    stmt.span(),
                    "unreachable statement after top-level `return`",
                ));
            }
            let stmt_has_ret = !checked && self.early_ret_mode && stmt_contains_return(stmt);
            match stmt {
                RustStmt::Let {
                    name,
                    mutable,
                    ty,
                    init,
                    span,
                } => match init {
                    RustExpr::StructLit {
                        struct_name,
                        fields,
                        span: lit_span,
                    } => {
                        let def = self.struct_defs.get(struct_name).cloned().ok_or_else(|| {
                            TranspileError::with_span(
                                "E_R2N_UNKNOWN_STRUCT",
                                *lit_span,
                                format!("unknown POD struct `{struct_name}`"),
                            )
                        })?;
                        let mut field_infos = BTreeMap::new();
                        if checked {
                            let rz = self.ret_zero_ssa.clone();
                            for fdef in &def.fields {
                                let fssa = self.alloc_var_ssa(&format!("{name}__{}", fdef.name));
                                self.emit(format!("let mut {fssa} = copy {rz}"));
                                field_infos.insert(
                                    fdef.name.clone(),
                                    VarInfo {
                                        ssa_name: fssa,
                                        ty: fdef.ty,
                                        mutable: *mutable,
                                    },
                                );
                            }
                            let nt = self.emit_not_trapped();
                            self.emit(format!("if {nt} {{"));
                            self.indent = self.indent.saturating_add(1);
                            let lowered =
                                self.lower_struct_lit_values(struct_name, fields, *lit_span)?;
                            for fdef in &def.fields {
                                if let (Some(fi), Some((vssa, _))) =
                                    (field_infos.get(&fdef.name), lowered.get(&fdef.name))
                                {
                                    self.emit(format!("{} = copy {vssa}", fi.ssa_name));
                                }
                            }
                            self.indent = self.indent.saturating_sub(1);
                            self.emit("}");
                        } else {
                            let lowered =
                                self.lower_struct_lit_values(struct_name, fields, *lit_span)?;
                            for fdef in &def.fields {
                                let fssa = self.alloc_var_ssa(&format!("{name}__{}", fdef.name));
                                if let Some((vssa, _)) = lowered.get(&fdef.name) {
                                    if *mutable {
                                        self.emit(format!("let mut {fssa} = copy {vssa}"));
                                    } else {
                                        self.emit(format!("{fssa} = copy {vssa}"));
                                    }
                                }
                                field_infos.insert(
                                    fdef.name.clone(),
                                    VarInfo {
                                        ssa_name: fssa,
                                        ty: fdef.ty,
                                        mutable: *mutable,
                                    },
                                );
                            }
                        }
                        self.vars.remove(name);
                        self.struct_vars.insert(
                            name.clone(),
                            StructVarInfo {
                                struct_name: struct_name.clone(),
                                mutable: *mutable,
                                fields: field_infos,
                            },
                        );
                    }
                    RustExpr::Var {
                        name: src_name,
                        span: _,
                    } if self.struct_vars.contains_key(src_name) => {
                        let src_info = self.struct_vars.get(src_name).cloned().ok_or_else(|| {
                            TranspileError::with_span(
                                "E_R2N_UNDEF_VAR",
                                *span,
                                format!("undefined struct variable `{src_name}`"),
                            )
                        })?;
                        let mut field_infos = BTreeMap::new();
                        for (fname, src_f) in &src_info.fields {
                            let fssa = self.alloc_var_ssa(&format!("{name}__{fname}"));
                            if *mutable || checked {
                                self.emit(format!("let mut {fssa} = copy {}", src_f.ssa_name));
                            } else {
                                self.emit(format!("{fssa} = copy {}", src_f.ssa_name));
                            }
                            field_infos.insert(
                                fname.clone(),
                                VarInfo {
                                    ssa_name: fssa,
                                    ty: src_f.ty,
                                    mutable: *mutable,
                                },
                            );
                        }
                        self.vars.remove(name);
                        self.struct_vars.insert(
                            name.clone(),
                            StructVarInfo {
                                struct_name: src_info.struct_name,
                                mutable: *mutable,
                                fields: field_infos,
                            },
                        );
                    }
                    _ => {
                        let prim_ty = match ty {
                            Some(VarType::Prim(pt)) => Some(*pt),
                            Some(VarType::Struct(sname)) => {
                                return Err(TranspileError::with_span(
                                    "E_R2N_TYPE",
                                    *span,
                                    format!("expected struct `{sname}` initializer for `{name}`"),
                                ));
                            }
                            None => None,
                        };
                        if checked {
                            let ssa_name = self.alloc_var_ssa(name);
                            let rz = self.ret_zero_ssa.clone();
                            self.emit(format!("let mut {ssa_name} = copy {rz}"));
                            let nt = self.emit_not_trapped();
                            self.emit(format!("if {nt} {{"));
                            self.indent = self.indent.saturating_add(1);
                            let (raw_ssa, inferred_ety) = self.lower_expr(init)?;
                            let final_ty = match (prim_ty, inferred_ety) {
                                (Some(declared), ExprType::Concrete(inferred)) => {
                                    check_compatible_signedness(
                                        declared,
                                        inferred,
                                        *span,
                                        "variable initialization",
                                    )?;
                                    declared
                                }
                                (Some(declared), ExprType::UntypedInt) => declared,
                                (None, inferred) => inferred.default_concrete(),
                            };
                            let val_ssa = self.emit_mask_for_type(raw_ssa, final_ty);
                            self.emit(format!("{ssa_name} = copy {val_ssa}"));
                            self.indent = self.indent.saturating_sub(1);
                            self.emit("}");
                            self.struct_vars.remove(name);
                            self.vars.insert(
                                name.clone(),
                                VarInfo {
                                    ssa_name,
                                    ty: final_ty,
                                    mutable: *mutable,
                                },
                            );
                        } else {
                            let (raw_ssa, inferred_ety) = self.lower_expr(init)?;
                            let final_ty = match (prim_ty, inferred_ety) {
                                (Some(declared), ExprType::Concrete(inferred)) => {
                                    check_compatible_signedness(
                                        declared,
                                        inferred,
                                        *span,
                                        "variable initialization",
                                    )?;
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
                            self.struct_vars.remove(name);
                            self.vars.insert(
                                name.clone(),
                                VarInfo {
                                    ssa_name,
                                    ty: final_ty,
                                    mutable: *mutable,
                                },
                            );
                        }
                    }
                },
                RustStmt::LetUninit {
                    name,
                    mutable: _,
                    ty,
                    span,
                } => match ty {
                    VarType::Prim(pt) => {
                        let ssa_name = self.alloc_var_ssa(name);
                        if checked || self.early_ret_mode {
                            let rz = self.ret_zero_ssa.clone();
                            self.emit(format!("let mut {ssa_name} = copy {rz}"));
                        }
                        self.struct_vars.remove(name);
                        self.vars.insert(
                            name.clone(),
                            VarInfo {
                                ssa_name,
                                ty: *pt,
                                mutable: true,
                            },
                        );
                    }
                    VarType::Struct(sname) => {
                        let def = self.struct_defs.get(sname).cloned().ok_or_else(|| {
                            TranspileError::with_span(
                                "E_R2N_UNKNOWN_STRUCT",
                                *span,
                                format!("unknown POD struct `{sname}`"),
                            )
                        })?;
                        let mut field_infos = BTreeMap::new();
                        for fdef in &def.fields {
                            let fssa = self.alloc_var_ssa(&format!("{name}__{}", fdef.name));
                            if checked || self.early_ret_mode {
                                let rz = self.ret_zero_ssa.clone();
                                self.emit(format!("let mut {fssa} = copy {rz}"));
                            }
                            field_infos.insert(
                                fdef.name.clone(),
                                VarInfo {
                                    ssa_name: fssa,
                                    ty: fdef.ty,
                                    mutable: true,
                                },
                            );
                        }
                        self.vars.remove(name);
                        self.struct_vars.insert(
                            name.clone(),
                            StructVarInfo {
                                struct_name: sname.clone(),
                                mutable: true,
                                fields: field_infos,
                            },
                        );
                    }
                },
                RustStmt::Assign {
                    name,
                    op,
                    value,
                    span,
                } => {
                    if let Some(target_struct) = self.struct_vars.get(name).cloned() {
                        if !target_struct.mutable {
                            return Err(TranspileError::with_span(
                                "E_R2N_IMMUTABLE",
                                *span,
                                format!("cannot assign to immutable struct variable `{name}`"),
                            ));
                        }
                        if checked {
                            let nt = self.emit_not_trapped();
                            self.emit(format!("if {nt} {{"));
                            self.indent = self.indent.saturating_add(1);
                        }
                        match value {
                            RustExpr::StructLit {
                                struct_name,
                                fields,
                                span: lit_span,
                            } => {
                                let lowered =
                                    self.lower_struct_lit_values(struct_name, fields, *lit_span)?;
                                for (fname, finfo) in &target_struct.fields {
                                    if let Some((vssa, _)) = lowered.get(fname) {
                                        self.emit(format!("{} = copy {vssa}", finfo.ssa_name));
                                    }
                                }
                            }
                            RustExpr::Var {
                                name: src_name,
                                span: src_span,
                            } => {
                                let src_info =
                                    self.struct_vars.get(src_name).cloned().ok_or_else(|| {
                                        TranspileError::with_span(
                                            "E_R2N_TYPE",
                                            *src_span,
                                            format!("variable `{src_name}` is not a POD struct"),
                                        )
                                    })?;
                                for (fname, dst_f) in &target_struct.fields {
                                    if let Some(src_f) = src_info.fields.get(fname) {
                                        self.emit(format!(
                                            "{} = copy {}",
                                            dst_f.ssa_name, src_f.ssa_name
                                        ));
                                    }
                                }
                            }
                            _ => {
                                return Err(TranspileError::with_span(
                                    "E_R2N_TYPE",
                                    *span,
                                    format!("cannot assign scalar expression to POD struct `{name}`"),
                                ));
                            }
                        }
                        if checked {
                            self.indent = self.indent.saturating_sub(1);
                            self.emit("}");
                        }
                        continue;
                    }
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
                    if checked {
                        let nt = self.emit_not_trapped();
                        self.emit(format!("if {nt} {{"));
                        self.indent = self.indent.saturating_add(1);
                    }
                    let (val_ssa, val_ety) = self.lower_expr(value)?;
                    if let ExprType::Concrete(vt) = val_ety {
                        check_compatible_signedness(target_ty, vt, *span, "assignment")?;
                    }
                    self.emit_assign_scalar(&target_ssa, target_ty, *op, val_ssa);
                    if checked {
                        self.indent = self.indent.saturating_sub(1);
                        self.emit("}");
                    }
                }
                RustStmt::FieldAssign {
                    base,
                    field,
                    op,
                    value,
                    span,
                } => {
                    let sinfo = self.struct_vars.get(base).cloned().ok_or_else(|| {
                        TranspileError::with_span(
                            "E_R2N_TYPE",
                            *span,
                            format!("variable `{base}` is not a POD struct"),
                        )
                    })?;
                    if !sinfo.mutable {
                        return Err(TranspileError::with_span(
                            "E_R2N_IMMUTABLE",
                            *span,
                            format!("cannot mutate field `{base}.{field}` on immutable struct `{base}`"),
                        ));
                    }
                    let finfo = sinfo.fields.get(field).cloned().ok_or_else(|| {
                        TranspileError::with_span(
                            "E_R2N_UNKNOWN_FIELD",
                            *span,
                            format!("struct `{}` has no field `{field}`", sinfo.struct_name),
                        )
                    })?;
                    if checked {
                        let nt = self.emit_not_trapped();
                        self.emit(format!("if {nt} {{"));
                        self.indent = self.indent.saturating_add(1);
                    }
                    let (val_ssa, val_ety) = self.lower_expr(value)?;
                    if let ExprType::Concrete(vt) = val_ety {
                        check_compatible_signedness(finfo.ty, vt, *span, "field assignment")?;
                    }
                    self.emit_assign_scalar(&finfo.ssa_name, finfo.ty, *op, val_ssa);
                    if checked {
                        self.indent = self.indent.saturating_sub(1);
                        self.emit("}");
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
                    if checked {
                        let nt = self.emit_not_trapped();
                        self.emit(format!("if {nt} {{"));
                        self.indent = self.indent.saturating_add(1);
                        let (idx_ssa, _) = self.lower_expr(idx)?;
                        let (val_ssa, _) = self.lower_expr(value)?;
                        self.emit_checked_buf_store(
                            CheckedBufAccess {
                                buf_name: buf,
                                buf_ssa: &buf_ssa,
                                idx_ssa: &idx_ssa,
                                op_name: "buf.store.u8",
                                width: 1,
                                span: *span,
                            },
                            &val_ssa,
                        )?;
                        self.indent = self.indent.saturating_sub(1);
                        self.emit("}");
                    } else {
                        let (idx_ssa, _) = self.lower_expr(idx)?;
                        let (val_ssa, _) = self.lower_expr(value)?;
                        self.emit(format!("buf.store.u8 {buf_ssa}, {idx_ssa}, {val_ssa}"));
                    }
                }
                RustStmt::HelperStmt { name, args, span } => {
                    let (store_op, width) = match name.as_str() {
                        "write_u8" => ("buf.store.u8", 1u64),
                        "write_u16_le" => ("buf.store.u16", 2u64),
                        "write_u16_be" => ("buf.store_be.u16", 2u64),
                        "write_u32_le" => ("buf.store.u32", 4u64),
                        "write_u32_be" => ("buf.store_be.u32", 4u64),
                        "write_u64_le" => ("buf.store.u64", 8u64),
                        "write_u64_be" => ("buf.store_be.u64", 8u64),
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
                    let (buf_name, buf_ssa) = match &args[0] {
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
                            (bname.clone(), binfo.ssa_name.clone())
                        }
                        _ => {
                            return Err(TranspileError::with_span(
                                "E_R2N_TYPE",
                                *span,
                                format!("helper `{name}` arg 0 must be a mutable buffer parameter"),
                            ));
                        }
                    };
                    if checked {
                        let nt = self.emit_not_trapped();
                        self.emit(format!("if {nt} {{"));
                        self.indent = self.indent.saturating_add(1);
                        let (off_ssa, _) = self.lower_expr(&args[1])?;
                        let (val_ssa, _) = self.lower_expr(&args[2])?;
                        self.emit_checked_buf_store(
                            CheckedBufAccess {
                                buf_name: &buf_name,
                                buf_ssa: &buf_ssa,
                                idx_ssa: &off_ssa,
                                op_name: store_op,
                                width,
                                span: *span,
                            },
                            &val_ssa,
                        )?;
                        self.indent = self.indent.saturating_sub(1);
                        self.emit("}");
                    } else {
                        let (off_ssa, _) = self.lower_expr(&args[1])?;
                        let (val_ssa, _) = self.lower_expr(&args[2])?;
                        self.emit(format!("{store_op} {buf_ssa}, {off_ssa}, {val_ssa}"));
                    }
                }
                RustStmt::If {
                    cond,
                    then_body,
                    else_body,
                    span: _,
                } => {
                    if checked {
                        let nt = self.emit_not_trapped();
                        self.emit(format!("if {nt} {{"));
                        self.indent = self.indent.saturating_add(1);
                    }
                    let (cond_ssa, _) = self.lower_expr(cond)?;
                    if checked {
                        let nt_if = self.emit_not_trapped();
                        self.emit(format!("if {nt_if} {{"));
                        self.indent = self.indent.saturating_add(1);
                    }
                    self.emit(format!("if {cond_ssa} {{"));
                    self.indent = self.indent.saturating_add(1);
                    let saved_vars = self.vars.clone();
                    let saved_structs = self.struct_vars.clone();
                    let _ = self.lower_stmts(then_body, false)?;
                    self.vars = saved_vars.clone();
                    self.struct_vars = saved_structs.clone();
                    self.indent = self.indent.saturating_sub(1);
                    if else_body.is_empty() {
                        self.emit("}");
                    } else {
                        self.emit("} else {");
                        self.indent = self.indent.saturating_add(1);
                        let _ = self.lower_stmts(else_body, false)?;
                        self.vars = saved_vars;
                        self.struct_vars = saved_structs;
                        self.indent = self.indent.saturating_sub(1);
                        self.emit("}");
                    }
                    if checked {
                        self.indent = self.indent.saturating_sub(1);
                        self.emit("}");
                        self.indent = self.indent.saturating_sub(1);
                        self.emit("}");
                    }
                }
                RustStmt::Match {
                    scrutinee,
                    arms,
                    span: _,
                } => {
                    if checked {
                        let nt = self.emit_not_trapped();
                        self.emit(format!("if {nt} {{"));
                        self.indent = self.indent.saturating_add(1);
                    }
                    let (scrut_ssa, _) = self.lower_expr(scrutinee)?;
                    if checked {
                        let nt_m = self.emit_not_trapped();
                        self.emit(format!("if {nt_m} {{"));
                        self.indent = self.indent.saturating_add(1);
                    }
                    self.lower_match_stmt_arms(&scrut_ssa, arms)?;
                    if checked {
                        self.indent = self.indent.saturating_sub(1);
                        self.emit("}");
                        self.indent = self.indent.saturating_sub(1);
                        self.emit("}");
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
                    for inv in invariants {
                        self.emit(format!("// @invariant {}", inv.expr));
                    }
                    if checked {
                        let nt = self.emit_not_trapped();
                        self.emit(format!("if {nt} {{"));
                        self.indent = self.indent.saturating_add(1);
                    }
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
                    let is_signed_bound = resolved_iter_ty.is_signed();
                    if checked {
                        let nt_loop = self.emit_not_trapped();
                        self.emit(format!("if {nt_loop} {{"));
                        self.indent = self.indent.saturating_add(1);
                    }
                    if is_signed_bound {
                        // Guard signed loops (`for (int64_t i = 0; i < n; i++)`) with `n > 0`
                        // so negative `n` executes 0 iterations instead of wrapping to unsigned u64!
                        let zero = self.emit_const(0);
                        let pos = self.fresh_tmp();
                        self.emit(format!("{pos} = i64.sgt {end_ssa}, {zero}"));
                        self.emit(format!("if {pos} {{"));
                        self.indent = self.indent.saturating_add(1);
                    }

                    let read_keys: BTreeSet<String> = self.read_bounds.keys().cloned().collect();
                    let write_keys: BTreeSet<String> = self.write_bounds.keys().cloned().collect();
                    let hoist_plan = if checked {
                        Some(analyze_for_loop_hoistable_accesses(
                            iter,
                            body,
                            &read_keys,
                            &write_keys,
                        ))
                    } else {
                        None
                    };

                    if let Some(plan) = hoist_plan.filter(|p| !p.accesses.is_empty()) {
                        let mut hoisted_ok: Option<String> = None;
                        for acc in &plan.accesses {
                            let bound_opt = if acc.is_write {
                                self.write_bounds.get(&acc.buf_name).cloned()
                            } else {
                                self.read_bounds.get(&acc.buf_name).cloned()
                            };
                            if let Some(bound) = bound_opt {
                                let ok = self.emit_hoisted_for_bound_ok(&bound, &end_ssa, acc.width);
                                hoisted_ok = match hoisted_ok {
                                    None => Some(ok),
                                    Some(prev) => {
                                        let combined = self.fresh_tmp();
                                        self.emit(format!("{combined} = i64.and {prev}, {ok}"));
                                        Some(combined)
                                    }
                                };
                            }
                        }
                        let cond_ssa = hoisted_ok.unwrap_or_else(|| self.emit_const(1));
                        self.emit(format!("if {cond_ssa} {{"));
                        self.indent = self.indent.saturating_add(1);

                        let iter_ssa_fast = self.alloc_var_ssa(iter);
                        let saved_hoisted_reads = self.hoisted_reads.clone();
                        let saved_hoisted_writes = self.hoisted_writes.clone();
                        for acc in &plan.accesses {
                            let key = (acc.buf_name.clone(), iter_ssa_fast.clone());
                            if acc.is_write {
                                let entry = self.hoisted_writes.entry(key).or_insert(0);
                                *entry = (*entry).max(acc.width);
                            } else {
                                let entry = self.hoisted_reads.entry(key).or_insert(0);
                                *entry = (*entry).max(acc.width);
                            }
                        }
                        self.hoisted_bounds_count =
                            self.hoisted_bounds_count.saturating_add(plan.accesses.len());

                        self.emit(format!("for {iter_ssa_fast} in 0..{end_ssa} {{"));
                        self.indent = self.indent.saturating_add(1);
                        self.loop_depth = self.loop_depth.saturating_add(1);
                        let saved_vars = self.vars.clone();
                        let saved_structs = self.struct_vars.clone();
                        self.vars.insert(
                            iter.clone(),
                            VarInfo {
                                ssa_name: iter_ssa_fast,
                                ty: resolved_iter_ty,
                                mutable: false,
                            },
                        );
                        let _ = self.lower_stmts(body, false)?;
                        self.vars = saved_vars;
                        self.struct_vars = saved_structs;
                        self.loop_depth = self.loop_depth.saturating_sub(1);
                        self.indent = self.indent.saturating_sub(1);
                        self.emit("}");

                        self.hoisted_reads = saved_hoisted_reads;
                        self.hoisted_writes = saved_hoisted_writes;
                        self.indent = self.indent.saturating_sub(1);
                        self.emit("} else {");
                        self.indent = self.indent.saturating_add(1);
                        if plan.can_fast_trap_directly {
                            let z = self.emit_const(0);
                            let end_nz = self.fresh_tmp();
                            self.emit(format!("{end_nz} = i64.ne {end_ssa}, {z}"));
                            self.emit(format!("if {end_nz} {{"));
                            self.indent = self.indent.saturating_add(1);
                            let err_ssa = self.emit_const(CHECKED_ERR_INDEX_OOB as u64);
                            let one = self.emit_const(1);
                            let rv = self.ret_val_ssa.clone();
                            let rf = self.ret_flag_ssa.clone();
                            self.emit(format!("{rv} = copy {err_ssa}"));
                            self.emit(format!("{rf} = copy {one}"));
                            self.indent = self.indent.saturating_sub(1);
                            self.emit("}");
                        } else {
                            let iter_ssa_fb = self.alloc_var_ssa(iter);
                            self.emit(format!("for {iter_ssa_fb} in 0..{end_ssa} {{"));
                            self.indent = self.indent.saturating_add(1);
                            self.loop_depth = self.loop_depth.saturating_add(1);
                            let saved_vars = self.vars.clone();
                            let saved_structs = self.struct_vars.clone();
                            self.vars.insert(
                                iter.clone(),
                                VarInfo {
                                    ssa_name: iter_ssa_fb,
                                    ty: resolved_iter_ty,
                                    mutable: false,
                                },
                            );
                            let _ = self.lower_stmts(body, false)?;
                            self.vars = saved_vars;
                            self.struct_vars = saved_structs;
                            self.loop_depth = self.loop_depth.saturating_sub(1);
                            self.indent = self.indent.saturating_sub(1);
                            self.emit("}");
                        }
                        self.indent = self.indent.saturating_sub(1);
                        self.emit("}");
                    } else {
                        let iter_ssa = self.alloc_var_ssa(iter);
                        self.emit(format!("for {iter_ssa} in 0..{end_ssa} {{"));
                        self.indent = self.indent.saturating_add(1);
                        self.loop_depth = self.loop_depth.saturating_add(1);
                        let saved_vars = self.vars.clone();
                        let saved_structs = self.struct_vars.clone();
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
                        self.struct_vars = saved_structs;
                        self.loop_depth = self.loop_depth.saturating_sub(1);
                        self.indent = self.indent.saturating_sub(1);
                        self.emit("}");
                    }
                    if is_signed_bound {
                        self.indent = self.indent.saturating_sub(1);
                        self.emit("}");
                    }
                    if checked {
                        self.indent = self.indent.saturating_sub(1);
                        self.emit("}");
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
                    if checked {
                        let nt = self.emit_not_trapped();
                        self.emit(format!("if {nt} {{"));
                        self.indent = self.indent.saturating_add(1);
                        let one = self.emit_const(1);
                        self.emit(format!("break_if {one}"));
                        self.indent = self.indent.saturating_sub(1);
                        self.emit("}");
                    } else {
                        let one = self.emit_const(1);
                        self.emit(format!("break_if {one}"));
                    }
                }
                RustStmt::BreakIf { cond, span } => {
                    if self.loop_depth == 0 {
                        return Err(TranspileError::with_span(
                            "E_R2N_BREAK_OUTSIDE_LOOP",
                            *span,
                            "`break` is only permitted inside a `for` loop",
                        ));
                    }
                    if checked {
                        let nt = self.emit_not_trapped();
                        self.emit(format!("if {nt} {{"));
                        self.indent = self.indent.saturating_add(1);
                        let (cond_ssa, _) = self.lower_expr(cond)?;
                        self.emit(format!("break_if {cond_ssa}"));
                        self.indent = self.indent.saturating_sub(1);
                        self.emit("}");
                    } else {
                        let (cond_ssa, _) = self.lower_expr(cond)?;
                        self.emit(format!("break_if {cond_ssa}"));
                    }
                }
                RustStmt::Return { value, span } => {
                    if checked {
                        let nt = self.emit_not_trapped();
                        self.emit(format!("if {nt} {{"));
                        self.indent = self.indent.saturating_add(1);
                        let (val_ssa, _) = self.lower_expr(value)?;
                        let nt_after = self.emit_not_trapped();
                        self.emit(format!("if {nt_after} {{"));
                        self.indent = self.indent.saturating_add(1);
                        let rv = self.ret_val_ssa.clone();
                        let rf = self.ret_flag_ssa.clone();
                        self.emit(format!("{rv} = copy {val_ssa}"));
                        let one = self.emit_const(1);
                        self.emit(format!("{rf} = copy {one}"));
                        self.indent = self.indent.saturating_sub(1);
                        self.emit("}");
                        self.indent = self.indent.saturating_sub(1);
                        self.emit("}");
                        if self.loop_depth > 0 {
                            let rf = self.ret_flag_ssa.clone();
                            self.emit(format!("break_if {rf}"));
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
            if checked && self.loop_depth > 0 {
                let rf = self.ret_flag_ssa.clone();
                self.emit(format!("break_if {rf}"));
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

    fn lower_fn(mut self, func: &RustFn) -> Result<(String, usize), TranspileError> {
        for s in &func.structs {
            self.struct_defs.insert(s.name.clone(), s.clone());
        }
        // NOTE: `func.proof_hints` (`// @cut`, `// @model`) are 100% ERASED here and emit
        // ZERO comments, tokens, or instructions into the generated `.nssa`.
        match self.dialect {
            LoweringDialect::Strict => {
                self.lines.push(format!(
                    "// Generated deterministically by tools/noble-rust-to-nssa from `{}` (UNTRUSTED transpiler; TCB verifies ONLY this .nssa + frozen spec_id).",
                    func.name
                ));
            }
            LoweringDialect::CheckedScaffolding => {
                self.lines.push(format!(
                    "// Generated deterministically by tools/noble-rust-to-nssa from `{}` (UNTRUSTED one-way scaffolding; dialect=checked_scaffolding, scaffolding_only=true, authority_target=emitted_nssa_only).",
                    func.name
                ));
            }
        }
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
        if self.is_checked() {
            self.populate_checked_buf_bounds(func)?;
        }
        let needs_early = self.is_checked() || body_needs_early_return_lowering(&func.body);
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
        Ok((format!("{}\n", self.lines.join("\n")), self.hoisted_bounds_count))
    }
}

/// Transpile a pre-parsed [`RustFn`] (from Rust-subset or C-subset frontend) into canonical
/// `.nssa` using [`LoweringDialect::Strict`].
pub fn lower_parsed_fn_to_nssa(func: RustFn) -> Result<TranspileOutput, TranspileError> {
    lower_parsed_fn_to_nssa_with_dialect(func, LoweringDialect::Strict)
}

/// Transpile a pre-parsed [`RustFn`] (from Rust-subset or C-subset frontend) into canonical
/// `.nssa` under an explicit [`LoweringDialect`], run the fast contract & boundary pre-checker,
/// and verify immediately via `noble-ssa-ast`.
pub fn lower_parsed_fn_to_nssa_with_dialect(
    func: RustFn,
    dialect: LoweringDialect,
) -> Result<TranspileOutput, TranspileError> {
    let report = precheck_rust_fn_with_dialect(&func, dialect)?;
    let (nssa_source, hoisted_bounds_count) = Lowerer::new(dialect).lower_fn(&func)?;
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
        proof_hints: func.proof_hints,
        dialect,
        metadata: AuthoringMetadata::for_dialect(dialect),
        precheck_vectors_run: report.vectors_checked,
        hoisted_bounds_count,
    })
}

/// Transpile a clean pure Rust-subset function into canonical `.nssa` using [`LoweringDialect::Strict`].
pub fn transpile_rust_to_nssa(rust_src: &str) -> Result<TranspileOutput, TranspileError> {
    transpile_rust_to_nssa_with_dialect(rust_src, LoweringDialect::Strict)
}

/// Transpile a clean pure Rust-subset function into canonical `.nssa` under an explicit [`LoweringDialect`].
pub fn transpile_rust_to_nssa_with_dialect(
    rust_src: &str,
    dialect: LoweringDialect,
) -> Result<TranspileOutput, TranspileError> {
    let func = parse_rust_subset(rust_src)?;
    lower_parsed_fn_to_nssa_with_dialect(func, dialect)
}
