#![forbid(unsafe_code)]
//! Deterministic `Noble Core` -> `StoreWorld` `.nssa` Lowerer + `noble-ssa` Self-Check.

use std::collections::{BTreeMap, BTreeSet};

use noble_ssa::nssa_call_ir::CalleeRegistry;
use noble_ssa::nssa_store_world_ir::{
    parse_store_world_ssa_with_sw_store, StoreWorldCalleeStore,
};
use serde::Serialize;

use crate::ast::{
    compute_core_alpha_blake3, parse_noble_core, resolve_pre_arg_index, to_u64_bits, AccessStep,
    BareVariant, BinOp, CoreError, CoreErrorCode, CoreModule, Expr, FieldType, MatchArm,
    MatchPattern, MemAccess, ParamDef, ParamType, PreDirective, PrimType, Stmt, UnaryOp,
};

/// Serializable packed field metadata in compilation JSON output.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct FieldSummary {
    pub name: String,
    pub field_type: String,
    pub offset: usize,
    pub size: usize,
}

/// Serializable packed struct layout summary.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct StructSummary {
    pub name: String,
    pub size: usize,
    pub stride: usize,
    pub packed: bool,
    pub layout_blake3: String,
    pub fields: Vec<FieldSummary>,
}

/// Serializable enum summary.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct EnumSummary {
    pub name: String,
    pub variants: BTreeMap<String, i64>,
}

/// Raw lowered `.nssa` output prior to `noble-ssa` self-check.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LoweredNssa {
    pub fn_name: String,
    pub nssa: String,
    pub core_alpha_blake3: String,
    pub nssa_blake3: String,
    pub hoisted_consts: usize,
    pub line_count: usize,
    pub has_call_sw: bool,
    pub structs: BTreeMap<String, StructSummary>,
    pub enums: BTreeMap<String, EnumSummary>,
}

/// Full compiled and `noble-ssa`-validated compilation result.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct CompileOutput {
    pub status: &'static str,
    pub fn_name: String,
    pub core_blake3: String,
    pub core_alpha_blake3: String,
    pub nssa_blake3: String,
    pub ssa_canonical_blake3: String,
    pub stmt_count: usize,
    pub num_slots: usize,
    pub frame_bytes: usize,
    pub static_stack_bound_bytes: usize,
    pub hoisted_consts: usize,
    pub line_count: usize,
    pub validated_by_noble_ssa: bool,
    pub structs: BTreeMap<String, StructSummary>,
    pub enums: BTreeMap<String, EnumSummary>,
    #[serde(skip_serializing)]
    pub nssa: String,
}

fn format_nssa_imm(v: i128) -> String {
    if (-1_000_000_000..0).contains(&v) {
        return v.to_string();
    }
    let u = to_u64_bits(v);
    if u <= 0xFFFF {
        u.to_string()
    } else {
        format!("0x{u:X}")
    }
}

fn contains_any_return(stmts: &[Stmt]) -> bool {
    for stmt in stmts {
        match stmt {
            Stmt::Return { .. } => return true,
            Stmt::If {
                then_stmts,
                else_stmts,
                ..
            } => {
                if contains_any_return(then_stmts) || contains_any_return(else_stmts) {
                    return true;
                }
            }
            Stmt::For { body, .. } => {
                if contains_any_return(body) {
                    return true;
                }
            }
            Stmt::Match { arms, .. } => {
                if arms.iter().any(|arm| contains_any_return(&arm.body)) {
                    return true;
                }
            }
            Stmt::Let { .. } | Stmt::Assign { .. } | Stmt::Store { .. } | Stmt::ExprCall { .. } => {
            }
        }
    }
    false
}

fn has_nested_return(stmts: &[Stmt]) -> bool {
    for (idx, stmt) in stmts.iter().enumerate() {
        match stmt {
            Stmt::Return { .. } if idx + 1 != stmts.len() => return true,
            Stmt::If {
                then_stmts,
                else_stmts,
                ..
            } => {
                if contains_any_return(then_stmts) || contains_any_return(else_stmts) {
                    return true;
                }
            }
            Stmt::For { body, .. } => {
                if contains_any_return(body) {
                    return true;
                }
            }
            Stmt::Match { arms, .. } => {
                if arms.iter().any(|arm| contains_any_return(&arm.body)) {
                    return true;
                }
            }
            Stmt::Return { .. }
            | Stmt::Let { .. }
            | Stmt::Assign { .. }
            | Stmt::Store { .. }
            | Stmt::ExprCall { .. } => {}
        }
    }
    false
}

#[derive(Clone, Debug)]
struct ScopeEntry {
    ssa_name: String,
    is_param: bool,
    is_mut: bool,
    is_bool: bool,
}

#[derive(Clone, Debug)]
struct DynAccess {
    index_expr: Expr,
    stride: usize,
    count: usize,
}

#[derive(Clone, Debug)]
struct ResolvedMemAccess {
    base_ssa: String,
    width: PrimType,
    is_be: bool,
    static_offset: usize,
    dyn_access: Option<DynAccess>,
}

struct HoistedConst {
    name: String,
    imm_text: String,
}

struct HoistedPtrBase {
    name: String,
    base_ssa: String,
    off_const: String,
}

fn needs_early_return_guard(stmts: &[Stmt]) -> bool {
    for (idx, stmt) in stmts.iter().enumerate() {
        let has_following = idx + 1 < stmts.len();
        match stmt {
            Stmt::Return { .. } => {
                if has_following {
                    return true;
                }
            }
            Stmt::If {
                then_stmts,
                else_stmts,
                ..
            } => {
                if has_following
                    && (contains_any_return(then_stmts) || contains_any_return(else_stmts))
                {
                    return true;
                }
                if needs_early_return_guard(then_stmts) || needs_early_return_guard(else_stmts) {
                    return true;
                }
            }
            Stmt::For { body, .. } => {
                if contains_any_return(body) {
                    return true;
                }
            }
            Stmt::Match { arms, .. } => {
                if has_following && arms.iter().any(|arm| contains_any_return(&arm.body)) {
                    return true;
                }
                if arms.iter().any(|arm| needs_early_return_guard(&arm.body)) {
                    return true;
                }
            }
            Stmt::Let { .. } | Stmt::Assign { .. } | Stmt::Store { .. } | Stmt::ExprCall { .. } => {
            }
        }
    }
    false
}

struct Lowerer<'a> {
    module: &'a CoreModule,
    param_map: BTreeMap<String, (&'a ParamDef, String)>,
    param_extent_bytes: BTreeMap<usize, u64>,
    immutable_slots: BTreeSet<String>,
    const_map: BTreeMap<u64, usize>,
    const_order: Vec<HoistedConst>,
    ptr_base_map: BTreeMap<(String, usize), usize>,
    ptr_base_order: Vec<HoistedPtrBase>,
    temp_counter: usize,
    local_counter: usize,
    use_ret_slot: bool,
    use_has_ret_guard: bool,
    ret_var_name: Option<String>,
    has_call_sw: bool,
}

impl<'a> Lowerer<'a> {
    fn new(module: &'a CoreModule, param_extent_bytes: BTreeMap<usize, u64>) -> Self {
        let mut param_map = BTreeMap::new();
        let mut immutable_slots = BTreeSet::new();
        for p in &module.function.params {
            let ssa = format!("%{}", p.name);
            immutable_slots.insert(ssa.clone());
            param_map.insert(p.name.clone(), (p, ssa));
        }
        let use_ret_slot = has_nested_return(&module.function.body);
        let use_has_ret_guard = use_ret_slot && needs_early_return_guard(&module.function.body);
        Self {
            module,
            param_map,
            param_extent_bytes,
            immutable_slots,
            const_map: BTreeMap::new(),
            const_order: Vec::new(),
            ptr_base_map: BTreeMap::new(),
            ptr_base_order: Vec::new(),
            temp_counter: 0,
            local_counter: 0,
            use_ret_slot,
            use_has_ret_guard,
            ret_var_name: None,
            has_call_sw: false,
        }
    }

    fn intern_const(&mut self, val: i128) -> String {
        let key = to_u64_bits(val);
        if let Some(&idx) = self.const_map.get(&key) {
            return self.const_order[idx].name.clone();
        }
        let idx = self.const_order.len();
        let name = format!("%c{idx}");
        let imm_text = format_nssa_imm(val);
        self.const_order.push(HoistedConst {
            name: name.clone(),
            imm_text,
        });
        self.const_map.insert(key, idx);
        name
    }

    fn fresh_temp(&mut self) -> String {
        let id = self.temp_counter;
        self.temp_counter += 1;
        let name = format!("%t{id}");
        self.immutable_slots.insert(name.clone());
        name
    }

    fn fresh_local(&mut self, base_name: &str) -> String {
        let id = self.local_counter;
        self.local_counter += 1;
        format!("%v_{base_name}_{id}")
    }

    fn intern_ptr_base(&mut self, base_ssa: &str, static_offset: usize) -> String {
        if static_offset == 0 {
            return base_ssa.to_string();
        }
        let key = (base_ssa.to_string(), static_offset);
        if let Some(&idx) = self.ptr_base_map.get(&key) {
            return self.ptr_base_order[idx].name.clone();
        }
        let off_const = self.intern_const(static_offset as i128);
        let idx = self.ptr_base_order.len();
        let name = format!("%p{idx}");
        self.ptr_base_order.push(HoistedPtrBase {
            name: name.clone(),
            base_ssa: base_ssa.to_string(),
            off_const,
        });
        self.ptr_base_map.insert(key, idx);
        name
    }

    fn try_eval_const_expr(&self, expr: &Expr, scope: &BTreeMap<String, ScopeEntry>) -> Option<i128> {
        match expr {
            Expr::Num { value, .. } => Some(*value),
            Expr::Ident { name, .. } => {
                if scope.contains_key(name) {
                    return None;
                }
                if let Some(&v) = self.module.consts.get(name) {
                    return Some(v);
                }
                if let Some(BareVariant::Unique(v)) = self.module.bare_variants.get(name) {
                    return Some(*v);
                }
                None
            }
            Expr::Unary {
                op: UnaryOp::Neg,
                expr,
                ..
            } => self.try_eval_const_expr(expr, scope)?.checked_neg(),
            _ => None,
        }
    }

    fn is_boolean_expr(&self, expr: &Expr, scope: &BTreeMap<String, ScopeEntry>) -> bool {
        match expr {
            Expr::BinOp { op, .. } => op.is_boolean(),
            Expr::Unary {
                op: UnaryOp::LogNot,
                ..
            } => true,
            Expr::Ident { name, .. } => scope.get(name).is_some_and(|entry| entry.is_bool),
            _ => false,
        }
    }

    fn resolve_mem_access(
        &self,
        mem: &MemAccess,
        scope: &BTreeMap<String, ScopeEntry>,
    ) -> Result<ResolvedMemAccess, CoreError> {
        let Some(&(param, ref base_ssa)) = self.param_map.get(&mem.base) else {
            return Err(CoreError::new(
                CoreErrorCode::UnknownIdent,
                Some(mem.line),
                format!("unknown buffer identifier '{}'", mem.base),
            ));
        };
        if !param.is_buf {
            return Err(CoreError::new(
                CoreErrorCode::Parse,
                Some(mem.line),
                format!("memory access base '{}' is not a 'buf' parameter", mem.base),
            ));
        }

        let mut cur_ty: FieldType = match &param.ty {
            ParamType::RawBuf => FieldType::Prim(PrimType::U8),
            ParamType::Field(ft) => ft.clone(),
        };
        let mut static_offset = 0usize;
        let mut dyn_access: Option<DynAccess> = None;

        for step in &mem.steps {
            match step {
                AccessStep::Index(idx_expr) => {
                    let (elem_ty, count) = match &cur_ty {
                        FieldType::Arena { elem, count, .. } => ((**elem).clone(), *count),
                        FieldType::Struct { .. } | FieldType::Prim(_) => {
                            let elem_size = cur_ty.byte_size();
                            let declared =
                                self.param_extent_bytes.get(&param.index).copied().unwrap_or(0);
                            if (declared as usize) < static_offset.saturating_add(elem_size) {
                                return Err(CoreError::new(
                                    CoreErrorCode::OobArena,
                                    Some(mem.line),
                                    format!(
                                        "indexed buffer '%{}' requires @pre writable_const/readable_const >= {} bytes",
                                        param.name,
                                        static_offset.saturating_add(elem_size)
                                    ),
                                ));
                            }
                            let max_elems = ((declared as usize) - static_offset) / elem_size;
                            let pow2_count = if max_elems.is_power_of_two() {
                                max_elems
                            } else {
                                1usize << (usize::BITS - 1 - max_elems.leading_zeros())
                            };
                            (cur_ty.clone(), pow2_count)
                        }
                    };

                    if let Some(const_idx) = self.try_eval_const_expr(idx_expr, scope) {
                        if const_idx < 0 || const_idx >= count as i128 {
                            return Err(CoreError::new(
                                CoreErrorCode::OobArena,
                                Some(mem.line),
                                format!(
                                    "constant arena index {const_idx} out of bounds 0..{count}"
                                ),
                            ));
                        }
                        let byte_delta = (const_idx as usize)
                            .checked_mul(elem_ty.byte_size())
                            .ok_or_else(|| {
                                CoreError::new(
                                    CoreErrorCode::OobArena,
                                    Some(mem.line),
                                    "arena byte offset overflow",
                                )
                            })?;
                        static_offset = static_offset.checked_add(byte_delta).ok_or_else(|| {
                            CoreError::new(
                                CoreErrorCode::OobArena,
                                Some(mem.line),
                                "memory byte offset overflow",
                            )
                        })?;
                    } else {
                        if dyn_access.is_some() {
                            return Err(CoreError::new(
                                CoreErrorCode::Parse,
                                Some(mem.line),
                                "nested dynamic arena indexing is not supported in StoreWorld lowering",
                            ));
                        }
                        dyn_access = Some(DynAccess {
                            index_expr: idx_expr.clone(),
                            stride: elem_ty.byte_size(),
                            count,
                        });
                    }
                    cur_ty = elem_ty;
                }
                AccessStep::Field(field_name) => {
                    let FieldType::Struct { name: st_name, .. } = &cur_ty else {
                        return Err(CoreError::new(
                            CoreErrorCode::Parse,
                            Some(mem.line),
                            format!(
                                "cannot access field '.{field_name}' on non-struct type '{}'",
                                cur_ty.type_text()
                            ),
                        ));
                    };
                    let st = self.module.structs.get(st_name).ok_or_else(|| {
                        CoreError::new(
                            CoreErrorCode::UnknownIdent,
                            Some(mem.line),
                            format!("unknown struct '{st_name}'"),
                        )
                    })?;
                    let field = st.field(field_name).ok_or_else(|| {
                        CoreError::new(
                            CoreErrorCode::UnknownIdent,
                            Some(mem.line),
                            format!("struct '{st_name}' has no field '{field_name}'"),
                        )
                    })?;
                    static_offset = static_offset.checked_add(field.offset).ok_or_else(|| {
                        CoreError::new(
                            CoreErrorCode::OobArena,
                            Some(mem.line),
                            "field byte offset overflow",
                        )
                    })?;
                    cur_ty = field.ty.clone();
                }
            }
        }

        let FieldType::Prim(prim) = cur_ty else {
            return Err(CoreError::new(
                CoreErrorCode::Parse,
                Some(mem.line),
                format!(
                    "memory access must resolve to a primitive field (u8/u16/u32/u64/i64), got '{}'",
                    cur_ty.type_text()
                ),
            ));
        };

        // Fail closed if static/masked access exceeds declared @pre writable_const/readable_const extent!
        if let Some(&declared_bytes) = self.param_extent_bytes.get(&param.index) {
            let max_dyn_off = match &dyn_access {
                None => 0usize,
                Some(d) => {
                    let raw_max = d.count.saturating_sub(1).saturating_mul(d.stride);
                    if d.stride.is_power_of_two() && d.count.is_power_of_two() {
                        raw_max
                    } else {
                        raw_max.saturating_add(1).next_power_of_two().saturating_sub(1)
                    }
                }
            };
            let end_byte = (static_offset as u64)
                .saturating_add(max_dyn_off as u64)
                .saturating_add(prim.byte_size() as u64);
            if end_byte > declared_bytes {
                return Err(CoreError::new(
                    CoreErrorCode::OobArena,
                    Some(mem.line),
                    format!(
                        "access on '%{}' reaches byte {} which exceeds declared @pre extent {} bytes",
                        param.name, end_byte, declared_bytes
                    ),
                ));
            }
        }

        Ok(ResolvedMemAccess {
            base_ssa: base_ssa.clone(),
            width: prim,
            is_be: mem.is_be,
            static_offset,
            dyn_access,
        })
    }

    fn emit_mem_base_and_idx(
        &mut self,
        access: &ResolvedMemAccess,
        scope: &BTreeMap<String, ScopeEntry>,
        offset_cache: &mut BTreeMap<(String, usize, usize), String>,
        out: &mut Vec<String>,
        indent: &str,
    ) -> Result<(String, String), CoreError> {
        let Some(dyn_acc) = &access.dyn_access else {
            let idx_slot = self.intern_const(access.static_offset as i128);
            return Ok((access.base_ssa.clone(), idx_slot));
        };

        let idx_slot = self.lower_expr(&dyn_acc.index_expr, scope, offset_cache, out, indent)?;
        let cache_key = (idx_slot.clone(), dyn_acc.stride, dyn_acc.count);
        let elem_off_slot = if let Some(cached) = offset_cache.get(&cache_key) {
            cached.clone()
        } else {
            let slot = if dyn_acc.stride.is_power_of_two() && dyn_acc.count.is_power_of_two() {
                let sh = dyn_acc.stride.trailing_zeros() as i128;
                let mask = ((dyn_acc.count - 1) * dyn_acc.stride) as i128;
                if sh == 0 {
                    let dst = self.fresh_temp();
                    let c_mask = self.intern_const(mask);
                    out.push(format!("{indent}{dst} = i64.and {idx_slot}, {c_mask}"));
                    dst
                } else {
                    let sh_tmp = self.fresh_temp();
                    let c_sh = self.intern_const(sh);
                    out.push(format!("{indent}{sh_tmp} = i64.shl {idx_slot}, {c_sh}"));
                    let dst = self.fresh_temp();
                    let c_mask = self.intern_const(mask);
                    out.push(format!("{indent}{dst} = i64.and {sh_tmp}, {c_mask}"));
                    dst
                }
            } else {
                let max_off = dyn_acc.count.saturating_sub(1) * dyn_acc.stride;
                let mask = (max_off.saturating_add(1).next_power_of_two() - 1) as i128;
                let mul_tmp = self.fresh_temp();
                let c_stride = self.intern_const(dyn_acc.stride as i128);
                out.push(format!("{indent}{mul_tmp} = i64.mul {idx_slot}, {c_stride}"));
                let dst = self.fresh_temp();
                let c_mask = self.intern_const(mask);
                out.push(format!("{indent}{dst} = i64.and {mul_tmp}, {c_mask}"));
                dst
            };
            offset_cache.insert(cache_key, slot.clone());
            slot
        };

        let base_slot = self.intern_ptr_base(&access.base_ssa, access.static_offset);
        Ok((base_slot, elem_off_slot))
    }

    fn lower_expr(
        &mut self,
        expr: &Expr,
        scope: &BTreeMap<String, ScopeEntry>,
        offset_cache: &mut BTreeMap<(String, usize, usize), String>,
        out: &mut Vec<String>,
        indent: &str,
    ) -> Result<String, CoreError> {
        match expr {
            Expr::Num { value, .. } => Ok(self.intern_const(*value)),
            Expr::Ident { name, line } => {
                if let Some(entry) = scope.get(name) {
                    return Ok(entry.ssa_name.clone());
                }
                if let Some(&v) = self.module.consts.get(name) {
                    return Ok(self.intern_const(v));
                }
                if let Some(ev) = self.module.bare_variants.get(name) {
                    return match ev {
                        BareVariant::Unique(v) => Ok(self.intern_const(*v)),
                        BareVariant::Ambiguous => Err(CoreError::new(
                            CoreErrorCode::UnknownIdent,
                            Some(*line),
                            format!("ambiguous enum variant '{name}'; qualify as EnumName::{name}"),
                        )),
                    };
                }
                Err(CoreError::new(
                    CoreErrorCode::UnknownIdent,
                    Some(*line),
                    format!("unknown identifier '{name}'"),
                ))
            }
            Expr::ResultOk { inner, line } => {
                if let Some(v) = self.try_eval_const_expr(inner, scope) {
                    if (v as i64) < 0 {
                        return Err(CoreError::new(
                            CoreErrorCode::Parse,
                            Some(*line),
                            format!(
                                "Ok({v}) violates signed i64 Result ABI convention (Ok values must be >= 0)"
                            ),
                        ));
                    }
                }
                self.lower_expr(inner, scope, offset_cache, out, indent)
            }
            Expr::ResultErr { inner, line } => {
                if let Some(v) = self.try_eval_const_expr(inner, scope) {
                    if (v as i64) >= 0 {
                        return Err(CoreError::new(
                            CoreErrorCode::Parse,
                            Some(*line),
                            format!(
                                "Err({v}) violates signed i64 Result ABI convention (Err codes must be < 0)"
                            ),
                        ));
                    }
                }
                self.lower_expr(inner, scope, offset_cache, out, indent)
            }
            Expr::Unary { op, expr: inner, .. } => {
                let inner_slot = self.lower_expr(inner, scope, offset_cache, out, indent)?;
                let dst = self.fresh_temp();
                match op {
                    UnaryOp::Neg => {
                        let c0 = self.intern_const(0);
                        out.push(format!("{indent}{dst} = i64.sub {c0}, {inner_slot}"));
                    }
                    UnaryOp::BitNot => {
                        let cm1 = self.intern_const(-1);
                        out.push(format!("{indent}{dst} = i64.xor {inner_slot}, {cm1}"));
                    }
                    UnaryOp::LogNot => {
                        let c0 = self.intern_const(0);
                        out.push(format!("{indent}{dst} = i64.eq {inner_slot}, {c0}"));
                    }
                }
                Ok(dst)
            }
            Expr::BinOp {
                op, left, right, ..
            } => {
                let mut lhs = self.lower_expr(left, scope, offset_cache, out, indent)?;
                let mut rhs = self.lower_expr(right, scope, offset_cache, out, indent)?;
                if matches!(op, BinOp::LogAnd | BinOp::LogOr) {
                    if !self.is_boolean_expr(left, scope) {
                        let b_l = self.fresh_temp();
                        let c0 = self.intern_const(0);
                        out.push(format!("{indent}{b_l} = i64.ne {lhs}, {c0}"));
                        lhs = b_l;
                    }
                    if !self.is_boolean_expr(right, scope) {
                        let b_r = self.fresh_temp();
                        let c0 = self.intern_const(0);
                        out.push(format!("{indent}{b_r} = i64.ne {rhs}, {c0}"));
                        rhs = b_r;
                    }
                    let dst = self.fresh_temp();
                    let ssa_op = if matches!(op, BinOp::LogAnd) {
                        "and"
                    } else {
                        "or"
                    };
                    out.push(format!("{indent}{dst} = i64.{ssa_op} {lhs}, {rhs}"));
                    return Ok(dst);
                }
                let ssa_op = match op {
                    BinOp::Add => "add",
                    BinOp::Sub => "sub",
                    BinOp::Mul => "mul",
                    BinOp::BitAnd => "and",
                    BinOp::BitOr => "or",
                    BinOp::BitXor => "xor",
                    BinOp::Shl => "shl",
                    BinOp::Shr => "shr",
                    BinOp::Eq => "eq",
                    BinOp::Ne => "ne",
                    BinOp::Lt => "ult",
                    BinOp::Le => "ule",
                    BinOp::Gt => "ugt",
                    BinOp::Ge => "uge",
                    BinOp::LogAnd => "and",
                    BinOp::LogOr => "or",
                };
                let dst = self.fresh_temp();
                out.push(format!("{indent}{dst} = i64.{ssa_op} {lhs}, {rhs}"));
                Ok(dst)
            }
            Expr::Mem(mem) => {
                let access = self.resolve_mem_access(mem, scope)?;
                let (base_slot, idx_slot) =
                    self.emit_mem_base_and_idx(&access, scope, offset_cache, out, indent)?;
                let dst = self.fresh_temp();
                let op = if access.is_be {
                    format!("buf.load_be.{}", access.width.ssa_width())
                } else {
                    format!("buf.load.{}", access.width.ssa_width())
                };
                out.push(format!("{indent}{dst} = {op} {base_slot}, {idx_slot}"));
                Ok(dst)
            }
            Expr::CallSw { callee, args, line } => {
                let imp = self.module.imports.get(callee).ok_or_else(|| {
                    CoreError::new(
                        CoreErrorCode::UnknownIdent,
                        Some(*line),
                        format!("unknown imported callee '@{callee}' in call_sw"),
                    )
                })?;
                if args.is_empty() || args.len() > 4 {
                    return Err(CoreError::new(
                        CoreErrorCode::Parse,
                        Some(*line),
                        format!(
                            "call_sw '@{callee}' passes {} args (System V ABI requires 1..=4)",
                            args.len()
                        ),
                    ));
                }
                let mut arg_slots = Vec::with_capacity(args.len());
                for a in args {
                    arg_slots.push(self.lower_expr(a, scope, offset_cache, out, indent)?);
                }
                self.has_call_sw = true;
                let dst = self.fresh_temp();
                out.push(format!(
                    "{indent}{dst} = call_sw {}#{}({})",
                    imp.alias,
                    imp.hash,
                    arg_slots.join(", ")
                ));
                Ok(dst)
            }
            Expr::CallBuiltin { callee, args, line } => {
                let imp = self.module.imports.get(callee).ok_or_else(|| {
                    CoreError::new(
                        CoreErrorCode::UnknownIdent,
                        Some(*line),
                        format!("unknown imported callee '@{callee}' in call"),
                    )
                })?;
                if args.len() > 4 {
                    return Err(CoreError::new(
                        CoreErrorCode::Parse,
                        Some(*line),
                        format!(
                            "call '@{callee}' passes {} args (System V ABI max is 4)",
                            args.len()
                        ),
                    ));
                }
                let mut arg_slots = Vec::with_capacity(args.len());
                for a in args {
                    arg_slots.push(self.lower_expr(a, scope, offset_cache, out, indent)?);
                }
                let dst = self.fresh_temp();
                out.push(format!(
                    "{indent}{dst} = call {}#{}({})",
                    imp.alias,
                    imp.hash,
                    arg_slots.join(", ")
                ));
                Ok(dst)
            }
        }
    }

    fn lower_match_arms(
        &mut self,
        scrut_slot: &str,
        arms: &[MatchArm],
        scope: &BTreeMap<String, ScopeEntry>,
        offset_cache: &BTreeMap<(String, usize, usize), String>,
        out: &mut Vec<String>,
        indent: &str,
    ) -> Result<(), CoreError> {
        let Some((first, rest)) = arms.split_first() else {
            return Ok(());
        };
        match &first.pattern {
            MatchPattern::Wildcard => {
                self.lower_block(&first.body, scope, offset_cache, out, indent, false)
            }
            MatchPattern::Values(vals) => {
                let mut cond_slot = String::new();
                for (i, &val) in vals.iter().enumerate() {
                    let c_val = self.intern_const(val);
                    let eq_tmp = self.fresh_temp();
                    out.push(format!("{indent}{eq_tmp} = i64.eq {scrut_slot}, {c_val}"));
                    if i == 0 {
                        cond_slot = eq_tmp;
                    } else {
                        let or_tmp = self.fresh_temp();
                        out.push(format!("{indent}{or_tmp} = i64.or {cond_slot}, {eq_tmp}"));
                        cond_slot = or_tmp;
                    }
                }
                out.push(format!("{indent}if {cond_slot} {{"));
                let child_indent = format!("{indent}  ");
                self.lower_block(&first.body, scope, offset_cache, out, &child_indent, false)?;
                out.push(format!("{indent}}} else {{"));
                if !rest.is_empty() {
                    self.lower_match_arms(
                        scrut_slot,
                        rest,
                        scope,
                        offset_cache,
                        out,
                        &child_indent,
                    )?;
                }
                out.push(format!("{indent}}}"));
                Ok(())
            }
        }
    }

    fn lower_block(
        &mut self,
        stmts: &[Stmt],
        parent_scope: &BTreeMap<String, ScopeEntry>,
        parent_cache: &BTreeMap<(String, usize, usize), String>,
        out: &mut Vec<String>,
        indent: &str,
        is_top_level: bool,
    ) -> Result<(), CoreError> {
        let mut scope = parent_scope.clone();
        let mut cache = parent_cache.clone();

        for (i, stmt) in stmts.iter().enumerate() {
            if self.use_has_ret_guard && i > 0 && contains_any_return(&stmts[..i]) {
                let run_cond = self.fresh_temp();
                let c0 = self.intern_const(0);
                out.push(format!("{indent}{run_cond} = i64.eq %__has_ret, {c0}"));
                out.push(format!("{indent}if {run_cond} {{"));
                let child_indent = format!("{indent}  ");
                self.lower_block(&stmts[i..], &scope, &cache, out, &child_indent, false)?;
                out.push(format!("{indent}}} else {{"));
                out.push(format!("{indent}}}"));
                return Ok(());
            }

            match stmt {
                Stmt::Let {
                    name, is_mut, init, ..
                } => {
                    let is_bool = self.is_boolean_expr(init, &scope);
                    if !is_mut {
                        let val_slot = self.lower_expr(init, &scope, &mut cache, out, indent)?;
                        scope.insert(
                            name.clone(),
                            ScopeEntry {
                                ssa_name: val_slot,
                                is_param: false,
                                is_mut: false,
                                is_bool,
                            },
                        );
                    } else {
                        let ssa_name = self.fresh_local(name);
                        if let Expr::Num { value, .. } = init {
                            out.push(format!(
                                "{indent}let mut {ssa_name} = {}",
                                format_nssa_imm(*value)
                            ));
                        } else {
                            let val_slot =
                                self.lower_expr(init, &scope, &mut cache, out, indent)?;
                            out.push(format!("{indent}let mut {ssa_name} = copy {val_slot}"));
                        }
                        scope.insert(
                            name.clone(),
                            ScopeEntry {
                                ssa_name,
                                is_param: false,
                                is_mut: true,
                                is_bool: false,
                            },
                        );
                    }
                }
                Stmt::Assign { name, value, line } => {
                    let entry = scope.get(name).cloned().ok_or_else(|| {
                        CoreError::new(
                            CoreErrorCode::UnknownIdent,
                            Some(*line),
                            format!("assignment to undeclared variable '{name}'"),
                        )
                    })?;
                    if entry.is_param {
                        return Err(CoreError::new(
                            CoreErrorCode::Parse,
                            Some(*line),
                            format!("cannot reassign parameter '{name}'"),
                        ));
                    }
                    if !entry.is_mut {
                        return Err(CoreError::new(
                            CoreErrorCode::Parse,
                            Some(*line),
                            format!(
                                "cannot reassign immutable variable '{name}'; declare with 'let mut'"
                            ),
                        ));
                    }
                    if let Expr::Num { value: imm, .. } = value {
                        out.push(format!(
                            "{indent}{} = const {}",
                            entry.ssa_name,
                            format_nssa_imm(*imm)
                        ));
                    } else {
                        let val_slot = self.lower_expr(value, &scope, &mut cache, out, indent)?;
                        out.push(format!("{indent}{} = copy {val_slot}", entry.ssa_name));
                    }
                    cache.retain(|(slot, _, _), _| slot != &entry.ssa_name);
                }
                Stmt::Store { target, value, .. } => {
                    let access = self.resolve_mem_access(target, &scope)?;
                    let (base_slot, idx_slot) =
                        self.emit_mem_base_and_idx(&access, &scope, &mut cache, out, indent)?;
                    let val_slot = self.lower_expr(value, &scope, &mut cache, out, indent)?;
                    let op = if access.is_be {
                        format!("buf.store_be.{}", access.width.ssa_width())
                    } else {
                        format!("buf.store.{}", access.width.ssa_width())
                    };
                    out.push(format!("{indent}{op} {base_slot}, {idx_slot}, {val_slot}"));
                }
                Stmt::If {
                    cond,
                    then_stmts,
                    else_stmts,
                    ..
                } => {
                    let cond_slot = self.lower_expr(cond, &scope, &mut cache, out, indent)?;
                    out.push(format!("{indent}if {cond_slot} {{"));
                    let child_indent = format!("{indent}  ");
                    self.lower_block(then_stmts, &scope, &cache, out, &child_indent, false)?;
                    out.push(format!("{indent}}} else {{"));
                    if !else_stmts.is_empty() {
                        self.lower_block(else_stmts, &scope, &cache, out, &child_indent, false)?;
                    }
                    out.push(format!("{indent}}}"));
                    cache.retain(|(slot, _, _), _| self.immutable_slots.contains(slot));
                }
                Stmt::For {
                    iter_name,
                    count_expr,
                    body,
                    ..
                } => {
                    let count_slot = self.lower_expr(count_expr, &scope, &mut cache, out, indent)?;
                    let iter_ssa = self.fresh_local(iter_name);
                    let mut loop_scope = scope.clone();
                    loop_scope.insert(
                        iter_name.clone(),
                        ScopeEntry {
                            ssa_name: iter_ssa.clone(),
                            is_param: false,
                            is_mut: false,
                            is_bool: false,
                        },
                    );
                    out.push(format!("{indent}for {iter_ssa} in 0..{count_slot} {{"));
                    let child_indent = format!("{indent}  ");
                    if self.use_has_ret_guard && contains_any_return(body) {
                        let run_cond = self.fresh_temp();
                        let c0 = self.intern_const(0);
                        out.push(format!("{child_indent}{run_cond} = i64.eq %__has_ret, {c0}"));
                        out.push(format!("{child_indent}if {run_cond} {{"));
                        let inner_indent = format!("{child_indent}  ");
                        self.lower_block(body, &loop_scope, &cache, out, &inner_indent, false)?;
                        out.push(format!("{child_indent}}} else {{"));
                        out.push(format!("{child_indent}}}"));
                    } else {
                        self.lower_block(body, &loop_scope, &cache, out, &child_indent, false)?;
                    }
                    out.push(format!("{indent}}}"));
                    cache.retain(|(slot, _, _), _| self.immutable_slots.contains(slot));
                }
                Stmt::Match {
                    scrutinee, arms, ..
                } => {
                    let scrut_slot = self.lower_expr(scrutinee, &scope, &mut cache, out, indent)?;
                    self.lower_match_arms(&scrut_slot, arms, &scope, &cache, out, indent)?;
                    cache.retain(|(slot, _, _), _| self.immutable_slots.contains(slot));
                }
                Stmt::Return { expr, .. } => {
                    let const_ret = match expr {
                        Expr::ResultOk { inner, line } => {
                            if let Some(v) = self.try_eval_const_expr(inner, &scope) {
                                if (v as i64) < 0 {
                                    return Err(CoreError::new(
                                        CoreErrorCode::Parse,
                                        Some(*line),
                                        format!(
                                            "Ok({v}) violates signed i64 Result ABI convention (Ok values must be >= 0)"
                                        ),
                                    ));
                                }
                                Some(v)
                            } else {
                                None
                            }
                        }
                        Expr::ResultErr { inner, line } => {
                            if let Some(v) = self.try_eval_const_expr(inner, &scope) {
                                if (v as i64) >= 0 {
                                    return Err(CoreError::new(
                                        CoreErrorCode::Parse,
                                        Some(*line),
                                        format!(
                                            "Err({v}) violates signed i64 Result ABI convention (Err codes must be < 0)"
                                        ),
                                    ));
                                }
                                Some(v)
                            } else {
                                None
                            }
                        }
                        other => self.try_eval_const_expr(other, &scope),
                    };
                    if self.use_ret_slot {
                        if let Some(imm) = const_ret {
                            out.push(format!(
                                "{indent}%__ret_val = const {}",
                                format_nssa_imm(imm)
                            ));
                        } else {
                            let val_slot =
                                self.lower_expr(expr, &scope, &mut cache, out, indent)?;
                            out.push(format!("{indent}%__ret_val = copy {val_slot}"));
                        }
                        if self.use_has_ret_guard {
                            out.push(format!("{indent}%__has_ret = const 1"));
                        }
                    } else if is_top_level {
                        let val_slot = self.lower_expr(expr, &scope, &mut cache, out, indent)?;
                        self.ret_var_name = Some(val_slot);
                    }
                }
                Stmt::ExprCall { expr, .. } => {
                    let _ = self.lower_expr(expr, &scope, &mut cache, out, indent)?;
                }
            }
        }
        Ok(())
    }
}

/// Lower a parsed `CoreModule` into deterministic canonical `StoreWorld` `.nssa` source.
pub fn lower_module_to_nssa(module: &CoreModule) -> Result<LoweredNssa, CoreError> {
    let fn_def = &module.function;
    let mut pre_lines = Vec::new();
    let mut param_extent_bytes: BTreeMap<usize, u64> = BTreeMap::new();

    for pre in &fn_def.pres {
        match pre {
            PreDirective::WritableConst { arg, bytes, line } => {
                let idx = resolve_pre_arg_index(arg, fn_def, *line)?;
                pre_lines.push(format!("@pre writable_const {idx} {bytes}"));
                let prev = param_extent_bytes.get(&idx).copied().unwrap_or(0);
                if *bytes > prev {
                    param_extent_bytes.insert(idx, *bytes);
                }
            }
            PreDirective::ReadableConst { arg, bytes, line } => {
                let idx = resolve_pre_arg_index(arg, fn_def, *line)?;
                pre_lines.push(format!("@pre readable_const {idx} {bytes}"));
                let prev = param_extent_bytes.get(&idx).copied().unwrap_or(0);
                if *bytes > prev {
                    param_extent_bytes.insert(idx, *bytes);
                }
            }
            PreDirective::ArgBounds { arg, lo, hi, line } => {
                let idx = resolve_pre_arg_index(arg, fn_def, *line)?;
                pre_lines.push(format!(
                    "@pre arg_bounds {idx} {} {}",
                    format_nssa_imm(*lo),
                    format_nssa_imm(*hi)
                ));
            }
            PreDirective::ReadableSlice {
                ptr_arg,
                len_arg,
                max_len,
                line,
            } => {
                let pi = resolve_pre_arg_index(ptr_arg, fn_def, *line)?;
                let li = resolve_pre_arg_index(len_arg, fn_def, *line)?;
                pre_lines.push(format!("@pre readable_slice {pi} {li} {max_len}"));
            }
            PreDirective::WritableTable {
                ptr_arg,
                cap_arg,
                stride,
                max_cap,
                line,
            } => {
                let pi = resolve_pre_arg_index(ptr_arg, fn_def, *line)?;
                let ci = resolve_pre_arg_index(cap_arg, fn_def, *line)?;
                pre_lines.push(format!("@pre writable_table {pi} {ci} {stride} {max_cap}"));
            }
            PreDirective::HasWorldToken { value, .. } => {
                pre_lines.push(format!(
                    "@pre has_world_token {}",
                    if *value { "true" } else { "false" }
                ));
            }
        }
    }

    let mut lowerer = Lowerer::new(module, param_extent_bytes);
    let mut root_scope = BTreeMap::new();
    for p in &fn_def.params {
        root_scope.insert(
            p.name.clone(),
            ScopeEntry {
                ssa_name: format!("%{}", p.name),
                is_param: true,
                is_mut: false,
                is_bool: false,
            },
        );
    }

    let mut body_lines = Vec::new();
    if lowerer.use_ret_slot {
        body_lines.push("  let mut %__ret_val = 0".to_string());
    }
    if lowerer.use_has_ret_guard {
        body_lines.push("  let mut %__has_ret = 0".to_string());
    }

    let empty_cache = BTreeMap::new();
    lowerer.lower_block(&fn_def.body, &root_scope, &empty_cache, &mut body_lines, "  ", true)?;

    let ret_ssa = if lowerer.use_ret_slot {
        "%__ret_val".to_string()
    } else {
        lowerer.ret_var_name.clone().ok_or_else(|| {
            CoreError::new(
                CoreErrorCode::Parse,
                Some(fn_def.line),
                format!("function '{}' is missing a terminal 'return <expr>;'", fn_def.name),
            )
        })?
    };

    let param_header: String = fn_def
        .params
        .iter()
        .map(|p| {
            if p.is_buf {
                format!("buf.u8 %{}", p.name)
            } else {
                format!("%{}: i64", p.name)
            }
        })
        .collect::<Vec<_>>()
        .join(", ");

    let mut lines = Vec::new();
    lines.push("// Generated deterministically by crates/noble-core (Rust)".to_string());
    lines.push(format!(
        "// Source function: {} ({} packed structs, {} enums, {} consts)",
        fn_def.name,
        module.structs.len(),
        module.enums.len(),
        module.consts.len()
    ));
    lines.extend(pre_lines);
    lines.push(format!("fn {}({param_header}) -> i64 {{", fn_def.name));
    for c in &lowerer.const_order {
        lines.push(format!("  {} = const {}", c.name, c.imm_text));
    }
    for p in &lowerer.ptr_base_order {
        lines.push(format!("  {} = i64.add {}, {}", p.name, p.base_ssa, p.off_const));
    }
    lines.extend(body_lines);
    lines.push(format!("  ret {ret_ssa}"));
    lines.push("}".to_string());
    lines.push(String::new());

    let line_count = lines.len().saturating_sub(1);
    let nssa = lines.join("\n");
    let nssa_blake3 = blake3::hash(nssa.as_bytes()).to_hex().to_string();
    let core_alpha_blake3 = compute_core_alpha_blake3(module)?;

    let mut structs = BTreeMap::new();
    for (name, st) in &module.structs {
        structs.insert(
            name.clone(),
            StructSummary {
                name: st.name.clone(),
                size: st.size,
                stride: st.stride,
                packed: true,
                layout_blake3: st.layout_blake3.clone(),
                fields: st
                    .fields
                    .iter()
                    .map(|f| FieldSummary {
                        name: f.name.clone(),
                        field_type: f.ty.type_text(),
                        offset: f.offset,
                        size: f.size,
                    })
                    .collect(),
            },
        );
    }

    let mut enums = BTreeMap::new();
    for (name, en) in &module.enums {
        let mut variants = BTreeMap::new();
        for (vk, vv) in &en.variants {
            variants.insert(vk.clone(), *vv as i64);
        }
        enums.insert(
            name.clone(),
            EnumSummary {
                name: en.name.clone(),
                variants,
            },
        );
    }

    Ok(LoweredNssa {
        fn_name: fn_def.name.clone(),
        nssa,
        core_alpha_blake3,
        nssa_blake3,
        hoisted_consts: lowerer.const_order.len(),
        line_count,
        has_call_sw: lowerer.has_call_sw,
        structs,
        enums,
    })
}

/// Compile a Noble Core (`.ncore`) source string into canonical `StoreWorld` `.nssa` and
/// self-check the emitted `.nssa` through `noble_ssa::nssa_store_world_ir::parse_store_world_ssa_with_sw_store`.
pub fn compile_to_store_world_with_store(
    source: &str,
    sw_store: Option<&StoreWorldCalleeStore>,
) -> Result<CompileOutput, CoreError> {
    let core_blake3 = blake3::hash(source.as_bytes()).to_hex().to_string();
    let module = parse_noble_core(source)?;
    let lowered = lower_module_to_nssa(&module)?;

    let registry = CalleeRegistry::with_builtin_proved_kernels();
    let validated = parse_store_world_ssa_with_sw_store(&lowered.nssa, &registry, sw_store)
        .map_err(|e| {
            CoreError::new(
                CoreErrorCode::SsaValidation,
                None,
                format!("noble-ssa self-check rejected lowered .nssa ({}): {}", e.code, e.message),
            )
        })?;

    Ok(CompileOutput {
        status: "ok",
        fn_name: lowered.fn_name,
        core_blake3,
        core_alpha_blake3: lowered.core_alpha_blake3,
        nssa_blake3: lowered.nssa_blake3,
        ssa_canonical_blake3: validated.ssa_blake3().to_string(),
        stmt_count: validated.body().stmt_count(),
        num_slots: validated.num_slots(),
        frame_bytes: validated.frame_bytes(),
        static_stack_bound_bytes: validated.static_stack_bound_bytes(),
        hoisted_consts: lowered.hoisted_consts,
        line_count: lowered.line_count,
        validated_by_noble_ssa: true,
        structs: lowered.structs,
        enums: lowered.enums,
        nssa: lowered.nssa,
    })
}

/// Compile a Noble Core (`.ncore`) source string with built-in proved callees only.
pub fn compile_to_store_world(source: &str) -> Result<CompileOutput, CoreError> {
    compile_to_store_world_with_store(source, None)
}
