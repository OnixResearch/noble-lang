#![forbid(unsafe_code)]
//! Out-of-TCB `#![no_std]` + `alloc` deterministic `NLD1` binary Merkle-delta encoder.
//!
//! Carved out of the minimal verifier-only TCB crate `noble-verify-core`: verifiers only decode
//! and replay `NLD1` deltas (`noble_verify_core::binary_delta_export::decode_binary_delta_export`);
//! untrusted producers and test harnesses encode deltas via this module.

use alloc::{
    collections::{BTreeMap, BTreeSet},
    format,
    string::{String, ToString},
    vec::Vec,
};

use noble_verify_core::binary_delta_export::{
    compute_payload_blake3, is_valid_name_segment, BinaryDeltaError, DeltaDecl, DeltaDeclDetail,
    DeltaExpr, DeltaLevel, DeltaNameEntry, DeltaRecRule, BINDER_DEFAULT, BINDER_IMPLICIT,
    BINDER_INST_IMPLICIT, BINDER_STRICT_IMPLICIT, DECL_TAG_AXIOM, DECL_TAG_CTOR, DECL_TAG_DEF,
    DECL_TAG_IND, DECL_TAG_OPAQUE, DECL_TAG_QUOT, DECL_TAG_REC, DECL_TAG_THM,
    E_DELTA_DEPTH_EXCEEDED, E_DELTA_DUPLICATE_DECL, E_DELTA_ENCODE_FAILED, E_DELTA_INVALID_INDEX,
    E_DELTA_INVALID_NAT_LIT, E_DELTA_INVALID_UTF8, E_DELTA_LIMIT_EXCEEDED, E_DELTA_TRUNCATED,
    EXPR_TAG_APP, EXPR_TAG_BVAR, EXPR_TAG_CONST, EXPR_TAG_FORALL, EXPR_TAG_LAM, EXPR_TAG_LET,
    EXPR_TAG_NAT_LIT, EXPR_TAG_PROJ, EXPR_TAG_SORT, EXPR_TAG_STR_LIT, HINT_TAG_ABBREV,
    HINT_TAG_OPAQUE, HINT_TAG_REGULAR, LEVEL_TAG_IMAX, LEVEL_TAG_MAX, LEVEL_TAG_PARAM,
    LEVEL_TAG_SUCC, MAX_DELTA_DECLS, MAX_DELTA_EXPRS, MAX_DELTA_LEVELS, MAX_DELTA_LIST_ITEMS,
    MAX_DELTA_NAMES, MAX_DELTA_RECURSION_DEPTH, MAX_DELTA_STRINGS, MAX_DELTA_STRING_BYTES,
    MAX_DELTA_WIRE_BYTES, NAME_TAG_NUM, NAME_TAG_STR, NLD1_HEADER_BYTES, NLD1_MAGIC, NLD1_VERSION,
    QUOT_TAG_CTOR, QUOT_TAG_IND, QUOT_TAG_LIFT, QUOT_TAG_TYPE,
};
use noble_verify_core::option_b_dag::{
    is_canonical_decimal_nat, BinderInfo, ExportDag, ExportDecl, ExportDeclDetail, ExportDeclKind,
    ExportExpr, ExportLevel, ExportLit, ExportRecRule, QuotKind, ReducibilityHint,
};

fn write_var_u32(out: &mut Vec<u8>, mut v: u32) {
    loop {
        let mut byte = (v & 0x7f) as u8;
        v >>= 7;
        if v != 0 {
            byte |= 0x80;
            out.push(byte);
        } else {
            out.push(byte);
            break;
        }
    }
}

fn write_var_u64(out: &mut Vec<u8>, mut v: u64) {
    loop {
        let mut byte = (v & 0x7f) as u8;
        v >>= 7;
        if v != 0 {
            byte |= 0x80;
            out.push(byte);
        } else {
            out.push(byte);
            break;
        }
    }
}

fn encode_binder_info(bi: BinderInfo) -> u8 {
    match bi {
        BinderInfo::Default => BINDER_DEFAULT,
        BinderInfo::Implicit => BINDER_IMPLICIT,
        BinderInfo::StrictImplicit => BINDER_STRICT_IMPLICIT,
        BinderInfo::InstImplicit => BINDER_INST_IMPLICIT,
    }
}

// ============================================================================
// 3. Deterministic Hash-Consed Encoder (`NLD1`)
// ============================================================================

struct DeltaEncoder<'a> {
    dag: &'a ExportDag,
    strings: Vec<String>,
    string_intern: BTreeMap<String, u32>,
    names: Vec<DeltaNameEntry>,
    name_intern: BTreeMap<DeltaNameEntry, u32>,
    dag_name_map: BTreeMap<u32, u32>,
    levels: Vec<DeltaLevel>,
    level_intern: BTreeMap<DeltaLevel, u32>,
    dag_level_map: BTreeMap<u64, u32>,
    exprs: Vec<DeltaExpr>,
    expr_intern: BTreeMap<DeltaExpr, u32>,
    dag_expr_map: BTreeMap<u64, u32>,
}

impl<'a> DeltaEncoder<'a> {
    fn new(dag: &'a ExportDag) -> Self {
        Self {
            dag,
            strings: Vec::with_capacity(64),
            string_intern: BTreeMap::new(),
            names: Vec::with_capacity(64),
            name_intern: BTreeMap::new(),
            dag_name_map: BTreeMap::new(),
            levels: Vec::with_capacity(32),
            level_intern: BTreeMap::new(),
            dag_level_map: BTreeMap::new(),
            exprs: Vec::with_capacity(128),
            expr_intern: BTreeMap::new(),
            dag_expr_map: BTreeMap::new(),
        }
    }

    fn intern_string(&mut self, s: &str) -> Result<u32, BinaryDeltaError> {
        if s.len() > MAX_DELTA_STRING_BYTES {
            return Err(BinaryDeltaError::new(
                E_DELTA_LIMIT_EXCEEDED,
                format!(
                    "string length {} exceeds MAX_DELTA_STRING_BYTES ({MAX_DELTA_STRING_BYTES})",
                    s.len()
                ),
            ));
        }
        if let Some(&idx) = self.string_intern.get(s) {
            return Ok(idx);
        }
        if self.strings.len() >= MAX_DELTA_STRINGS {
            return Err(BinaryDeltaError::new(
                E_DELTA_LIMIT_EXCEEDED,
                format!("string table exceeded MAX_DELTA_STRINGS ({MAX_DELTA_STRINGS})"),
            ));
        }
        let idx = u32::try_from(self.strings.len()).map_err(|_| {
            BinaryDeltaError::new(E_DELTA_LIMIT_EXCEEDED, "string table index overflow")
        })?;
        let owned = s.to_string();
        self.strings.push(owned.clone());
        self.string_intern.insert(owned, idx);
        Ok(idx)
    }

    fn intern_name_entry(&mut self, entry: DeltaNameEntry) -> Result<u32, BinaryDeltaError> {
        if let Some(&idx) = self.name_intern.get(&entry) {
            return Ok(idx);
        }
        if self.names.len() >= MAX_DELTA_NAMES {
            return Err(BinaryDeltaError::new(
                E_DELTA_LIMIT_EXCEEDED,
                format!("name table exceeded MAX_DELTA_NAMES ({MAX_DELTA_NAMES})"),
            ));
        }
        // 1-based index (0 is implicit Anon)
        let idx = u32::try_from(self.names.len().saturating_add(1)).map_err(|_| {
            BinaryDeltaError::new(E_DELTA_LIMIT_EXCEEDED, "name table index overflow")
        })?;
        self.names.push(entry);
        self.name_intern.insert(entry, idx);
        Ok(idx)
    }

    fn encode_name(&mut self, dag_name: u32) -> Result<u32, BinaryDeltaError> {
        if dag_name == 0 {
            return Ok(0);
        }
        if let Some(&idx) = self.dag_name_map.get(&dag_name) {
            return Ok(idx);
        }
        let disp = self.dag.names().display(dag_name);
        if disp.is_empty() {
            return Ok(0);
        }
        let mut parent: u32 = 0;
        let mut seg_count: usize = 0;
        for seg in disp.split('.') {
            seg_count = seg_count.saturating_add(1);
            if seg_count > MAX_DELTA_RECURSION_DEPTH {
                return Err(BinaryDeltaError::new(
                    E_DELTA_DEPTH_EXCEEDED,
                    format!("name `{disp}` exceeds MAX_DELTA_RECURSION_DEPTH"),
                ));
            }
            let entry = if let Some(num_str) = seg.strip_prefix('#') {
                if is_canonical_decimal_nat(num_str) {
                    let val = num_str.parse::<u64>().map_err(|_| {
                        BinaryDeltaError::new(
                            E_DELTA_INVALID_UTF8,
                            format!("numeric name segment `{seg}` in `{disp}` overflows u64"),
                        )
                    })?;
                    DeltaNameEntry::Num { parent, val }
                } else {
                    if !is_valid_name_segment(seg) {
                        return Err(BinaryDeltaError::new(
                            E_DELTA_INVALID_UTF8,
                            format!("illegal name segment `{seg}` in `{disp}`"),
                        ));
                    }
                    let str_idx = self.intern_string(seg)?;
                    DeltaNameEntry::Str { parent, str_idx }
                }
            } else {
                if !is_valid_name_segment(seg) {
                    return Err(BinaryDeltaError::new(
                        E_DELTA_INVALID_UTF8,
                        format!("illegal name segment `{seg}` in `{disp}`"),
                    ));
                }
                let str_idx = self.intern_string(seg)?;
                DeltaNameEntry::Str { parent, str_idx }
            };
            parent = self.intern_name_entry(entry)?;
        }
        self.dag_name_map.insert(dag_name, parent);
        Ok(parent)
    }

    fn intern_level(&mut self, lvl: DeltaLevel) -> Result<u32, BinaryDeltaError> {
        if let Some(&idx) = self.level_intern.get(&lvl) {
            return Ok(idx);
        }
        if self.levels.len() >= MAX_DELTA_LEVELS {
            return Err(BinaryDeltaError::new(
                E_DELTA_LIMIT_EXCEEDED,
                format!("level table exceeded MAX_DELTA_LEVELS ({MAX_DELTA_LEVELS})"),
            ));
        }
        // 1-based index (0 is implicit Zero)
        let idx = u32::try_from(self.levels.len().saturating_add(1)).map_err(|_| {
            BinaryDeltaError::new(E_DELTA_LIMIT_EXCEEDED, "level table index overflow")
        })?;
        self.levels.push(lvl);
        self.level_intern.insert(lvl, idx);
        Ok(idx)
    }

    fn encode_level(&mut self, export_id: u64, depth: usize) -> Result<u32, BinaryDeltaError> {
        if depth > MAX_DELTA_RECURSION_DEPTH {
            return Err(BinaryDeltaError::new(
                E_DELTA_DEPTH_EXCEEDED,
                "universe level encoding depth exceeded",
            ));
        }
        if let Some(&idx) = self.dag_level_map.get(&export_id) {
            return Ok(idx);
        }
        let raw = self.dag.get_level(export_id).ok_or_else(|| {
            BinaryDeltaError::new(
                E_DELTA_ENCODE_FAILED,
                format!("dangling universe level id {export_id}"),
            )
        })?;
        let idx = match raw {
            ExportLevel::Zero => 0,
            ExportLevel::Succ(a) => {
                let ea = self.encode_level(a, depth.saturating_add(1))?;
                self.intern_level(DeltaLevel::Succ(ea))?
            }
            ExportLevel::Max(a, b) => {
                let ea = self.encode_level(a, depth.saturating_add(1))?;
                let eb = self.encode_level(b, depth.saturating_add(1))?;
                self.intern_level(DeltaLevel::Max(ea, eb))?
            }
            ExportLevel::IMax(a, b) => {
                let ea = self.encode_level(a, depth.saturating_add(1))?;
                let eb = self.encode_level(b, depth.saturating_add(1))?;
                self.intern_level(DeltaLevel::IMax(ea, eb))?
            }
            ExportLevel::Param(nm) => {
                let en = self.encode_name(nm)?;
                if en == 0 {
                    return Err(BinaryDeltaError::new(
                        E_DELTA_INVALID_INDEX,
                        "universe level param cannot be Name.anonymous",
                    ));
                }
                self.intern_level(DeltaLevel::Param(en))?
            }
        };
        self.dag_level_map.insert(export_id, idx);
        Ok(idx)
    }

    fn intern_expr(&mut self, expr: DeltaExpr) -> Result<u32, BinaryDeltaError> {
        if let Some(&idx) = self.expr_intern.get(&expr) {
            return Ok(idx);
        }
        if self.exprs.len() >= MAX_DELTA_EXPRS {
            return Err(BinaryDeltaError::new(
                E_DELTA_LIMIT_EXCEEDED,
                format!("expr table exceeded MAX_DELTA_EXPRS ({MAX_DELTA_EXPRS})"),
            ));
        }
        let idx = u32::try_from(self.exprs.len()).map_err(|_| {
            BinaryDeltaError::new(E_DELTA_LIMIT_EXCEEDED, "expr table index overflow")
        })?;
        self.exprs.push(expr.clone());
        self.expr_intern.insert(expr, idx);
        Ok(idx)
    }

    fn encode_expr(&mut self, export_id: u64, depth: usize) -> Result<u32, BinaryDeltaError> {
        if depth > MAX_DELTA_RECURSION_DEPTH {
            return Err(BinaryDeltaError::new(
                E_DELTA_DEPTH_EXCEEDED,
                "expression encoding depth exceeded",
            ));
        }
        if let Some(&idx) = self.dag_expr_map.get(&export_id) {
            return Ok(idx);
        }
        let raw = self.dag.get_expr(export_id).ok_or_else(|| {
            BinaryDeltaError::new(
                E_DELTA_ENCODE_FAILED,
                format!("dangling expression id {export_id}"),
            )
        })?;
        let idx = match raw {
            ExportExpr::MData { inner } => {
                self.encode_expr(*inner, depth.saturating_add(1))?
            }
            ExportExpr::BVar(v) => self.intern_expr(DeltaExpr::BVar(*v))?,
            ExportExpr::Sort(lid) => {
                let el = self.encode_level(*lid, 0)?;
                self.intern_expr(DeltaExpr::Sort(el))?
            }
            ExportExpr::Const { name, us } => {
                if us.len() > MAX_DELTA_LIST_ITEMS {
                    return Err(BinaryDeltaError::new(
                        E_DELTA_LIMIT_EXCEEDED,
                        "const universe list exceeds MAX_DELTA_LIST_ITEMS",
                    ));
                }
                let en = self.encode_name(*name)?;
                if en == 0 {
                    return Err(BinaryDeltaError::new(
                        E_DELTA_INVALID_INDEX,
                        "const name cannot be Name.anonymous",
                    ));
                }
                let mut eus = Vec::with_capacity(us.len());
                for &u in us {
                    eus.push(self.encode_level(u, 0)?);
                }
                self.intern_expr(DeltaExpr::Const { name: en, us: eus })?
            }
            ExportExpr::App { fn_expr, arg_expr } => {
                let ef = self.encode_expr(*fn_expr, depth.saturating_add(1))?;
                let ea = self.encode_expr(*arg_expr, depth.saturating_add(1))?;
                self.intern_expr(DeltaExpr::App {
                    fn_expr: ef,
                    arg_expr: ea,
                })?
            }
            ExportExpr::Lam {
                binder_name,
                binder_info,
                ty,
                body,
            } => {
                let en = self.encode_name(*binder_name)?;
                let et = self.encode_expr(*ty, depth.saturating_add(1))?;
                let eb = self.encode_expr(*body, depth.saturating_add(1))?;
                self.intern_expr(DeltaExpr::Lam {
                    binder_name: en,
                    binder_info: encode_binder_info(*binder_info),
                    ty: et,
                    body: eb,
                })?
            }
            ExportExpr::ForallE {
                binder_name,
                binder_info,
                ty,
                body,
            } => {
                let en = self.encode_name(*binder_name)?;
                let et = self.encode_expr(*ty, depth.saturating_add(1))?;
                let eb = self.encode_expr(*body, depth.saturating_add(1))?;
                self.intern_expr(DeltaExpr::ForallE {
                    binder_name: en,
                    binder_info: encode_binder_info(*binder_info),
                    ty: et,
                    body: eb,
                })?
            }
            ExportExpr::LetE {
                decl_name,
                ty,
                val,
                body,
                nondep,
            } => {
                let en = self.encode_name(*decl_name)?;
                let et = self.encode_expr(*ty, depth.saturating_add(1))?;
                let ev = self.encode_expr(*val, depth.saturating_add(1))?;
                let eb = self.encode_expr(*body, depth.saturating_add(1))?;
                self.intern_expr(DeltaExpr::LetE {
                    decl_name: en,
                    ty: et,
                    val: ev,
                    body: eb,
                    nondep: *nondep,
                })?
            }
            ExportExpr::Lit(ExportLit::NatVal(s)) => {
                if !is_canonical_decimal_nat(s) {
                    return Err(BinaryDeltaError::new(
                        E_DELTA_INVALID_NAT_LIT,
                        format!("non-canonical natVal `{s}`"),
                    ));
                }
                let si = self.intern_string(s)?;
                self.intern_expr(DeltaExpr::NatLit(si))?
            }
            ExportExpr::Lit(ExportLit::StrVal(s)) => {
                let si = self.intern_string(s)?;
                self.intern_expr(DeltaExpr::StrLit(si))?
            }
            ExportExpr::Proj {
                type_name,
                idx,
                struct_expr,
            } => {
                let en = self.encode_name(*type_name)?;
                if en == 0 {
                    return Err(BinaryDeltaError::new(
                        E_DELTA_INVALID_INDEX,
                        "proj typeName cannot be Name.anonymous",
                    ));
                }
                let es = self.encode_expr(*struct_expr, depth.saturating_add(1))?;
                self.intern_expr(DeltaExpr::Proj {
                    type_name: en,
                    idx: *idx,
                    struct_expr: es,
                })?
            }
        };
        self.dag_expr_map.insert(export_id, idx);
        Ok(idx)
    }

    fn encode_decl(&mut self, decl: &ExportDecl) -> Result<DeltaDecl, BinaryDeltaError> {
        let ExportDecl {
            name,
            kind,
            ref level_params,
            type_expr,
            value_expr,
            ref detail,
        } = *decl;

        if level_params.len() > MAX_DELTA_LIST_ITEMS {
            return Err(BinaryDeltaError::new(
                E_DELTA_LIMIT_EXCEEDED,
                "declaration level_params exceeds MAX_DELTA_LIST_ITEMS",
            ));
        }

        let en = self.encode_name(name)?;
        if en == 0 {
            return Err(BinaryDeltaError::new(
                E_DELTA_INVALID_INDEX,
                "declaration name cannot be Name.anonymous",
            ));
        }
        let mut elps = Vec::with_capacity(level_params.len());
        for &lp in level_params {
            let elp = self.encode_name(lp)?;
            if elp == 0 {
                return Err(BinaryDeltaError::new(
                    E_DELTA_INVALID_INDEX,
                    "levelParam name cannot be Name.anonymous",
                ));
            }
            elps.push(elp);
        }
        let ety = self.encode_expr(type_expr, 0)?;
        let eval = match value_expr {
            Some(v) => Some(self.encode_expr(v, 0)?),
            None => None,
        };

        let ddetail = match *detail {
            ExportDeclDetail::Axiom => DeltaDeclDetail::Axiom,
            ExportDeclDetail::Def { hints } => DeltaDeclDetail::Def { hints },
            ExportDeclDetail::Thm => DeltaDeclDetail::Thm,
            ExportDeclDetail::Opaque => DeltaDeclDetail::Opaque,
            ExportDeclDetail::Quot { quot_kind } => DeltaDeclDetail::Quot { quot_kind },
            ExportDeclDetail::Ind {
                num_params,
                num_indices,
                ref all,
                ref ctors,
                is_rec,
                is_reflexive,
                num_nested,
            } => {
                if all.len() > MAX_DELTA_LIST_ITEMS || ctors.len() > MAX_DELTA_LIST_ITEMS {
                    return Err(BinaryDeltaError::new(
                        E_DELTA_LIMIT_EXCEEDED,
                        "inductive all/ctors exceeds MAX_DELTA_LIST_ITEMS",
                    ));
                }
                let mut eall = Vec::with_capacity(all.len());
                for &a in all {
                    eall.push(self.encode_name(a)?);
                }
                let mut ectors = Vec::with_capacity(ctors.len());
                for &c in ctors {
                    ectors.push(self.encode_name(c)?);
                }
                DeltaDeclDetail::Ind {
                    num_params,
                    num_indices,
                    all: eall,
                    ctors: ectors,
                    is_rec,
                    is_reflexive,
                    num_nested,
                }
            }
            ExportDeclDetail::Ctor {
                induct,
                cidx,
                num_params,
                num_fields,
            } => DeltaDeclDetail::Ctor {
                induct: self.encode_name(induct)?,
                cidx,
                num_params,
                num_fields,
            },
            ExportDeclDetail::Rec {
                ref all,
                num_params,
                num_indices,
                num_motives,
                num_minors,
                ref rules,
                k,
            } => {
                if all.len() > MAX_DELTA_LIST_ITEMS || rules.len() > MAX_DELTA_LIST_ITEMS {
                    return Err(BinaryDeltaError::new(
                        E_DELTA_LIMIT_EXCEEDED,
                        "recursor all/rules exceeds MAX_DELTA_LIST_ITEMS",
                    ));
                }
                let mut eall = Vec::with_capacity(all.len());
                for &a in all {
                    eall.push(self.encode_name(a)?);
                }
                let mut erules = Vec::with_capacity(rules.len());
                for &ExportRecRule { ctor, nfields, rhs } in rules {
                    erules.push(DeltaRecRule {
                        ctor: self.encode_name(ctor)?,
                        nfields,
                        rhs: self.encode_expr(rhs, 0)?,
                    });
                }
                DeltaDeclDetail::Rec {
                    all: eall,
                    num_params,
                    num_indices,
                    num_motives,
                    num_minors,
                    rules: erules,
                    k,
                }
            }
        };

        Ok(DeltaDecl {
            name: en,
            kind,
            level_params: elps,
            type_expr: ety,
            value_expr: eval,
            detail: ddetail,
        })
    }

    fn serialize(
        &self,
        decls: &[DeltaDecl],
        base_decl_count: u32,
        base_closure_blake3: [u8; 32],
    ) -> Result<Vec<u8>, BinaryDeltaError> {
        let delta_decl_count = u32::try_from(decls.len()).map_err(|_| {
            BinaryDeltaError::new(E_DELTA_LIMIT_EXCEEDED, "delta_decl_count exceeds u32")
        })?;
        let string_table_len = u32::try_from(self.strings.len()).map_err(|_| {
            BinaryDeltaError::new(E_DELTA_LIMIT_EXCEEDED, "string_table_len exceeds u32")
        })?;
        let name_table_len = u32::try_from(self.names.len()).map_err(|_| {
            BinaryDeltaError::new(E_DELTA_LIMIT_EXCEEDED, "name_table_len exceeds u32")
        })?;
        let level_table_len = u32::try_from(self.levels.len()).map_err(|_| {
            BinaryDeltaError::new(E_DELTA_LIMIT_EXCEEDED, "level_table_len exceeds u32")
        })?;
        let expr_table_len = u32::try_from(self.exprs.len()).map_err(|_| {
            BinaryDeltaError::new(E_DELTA_LIMIT_EXCEEDED, "expr_table_len exceeds u32")
        })?;

        let mut payload: Vec<u8> = Vec::with_capacity(1024);

        // 1. string_table
        for s in &self.strings {
            let slen = u32::try_from(s.len()).map_err(|_| {
                BinaryDeltaError::new(E_DELTA_LIMIT_EXCEEDED, "string length exceeds u32")
            })?;
            write_var_u32(&mut payload, slen);
            payload.extend_from_slice(s.as_bytes());
        }

        // 2. name_table
        for &entry in &self.names {
            match entry {
                DeltaNameEntry::Str { parent, str_idx } => {
                    payload.push(NAME_TAG_STR);
                    write_var_u32(&mut payload, parent);
                    write_var_u32(&mut payload, str_idx);
                }
                DeltaNameEntry::Num { parent, val } => {
                    payload.push(NAME_TAG_NUM);
                    write_var_u32(&mut payload, parent);
                    write_var_u64(&mut payload, val);
                }
            }
        }

        // 3. level_table
        for &lvl in &self.levels {
            match lvl {
                DeltaLevel::Succ(a) => {
                    payload.push(LEVEL_TAG_SUCC);
                    write_var_u32(&mut payload, a);
                }
                DeltaLevel::Max(a, b) => {
                    payload.push(LEVEL_TAG_MAX);
                    write_var_u32(&mut payload, a);
                    write_var_u32(&mut payload, b);
                }
                DeltaLevel::IMax(a, b) => {
                    payload.push(LEVEL_TAG_IMAX);
                    write_var_u32(&mut payload, a);
                    write_var_u32(&mut payload, b);
                }
                DeltaLevel::Param(nm) => {
                    payload.push(LEVEL_TAG_PARAM);
                    write_var_u32(&mut payload, nm);
                }
            }
        }

        // 4. expr_table
        for expr in &self.exprs {
            match *expr {
                DeltaExpr::BVar(v) => {
                    payload.push(EXPR_TAG_BVAR);
                    write_var_u64(&mut payload, v);
                }
                DeltaExpr::Sort(lid) => {
                    payload.push(EXPR_TAG_SORT);
                    write_var_u32(&mut payload, lid);
                }
                DeltaExpr::Const { name, ref us } => {
                    payload.push(EXPR_TAG_CONST);
                    write_var_u32(&mut payload, name);
                    write_var_u32(&mut payload, us.len() as u32);
                    for &u in us {
                        write_var_u32(&mut payload, u);
                    }
                }
                DeltaExpr::App { fn_expr, arg_expr } => {
                    payload.push(EXPR_TAG_APP);
                    write_var_u32(&mut payload, fn_expr);
                    write_var_u32(&mut payload, arg_expr);
                }
                DeltaExpr::Lam {
                    binder_name,
                    binder_info,
                    ty,
                    body,
                } => {
                    payload.push(EXPR_TAG_LAM);
                    write_var_u32(&mut payload, binder_name);
                    payload.push(binder_info);
                    write_var_u32(&mut payload, ty);
                    write_var_u32(&mut payload, body);
                }
                DeltaExpr::ForallE {
                    binder_name,
                    binder_info,
                    ty,
                    body,
                } => {
                    payload.push(EXPR_TAG_FORALL);
                    write_var_u32(&mut payload, binder_name);
                    payload.push(binder_info);
                    write_var_u32(&mut payload, ty);
                    write_var_u32(&mut payload, body);
                }
                DeltaExpr::LetE {
                    decl_name,
                    ty,
                    val,
                    body,
                    nondep,
                } => {
                    payload.push(EXPR_TAG_LET);
                    write_var_u32(&mut payload, decl_name);
                    payload.push(u8::from(nondep));
                    write_var_u32(&mut payload, ty);
                    write_var_u32(&mut payload, val);
                    write_var_u32(&mut payload, body);
                }
                DeltaExpr::NatLit(si) => {
                    payload.push(EXPR_TAG_NAT_LIT);
                    write_var_u32(&mut payload, si);
                }
                DeltaExpr::StrLit(si) => {
                    payload.push(EXPR_TAG_STR_LIT);
                    write_var_u32(&mut payload, si);
                }
                DeltaExpr::Proj {
                    type_name,
                    idx,
                    struct_expr,
                } => {
                    payload.push(EXPR_TAG_PROJ);
                    write_var_u32(&mut payload, type_name);
                    write_var_u64(&mut payload, idx);
                    write_var_u32(&mut payload, struct_expr);
                }
            }
        }

        // 5. delta_decls
        for decl in decls {
            let DeltaDecl {
                name,
                kind,
                ref level_params,
                type_expr,
                value_expr,
                ref detail,
            } = *decl;
            let ktag = match kind {
                ExportDeclKind::Axiom => DECL_TAG_AXIOM,
                ExportDeclKind::Def => DECL_TAG_DEF,
                ExportDeclKind::Thm => DECL_TAG_THM,
                ExportDeclKind::Opaque => DECL_TAG_OPAQUE,
                ExportDeclKind::Quot => DECL_TAG_QUOT,
                ExportDeclKind::Ind => DECL_TAG_IND,
                ExportDeclKind::Ctor => DECL_TAG_CTOR,
                ExportDeclKind::Rec => DECL_TAG_REC,
            };
            payload.push(ktag);
            write_var_u32(&mut payload, name);
            write_var_u32(&mut payload, level_params.len() as u32);
            for &lp in level_params {
                write_var_u32(&mut payload, lp);
            }
            write_var_u32(&mut payload, type_expr);

            match *detail {
                DeltaDeclDetail::Axiom => {}
                DeltaDeclDetail::Def { hints } => {
                    let v = value_expr.ok_or_else(|| {
                        BinaryDeltaError::new(E_DELTA_ENCODE_FAILED, "def missing value_expr")
                    })?;
                    write_var_u32(&mut payload, v);
                    match hints {
                        ReducibilityHint::Opaque => payload.push(HINT_TAG_OPAQUE),
                        ReducibilityHint::Abbrev => payload.push(HINT_TAG_ABBREV),
                        ReducibilityHint::Regular(h) => {
                            payload.push(HINT_TAG_REGULAR);
                            write_var_u32(&mut payload, h);
                        }
                    }
                }
                DeltaDeclDetail::Thm | DeltaDeclDetail::Opaque => {
                    let v = value_expr.ok_or_else(|| {
                        BinaryDeltaError::new(
                            E_DELTA_ENCODE_FAILED,
                            "thm/opaque missing value_expr",
                        )
                    })?;
                    write_var_u32(&mut payload, v);
                }
                DeltaDeclDetail::Quot { quot_kind } => {
                    let qtag = match quot_kind {
                        QuotKind::Type => QUOT_TAG_TYPE,
                        QuotKind::Ctor => QUOT_TAG_CTOR,
                        QuotKind::Lift => QUOT_TAG_LIFT,
                        QuotKind::Ind => QUOT_TAG_IND,
                    };
                    payload.push(qtag);
                }
                DeltaDeclDetail::Ind {
                    num_params,
                    num_indices,
                    ref all,
                    ref ctors,
                    is_rec,
                    is_reflexive,
                    num_nested,
                } => {
                    write_var_u64(&mut payload, num_params);
                    write_var_u64(&mut payload, num_indices);
                    write_var_u32(&mut payload, all.len() as u32);
                    for &a in all {
                        write_var_u32(&mut payload, a);
                    }
                    write_var_u32(&mut payload, ctors.len() as u32);
                    for &c in ctors {
                        write_var_u32(&mut payload, c);
                    }
                    let ind_flags = u8::from(is_rec) | (u8::from(is_reflexive) << 1);
                    payload.push(ind_flags);
                    write_var_u64(&mut payload, num_nested);
                }
                DeltaDeclDetail::Ctor {
                    induct,
                    cidx,
                    num_params,
                    num_fields,
                } => {
                    write_var_u32(&mut payload, induct);
                    write_var_u64(&mut payload, cidx);
                    write_var_u64(&mut payload, num_params);
                    write_var_u64(&mut payload, num_fields);
                }
                DeltaDeclDetail::Rec {
                    ref all,
                    num_params,
                    num_indices,
                    num_motives,
                    num_minors,
                    ref rules,
                    k,
                } => {
                    write_var_u32(&mut payload, all.len() as u32);
                    for &a in all {
                        write_var_u32(&mut payload, a);
                    }
                    write_var_u64(&mut payload, num_params);
                    write_var_u64(&mut payload, num_indices);
                    write_var_u64(&mut payload, num_motives);
                    write_var_u64(&mut payload, num_minors);
                    payload.push(u8::from(k));
                    write_var_u32(&mut payload, rules.len() as u32);
                    for &DeltaRecRule { ctor, nfields, rhs } in rules {
                        write_var_u32(&mut payload, ctor);
                        write_var_u64(&mut payload, nfields);
                        write_var_u32(&mut payload, rhs);
                    }
                }
            }
        }

        let total_len = NLD1_HEADER_BYTES.checked_add(payload.len()).ok_or_else(|| {
            BinaryDeltaError::new(E_DELTA_LIMIT_EXCEEDED, "wire byte length overflow")
        })?;
        if total_len > MAX_DELTA_WIRE_BYTES {
            return Err(BinaryDeltaError::new(
                E_DELTA_LIMIT_EXCEEDED,
                format!("encoded wire length {total_len} exceeds MAX_DELTA_WIRE_BYTES ({MAX_DELTA_WIRE_BYTES})"),
            ));
        }

        let mut header_prefix = [0u8; 64];
        header_prefix[0..4].copy_from_slice(&NLD1_MAGIC);
        header_prefix[4..6].copy_from_slice(&NLD1_VERSION.to_le_bytes());
        header_prefix[6..8].copy_from_slice(&0u16.to_le_bytes());
        header_prefix[8..40].copy_from_slice(&base_closure_blake3);
        header_prefix[40..44].copy_from_slice(&base_decl_count.to_le_bytes());
        header_prefix[44..48].copy_from_slice(&delta_decl_count.to_le_bytes());
        header_prefix[48..52].copy_from_slice(&string_table_len.to_le_bytes());
        header_prefix[52..56].copy_from_slice(&name_table_len.to_le_bytes());
        header_prefix[56..60].copy_from_slice(&level_table_len.to_le_bytes());
        header_prefix[60..64].copy_from_slice(&expr_table_len.to_le_bytes());

        let payload_digest = compute_payload_blake3(&header_prefix, &payload);

        let mut out = Vec::with_capacity(total_len);
        out.extend_from_slice(&header_prefix);
        out.extend_from_slice(&payload_digest);
        out.extend_from_slice(&payload);
        Ok(out)
    }
}

/// Encode a deterministic `NLD1` binary Merkle-delta wire payload directly from an already-parsed
/// [`ExportDag`], omitting all declarations whose canonical dotted name is in `base_decl_names`.
pub fn encode_delta_from_dag(
    full_dag: &ExportDag,
    base_decl_names: &BTreeSet<String>,
    base_closure_blake3: [u8; 32],
) -> Result<Vec<u8>, BinaryDeltaError> {
    let base_decl_count = u32::try_from(base_decl_names.len()).map_err(|_| {
        BinaryDeltaError::new(E_DELTA_LIMIT_EXCEEDED, "base_decl_names count exceeds u32")
    })?;
    let mut enc = DeltaEncoder::new(full_dag);
    let mut delta_decls: Vec<DeltaDecl> = Vec::new();
    let mut seen_delta: BTreeSet<u32> = BTreeSet::new();

    for &nm in full_dag.decl_order() {
        let disp = full_dag.names().display(nm);
        if base_decl_names.contains(&disp) {
            continue;
        }
        let decl = full_dag.get_decl(nm).ok_or_else(|| {
            BinaryDeltaError::new(
                E_DELTA_ENCODE_FAILED,
                format!("declaration `{disp}` absent from ExportDag"),
            )
        })?;
        if delta_decls.len() >= MAX_DELTA_DECLS {
            return Err(BinaryDeltaError::new(
                E_DELTA_LIMIT_EXCEEDED,
                format!("delta declaration count exceeds MAX_DELTA_DECLS ({MAX_DELTA_DECLS})"),
            ));
        }
        let encoded = enc.encode_decl(decl)?;
        if !seen_delta.insert(encoded.name) {
            return Err(BinaryDeltaError::new(
                E_DELTA_DUPLICATE_DECL,
                format!("duplicate delta declaration `{disp}`"),
            ));
        }
        delta_decls.push(encoded);
    }

    enc.serialize(&delta_decls, base_decl_count, base_closure_blake3)
}

/// Encode a deterministic `NLD1` binary Merkle-delta wire payload from a full Lean 4.35
/// text `leanexport` NDJSON string, emitting ONLY declarations outside `base_decl_names`.
pub fn encode_delta_from_text_export(
    full_text_export: &str,
    base_decl_names: &BTreeSet<String>,
    base_closure_blake3: [u8; 32],
) -> Result<Vec<u8>, BinaryDeltaError> {
    let raw = full_text_export.as_bytes();
    let max_text_bytes = raw.len().max(MAX_DELTA_WIRE_BYTES);
    let dag = ExportDag::parse_ndjson(raw, max_text_bytes).map_err(|e| {
        BinaryDeltaError::new(
            E_DELTA_ENCODE_FAILED,
            format!("failed to parse full text leanexport NDJSON: {e}"),
        )
    })?;
    encode_delta_from_dag(&dag, base_decl_names, base_closure_blake3)
}

/// Helper to recompute and rewrite `delta_payload_blake3` on an `NLD1` wire buffer (test/tooling
/// utility for constructing structurally mutated negative controls whose outer hash is valid).
pub fn seal_nld1_payload_digest(wire: &mut [u8]) -> Result<[u8; 32], BinaryDeltaError> {
    if wire.len() < NLD1_HEADER_BYTES {
        return Err(BinaryDeltaError::new(
            E_DELTA_TRUNCATED,
            "buffer shorter than NLD1_HEADER_BYTES",
        ));
    }
    let digest = compute_payload_blake3(&wire[0..64], &wire[NLD1_HEADER_BYTES..]);
    wire[64..96].copy_from_slice(&digest);
    Ok(digest)
}

