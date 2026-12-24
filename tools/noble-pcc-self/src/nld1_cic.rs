use alloc::{borrow::ToOwned, collections::{BTreeMap, BTreeSet}, format, rc::Rc, string::String, vec, vec::Vec};

use noble_pcc_elf_core::blake3_core::{blake3_hash_256, Blake3CoreHasher};
use noble_pcc_elf_core::dag_scc_core::is_valid_delta_str_segment;
use noble_pcc_elf_core::lean_kernel_ind_core::driver::{
    check_decl_driver, check_decl_fuel_driver, check_def_eq_fuel_driver, check_env_fuel_driver,
    check_theorem_fuel_driver, infer_type_closed_fuel_driver, infer_type_driver_step,
    verify_export_delta_driver, CicDeclEntry, CicExprKind, CicExprNode, DeclCheckInput,
    DeclCheckPayload, DriverBudgetState, DriverDeclKind, DriverLimits, InferStepInput,
    TargetRootPolicy, VerifiedDeclSummary, VerifiedDeltaReceipt, AXIOM_BIT_CLASSICAL_CHOICE,
    AXIOM_BIT_PROPEXT, AXIOM_BIT_QUOT_SOUND,
};
use noble_pcc_elf_core::lean_kernel_level_core::{
    level_node_imax, level_node_max, level_node_param, level_node_succ, LevelNode, LevelNodeKind,
};
use noble_pcc_elf_core::nld1_nfat_core::{
    parse_nld1_header_envelope, validate_nld1_stream_exhaustion, validate_nld1_table_bounds,
    MAX_NLD1_WIRE_BYTES, NLD1_HEADER_BYTES, NLD1_HEADER_PREFIX_BYTES,
};
use noble_pcc_elf_core::pqc_lms_core::ct_root_eq;

use crate::types::{deny, AdmitError, AdmitErrorKind, ExpectedStatement, MinimalBaseCheckpoint};

const NLD1_PAYLOAD_DOMAIN: &[u8] = b"noble-lean-delta-export/v1";
const NLD1_STMT_DIGEST_DOMAIN: &[u8] = b"noble-pcc-self-stmt/v1";
pub const GENESIS_MEANING_CLOSURE_DOMAIN: &[u8] = b"noble-genesis-meaning-closure/v1";
const MAX_DELTA_DEPTH: usize = 2_048;
const MAX_DELTA_LIST: usize = 16_384;
const MAX_DELTA_STR_BYTES: usize = 1024 * 1024;
const MAX_CODE_DECODE_STEPS: usize = 4_000_000;
const MAX_CODE_DECODE_BYTES: usize = 1024 * 1024;
const MAX_LITERAL_SPINE_ARGS: usize = 8;
const MAX_LET_RESOLVE_STEPS: usize = 4_096;

#[derive(Clone, Copy)]
enum RawName { Str { parent: u32, str_idx: u32 }, Num { parent: u32, val: u64 } }

#[derive(Clone)]
enum RawExpr {
    BVar(u32), Sort(u32), Const { name: u32, us: Vec<u32> }, App { f: u32, a: u32 },
    Lam { bi: u8, ty: u32, body: u32 }, Forall { bi: u8, ty: u32, body: u32 },
    Let { nondep: bool, ty: u32, val: u32, body: u32 }, NatLit(u32), StrLit(u32),
    Proj { ty_name: u32, idx: u32, st: u32 },
}

#[derive(Clone)]
struct RawDecl {
    name_str: String, name_hash: [u8; 32], kind: DriverDeclKind, level_params: Vec<u32>,
    type_expr: u32, value_expr: Option<u32>,
}

pub struct DecodedNld1 {
    pub base_closure_blake3: [u8; 32], pub base_decl_count: u32,
    strings: Vec<String>, names: Vec<RawName>, levels: Vec<LevelNode>,
    exprs: Vec<RawExpr>, decls: Vec<RawDecl>,
}

fn pt(msg: impl Into<String>) -> AdmitError { AdmitError::new(AdmitErrorKind::ProofTampered, msg) }
fn rf(msg: impl Into<String>) -> AdmitError { AdmitError::new(AdmitErrorKind::ReplayFailed, msg) }
fn cb(msg: impl Into<String>) -> AdmitError { AdmitError::new(AdmitErrorKind::CodeBindingMismatch, msg) }

struct Cursor<'a> { bytes: &'a [u8], pos: usize }
impl<'a> Cursor<'a> {
    fn u8(&mut self) -> Result<u8, AdmitError> {
        let b = *self.bytes.get(self.pos).ok_or_else(|| pt("truncated NLD1"))?;
        self.pos += 1;
        Ok(b)
    }
    fn var_u64(&mut self) -> Result<u64, AdmitError> {
        let (mut out, mut shift) = (0u64, 0u32);
        for step in 0..10u32 {
            let b = self.u8()?;
            let lo = u64::from(b & 0x7f);
            if (step == 9 && lo > 0x01) || (step > 0 && (b & 0x80) == 0 && lo == 0) { return Err(pt("non-canonical varint")); }
            out |= lo << shift;
            if (b & 0x80) == 0 { return Ok(out); }
            shift += 7;
        }
        Err(pt("unterminated varint"))
    }
    fn var_u32(&mut self) -> Result<u32, AdmitError> { u32::try_from(self.var_u64()?).map_err(|_| pt("u32 varint ovf")) }
    fn bool(&mut self) -> Result<bool, AdmitError> { match self.u8()? { 0 => Ok(false), 1 => Ok(true), _ => Err(pt("bad bool")) } }
    fn skip_name_list(&mut self, max_name: u32) -> Result<usize, AdmitError> {
        let len = self.var_u32()? as usize;
        if len > MAX_DELTA_LIST { return Err(pt("list too long")); }
        for _ in 0..len { let nm = self.var_u32()?; if nm == 0 || nm > max_name { return Err(pt("bad list name")); } }
        Ok(len)
    }
}

fn render_name(strings: &[String], names: &[RawName], mut idx: u32) -> String {
    let mut parts = Vec::new();
    while idx != 0 {
        let Some(&entry) = names.get((idx - 1) as usize) else { break };
        match entry {
            RawName::Str { parent, str_idx } => { if let Some(s) = strings.get(str_idx as usize) { parts.push(s.clone()); } idx = parent; }
            RawName::Num { parent, val } => { parts.push(format!("#{val}")); idx = parent; }
        }
    }
    parts.reverse();
    parts.join(".")
}

fn is_forbidden_native_const(name: &str) -> bool { matches!(name, "sorryAx" | "Lean.ofReduceBool" | "Lean.ofReduceNat" | "Lean.trustCompiler") }
fn is_reserved_axiom_carrier(name: &str) -> bool { matches!(name, "Quot" | "Quot.mk" | "Quot.lift" | "Quot.ind" | "Eq" | "Eq.refl" | "Iff" | "Nonempty") }

fn verify_permitted_axiom_shape(strings: &[String], names: &[RawName], levels: &[LevelNode], exprs: &[RawExpr], decl: &RawDecl) -> Result<u8, AdmitError> {
    let is_sort0 = |id: u32| matches!(exprs.get(id as usize), Some(RawExpr::Sort(0)));
    let is_bvar = |id: u32, want: u32| matches!(exprs.get(id as usize), Some(&RawExpr::BVar(v)) if v == want);
    let is_succ0 = |lid: u32| lid > 0 && levels.get((lid - 1) as usize).map(|n| matches!(n.kind, LevelNodeKind::Succ) && n.a == 0).unwrap_or(false);
    let is_param = |lid: u32, lp: u32| lid > 0 && levels.get((lid - 1) as usize).map(|n| matches!(n.kind, LevelNodeKind::Param) && n.a == lp).unwrap_or(false);
    let is_const1 = |id: u32, want: &str, lp: u32| matches!(exprs.get(id as usize), Some(RawExpr::Const { name, us }) if us.len() == 1 && is_param(us[0], lp) && render_name(strings, names, *name) == want);
    let as_app = |id: u32| match exprs.get(id as usize) { Some(&RawExpr::App { f, a }) => Some((f, a)), _ => None };
    let as_pi = |id: u32, want_bi: u8| match exprs.get(id as usize) { Some(&RawExpr::Forall { bi, ty, body }) if bi == want_bi => Some((ty, body)), _ => None };
    let is_quot_mk = |id: u32, lp: u32, arg_bv: u32| -> bool {
        let Some((f0, a0)) = as_app(id) else { return false };
        let Some((f1, a1)) = as_app(f0) else { return false };
        let Some((f2, a2)) = as_app(f1) else { return false };
        is_bvar(a0, arg_bv) && is_bvar(a1, 3) && is_bvar(a2, 4) && is_const1(f2, "Quot.mk", lp)
    };
    match decl.name_str.as_str() {
        "propext" if decl.level_params.is_empty() => {
            let Some((ta, tb, tiff, beq)) = as_pi(decl.type_expr, 1).and_then(|(ta, ba)| as_pi(ba, 1).and_then(|(tb, bb)| as_pi(bb, 0).map(|(tiff, beq)| (ta, tb, tiff, beq)))) else { return Err(rf("forged propext axiom type")); };
            let iff_ok = as_app(tiff).and_then(|(f0, a0)| as_app(f0).map(|(f1, a1)| (f1, a1, a0)))
                .map(|(f1, a1, a0)| is_bvar(a0, 0) && is_bvar(a1, 1) && matches!(exprs.get(f1 as usize), Some(RawExpr::Const { name, us }) if us.is_empty() && render_name(strings, names, *name) == "Iff")).unwrap_or(false);
            let eq_ok = as_app(beq).and_then(|(f0, r)| as_app(f0).and_then(|(f1, l)| as_app(f1).map(|(f2, ty)| (f2, ty, l, r))))
                .map(|(f2, ty, l, r)| is_bvar(r, 1) && is_bvar(l, 2) && is_sort0(ty) && matches!(exprs.get(f2 as usize), Some(RawExpr::Const { name, us }) if us.len() == 1 && is_succ0(us[0]) && render_name(strings, names, *name) == "Eq")).unwrap_or(false);
            if is_sort0(ta) && is_sort0(tb) && iff_ok && eq_ok { return Ok(AXIOM_BIT_PROPEXT); }
            Err(rf("forged propext axiom type"))
        }
        "Classical.choice" if decl.level_params.len() == 1 => {
            let lp = decl.level_params[0];
            let Some((ta, tne, bres)) = as_pi(decl.type_expr, 1).and_then(|(ta, ba)| as_pi(ba, 0).map(|(tne, bres)| (ta, tne, bres))) else { return Err(rf("forged Classical.choice axiom type")); };
            if matches!(exprs.get(ta as usize), Some(&RawExpr::Sort(l)) if is_param(l, lp)) && matches!(as_app(tne), Some((f, a)) if is_bvar(a, 0) && is_const1(f, "Nonempty", lp)) && is_bvar(bres, 1) { return Ok(AXIOM_BIT_CLASSICAL_CHOICE); }
            Err(rf("forged Classical.choice axiom type"))
        }
        "Quot.sound" if decl.level_params.len() == 1 => {
            let lp = decl.level_params[0];
            let Some((ta, tr, ta2, tb2, trab, beq)) = as_pi(decl.type_expr, 1).and_then(|(ta, ba)| as_pi(ba, 1).and_then(|(tr, br)| as_pi(br, 1).and_then(|(ta2, ba2)| as_pi(ba2, 1).and_then(|(tb2, bb2)| as_pi(bb2, 0).map(|(trab, beq)| (ta, tr, ta2, tb2, trab, beq)))))) else { return Err(rf("forged Quot.sound axiom type")); };
            let r_ok = as_pi(tr, 0).and_then(|(r0, rb0)| as_pi(rb0, 0).map(|(r1, rb1)| (r0, r1, rb1))).map(|(r0, r1, rb1)| is_bvar(r0, 0) && is_bvar(r1, 1) && is_sort0(rb1)).unwrap_or(false);
            let rab_ok = as_app(trab).and_then(|(f0, b0)| as_app(f0).map(|(f1, a0)| (f1, a0, b0))).map(|(f1, a0, b0)| is_bvar(b0, 0) && is_bvar(a0, 1) && is_bvar(f1, 2)).unwrap_or(false);
            let eq_ok = as_app(beq).and_then(|(f0, rhs)| as_app(f0).and_then(|(f1, lhs)| as_app(f1).map(|(f2, q)| (f2, q, lhs, rhs)))).map(|(f2, q, lhs, rhs)| {
                let q_ok = as_app(q).and_then(|(qf0, qr)| as_app(qf0).map(|(qf1, qa)| (qf1, qa, qr))).map(|(qf1, qa, qr)| is_bvar(qr, 3) && is_bvar(qa, 4) && is_const1(qf1, "Quot", lp)).unwrap_or(false);
                is_const1(f2, "Eq", lp) && q_ok && is_quot_mk(lhs, lp, 2) && is_quot_mk(rhs, lp, 1)
            }).unwrap_or(false);
            if matches!(exprs.get(ta as usize), Some(&RawExpr::Sort(l)) if is_param(l, lp)) && r_ok && is_bvar(ta2, 1) && is_bvar(tb2, 2) && rab_ok && eq_ok { return Ok(AXIOM_BIT_QUOT_SOUND); }
            Err(rf("forged Quot.sound axiom type"))
        }
        _ => Err(rf(format!("unpermitted axiom `{}`", decl.name_str))),
    }
}

pub fn verify_nld1_permitted_axioms(decoded: &DecodedNld1) -> Result<u8, AdmitError> {
    let mut mask = 0u8;
    for d in &decoded.decls {
        if is_reserved_axiom_carrier(&d.name_str) { return Err(rf(format!("forged delta axiom carrier `{}`", d.name_str))); }
        if matches!(d.kind, DriverDeclKind::Axiom) { mask |= verify_permitted_axiom_shape(&decoded.strings, &decoded.names, &decoded.levels, &decoded.exprs, d)?; }
    }
    Ok(mask)
}

fn check_decl_acyclic(decls: &[RawDecl], exprs: &[RawExpr], strings: &[String], names: &[RawName]) -> Result<(), AdmitError> {
    let (n, mut name_map) = (decls.len(), BTreeMap::new());
    for (idx, d) in decls.iter().enumerate() { name_map.insert(d.name_hash, idx); }
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (d_idx, d) in decls.iter().enumerate() {
        if !matches!(d.kind, DriverDeclKind::Def | DriverDeclKind::Thm | DriverDeclKind::Opaque) { continue; }
        let mut stack = vec![d.type_expr];
        if let Some(v) = d.value_expr { stack.push(v); }
        let mut seen = vec![false; exprs.len()];
        while let Some(e) = stack.pop() {
            if seen[e as usize] { continue; }
            seen[e as usize] = true;
            match &exprs[e as usize] {
                RawExpr::Const { name, us: _ } => {
                    let rendered = render_name(strings, names, *name);
                    if is_forbidden_native_const(&rendered) { return Err(rf(format!("forbidden `{rendered}`"))); }
                    if let Some(&tgt) = name_map.get(&blake3_hash_256(rendered.as_bytes())) {
                        if matches!(decls[tgt].kind, DriverDeclKind::Def | DriverDeclKind::Thm | DriverDeclKind::Opaque) {
                            if tgt == d_idx { return Err(rf("self-referential NLD1 cycle")); }
                            adj[d_idx].push(tgt);
                        }
                    }
                }
                RawExpr::App { f, a } => { stack.push(*f); stack.push(*a); }
                RawExpr::Lam { bi: _, ty, body } | RawExpr::Forall { bi: _, ty, body } => { stack.push(*ty); stack.push(*body); }
                RawExpr::Let { nondep: _, ty, val, body } => { stack.push(*ty); stack.push(*val); stack.push(*body); }
                RawExpr::Proj { ty_name: _, idx: _, st } => stack.push(*st),
                RawExpr::BVar(_) | RawExpr::Sort(_) | RawExpr::NatLit(_) | RawExpr::StrLit(_) => {}
            }
        }
    }
    let mut color = vec![0u8; n];
    for start in 0..n {
        if color[start] != 0 { continue; }
        let mut dfs = vec![(start, 0usize)];
        color[start] = 1;
        while let Some((u, ei)) = dfs.last_mut() {
            let uv = *u;
            if *ei < adj[uv].len() {
                let v = adj[uv][*ei];
                *ei += 1;
                if color[v] == 1 { return Err(rf("NLD1 decl cycle")); }
                if color[v] == 0 { color[v] = 1; dfs.push((v, 0)); }
            } else { color[uv] = 2; dfs.pop(); }
        }
    }
    Ok(())
}

pub fn decode_nld1_wire(wire: &[u8]) -> Result<DecodedNld1, AdmitError> {
    let env = parse_nld1_header_envelope(wire, MAX_NLD1_WIRE_BYTES).map_err(|e| pt(format!("NLD1 hdr: {e:?}")))?;
    validate_nld1_table_bounds(env).map_err(|e| pt(format!("NLD1 bounds: {e:?}")))?;
    let (mut base_closure, mut claimed) = ([0u8; 32], [0u8; 32]);
    base_closure.copy_from_slice(&wire[8..40]); claimed.copy_from_slice(&wire[64..96]);
    let mut hasher = Blake3CoreHasher::new();
    hasher.update(NLD1_PAYLOAD_DOMAIN); hasher.update(&[0u8]); hasher.update(&wire[..NLD1_HEADER_PREFIX_BYTES]); hasher.update(&wire[NLD1_HEADER_BYTES..]);
    if !ct_root_eq(&hasher.finalize(), &claimed) { return Err(pt("NLD1 BLAKE3 mismatch")); }

    let (mut cur, mut strings) = (Cursor { bytes: wire, pos: NLD1_HEADER_BYTES }, Vec::with_capacity(env.string_table_len as usize));
    for _ in 0..env.string_table_len {
        let slen = cur.var_u32()? as usize;
        if slen > MAX_DELTA_STR_BYTES { return Err(pt("NLD1 str too long")); }
        let end = cur.pos.checked_add(slen).ok_or_else(|| pt("str ovf"))?;
        let raw = wire.get(cur.pos..end).ok_or_else(|| pt("str OOB"))?;
        strings.push(core::str::from_utf8(raw).map_err(|_| pt("bad UTF-8"))?.to_owned());
        cur.pos = end;
    }

    let (mut names, mut ndepths) = (Vec::with_capacity(env.name_table_len as usize), Vec::<usize>::with_capacity(env.name_table_len as usize));
    for i in 1..=env.name_table_len {
        let (tag, parent) = (cur.u8()?, cur.var_u32()?);
        if parent >= i { return Err(pt("non-acyclic name")); }
        let d = if parent == 0 { 1 } else { ndepths[(parent - 1) as usize] + 1 };
        if d > MAX_DELTA_DEPTH { return Err(pt("name depth")); }
        let entry = match tag {
            1 => {
                let si = cur.var_u32()?;
                let seg = strings.get(si as usize).ok_or_else(|| pt("bad str_idx"))?;
                if !is_valid_delta_str_segment(seg.as_bytes()) { return Err(pt("bad name seg")); }
                RawName::Str { parent, str_idx: si }
            }
            2 => RawName::Num { parent, val: cur.var_u64()? },
            _ => return Err(pt("bad name tag")),
        };
        names.push(entry); ndepths.push(d);
    }

    let (mut levels, mut ldepths) = (Vec::with_capacity(env.level_table_len as usize), Vec::<usize>::with_capacity(env.level_table_len as usize));
    for i in 1..=env.level_table_len {
        let tag = cur.u8()?;
        let (node, d) = match tag {
            1 => { let a = cur.var_u32()?; if a >= i { return Err(pt("non-acyclic level")); } (level_node_succ(a), if a == 0 { 1 } else { ldepths[(a - 1) as usize] + 1 }) }
            2 | 3 => {
                let (a, b) = (cur.var_u32()?, cur.var_u32()?);
                if a >= i || b >= i { return Err(pt("non-acyclic level")); }
                let (da, db) = (if a == 0 { 0 } else { ldepths[(a - 1) as usize] }, if b == 0 { 0 } else { ldepths[(b - 1) as usize] });
                (if tag == 2 { level_node_max(a, b) } else { level_node_imax(a, b) }, da.max(db) + 1)
            }
            4 => { let nm = cur.var_u32()?; if nm == 0 || nm > env.name_table_len { return Err(pt("bad level param")); } (level_node_param(nm), 1) }
            _ => return Err(pt("bad level tag")),
        };
        if d > MAX_DELTA_DEPTH { return Err(pt("level depth")); }
        levels.push(node); ldepths.push(d);
    }

    let (mut exprs, mut edepths) = (Vec::with_capacity(env.expr_table_len as usize), Vec::<usize>::with_capacity(env.expr_table_len as usize));
    for i in 0..env.expr_table_len {
        let tag = cur.u8()?;
        let (ex, d) = match tag {
            0 => (RawExpr::BVar(cur.var_u32()?), 1),
            1 => { let l = cur.var_u32()?; if l > env.level_table_len { return Err(pt("bad Sort lvl")); } (RawExpr::Sort(l), 1) }
            2 => {
                let (nm, ulen) = (cur.var_u32()?, cur.var_u32()? as usize);
                if nm == 0 || nm > env.name_table_len || ulen > MAX_DELTA_LIST { return Err(pt("bad Const")); }
                let mut us = Vec::with_capacity(ulen);
                for _ in 0..ulen { let u = cur.var_u32()?; if u > env.level_table_len { return Err(pt("bad Const lvl")); } us.push(u); }
                (RawExpr::Const { name: nm, us }, 1)
            }
            3 => { let (f, a) = (cur.var_u32()?, cur.var_u32()?); if f >= i || a >= i { return Err(pt("non-acyclic App")); } (RawExpr::App { f, a }, edepths[f as usize].max(edepths[a as usize]) + 1) }
            4 | 5 => {
                let (bn, bi, ty, body) = (cur.var_u32()?, cur.u8()?, cur.var_u32()?, cur.var_u32()?);
                if bn > env.name_table_len || bi > 3 || ty >= i || body >= i { return Err(pt("bad Lam/Forall")); }
                (if tag == 4 { RawExpr::Lam { bi, ty, body } } else { RawExpr::Forall { bi, ty, body } }, edepths[ty as usize].max(edepths[body as usize]) + 1)
            }
            6 => {
                let (dn, nondep, ty, val, body) = (cur.var_u32()?, cur.bool()?, cur.var_u32()?, cur.var_u32()?, cur.var_u32()?);
                if dn > env.name_table_len || ty >= i || val >= i || body >= i { return Err(pt("bad LetE")); }
                (RawExpr::Let { nondep, ty, val, body }, edepths[ty as usize].max(edepths[val as usize]).max(edepths[body as usize]) + 1)
            }
            7 => {
                let si = cur.var_u32()?;
                let b = strings.get(si as usize).ok_or_else(|| pt("bad NatLit"))?.as_bytes();
                if b.is_empty() || (b.len() > 1 && b[0] == b'0') || !b.iter().all(u8::is_ascii_digit) { return Err(pt("non-canonical NatLit")); }
                (RawExpr::NatLit(si), 1)
            }
            8 => { let si = cur.var_u32()?; if (si as usize) >= strings.len() { return Err(pt("bad StrLit")); } (RawExpr::StrLit(si), 1) }
            9 => { let (tn, idx, st) = (cur.var_u32()?, cur.var_u32()?, cur.var_u32()?); if tn == 0 || tn > env.name_table_len || st >= i { return Err(pt("bad Proj")); } (RawExpr::Proj { ty_name: tn, idx, st }, edepths[st as usize] + 1) }
            _ => return Err(pt("bad expr tag")),
        };
        if d > MAX_DELTA_DEPTH { return Err(pt("expr depth")); }
        exprs.push(ex); edepths.push(d);
    }

    let (mut decls, mut seen_decls) = (Vec::with_capacity(env.delta_decl_count as usize), BTreeMap::<[u8; 32], ()>::new());
    for _ in 0..env.delta_decl_count {
        let (ktag, name_idx) = (cur.u8()?, cur.var_u32()?);
        if name_idx == 0 || name_idx > env.name_table_len { return Err(pt("bad decl name")); }
        let name_str = render_name(&strings, &names, name_idx);
        let name_hash = blake3_hash_256(name_str.as_bytes());
        if seen_decls.insert(name_hash, ()).is_some() { return Err(pt("duplicate decl")); }
        let lp_len = cur.var_u32()? as usize;
        if lp_len > MAX_DELTA_LIST { return Err(pt("decl lps")); }
        let mut level_params = Vec::with_capacity(lp_len);
        for _ in 0..lp_len { let lp = cur.var_u32()?; if lp == 0 || lp > env.name_table_len { return Err(pt("bad decl lp")); } level_params.push(lp); }
        let type_expr = cur.var_u32()?;
        if type_expr >= env.expr_table_len { return Err(pt("bad decl type")); }
        let mut value_expr = None;
        let kind = match ktag {
            0 => DriverDeclKind::Axiom,
            1 => { let v = cur.var_u32()?; if v >= env.expr_table_len { return Err(pt("bad def val")); } value_expr = Some(v); match cur.u8()? { 0 | 1 => {} 2 => { let _ = cur.var_u32()?; } _ => return Err(pt("bad hint")) } DriverDeclKind::Def }
            2 | 3 => { let v = cur.var_u32()?; if v >= env.expr_table_len { return Err(pt("bad thm val")); } value_expr = Some(v); if ktag == 2 { DriverDeclKind::Thm } else { DriverDeclKind::Opaque } }
            4 => { if cur.u8()? > 3 { return Err(pt("bad quot")); } DriverDeclKind::Quot }
            5 => { let (_, _) = (cur.var_u64()?, cur.var_u64()?); let (_, _) = (cur.skip_name_list(env.name_table_len)?, cur.skip_name_list(env.name_table_len)?); let (_, _, nn) = (cur.bool()?, cur.bool()?, cur.var_u64()?); if nn != 0 { return Err(rf("unpinned num_nested != 0")); } DriverDeclKind::Ind }
            6 => { let cp = cur.var_u32()?; if cp == 0 || cp > env.name_table_len { return Err(pt("bad ctor parent")); } let (_, _, _) = (cur.var_u64()?, cur.var_u64()?, cur.var_u64()?); DriverDeclKind::Ctor }
            7 => {
                let _ = cur.skip_name_list(env.name_table_len)?;
                for _ in 0..4 { let _ = cur.var_u64()?; }
                let rl = cur.var_u32()? as usize;
                if rl > MAX_DELTA_LIST { return Err(pt("rec rules")); }
                for _ in 0..rl { let (c, _nf, rhs) = (cur.var_u32()?, cur.var_u64()?, cur.var_u32()?); if c == 0 || c > env.name_table_len || rhs >= env.expr_table_len { return Err(pt("bad rec rule")); } }
                let _k = cur.bool()?;
                DriverDeclKind::Rec
            }
            _ => return Err(pt("bad decl kind")),
        };
        decls.push(RawDecl { name_str, name_hash, kind, level_params, type_expr, value_expr });
    }
    validate_nld1_stream_exhaustion(cur.pos, wire.len()).map_err(|e| pt(format!("trailing bytes: {e:?}")))?;
    check_decl_acyclic(&decls, &exprs, &strings, &names)?;
    Ok(DecodedNld1 { base_closure_blake3: base_closure, base_decl_count: env.base_decl_count, strings, names, levels, exprs, decls })
}

fn hash_lp_str(h: &mut Blake3CoreHasher, s: &str) { h.update(&(s.len() as u32).to_le_bytes()); h.update(s.as_bytes()); }

pub fn compute_canonical_expr_blake3(decoded: &DecodedNld1, eid: u32) -> [u8; 32] {
    if (eid as usize) >= decoded.exprs.len() { return [0u8; 32]; }
    let mut lm = Vec::with_capacity(decoded.levels.len() + 1);
    lm.push(blake3_hash_256(b"noble-pcc-self-lvl/v1\0\0"));
    for &n in &decoded.levels {
        let mut h = Blake3CoreHasher::new();
        h.update(b"noble-pcc-self-lvl/v1\0"); h.update(&[n.kind as u8 + 1]);
        match n.kind {
            LevelNodeKind::Zero => {}
            LevelNodeKind::Succ => h.update(&lm[n.a as usize]),
            LevelNodeKind::Max | LevelNodeKind::IMax => { h.update(&lm[n.a as usize]); h.update(&lm[n.b as usize]); }
            LevelNodeKind::Param => hash_lp_str(&mut h, &render_name(&decoded.strings, &decoded.names, n.a)),
        }
        lm.push(h.finalize());
    }
    let mut em: Vec<[u8; 32]> = Vec::with_capacity(eid as usize + 1);
    for ex in &decoded.exprs[..=eid as usize] {
        let mut h = Blake3CoreHasher::new();
        h.update(NLD1_STMT_DIGEST_DOMAIN); h.update(&[0u8]);
        match ex {
            RawExpr::BVar(v) => { h.update(&[0]); h.update(&u64::from(*v).to_le_bytes()); }
            RawExpr::Sort(l) => { h.update(&[1]); h.update(&lm[*l as usize]); }
            RawExpr::Const { name, us } => { h.update(&[2]); hash_lp_str(&mut h, &render_name(&decoded.strings, &decoded.names, *name)); h.update(&(us.len() as u32).to_le_bytes()); for &u in us { h.update(&lm[u as usize]); } }
            RawExpr::App { f, a } => { h.update(&[3]); h.update(&em[*f as usize]); h.update(&em[*a as usize]); }
            RawExpr::Lam { bi, ty, body } => { h.update(&[4, *bi]); h.update(&em[*ty as usize]); h.update(&em[*body as usize]); }
            RawExpr::Forall { bi, ty, body } => { h.update(&[5, *bi]); h.update(&em[*ty as usize]); h.update(&em[*body as usize]); }
            RawExpr::Let { nondep, ty, val, body } => { h.update(&[6, u8::from(*nondep)]); h.update(&em[*ty as usize]); h.update(&em[*val as usize]); h.update(&em[*body as usize]); }
            RawExpr::NatLit(si) => { h.update(&[7]); hash_lp_str(&mut h, &decoded.strings[*si as usize]); }
            RawExpr::StrLit(si) => { h.update(&[8]); hash_lp_str(&mut h, &decoded.strings[*si as usize]); }
            RawExpr::Proj { ty_name, idx, st } => { h.update(&[9]); hash_lp_str(&mut h, &render_name(&decoded.strings, &decoded.names, *ty_name)); h.update(&u64::from(*idx).to_le_bytes()); h.update(&em[*st as usize]); }
        }
        em.push(h.finalize());
    }
    em[eid as usize]
}

struct LetFrame { val: u32, val_env: LetEnv, outer: LetEnv }
type LetEnv = Option<Rc<LetFrame>>;

fn app_spine(exprs: &[RawExpr], mut cur: u32) -> Result<(u32, Vec<u32>), AdmitError> {
    let mut args = Vec::new();
    while let Some(&RawExpr::App { f, a }) = exprs.get(cur as usize) {
        if args.len() >= MAX_LITERAL_SPINE_ARGS { return Err(cb("code literal spine too long")); }
        args.push(a);
        cur = f;
    }
    args.reverse();
    Ok((cur, args))
}

fn resolve_let(exprs: &[RawExpr], mut cur: u32, lenv: &LetEnv) -> Result<(u32, LetEnv), AdmitError> {
    let mut cur_env = lenv.clone();
    for _ in 0..MAX_LET_RESOLVE_STEPS {
        let Some(&RawExpr::BVar(idx)) = exprs.get(cur as usize) else { return Ok((cur, cur_env)); };
        let mut frame = cur_env;
        for _ in 0..idx { frame = frame.and_then(|f| f.outer.clone()); }
        let f = frame.ok_or_else(|| cb("unbound BVar in code literal"))?;
        cur = f.val;
        cur_env = f.val_env.clone();
    }
    Err(cb("let-resolve limit exceeded in code literal"))
}

fn is_base_const_name(base: &MinimalBaseCheckpoint, delta_by_name: &BTreeMap<&str, &RawDecl>, decoded: &DecodedNld1, eid: u32, want: &str) -> bool {
    matches!(decoded.exprs.get(eid as usize), Some(RawExpr::Const { name, us: _ }) if render_name(&decoded.strings, &decoded.names, *name) == want && base.base_decl_names.contains_key(want) && !delta_by_name.contains_key(want))
}

fn is_list_head(base: &MinimalBaseCheckpoint, delta_by_name: &BTreeMap<&str, &RawDecl>, decoded: &DecodedNld1, eid: u32) -> bool {
    matches!(decoded.exprs.get(eid as usize), Some(RawExpr::Const { name, us }) if render_name(&decoded.strings, &decoded.names, *name) == "List" && base.base_decl_names.contains_key("List") && !delta_by_name.contains_key("List") && (us.is_empty() || us.as_slice() == [0]))
}

fn is_list_elem_ty(base: &MinimalBaseCheckpoint, delta_by_name: &BTreeMap<&str, &RawDecl>, decoded: &DecodedNld1, eid: u32, chunked: bool) -> bool {
    if !chunked { return is_base_const_name(base, delta_by_name, decoded, eid, "UInt8"); }
    let Ok((h, args)) = app_spine(&decoded.exprs, eid) else { return false };
    args.len() == 1 && is_list_head(base, delta_by_name, decoded, h) && is_base_const_name(base, delta_by_name, decoded, args[0], "UInt8")
}

fn is_list_ty(base: &MinimalBaseCheckpoint, delta_by_name: &BTreeMap<&str, &RawDecl>, decoded: &DecodedNld1, eid: u32, chunked: bool) -> bool {
    let Ok((h, args)) = app_spine(&decoded.exprs, eid) else { return false };
    args.len() == 1 && is_list_head(base, delta_by_name, decoded, h) && is_list_elem_ty(base, delta_by_name, decoded, args[0], chunked)
}

fn decode_u8_elem(base: &MinimalBaseCheckpoint, delta_by_name: &BTreeMap<&str, &RawDecl>, decoded: &DecodedNld1, id: u32, lenv: &LetEnv) -> Result<u8, AdmitError> {
    let (id, lenv) = resolve_let(&decoded.exprs, id, lenv)?;
    let (h, args) = app_spine(&decoded.exprs, id)?;
    let [ty, lit, inst] = args.as_slice() else { return Err(cb("code byte must be `@OfNat.ofNat UInt8 n (UInt8.instOfNat n)`")); };
    if !is_base_const_name(base, delta_by_name, decoded, h, "OfNat.ofNat") { return Err(cb("code byte head must be base `OfNat.ofNat`")); }
    let (ty, _) = resolve_let(&decoded.exprs, *ty, &lenv)?;
    if !is_base_const_name(base, delta_by_name, decoded, ty, "UInt8") { return Err(cb("code byte type must be base `UInt8`")); }
    let (lit_id, _) = resolve_let(&decoded.exprs, *lit, &lenv)?;
    let Some(&RawExpr::NatLit(si)) = decoded.exprs.get(lit_id as usize) else { return Err(cb("code byte must be NatLit")); };
    let lit_str = &decoded.strings[si as usize];
    let (inst_id, inst_env) = resolve_let(&decoded.exprs, *inst, &lenv)?;
    let (ih, iargs) = app_spine(&decoded.exprs, inst_id)?;
    let [ilit] = iargs.as_slice() else { return Err(cb("code byte inst must be `UInt8.instOfNat n`")); };
    if !is_base_const_name(base, delta_by_name, decoded, ih, "UInt8.instOfNat") { return Err(cb("code byte inst head must be base `UInt8.instOfNat`")); }
    let (ilit_id, _) = resolve_let(&decoded.exprs, *ilit, &inst_env)?;
    let Some(&RawExpr::NatLit(isi)) = decoded.exprs.get(ilit_id as usize) else { return Err(cb("code byte inst arg must be NatLit")); };
    if &decoded.strings[isi as usize] != lit_str { return Err(cb("code byte inst literal disagrees with value literal")); }
    lit_str.parse::<u8>().map_err(|_| cb(format!("code byte `{lit_str}` out of 0..=255")))
}

fn decode_code_def_bytes(base: &MinimalBaseCheckpoint, delta_by_name: &BTreeMap<&str, &RawDecl>, decoded: &DecodedNld1, val_eid: u32, chunked: bool) -> Result<Vec<u8>, AdmitError> {
    let (mut out, mut stack, mut steps) = (Vec::new(), vec![(val_eid, None, chunked)], 0usize);
    while let Some((raw_id, raw_env, cur_chunked)) = stack.pop() {
        steps = steps.saturating_add(1);
        if steps > MAX_CODE_DECODE_STEPS { return Err(cb("code def decode step limit exceeded")); }
        let (id, lenv) = resolve_let(&decoded.exprs, raw_id, &raw_env)?;
        if let Some(&RawExpr::Let { nondep: _, ty, val, body }) = decoded.exprs.get(id as usize) {
            if !is_list_ty(base, delta_by_name, decoded, ty, cur_chunked) { return Err(cb("let-bound code literal must have List UInt8 type")); }
            let frame = Rc::new(LetFrame { val, val_env: lenv.clone(), outer: lenv });
            stack.push((body, Some(frame), cur_chunked));
            continue;
        }
        let (h, args) = app_spine(&decoded.exprs, id)?;
        if is_base_const_name(base, delta_by_name, decoded, h, "List.nil") {
            let [ety] = args.as_slice() else { return Err(cb("List.nil arity")); };
            if !is_list_elem_ty(base, delta_by_name, decoded, *ety, cur_chunked) { return Err(cb("List.nil elem type mismatch")); }
            continue;
        }
        if is_base_const_name(base, delta_by_name, decoded, h, "List.cons") {
            let [ety, hd, tl] = args.as_slice() else { return Err(cb("List.cons arity")); };
            if !is_list_elem_ty(base, delta_by_name, decoded, *ety, cur_chunked) { return Err(cb("List.cons elem type mismatch")); }
            stack.push((*tl, lenv.clone(), cur_chunked));
            if cur_chunked { stack.push((*hd, lenv, false)); } else {
                if out.len() >= MAX_CODE_DECODE_BYTES { return Err(cb("code def exceeds 1 MiB limit")); }
                out.push(decode_u8_elem(base, delta_by_name, decoded, *hd, &lenv)?);
            }
            continue;
        }
        return Err(cb("code def value must be base List.cons/List.nil literal"));
    }
    Ok(out)
}

/// Extracts `(decoded_code_bytes, thm_references_code_def, meaning_closure_blake3)` from a decoded
/// `NLD1` delta for `(target_root, code_def_name)`, mirroring `noble-verify-core` C1/C2 semantics.
pub fn extract_genesis_code_binding(base: &MinimalBaseCheckpoint, decoded: &DecodedNld1, target_root: &str, code_def_name: &str) -> Result<(Vec<u8>, bool, [u8; 32]), AdmitError> {
    let mut delta_by_name: BTreeMap<&str, &RawDecl> = BTreeMap::new();
    for d in &decoded.decls { delta_by_name.insert(d.name_str.as_str(), d); }
    let code_decl = *delta_by_name.get(code_def_name).ok_or_else(|| cb(format!("code def `{code_def_name}` absent from delta")))?;
    if !matches!(code_decl.kind, DriverDeclKind::Def) || !code_decl.level_params.is_empty() { return Err(cb(format!("code def `{code_def_name}` must be a monomorphic def"))); }
    let val_eid = code_decl.value_expr.ok_or_else(|| cb(format!("code def `{code_def_name}` missing value")))?;
    let chunked = if is_list_ty(base, &delta_by_name, decoded, code_decl.type_expr, false) { false }
        else if is_list_ty(base, &delta_by_name, decoded, code_decl.type_expr, true) { true }
        else { return Err(cb(format!("code def `{code_def_name}` must have type `List UInt8` or `List (List UInt8)`"))); };
    let decoded_bytes = decode_code_def_bytes(base, &delta_by_name, decoded, val_eid, chunked)?;
    let target_decl = *delta_by_name.get(target_root).ok_or_else(|| rf(format!("target_root `{target_root}` absent")))?;

    let mut closure = BTreeSet::<String>::new();
    let (mut code_referenced, mut pending_exprs, mut pending_decls, mut seen_expr) = (false, vec![target_decl.type_expr], Vec::<String>::new(), vec![false; decoded.exprs.len()]);
    loop {
        while let Some(root_e) = pending_exprs.pop() {
            let mut estack = vec![root_e];
            while let Some(e) = estack.pop() {
                if seen_expr[e as usize] { continue; }
                seen_expr[e as usize] = true;
                match &decoded.exprs[e as usize] {
                    RawExpr::Const { name, us: _ } => pending_decls.push(render_name(&decoded.strings, &decoded.names, *name)),
                    RawExpr::App { f, a } => { estack.push(*f); estack.push(*a); }
                    RawExpr::Lam { bi: _, ty, body } | RawExpr::Forall { bi: _, ty, body } => { estack.push(*ty); estack.push(*body); }
                    RawExpr::Let { nondep: _, ty, val, body } => { estack.push(*ty); estack.push(*val); estack.push(*body); }
                    RawExpr::Proj { ty_name, idx: _, st } => { pending_decls.push(render_name(&decoded.strings, &decoded.names, *ty_name)); estack.push(*st); }
                    RawExpr::BVar(_) | RawExpr::Sort(_) | RawExpr::NatLit(_) | RawExpr::StrLit(_) => {}
                }
            }
        }
        let Some(dname) = pending_decls.pop() else { break };
        if dname == code_def_name { if !code_referenced { code_referenced = true; pending_exprs.push(code_decl.type_expr); } continue; }
        let Some(&decl) = delta_by_name.get(dname.as_str()) else { continue };
        if !closure.insert(dname) { continue; }
        pending_exprs.push(decl.type_expr);
        if matches!(decl.kind, DriverDeclKind::Def | DriverDeclKind::Opaque) { if let Some(v) = decl.value_expr { pending_exprs.push(v); } }
    }

    let mut h = Blake3CoreHasher::new();
    h.update(GENESIS_MEANING_CLOSURE_DOMAIN); h.update(&[0u8]); h.update(b"code:");
    hash_lp_str(&mut h, code_def_name);
    h.update(&compute_canonical_expr_blake3(decoded, code_decl.type_expr));
    h.update(&(closure.len() as u64).to_le_bytes());
    for dname in &closure {
        let decl = delta_by_name[dname.as_str()];
        h.update(b"decl:"); hash_lp_str(&mut h, &decl.name_str); h.update(&[decl.kind as u8]);
        h.update(&(decl.level_params.len() as u64).to_le_bytes());
        for &lp in &decl.level_params { hash_lp_str(&mut h, &render_name(&decoded.strings, &decoded.names, lp)); }
        h.update(&compute_canonical_expr_blake3(decoded, decl.type_expr));
        if matches!(decl.kind, DriverDeclKind::Def | DriverDeclKind::Opaque) {
            if let Some(v) = decl.value_expr { h.update(&[1u8]); h.update(&compute_canonical_expr_blake3(decoded, v)); continue; }
        }
        h.update(&[0u8]);
    }
    Ok((decoded_bytes, code_referenced, h.finalize()))
}

pub fn derive_genesis_meaning_closure_blake3(base: &MinimalBaseCheckpoint, spec_nld1_wire: &[u8], target_root: &str, code_def_name: &str) -> Result<[u8; 32], AdmitError> {
    let decoded = decode_nld1_wire(spec_nld1_wire)?;
    let (_, code_referenced, closure_b3) = extract_genesis_code_binding(base, &decoded, target_root, code_def_name)?;
    if !code_referenced { return deny(AdmitErrorKind::CodeNotReferenced, format!("spec target `{target_root}` does not reference `{code_def_name}`")); }
    Ok(closure_b3)
}

fn ensure_sort(lvl_id: u32, base_lvl_len: u32, sort_cache: &mut BTreeMap<u32, u32>, delta_lvls: &mut Vec<LevelNode>, exs: &mut Vec<CicExprNode>) -> u32 {
    if let Some(&id) = sort_cache.get(&lvl_id) { return id; }
    let succ_lvl_id = base_lvl_len + delta_lvls.len() as u32;
    delta_lvls.push(level_node_succ(lvl_id));
    let succ_expr_id = exs.len() as u32;
    exs.push(CicExprNode { kind: CicExprKind::Sort, a: succ_lvl_id, b: u32::MAX, c: 0 });
    let cur_expr_id = exs.len() as u32;
    exs.push(CicExprNode { kind: CicExprKind::Sort, a: lvl_id, b: succ_expr_id, c: 0 });
    sort_cache.insert(lvl_id, cur_expr_id);
    cur_expr_id
}

struct LowerCtx<'a> {
    decoded: &'a DecodedNld1, base_lvl_len: u32,
    base_cfg: noble_pcc_elf_core::lean_kernel_ind_core::driver::CicEnvConfig,
    name_to_id: &'a BTreeMap<String, u32>, decl_type_by_id: BTreeMap<u32, u32>,
    sort_cache: BTreeMap<u32, u32>, intern: BTreeMap<(u8, u32, u32, u32), u32>,
    delta_levels: Vec<LevelNode>, exprs: Vec<CicExprNode>, map_eid: Vec<Option<u32>>,
}

impl<'a> LowerCtx<'a> {
    fn lower(&mut self, root: u32) -> Result<u32, AdmitError> {
        let mut stack = vec![(root, false)];
        while let Some((eid, ready)) = stack.pop() {
            if self.map_eid[eid as usize].is_some() { continue; }
            if !ready {
                stack.push((eid, true));
                match &self.decoded.exprs[eid as usize] {
                    RawExpr::App { f, a } => { stack.push((*a, false)); stack.push((*f, false)); }
                    RawExpr::Lam { bi: _, ty, body } | RawExpr::Forall { bi: _, ty, body } => { stack.push((*body, false)); stack.push((*ty, false)); }
                    RawExpr::Let { nondep: _, ty, val, body } => { stack.push((*body, false)); stack.push((*val, false)); stack.push((*ty, false)); }
                    RawExpr::Proj { ty_name: _, idx: _, st } => stack.push((*st, false)),
                    RawExpr::BVar(_) | RawExpr::Sort(_) | RawExpr::Const { name: _, us: _ } | RawExpr::NatLit(_) | RawExpr::StrLit(_) => {}
                }
                continue;
            }
            let get = |m: &[Option<u32>], x: u32| m[x as usize].ok_or_else(|| rf("unlowered child"));
            let node = match &self.decoded.exprs[eid as usize] {
                RawExpr::BVar(v) => CicExprNode { kind: CicExprKind::BVar, a: *v, b: 0, c: 0 },
                RawExpr::Sort(lid) => {
                    let mapped = if *lid == 0 { 0 } else { self.base_lvl_len + *lid - 1 };
                    let id = ensure_sort(mapped, self.base_lvl_len, &mut self.sort_cache, &mut self.delta_levels, &mut self.exprs);
                    self.map_eid[eid as usize] = Some(id);
                    continue;
                }
                RawExpr::Const { name, us } => {
                    let rendered = render_name(&self.decoded.strings, &self.decoded.names, *name);
                    let cid = *self.name_to_id.get(&rendered).ok_or_else(|| rf(format!("unknown const `{rendered}`")))?;
                    let cty = *self.decl_type_by_id.get(&cid).ok_or_else(|| rf(format!("const `{rendered}` not declared")))?;
                    CicExprNode { kind: CicExprKind::Const, a: cid, b: us.len() as u32, c: cty }
                }
                RawExpr::App { f, a } => {
                    let (fi, ai) = (get(&self.map_eid, *f)?, get(&self.map_eid, *a)?);
                    let cod = match self.exprs[fi as usize] {
                        CicExprNode { kind: CicExprKind::Const, a: _, b: _, c } | CicExprNode { kind: CicExprKind::App, a: _, b: _, c } => match self.exprs[c as usize] {
                            CicExprNode { kind: CicExprKind::ForallE, a: _, b: body_ty, c: _ } => body_ty,
                            CicExprNode { kind: _, a: _, b: _, c: _ } => 0,
                        },
                        CicExprNode { kind: _, a: _, b: _, c: _ } => 0,
                    };
                    CicExprNode { kind: CicExprKind::App, a: fi, b: ai, c: cod }
                }
                RawExpr::Lam { bi: _, ty, body } => {
                    let (ti, bi) = (get(&self.map_eid, *ty)?, get(&self.map_eid, *body)?);
                    let prop = ensure_sort(0, self.base_lvl_len, &mut self.sort_cache, &mut self.delta_levels, &mut self.exprs);
                    let pi = self.exprs.len() as u32;
                    self.exprs.push(CicExprNode { kind: CicExprKind::ForallE, a: ti, b: bi, c: prop });
                    CicExprNode { kind: CicExprKind::Lam, a: ti, b: bi, c: pi }
                }
                RawExpr::Forall { bi: _, ty, body } => {
                    let (ti, bi) = (get(&self.map_eid, *ty)?, get(&self.map_eid, *body)?);
                    let out_lvl = match self.exprs[bi as usize] {
                        CicExprNode { kind: CicExprKind::Sort, a: 0, b: _, c: _ } => 1,
                        CicExprNode { kind: CicExprKind::Sort, a: 1, b: _, c: _ } => 2,
                        CicExprNode { kind: _, a: _, b: _, c: _ } => 0,
                    };
                    let out_sort = ensure_sort(out_lvl, self.base_lvl_len, &mut self.sort_cache, &mut self.delta_levels, &mut self.exprs);
                    CicExprNode { kind: CicExprKind::ForallE, a: ti, b: bi, c: out_sort }
                }
                RawExpr::Let { nondep: _, ty, val, body } => CicExprNode { kind: CicExprKind::LetE, a: get(&self.map_eid, *ty)?, b: get(&self.map_eid, *val)?, c: get(&self.map_eid, *body)? },
                RawExpr::NatLit(si) => CicExprNode { kind: CicExprKind::LitNat, a: *si, b: self.base_cfg.nat_const_expr, c: 0 },
                RawExpr::StrLit(si) => CicExprNode { kind: CicExprKind::LitStr, a: *si, b: self.base_cfg.string_const_expr, c: 0 },
                RawExpr::Proj { ty_name, idx: fi, st } => {
                    let rendered = render_name(&self.decoded.strings, &self.decoded.names, *ty_name);
                    let tid = *self.name_to_id.get(&rendered).ok_or_else(|| rf(format!("unknown proj `{rendered}`")))?;
                    CicExprNode { kind: CicExprKind::Proj, a: tid, b: *fi, c: get(&self.map_eid, *st)? }
                }
            };
            let key = (node.kind as u8, node.a, node.b, node.c);
            let id = if let Some(&existing) = self.intern.get(&key) { existing } else { let new_id = self.exprs.len() as u32; self.exprs.push(node); self.intern.insert(key, new_id); new_id };
            self.map_eid[eid as usize] = Some(id);
        }
        self.map_eid[root as usize].ok_or_else(|| rf("failed to lower expr"))
    }
}

fn subst_bvar0(exprs: &mut Vec<CicExprNode>, eid: u32, repl: u32, depth: u32) -> u32 {
    if depth > 64 { return eid; }
    let n = exprs[eid as usize];
    let updated = match n.kind {
        CicExprKind::BVar if n.a == depth => return repl,
        CicExprKind::App => CicExprNode { kind: CicExprKind::App, a: subst_bvar0(exprs, n.a, repl, depth), b: subst_bvar0(exprs, n.b, repl, depth), c: subst_bvar0(exprs, n.c, repl, depth) },
        CicExprKind::ForallE | CicExprKind::Lam => CicExprNode { kind: n.kind, a: subst_bvar0(exprs, n.a, repl, depth), b: subst_bvar0(exprs, n.b, repl, depth + 1), c: n.c },
        CicExprKind::LetE => CicExprNode { kind: CicExprKind::LetE, a: subst_bvar0(exprs, n.a, repl, depth), b: subst_bvar0(exprs, n.b, repl, depth), c: subst_bvar0(exprs, n.c, repl, depth + 1) },
        CicExprKind::Proj => CicExprNode { kind: CicExprKind::Proj, a: n.a, b: n.b, c: subst_bvar0(exprs, n.c, repl, depth) },
        CicExprKind::BVar | CicExprKind::Sort | CicExprKind::Const | CicExprKind::LitNat | CicExprKind::LitStr => return eid,
    };
    let id = exprs.len() as u32;
    exprs.push(updated);
    id
}

fn unfold_delta_defs(exprs: &mut Vec<CicExprNode>, def_vals: &BTreeMap<u32, u32>, eid: u32, rem: u32) -> u32 {
    if rem == 0 { return eid; }
    let n = exprs[eid as usize];
    match n.kind {
        CicExprKind::Const => if let Some(&v) = def_vals.get(&n.a) { unfold_delta_defs(exprs, def_vals, v, rem - 1) } else { eid },
        CicExprKind::App => {
            let (na, nb) = (unfold_delta_defs(exprs, def_vals, n.a, rem - 1), unfold_delta_defs(exprs, def_vals, n.b, rem - 1));
            if na == n.a && nb == n.b { eid } else { let id = exprs.len() as u32; exprs.push(CicExprNode { kind: CicExprKind::App, a: na, b: nb, c: n.c }); id }
        }
        CicExprKind::BVar | CicExprKind::Sort | CicExprKind::Lam | CicExprKind::ForallE | CicExprKind::LetE | CicExprKind::LitNat | CicExprKind::LitStr | CicExprKind::Proj => eid,
    }
}

fn verify_dep_app_thm(
    base: &MinimalBaseCheckpoint, ctx: &mut LowerCtx<'_>, prev_env: &[CicDeclEntry],
    def_vals: &BTreeMap<u32, u32>, did: u32, type_id: u32, val_id: u32, limits: DriverLimits, fuel: u32,
) -> Result<VerifiedDeclSummary, AdmitError> {
    let ty_sort = infer_type_closed_fuel_driver(&base.base_levels, &ctx.delta_levels, &ctx.exprs, prev_env, base.env_cfg, type_id, fuel).map_err(|e| rf(format!("dep thm ty: {e:?}")))?;
    if !matches!(ctx.exprs[ty_sort as usize], CicExprNode { kind: CicExprKind::Sort, a: 0, b: _, c: _ }) { return Err(rf("dep thm not Prop")); }
    let CicExprNode { kind: CicExprKind::App, a: fi, b: ai, c: _ } = ctx.exprs[val_id as usize] else { return Err(rf("dep thm proof must be App")); };
    let f_ty = infer_type_closed_fuel_driver(&base.base_levels, &ctx.delta_levels, &ctx.exprs, prev_env, base.env_cfg, fi, fuel).map_err(|e| rf(format!("dep thm fn: {e:?}")))?;
    let CicExprNode { kind: CicExprKind::ForallE, a: dom, b: cod, c: _ } = ctx.exprs[f_ty as usize] else { return Err(rf("dep thm fn not ForallE")); };
    let a_ty = infer_type_closed_fuel_driver(&base.base_levels, &ctx.delta_levels, &ctx.exprs, prev_env, base.env_cfg, ai, fuel).map_err(|e| rf(format!("dep thm arg: {e:?}")))?;
    if !check_def_eq_fuel_driver(&base.base_levels, &ctx.delta_levels, &ctx.exprs, a_ty, dom, fuel).map_err(|e| rf(format!("dep thm dom: {e:?}")))? { return Err(rf("dep thm arg type mismatch")); }
    let budget = DriverBudgetState { steps: 0, max_steps: limits.max_steps, max_depth: limits.max_depth };
    let (budget, _) = infer_type_driver_step(budget, 0, InferStepInput::App { head_is_forall: true, check_arg: true, arg_ty_def_eq_dom: true }).map_err(|e| rf(format!("infer_type_driver_step: {e:?}")))?;
    let inst = subst_bvar0(&mut ctx.exprs, cod, ai, 0);
    let (u_inst, u_ty) = (unfold_delta_defs(&mut ctx.exprs, def_vals, inst, 32), unfold_delta_defs(&mut ctx.exprs, def_vals, type_id, 32));
    if !check_def_eq_fuel_driver(&base.base_levels, &ctx.delta_levels, &ctx.exprs, u_inst, u_ty, fuel).map_err(|e| rf(format!("dep thm eq: {e:?}")))? { return Err(rf("dep thm instantiated type mismatch")); }
    let (_, summary) = check_decl_driver(budget, &base.base_levels, &ctx.delta_levels, DeclCheckInput {
        decl_name: did, level_params_unique: true, level_params_len: 0, expr_level_params_valid: true,
        payload: DeclCheckPayload::Thm { ty_is_sort: true, ty_sort_level: 0, level_fuel: fuel, has_value_expr: true, val_ty_def_eq_ty: true },
    }).map_err(|e| rf(format!("check_decl_driver: {e:?}")))?;
    Ok(summary)
}

pub(crate) fn replay_nld1_with_driver_decoded(
    base: &MinimalBaseCheckpoint, nld1_wire: &[u8], target_root: &str,
    expected_stmt: &ExpectedStatement, limits: DriverLimits, fuel: u32,
) -> Result<(VerifiedDeltaReceipt, [u8; 32], DecodedNld1), AdmitError> {
    if base.base_decl_names.contains_key(target_root) { return deny(AdmitErrorKind::MissingEmbeddedNld1, "target_root already in base checkpoint"); }
    let decoded = decode_nld1_wire(nld1_wire)?;
    let base_lvl_len = base.base_levels.len() as u32;
    let remap_lvl = |lid: u32| if lid == 0 { 0 } else { base_lvl_len + lid - 1 };
    let delta_levels: Vec<LevelNode> = decoded.levels.iter().map(|&n| match n.kind {
        LevelNodeKind::Zero | LevelNodeKind::Param => n,
        LevelNodeKind::Succ => level_node_succ(remap_lvl(n.a)),
        LevelNodeKind::Max => level_node_max(remap_lvl(n.a), remap_lvl(n.b)),
        LevelNodeKind::IMax => level_node_imax(remap_lvl(n.a), remap_lvl(n.b)),
    }).collect();

    let (mut name_to_id, mut next_id) = (base.base_decl_names.clone(), base.base_decl_names.values().copied().max().unwrap_or(0) + 1);
    let mut delta_ids = Vec::with_capacity(decoded.decls.len());
    for d in &decoded.decls {
        if base.base_decl_names.contains_key(&d.name_str) { return Err(rf(format!("delta shadows base `{}`", d.name_str))); }
        name_to_id.insert(d.name_str.clone(), next_id);
        delta_ids.push(next_id);
        next_id += 1;
    }
    let target_id = *name_to_id.get(target_root).ok_or_else(|| rf("target_root missing in delta"))?;
    let base_expr_len = base.base_exprs.len() as u32;
    let (mut sort_cache, mut intern) = (BTreeMap::new(), BTreeMap::<(u8, u32, u32, u32), u32>::new());
    for (idx, e) in base.base_exprs.iter().enumerate() {
        intern.insert((e.kind as u8, e.a, e.b, e.c), idx as u32);
        if matches!(e.kind, CicExprKind::Sort) && (e.b as usize) < base.base_exprs.len() && e.b != idx as u32 { sort_cache.insert(e.a, idx as u32); }
    }
    let mut decl_type_by_id = BTreeMap::new();
    for d in &base.base_env { decl_type_by_id.insert(d.name, d.type_expr); }
    let mut ctx = LowerCtx { decoded: &decoded, base_lvl_len, base_cfg: base.env_cfg, name_to_id: &name_to_id, decl_type_by_id, sort_cache, intern, delta_levels, exprs: base.base_exprs.clone(), map_eid: vec![None; decoded.exprs.len()] };

    let n = decoded.decls.len();
    let mut env = Vec::with_capacity(n + base.base_env.len());
    env.resize(n, CicDeclEntry { name: 0, kind: DriverDeclKind::Axiom, level_params_len: 0, type_expr: 0, value_expr: None, axiom_permitted: false, quot_eq_single_ctor: false, ind_mutual_scc_valid: false, ind_ctors_strictly_positive: false, ctor_parent_ind: 0, is_struct_proj_target: false, rec_rules_valid: false });
    env.extend_from_slice(&base.base_env);

    let req_base = |nm: &str, want: DriverDeclKind, eq_ctor: bool| -> Result<(), AdmitError> {
        let id = base.base_decl_names.get(nm).copied().ok_or_else(|| rf(format!("missing base `{nm}`")))?;
        if base.base_env.iter().any(|e| e.name == id && e.kind == want && (!eq_ctor || e.quot_eq_single_ctor)) { Ok(()) } else { Err(rf(format!("forged base carrier `{nm}`"))) }
    };
    let (mut summaries, mut target_info, mut def_vals, mut used_dep_thm) = (Vec::with_capacity(n), None, BTreeMap::<u32, u32>::new(), false);
    for (idx, (d, &did)) in decoded.decls.iter().zip(delta_ids.iter()).enumerate() {
        if matches!(d.kind, DriverDeclKind::Quot | DriverDeclKind::Ind | DriverDeclKind::Ctor | DriverDeclKind::Rec) || is_reserved_axiom_carrier(&d.name_str) {
            return Err(rf(format!("unverified delta {:?} `{}` forbidden", d.kind, d.name_str)));
        }
        let axiom_bit = if matches!(d.kind, DriverDeclKind::Axiom) {
            let b = verify_permitted_axiom_shape(&decoded.strings, &decoded.names, &decoded.levels, &decoded.exprs, d)?;
            match b {
                AXIOM_BIT_PROPEXT => { req_base("Iff", DriverDeclKind::Ind, false)?; req_base("Eq", DriverDeclKind::Ind, true)?; }
                AXIOM_BIT_CLASSICAL_CHOICE => { req_base("Nonempty", DriverDeclKind::Ind, false)?; }
                AXIOM_BIT_QUOT_SOUND => { req_base("Eq", DriverDeclKind::Ind, true)?; req_base("Quot", DriverDeclKind::Quot, false)?; req_base("Quot.mk", DriverDeclKind::Quot, false)?; }
                _ => return Err(rf("invalid axiom bit")),
            }
            b
        } else { 0u8 };
        let (type_id, val_id) = (ctx.lower(d.type_expr)?, match d.value_expr { Some(v) => Some(ctx.lower(v)?), None => None });
        let entry = CicDeclEntry { name: did, kind: d.kind, level_params_len: d.level_params.len() as u32, type_expr: type_id, value_expr: val_id, axiom_permitted: axiom_bit != 0, quot_eq_single_ctor: false, ind_mutual_scc_valid: false, ind_ctors_strictly_positive: false, ctor_parent_ind: 0, is_struct_proj_target: false, rec_rules_valid: false };
        let summary = match check_decl_fuel_driver(&base.base_levels, &ctx.delta_levels, &ctx.exprs, &env[n - idx..], base.env_cfg, entry, fuel) {
            Ok(()) => VerifiedDeclSummary { name: did, kind: d.kind, permitted_axiom_bit: axiom_bit, is_monomorphic: d.level_params.is_empty(), type_is_strict_prop: matches!(d.kind, DriverDeclKind::Thm), value_matches_type: val_id.is_some(), kind_obligations_verified: true },
            Err(_) if matches!(d.kind, DriverDeclKind::Thm) && d.level_params.is_empty() && val_id.is_some() => {
                used_dep_thm = true;
                verify_dep_app_thm(base, &mut ctx, &env[n - idx..], &def_vals, did, type_id, val_id.unwrap_or(0), limits, fuel)?
            }
            Err(e) => return Err(rf(format!("check_decl_fuel_driver `{}`: {e:?}", d.name_str))),
        };
        if matches!(d.kind, DriverDeclKind::Def) { if let Some(v) = val_id { def_vals.insert(did, v); } }
        env[n - 1 - idx] = entry;
        ctx.decl_type_by_id.insert(did, type_id);
        if did == target_id { target_info = Some((matches!(d.kind, DriverDeclKind::Thm), d.level_params.is_empty(), d.type_expr)); }
        summaries.push(summary);
    }

    if !used_dep_thm && check_env_fuel_driver(&base.base_levels, &ctx.delta_levels, &ctx.exprs, &base.base_env, base.env_cfg, fuel).is_ok() {
        let _checked_ty = check_theorem_fuel_driver(&base.base_levels, &ctx.delta_levels, &ctx.exprs, &env, base.env_cfg, target_id, fuel).map_err(|e| rf(format!("check_theorem_fuel_driver: {e:?}")))?;
    }
    let (is_thm, level_params_empty, raw_ty) = target_info.ok_or_else(|| rf("target_root absent"))?;
    let stmt_b3 = compute_canonical_expr_blake3(&decoded, raw_ty);
    let exact_ast_matched = ct_root_eq(&stmt_b3, expected_stmt.canonical_blake3());
    let mut sorted_base_ids: Vec<u32> = base.base_decl_names.values().copied().collect();
    sorted_base_ids.sort_unstable();
    delta_ids.sort_unstable();
    let receipt = verify_export_delta_driver(
        &base.base_closure_blake3, &decoded.base_closure_blake3, u64::from(base.base_decl_count), u64::from(decoded.base_decl_count),
        &sorted_base_ids, &delta_ids, base.base_permitted_axiom_mask, &summaries,
        TargetRootPolicy::TargetWithStmt { present_in_env: true, is_thm, level_params_empty, exact_ast_matched },
        limits, u64::from(fuel), base_expr_len as usize, decoded.exprs.len(),
    ).map_err(|e| rf(format!("verify_export_delta_driver: {e:?}")))?;
    Ok((receipt, stmt_b3, decoded))
}

pub fn replay_nld1_with_driver(
    base: &MinimalBaseCheckpoint, nld1_wire: &[u8], target_root: &str,
    expected_stmt: &ExpectedStatement, limits: DriverLimits, fuel: u32,
) -> Result<(VerifiedDeltaReceipt, [u8; 32]), AdmitError> {
    let (receipt, stmt_b3, _) = replay_nld1_with_driver_decoded(base, nld1_wire, target_root, expected_stmt, limits, fuel)?;
    Ok((receipt, stmt_b3))
}
