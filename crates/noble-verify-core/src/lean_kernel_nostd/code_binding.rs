//! Consumer-owned code and meaning binding for a replayed `NLD1` target theorem (`r[NPKGV3-BIND-01]`),
//! plus the target theorem's own axiom closure.

use alloc::{collections::{BTreeMap, BTreeSet}, format, rc::Rc, string::String, vec, vec::Vec};
use crate::{
    option_b_dag::{strip_mdata_in_env, ByteListLayout, ExportDecl, ExportDeclDetail, ExportDeclKind, ExportExpr, ExportLevel, ExportLit, ExportRecRule, OptionBNoStdExprAst, ReducibilityHint, MAX_NOSTD_DECODED_ARTIFACT_BYTES, NOSTD_PERMITTED_AXIOMS},
    pqc_lms::encode_hex,
    recipe::{ensure, pub_err_codes},
};
use super::{is_canonical_decimal_nat, permitted_axiom_bit, BaseEnvCheckpoint, DeltaEnvOverlay, KernelEnvSource, NoStdKernelError, E_KERNEL_DEPTH_EXCEEDED, E_KERNEL_UNKNOWN_CONST};

pub_err_codes!(E_DELTA_CODE_BINDING_MISMATCH, E_DELTA_CODE_NOT_REFERENCED, E_DELTA_MEANING_CLOSURE_MISMATCH);
pub const DELTA_MEANING_CLOSURE_DOMAIN: &str = "noble-npkg-v3-meaning-closure/v1";

const MAX_CODE_DECODE_STEPS: usize = 4_000_000;
const MAX_LITERAL_SPINE_ARGS: usize = 8;
const MAX_LET_RESOLVE_STEPS: usize = 4096;
const MAX_STATEMENT_AST_NODES: usize = 1 << 20;
const MAX_AXIOM_CLOSURE_DECLS: usize = 1 << 20;

/// Consumer-owned binding of one replayed target theorem to exact code bytes and pinned meaning.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeltaCodeBinding { pub code_def: String, pub code_layout: ByteListLayout, pub meaning_closure_blake3: [u8; 32] }

#[inline] fn mismatch(msg: impl Into<String>) -> NoStdKernelError { NoStdKernelError::new(E_DELTA_CODE_BINDING_MISMATCH, msg) }
#[inline] fn is_base_decl(env: KernelEnvSource<'_>, overlay: &DeltaEnvOverlay, name: u32) -> bool { !overlay.decls.contains_key(&name) && env.get_decl(name).is_some() }

fn app_spine(env: KernelEnvSource<'_>, id: u64) -> Result<(u64, Vec<u64>), NoStdKernelError> {
    let (mut args, mut cur) = (Vec::new(), strip_mdata_in_env(&env, id));
    loop {
        match env.get_expr(cur) {
            Some(ExportExpr::App { fn_expr, arg_expr }) => { ensure!(args.len() < MAX_LITERAL_SPINE_ARGS, mismatch("application spine too long in code literal")); args.push(*arg_expr); cur = strip_mdata_in_env(&env, *fn_expr); }
            Some(_) => break,
            None => return Err(NoStdKernelError::new(E_KERNEL_UNKNOWN_CONST, format!("dangling expr 0x{cur:x} in code literal"))),
        }
    }
    args.reverse(); Ok((cur, args))
}
fn expect_base_const(env: KernelEnvSource<'_>, overlay: &DeltaEnvOverlay, id: u64, dotted: &str) -> Result<(), NoStdKernelError> {
    match env.get_expr(strip_mdata_in_env(&env, id)) {
        Some(ExportExpr::Const { name, us: _ }) if env.names().matches_dotted_str(*name, dotted) && is_base_decl(env, overlay, *name) => Ok(()),
        _ => Err(mismatch(format!("expected base constant `{dotted}` in code def type or literal"))),
    }
}
fn expect_list_head(env: KernelEnvSource<'_>, overlay: &DeltaEnvOverlay, head: u64) -> Result<(), NoStdKernelError> {
    match env.get_expr(head) {
        Some(ExportExpr::Const { name, us }) if env.names().matches_dotted_str(*name, "List") && is_base_decl(env, overlay, *name) => match us.as_slice() {
            [lvl] if env.get_level(*lvl) == Some(ExportLevel::Zero) => Ok(()),
            _ => Err(mismatch("code def `List` must be instantiated at universe 0")),
        },
        _ => Err(mismatch("code def type head must be the base constant `List`")),
    }
}
fn expect_list_type(env: KernelEnvSource<'_>, overlay: &DeltaEnvOverlay, id: u64, layout: ByteListLayout) -> Result<(), NoStdKernelError> {
    let (head, args) = app_spine(env, id)?;
    let [elem] = args.as_slice() else { return Err(mismatch("code literal must have a `List` type")); };
    expect_list_head(env, overlay, head)?;
    expect_elem_type(env, overlay, *elem, layout)
}
fn expect_elem_type(env: KernelEnvSource<'_>, overlay: &DeltaEnvOverlay, id: u64, layout: ByteListLayout) -> Result<(), NoStdKernelError> {
    match layout { ByteListLayout::FlatU8 => expect_base_const(env, overlay, id, "UInt8"), ByteListLayout::ChunkedListU8 => expect_list_type(env, overlay, id, ByteListLayout::FlatU8) }
}
fn resolve_code_def<'a>(env: KernelEnvSource<'a>, overlay: &'a DeltaEnvOverlay, code_def: &str, layout: ByteListLayout) -> Result<(u32, &'a ExportDecl), NoStdKernelError> {
    let id = env.names().lookup_dotted(code_def).ok_or_else(|| mismatch(format!("code def `{code_def}` absent from delta")))?;
    let decl = overlay.decls.get(&id).ok_or_else(|| mismatch(format!("code def `{code_def}` is not a delta decl")))?;
    let ExportDecl { name: _, kind, ref level_params, type_expr, value_expr, detail: _ } = *decl;
    ensure!(kind == ExportDeclKind::Def && level_params.is_empty() && value_expr.is_some(), mismatch(format!("code def `{code_def}` must be a monomorphic def with a value (got kind={}, level_params={})", kind.as_str(), level_params.len())));
    expect_list_type(env, overlay, type_expr, layout)?;
    Ok((id, decl))
}

struct LetFrame { value: u64, value_env: LetEnv, outer: LetEnv }
type LetEnv = Option<Rc<LetFrame>>;

fn resolve_let(env: KernelEnvSource<'_>, id: u64, lenv: &LetEnv) -> Result<(u64, LetEnv), NoStdKernelError> {
    let (mut cur, mut cur_env) = (strip_mdata_in_env(&env, id), lenv.clone());
    for _ in 0..MAX_LET_RESOLVE_STEPS {
        let Some(ExportExpr::BVar(idx)) = env.get_expr(cur) else { return Ok((cur, cur_env)); };
        let mut frame = cur_env;
        for _ in 0..*idx { frame = frame.and_then(|f| f.outer.clone()); }
        let f = frame.ok_or_else(|| mismatch("unbound variable in code literal"))?;
        cur = strip_mdata_in_env(&env, f.value); cur_env = f.value_env.clone();
    }
    Err(mismatch("let-variable resolution limit exceeded in code literal"))
}
fn nat_lit<'a>(env: KernelEnvSource<'a>, id: u64, lenv: &LetEnv) -> Result<&'a str, NoStdKernelError> {
    let (id, _) = resolve_let(env, id, lenv)?;
    match env.get_expr(id) { Some(ExportExpr::Lit(ExportLit::NatVal(s))) if is_canonical_decimal_nat(s) => Ok(s), _ => Err(mismatch("code byte must use a canonical Nat literal")) }
}
fn decode_u8(env: KernelEnvSource<'_>, overlay: &DeltaEnvOverlay, id: u64, lenv: &LetEnv) -> Result<u8, NoStdKernelError> {
    let (id, lenv) = resolve_let(env, id, lenv)?;
    let (head, args) = app_spine(env, id)?;
    let [ty, lit, inst] = args.as_slice() else { return Err(mismatch("code byte must be `@OfNat.ofNat UInt8 n (UInt8.instOfNat n)`")); };
    expect_base_const(env, overlay, head, "OfNat.ofNat")?;
    let (ty, _) = resolve_let(env, *ty, &lenv)?; expect_base_const(env, overlay, ty, "UInt8")?;
    let lit_str = nat_lit(env, *lit, &lenv)?;
    let (inst, inst_env) = resolve_let(env, *inst, &lenv)?;
    let (inst_head, inst_args) = app_spine(env, inst)?;
    let [inst_lit] = inst_args.as_slice() else { return Err(mismatch("code byte instance must be `UInt8.instOfNat n`")); };
    expect_base_const(env, overlay, inst_head, "UInt8.instOfNat")?;
    ensure!(nat_lit(env, *inst_lit, &inst_env)? == lit_str, mismatch("code byte instance literal disagrees with value literal"));
    lit_str.parse::<u8>().map_err(|_| mismatch(format!("code byte literal `{lit_str}` is not in 0..=255")))
}
fn decode_code_bytes(env: KernelEnvSource<'_>, overlay: &DeltaEnvOverlay, value_expr: u64, layout: ByteListLayout) -> Result<Vec<u8>, NoStdKernelError> {
    let (mut out, mut stack, mut steps) = (Vec::new(), vec![(value_expr, None, layout)], 0usize);
    while let Some((raw_id, raw_env, cur_layout)) = stack.pop() {
        steps = steps.saturating_add(1); ensure!(steps <= MAX_CODE_DECODE_STEPS, mismatch("step limit exceeded while decoding code def bytes"));
        let (id, lenv) = resolve_let(env, raw_id, &raw_env)?;
        if let Some(ExportExpr::LetE { decl_name: _, ty, val, body, nondep: _ }) = env.get_expr(id) {
            expect_list_type(env, overlay, *ty, cur_layout)?;
            let frame = Rc::new(LetFrame { value: *val, value_env: lenv.clone(), outer: lenv });
            stack.push((*body, Some(frame), cur_layout)); continue;
        }
        let (head, args) = app_spine(env, id)?;
        let Some(ExportExpr::Const { name, us: _ }) = env.get_expr(head) else { return Err(mismatch("code def value must be a literal `List` spine")); };
        let name = *name;
        ensure!(is_base_decl(env, overlay, name), mismatch(format!("code def uses non-base constant `{}`", env.names().display(name))));
        if env.names().matches_dotted_str(name, "List.nil") {
            let [elem_ty] = args.as_slice() else { return Err(mismatch("`List.nil` arity mismatch")); };
            expect_elem_type(env, overlay, *elem_ty, cur_layout)?; continue;
        }
        if env.names().matches_dotted_str(name, "List.cons") {
            let [elem_ty, hd, tl] = args.as_slice() else { return Err(mismatch("`List.cons` arity mismatch")); };
            expect_elem_type(env, overlay, *elem_ty, cur_layout)?;
            stack.push((*tl, lenv.clone(), cur_layout));
            match cur_layout {
                ByteListLayout::ChunkedListU8 => stack.push((*hd, lenv, ByteListLayout::FlatU8)),
                ByteListLayout::FlatU8 => { ensure!(out.len() < MAX_NOSTD_DECODED_ARTIFACT_BYTES, mismatch("code def exceeds 1 MiB decode limit")); out.push(decode_u8(env, overlay, *hd, &lenv)?); }
            }
            continue;
        }
        return Err(mismatch(format!("code def uses `{}`; only `List.cons`/`List.nil` accepted", env.names().display(name))));
    }
    Ok(out)
}

struct ClosureHasher<'a> { env: KernelEnvSource<'a>, level_memo: BTreeMap<u64, [u8; 32]>, expr_memo: BTreeMap<u64, [u8; 32]> }
impl ClosureHasher<'_> {
    fn expr(&mut self, id: u64) -> Result<[u8; 32], NoStdKernelError> { self.env.compute_expr_merkle_digest(id, &mut self.level_memo, &mut self.expr_memo, 0) }
    fn name(&self, name: u32, h: &mut blake3::Hasher) { self.env.hash_name_into(name, h); }
    fn names(&self, names: &[u32], h: &mut blake3::Hasher) { h.update(&(names.len() as u64).to_le_bytes()); for &n in names { self.name(n, h); } }
    fn decl(&mut self, decl: &ExportDecl, h: &mut blake3::Hasher) -> Result<(), NoStdKernelError> {
        let ExportDecl { name, kind, ref level_params, type_expr, value_expr, ref detail } = *decl;
        h.update(b"decl:"); self.name(name, h); h.update(kind.as_str().as_bytes()); h.update(&[0u8]);
        self.names(level_params, h); h.update(&self.expr(type_expr)?);
        let hashed_val = match kind { ExportDeclKind::Def | ExportDeclKind::Opaque => value_expr, ExportDeclKind::Axiom | ExportDeclKind::Thm | ExportDeclKind::Quot | ExportDeclKind::Ind | ExportDeclKind::Ctor | ExportDeclKind::Rec => None };
        match hashed_val { Some(v) => { h.update(&[1u8]); h.update(&self.expr(v)?); } None => { h.update(&[0u8]); } }
        match detail {
            ExportDeclDetail::Axiom => { h.update(b"axiom"); }
            ExportDeclDetail::Thm => { h.update(b"thm"); }
            ExportDeclDetail::Opaque => { h.update(b"opaque"); }
            ExportDeclDetail::Def { hints } => {
                h.update(b"def");
                match *hints { ReducibilityHint::Opaque => { h.update(&[0u8]); } ReducibilityHint::Abbrev => { h.update(&[1u8]); } ReducibilityHint::Regular(ht) => { h.update(&[2u8]); h.update(&ht.to_le_bytes()); } }
            }
            ExportDeclDetail::Quot { quot_kind } => { h.update(b"quot"); h.update(&[quot_kind.tag()]); }
            ExportDeclDetail::Ind { num_params, num_indices, all, ctors, is_rec, is_reflexive, num_nested } => {
                h.update(b"ind"); h.update(&num_params.to_le_bytes()); h.update(&num_indices.to_le_bytes());
                self.names(all, h); self.names(ctors, h); h.update(&[u8::from(*is_rec), u8::from(*is_reflexive)]); h.update(&num_nested.to_le_bytes());
            }
            ExportDeclDetail::Ctor { induct, cidx, num_params, num_fields } => {
                h.update(b"ctor"); self.name(*induct, h); for v in [*cidx, *num_params, *num_fields] { h.update(&v.to_le_bytes()); }
            }
            ExportDeclDetail::Rec { all, num_params, num_indices, num_motives, num_minors, rules, k } => {
                h.update(b"rec"); self.names(all, h); for v in [*num_params, *num_indices, *num_motives, *num_minors] { h.update(&v.to_le_bytes()); }
                h.update(&[u8::from(*k)]); h.update(&(rules.len() as u64).to_le_bytes());
                for &ExportRecRule { ctor, nfields, rhs } in rules { self.name(ctor, h); h.update(&nfields.to_le_bytes()); h.update(&self.expr(rhs)?); }
            }
        }
        Ok(())
    }
}

fn push_decl_detail_edges(detail: &ExportDeclDetail, pending_decls: &mut Vec<u32>, pending_exprs: &mut Vec<u64>) {
    match detail {
        ExportDeclDetail::Ind { num_params: _, num_indices: _, all, ctors, is_rec: _, is_reflexive: _, num_nested: _ } => pending_decls.extend(all.iter().chain(ctors.iter()).copied()),
        ExportDeclDetail::Ctor { induct, cidx: _, num_params: _, num_fields: _ } => pending_decls.push(*induct),
        ExportDeclDetail::Rec { all, num_params: _, num_indices: _, num_motives: _, num_minors: _, rules, k: _ } => {
            pending_decls.extend(all.iter().copied());
            for &ExportRecRule { ctor, nfields: _, rhs } in rules { pending_decls.push(ctor); pending_exprs.push(rhs); }
        }
        ExportDeclDetail::Axiom | ExportDeclDetail::Def { hints: _ } | ExportDeclDetail::Thm | ExportDeclDetail::Opaque | ExportDeclDetail::Quot { quot_kind: _ } => {}
    }
}

fn compute_meaning_closure(env: KernelEnvSource<'_>, overlay: &DeltaEnvOverlay, roots: Vec<u32>, code_id: u32, code_decl: &ExportDecl) -> Result<([u8; 32], bool), NoStdKernelError> {
    let (mut closure, mut code_referenced, mut pending_exprs, mut pending_decls) = (BTreeSet::new(), false, Vec::new(), roots);
    loop {
        while let Some(e) = pending_exprs.pop() { let mut deps = BTreeSet::new(); env.collect_expr_const_deps(e, &mut deps)?; pending_decls.extend(deps); }
        let Some(d) = pending_decls.pop() else { break };
        if d == code_id { if !code_referenced { code_referenced = true; pending_exprs.push(code_decl.type_expr); } continue; }
        let Some(decl) = overlay.decls.get(&d) else { continue };
        if !closure.insert(d) { continue; }
        let ExportDecl { name: _, kind, level_params: _, type_expr, value_expr, ref detail } = *decl;
        pending_exprs.push(type_expr);
        if matches!(kind, ExportDeclKind::Def | ExportDeclKind::Opaque) { if let Some(v) = value_expr { pending_exprs.push(v); } }
        push_decl_detail_edges(detail, &mut pending_decls, &mut pending_exprs);
    }
    let mut hasher = ClosureHasher { env, level_memo: BTreeMap::new(), expr_memo: BTreeMap::new() };
    let mut h = blake3::Hasher::new();
    for b in [DELTA_MEANING_CLOSURE_DOMAIN.as_bytes(), &[0u8], b"code:"] { h.update(b); }
    hasher.name(code_id, &mut h); h.update(&hasher.expr(code_decl.type_expr)?);
    let mut ordered: Vec<u32> = closure.into_iter().collect(); ordered.sort_by(|&a, &b| env.cmp_names(a, b));
    h.update(&(ordered.len() as u64).to_le_bytes());
    for d in ordered { let decl = overlay.decls.get(&d).ok_or_else(|| NoStdKernelError::new(E_KERNEL_UNKNOWN_CONST, "meaning closure lost decl"))?; hasher.decl(decl, &mut h)?; }
    Ok((*h.finalize().as_bytes(), code_referenced))
}

pub(super) fn verify_code_binding(env: KernelEnvSource<'_>, overlay: &DeltaEnvOverlay, target_type: u64, binding: &DeltaCodeBinding, exact_code: &[u8]) -> Result<[u8; 32], NoStdKernelError> {
    let DeltaCodeBinding { ref code_def, code_layout, ref meaning_closure_blake3 } = *binding;
    let (code_id, code_decl) = resolve_code_def(env, overlay, code_def, code_layout)?;
    let value = code_decl.value_expr.ok_or_else(|| mismatch(format!("code def `{code_def}` has no value")))?;
    let decoded = decode_code_bytes(env, overlay, value, code_layout)?;
    ensure!(decoded.as_slice() == exact_code, mismatch(format!("code def `{code_def}` decodes to {} bytes != {} RX bytes", decoded.len(), exact_code.len())));
    let mut roots = BTreeSet::new(); env.collect_expr_const_deps(target_type, &mut roots)?;
    let (digest, code_referenced) = compute_meaning_closure(env, overlay, roots.into_iter().collect(), code_id, code_decl)?;
    ensure!(code_referenced, NoStdKernelError::new(E_DELTA_CODE_NOT_REFERENCED, format!("target statement never mentions code def `{code_def}`")));
    ensure!(digest == *meaning_closure_blake3, NoStdKernelError::new(E_DELTA_MEANING_CLOSURE_MISMATCH, format!("meaning closure {} disagrees with pin {}", encode_hex(&digest), encode_hex(meaning_closure_blake3))));
    Ok(digest)
}

pub(super) fn statement_ast_roots(env: KernelEnvSource<'_>, statement: &OptionBNoStdExprAst) -> Result<Vec<u32>, NoStdKernelError> {
    let (mut roots, mut stack, mut visited) = (BTreeSet::new(), vec![statement], 0usize);
    while let Some(node) = stack.pop() {
        visited = visited.saturating_add(1);
        ensure!(visited <= MAX_STATEMENT_AST_NODES, NoStdKernelError::new(E_KERNEL_DEPTH_EXCEEDED, "statement AST exceeds node limit"));
        match node {
            OptionBNoStdExprAst::Const(name) | OptionBNoStdExprAst::ConstLevels(name, _) => { roots.insert(env.names().lookup_dotted(name).ok_or_else(|| NoStdKernelError::new(E_KERNEL_UNKNOWN_CONST, format!("statement constant `{name}` absent")))?); }
            OptionBNoStdExprAst::App(f, a) | OptionBNoStdExprAst::Lam { ty: f, body: a } | OptionBNoStdExprAst::ForallE { ty: f, body: a } => stack.extend([f.as_ref(), a.as_ref()]),
            OptionBNoStdExprAst::LetE { ty, val, body } => stack.extend([ty.as_ref(), val.as_ref(), body.as_ref()]),
            OptionBNoStdExprAst::Proj { type_name, idx: _, struct_expr } => { roots.insert(env.names().lookup_dotted(type_name).ok_or_else(|| NoStdKernelError::new(E_KERNEL_UNKNOWN_CONST, format!("statement proj `{type_name}` absent")))?); stack.push(struct_expr); }
            OptionBNoStdExprAst::BVar(_) | OptionBNoStdExprAst::Sort(_) | OptionBNoStdExprAst::NatVal(_) | OptionBNoStdExprAst::StrVal(_) => {}
        }
    }
    Ok(roots.into_iter().collect())
}

pub(super) fn derive_meaning_closure(env: KernelEnvSource<'_>, overlay: &DeltaEnvOverlay, expected_statement: &OptionBNoStdExprAst, code_def: &str, code_layout: ByteListLayout) -> Result<[u8; 32], NoStdKernelError> {
    let (code_id, code_decl) = resolve_code_def(env, overlay, code_def, code_layout)?;
    let roots = statement_ast_roots(env, expected_statement)?;
    let (digest, code_referenced) = compute_meaning_closure(env, overlay, roots, code_id, code_decl)?;
    ensure!(code_referenced, NoStdKernelError::new(E_DELTA_CODE_NOT_REFERENCED, format!("expected statement never mentions code def `{code_def}`")));
    Ok(digest)
}

pub(super) fn target_axiom_closure(env: KernelEnvSource<'_>, checkpoint: &BaseEnvCheckpoint, overlay: &DeltaEnvOverlay, root: u32) -> Result<Vec<String>, NoStdKernelError> {
    let (mut mask, mut seen_decls, mut seen_exprs, mut decl_stack, mut expr_stack) = (0u8, BTreeSet::new(), BTreeSet::new(), vec![root], Vec::new());
    while let Some(d) = decl_stack.pop() {
        if !seen_decls.insert(d) { continue; }
        ensure!(seen_decls.len() <= MAX_AXIOM_CLOSURE_DECLS, NoStdKernelError::new(E_KERNEL_DEPTH_EXCEEDED, "target axiom closure decl limit"));
        let Some(decl) = overlay.decls.get(&d) else { mask |= checkpoint.base_axiom_masks.get(&d).copied().unwrap_or(0); continue; };
        if decl.kind == ExportDeclKind::Axiom {
            let name = env.names().display(d);
            mask |= permitted_axiom_bit(&name).ok_or_else(|| NoStdKernelError::new(E_KERNEL_UNKNOWN_CONST, format!("delta axiom `{name}` not permitted")))?;
        }
        expr_stack.push(decl.type_expr);
        if let Some(v) = decl.value_expr { expr_stack.push(v); }
        push_decl_detail_edges(&decl.detail, &mut decl_stack, &mut expr_stack);
        while let Some(e) = expr_stack.pop() {
            let e = strip_mdata_in_env(&env, e); if !seen_exprs.insert(e) { continue; }
            let mut deps = BTreeSet::new(); env.collect_expr_const_deps(e, &mut deps)?; decl_stack.extend(deps);
        }
    }
    Ok(NOSTD_PERMITTED_AXIOMS.iter().filter(|a| permitted_axiom_bit(a).is_some_and(|bit| mask & bit != 0)).map(|a| String::from(*a)).collect())
}
