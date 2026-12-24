//! Consumer-owned code and meaning binding for a replayed `NLD1` target theorem (`r[NPKGV3-BIND-01]`),
//! plus the target theorem's own axiom closure.

use alloc::{collections::{BTreeMap, BTreeSet}, format, string::String, vec, vec::Vec};
use crate::{option_b_dag::*, pqc_lms::encode_hex, recipe::{ensure, hash_u64, pub_err_codes}};
use super::*;

pub_err_codes!(E_DELTA_CODE_BINDING_MISMATCH, E_DELTA_CODE_NOT_REFERENCED, E_DELTA_MEANING_CLOSURE_MISMATCH);
pub const DELTA_MEANING_CLOSURE_DOMAIN: &str = "noble-npkg-v3-meaning-closure/v1";
const MAX_CLOSURE_NODES: usize = 1 << 20;

/// Consumer-owned binding of one replayed target theorem to exact code bytes and pinned meaning.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeltaCodeBinding { pub code_def: String, pub code_layout: ByteListLayout, pub meaning_closure_blake3: [u8; 32] }

#[inline] fn mismatch(msg: impl Into<String>) -> NoStdKernelError { kerr(E_DELTA_CODE_BINDING_MISMATCH, msg) }
fn require_base_auth(env: KernelEnvSource<'_>, ov: &DeltaEnvOverlay, name: u32, role: &str) -> Result<(), OptionBNoStdError> {
    if !ov.decls.contains_key(&name) && env.get_decl(name).is_some() { Ok(()) } else { Err(OptionBNoStdError::new(E_DELTA_CODE_BINDING_MISMATCH, format!("non-base `{}` in {role}", env.display_name_view(name)))) }
}

fn compute_checked_meaning_closure(env: KernelEnvSource<'_>, ov: &DeltaEnvOverlay, roots: Vec<u32>, code_def: &str, code_layout: ByteListLayout, exact_code: Option<&[u8]>) -> Result<[u8; 32], NoStdKernelError> {
    let code_id = env.lookup_dotted_view(code_def).ok_or_else(|| mismatch(format!("code def `{code_def}` absent")))?;
    let ExportDecl { name: _, kind, ref level_params, type_expr, value_expr, detail: _ } = *ov.decls.get(&code_id).ok_or_else(|| mismatch(format!("code def `{code_def}` not in delta")))?;
    ensure!(kind == ExportDeclKind::Def && level_params.is_empty() && value_expr.is_some(), mismatch(format!("code def `{code_def}` must be monomorphic def")));
    let auth = |nm, r: &str| require_base_auth(env, ov, nm, r);
    verify_list_type_in_env(&env, &(type_expr, None), code_layout, true, false, &auth).map_err(|e| mismatch(e.message))?;
    if let Some(expected) = exact_code {
        let decoded = decode_bytes_in_env(&env, value_expr.ok_or_else(|| mismatch("code def has no value"))?, code_layout, true, &auth).map_err(|e| mismatch(e.message))?;
        ensure!(decoded.as_slice() == expected, mismatch(format!("code def `{code_def}` decoded {} B != {} RX B", decoded.len(), expected.len())));
    }
    let (mut closure, mut code_ref, mut pending_exprs, mut pending_decls) = (BTreeSet::new(), false, Vec::new(), roots);
    loop {
        while let Some(e) = pending_exprs.pop() { let mut deps = BTreeSet::new(); env.collect_expr_const_deps(e, &mut deps)?; pending_decls.extend(deps); }
        let Some(d) = pending_decls.pop() else { break };
        if d == code_id { if !code_ref { code_ref = true; pending_exprs.push(type_expr); } continue; }
        let Some(decl) = ov.decls.get(&d) else { continue };
        if !closure.insert(d) { continue; }
        pending_exprs.push(decl.type_expr);
        if matches!(decl.kind, ExportDeclKind::Def | ExportDeclKind::Opaque) { if let Some(v) = decl.value_expr { pending_exprs.push(v); } }
        push_decl_detail_edges(&decl.detail, &mut pending_decls, &mut pending_exprs);
    }
    ensure!(code_ref, kerr(E_DELTA_CODE_NOT_REFERENCED, format!("statement never mentions `{code_def}`")));
    let (mut lm, mut em, mut h, map_h) = (BTreeMap::new(), BTreeMap::new(), blake3::Hasher::new(), |e: OptionBNoStdError| kerr(E_KERNEL_UNKNOWN_CONST, e.message));
    for b in [DELTA_MEANING_CLOSURE_DOMAIN.as_bytes(), &[0u8], b"code:"] { h.update(b); }
    env.hash_name_view(code_id, &mut h);
    h.update(&compute_expr_merkle_in_env(&env, type_expr, &mut lm, &mut em, 0).map_err(map_h)?);
    let mut ordered: Vec<u32> = closure.into_iter().collect(); ordered.sort_by(|&a, &b| env.cmp_names_view(a, b));
    hash_u64(&mut h, ordered.len() as u64);
    for d in ordered {
        let ExportDecl { name, kind, ref level_params, type_expr: dty, value_expr: dval, ref detail } = *ov.decls.get(&d).ok_or_else(|| kerr(E_KERNEL_UNKNOWN_CONST, "meaning closure lost decl"))?;
        h.update(b"decl:"); env.hash_name_view(name, &mut h); h.update(kind.as_str().as_bytes()); h.update(&[0u8]);
        hash_name_list_in_env(&env, level_params, &mut h);
        h.update(&compute_expr_merkle_in_env(&env, dty, &mut lm, &mut em, 0).map_err(map_h)?);
        let hv = matches!(kind, ExportDeclKind::Def | ExportDeclKind::Opaque).then_some(dval).flatten();
        match hv { Some(v) => { h.update(&[1u8]); h.update(&compute_expr_merkle_in_env(&env, v, &mut lm, &mut em, 0).map_err(map_h)?); } None => { h.update(&[0u8]); } }
        hash_decl_detail_in_env(&env, detail, DeclDetailHashMode::MeaningClosure, &mut h, &mut lm, &mut em, None).map_err(map_h)?;
    } Ok(*h.finalize().as_bytes())
}
pub(super) fn verify_code_binding(env: KernelEnvSource<'_>, ov: &DeltaEnvOverlay, target_type: u64, binding: &DeltaCodeBinding, exact_code: &[u8]) -> Result<[u8; 32], NoStdKernelError> {
    let DeltaCodeBinding { ref code_def, code_layout, ref meaning_closure_blake3 } = *binding;
    let mut roots = BTreeSet::new(); env.collect_expr_const_deps(target_type, &mut roots)?;
    let digest = compute_checked_meaning_closure(env, ov, roots.into_iter().collect(), code_def, code_layout, Some(exact_code))?;
    ensure!(digest == *meaning_closure_blake3, kerr(E_DELTA_MEANING_CLOSURE_MISMATCH, format!("meaning closure {} != {}", encode_hex(&digest), encode_hex(meaning_closure_blake3)))); Ok(digest)
}
pub(super) fn derive_meaning_closure(env: KernelEnvSource<'_>, ov: &DeltaEnvOverlay, statement: &OptionBNoStdExprAst, code_def: &str, code_layout: ByteListLayout) -> Result<[u8; 32], NoStdKernelError> {
    let (mut roots, mut stack, mut visited) = (BTreeSet::new(), vec![statement], 0usize);
    while let Some(node) = stack.pop() {
        visited = visited.saturating_add(1); ensure!(visited <= MAX_CLOSURE_NODES, kerr(E_KERNEL_DEPTH_EXCEEDED, "statement AST > cap"));
        match node {
            OptionBNoStdExprAst::Const(n) | OptionBNoStdExprAst::ConstLevels(n, _) => { roots.insert(env.lookup_dotted_view(n).ok_or_else(|| kerr(E_KERNEL_UNKNOWN_CONST, format!("statement `{n}` absent")))?); }
            OptionBNoStdExprAst::App(f, a) | OptionBNoStdExprAst::Lam { ty: f, body: a } | OptionBNoStdExprAst::ForallE { ty: f, body: a } => stack.extend([f.as_ref(), a.as_ref()]),
            OptionBNoStdExprAst::LetE { ty, val, body } => stack.extend([ty.as_ref(), val.as_ref(), body.as_ref()]),
            OptionBNoStdExprAst::Proj { type_name, idx: _, struct_expr } => { roots.insert(env.lookup_dotted_view(type_name).ok_or_else(|| kerr(E_KERNEL_UNKNOWN_CONST, format!("proj `{type_name}` absent")))?); stack.push(struct_expr); }
            OptionBNoStdExprAst::BVar(_) | OptionBNoStdExprAst::Sort(_) | OptionBNoStdExprAst::NatVal(_) | OptionBNoStdExprAst::StrVal(_) => {}
        }
    } compute_checked_meaning_closure(env, ov, roots.into_iter().collect(), code_def, code_layout, None)
}
pub(super) fn target_axiom_closure(env: KernelEnvSource<'_>, cp: &BaseEnvCheckpoint, ov: &DeltaEnvOverlay, root: u32) -> Result<Vec<String>, NoStdKernelError> {
    let (mut mask, mut seen_d, mut seen_e, mut dstack, mut estack) = (0u8, BTreeSet::new(), BTreeSet::new(), vec![root], Vec::new());
    while let Some(d) = dstack.pop() {
        if !seen_d.insert(d) { continue; }
        ensure!(seen_d.len() <= MAX_CLOSURE_NODES, kerr(E_KERNEL_DEPTH_EXCEEDED, "axiom closure decl limit"));
        let Some(decl) = ov.decls.get(&d) else { mask |= cp.base_axiom_masks.get(&d).copied().unwrap_or(0); continue; };
        if decl.kind == ExportDeclKind::Axiom { let nm = env.display_name_view(d); mask |= permitted_axiom_bit(&nm).ok_or_else(|| kerr(E_KERNEL_UNKNOWN_CONST, format!("delta axiom `{nm}` forbidden")))?; }
        estack.push(decl.type_expr); if let Some(v) = decl.value_expr { estack.push(v); }
        push_decl_detail_edges(&decl.detail, &mut dstack, &mut estack);
        while let Some(e) = estack.pop() { let e = strip_mdata_in_env(&env, e); if seen_e.insert(e) { let mut deps = BTreeSet::new(); env.collect_expr_const_deps(e, &mut deps)?; dstack.extend(deps); } }
    } Ok(axioms_from_mask(mask))
}
