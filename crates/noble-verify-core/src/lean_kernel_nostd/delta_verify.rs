//! Binary Merkle-delta (`NLD1`) overlay builder, Verus-backed inductive-block SCC validator, topological ordering, exact statement AST check, code/meaning binding, and incremental `#![no_std]` kernel replay.
use super::*;
use crate::{
    binary_delta_export::*,
    option_b_dag::*,
    pqc_lms::encode_hex,
    recipe::{ensure, hash_slices, hash_u64, pub_err_codes},
};
use alloc::{
    collections::{BTreeMap, BTreeSet},
    format,
    string::String,
    vec,
    vec::Vec,
};
use noble_pcc_elf_core::{
    dag_scc_core::is_valid_delta_str_segment,
    lean_kernel_ind_core::{driver::*, *},
    lean_kernel_level_core::*,
    tcb_parsers::export_dag_parse_core::check_export_dag_decl_kind_and_binding,
};
pub_err_codes!(
    E_DELTA_CODE_BINDING_MISMATCH,
    E_DELTA_CODE_NOT_REFERENCED,
    E_DELTA_MEANING_CLOSURE_MISMATCH
);
pub const DELTA_MEANING_CLOSURE_DOMAIN: &str = "noble-npkg-v3-meaning-closure/v1";
const MAX_CLOSURE_NODES: usize = 1 << 20;
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeltaCodeBinding {
    pub code_def: String,
    pub code_layout: ByteListLayout,
    pub meaning_closure_blake3: [u8; 32],
}
#[inline]
fn decode_bi(b: u8) -> BinderInfo {
    match b {
        1 => BinderInfo::Implicit,
        2 => BinderInfo::StrictImplicit,
        3 => BinderInfo::InstImplicit,
        _ => BinderInfo::Default,
    }
}
#[inline]
fn d_id(x: u32) -> u64 {
    DELTA_ID_BIT | u64::from(x)
}
#[inline]
fn mismatch(msg: impl Into<String>) -> NoStdKernelError {
    kerr(E_DELTA_CODE_BINDING_MISMATCH, msg)
}
fn map_names(nm: &[u32], ids: &[u32]) -> Vec<u32> {
    ids.iter().map(|&i| nm[i as usize]).collect()
}
fn compute_checked_meaning_closure(
    env: KernelEnvSource<'_>,
    ov: &DeltaEnvOverlay,
    roots: Vec<u32>,
    code_def: &str,
    code_layout: ByteListLayout,
    exact_code: Option<&[u8]>,
) -> Result<[u8; 32], NoStdKernelError> {
    let code_id = env
        .lookup_dotted_view(code_def)
        .ok_or_else(|| mismatch(format!("code def `{code_def}` absent")))?;
    let ExportDecl {
        name: _,
        kind,
        ref level_params,
        type_expr,
        value_expr,
        detail: _,
    } = *ov
        .decls
        .get(&code_id)
        .ok_or_else(|| mismatch(format!("code def `{code_def}` not in delta")))?;
    ensure!(
        kind == ExportDeclKind::Def && level_params.is_empty() && value_expr.is_some(),
        mismatch(format!("code def `{code_def}` must be monomorphic def"))
    );
    let auth = |nm: u32, r: &str| {
        if !ov.decls.contains_key(&nm) && env.get_decl(nm).is_some() {
            Ok(())
        } else {
            Err(OptionBNoStdError::new(
                E_DELTA_CODE_BINDING_MISMATCH,
                format!("non-base `{}` in {r}", env.display_name_view(nm)),
            ))
        }
    };
    verify_list_type_in_env(&env, &(type_expr, None), code_layout, true, false, &auth)
        .map_err(|e| mismatch(e.message))?;
    if let Some(expected) = exact_code {
        let decoded = decode_bytes_in_env(
            &env,
            value_expr.ok_or_else(|| mismatch("code def has no value"))?,
            code_layout,
            true,
            &auth,
        )
        .map_err(|e| mismatch(e.message))?;
        ensure!(
            decoded.as_slice() == expected,
            mismatch(format!(
                "code def `{code_def}` decoded {} B != {} RX B",
                decoded.len(),
                expected.len()
            ))
        );
    }
    let (mut closure, mut code_ref, mut pending_exprs, mut pending_decls) =
        (BTreeSet::new(), false, Vec::new(), roots);
    loop {
        while let Some(e) = pending_exprs.pop() {
            let mut deps = BTreeSet::new();
            env.collect_expr_const_deps(e, &mut deps)?;
            pending_decls.extend(deps);
        }
        let Some(d) = pending_decls.pop() else { break };
        if d == code_id {
            if !code_ref {
                code_ref = true;
                pending_exprs.push(type_expr);
            }
            continue;
        }
        let Some(decl) = ov.decls.get(&d) else {
            continue;
        };
        if !closure.insert(d) {
            continue;
        }
        pending_exprs.push(decl.type_expr);
        if matches!(decl.kind, ExportDeclKind::Def | ExportDeclKind::Opaque) {
            if let Some(v) = decl.value_expr {
                pending_exprs.push(v);
            }
        }
        push_decl_detail_edges(&decl.detail, &mut pending_decls, &mut pending_exprs);
    }
    ensure!(
        code_ref,
        kerr(
            E_DELTA_CODE_NOT_REFERENCED,
            format!("statement never mentions `{code_def}`")
        )
    );
    let (mut lm, mut em, mut h, map_h) = (
        BTreeMap::new(),
        BTreeMap::new(),
        blake3::Hasher::new(),
        |e: OptionBNoStdError| kerr(E_KERNEL_UNKNOWN_CONST, e.message),
    );
    hash_slices(
        &mut h,
        &[DELTA_MEANING_CLOSURE_DOMAIN.as_bytes(), &[0u8], b"code:"],
    );
    env.hash_name_view(code_id, &mut h);
    h.update(&compute_expr_merkle_in_env(&env, type_expr, &mut lm, &mut em, 0).map_err(map_h)?);
    let mut ordered: Vec<u32> = closure.into_iter().collect();
    ordered.sort_by(|&a, &b| env.cmp_names_view(a, b));
    hash_u64(&mut h, ordered.len() as u64);
    for d in ordered {
        let ExportDecl {
            name,
            kind,
            ref level_params,
            type_expr: dty,
            value_expr: dval,
            ref detail,
        } = *ov
            .decls
            .get(&d)
            .ok_or_else(|| kerr(E_KERNEL_UNKNOWN_CONST, "meaning closure lost decl"))?;
        h.update(b"decl:");
        env.hash_name_view(name, &mut h);
        hash_slices(&mut h, &[kind.as_str().as_bytes(), &[0u8]]);
        hash_name_list_in_env(&env, level_params, &mut h);
        h.update(&compute_expr_merkle_in_env(&env, dty, &mut lm, &mut em, 0).map_err(map_h)?);
        match matches!(kind, ExportDeclKind::Def | ExportDeclKind::Opaque)
            .then_some(dval)
            .flatten()
        {
            Some(v) => {
                h.update(&[1u8]);
                h.update(&compute_expr_merkle_in_env(&env, v, &mut lm, &mut em, 0).map_err(map_h)?);
            }
            None => {
                h.update(&[0u8]);
            }
        }
        hash_decl_detail_in_env(
            &env,
            detail,
            DeclDetailHashMode::MeaningClosure,
            &mut h,
            &mut lm,
            &mut em,
            None,
        )
        .map_err(map_h)?;
    }
    Ok(*h.finalize().as_bytes())
}
fn verify_code_binding(
    env: KernelEnvSource<'_>,
    ov: &DeltaEnvOverlay,
    target_type: u64,
    binding: &DeltaCodeBinding,
    exact_code: &[u8],
) -> Result<[u8; 32], NoStdKernelError> {
    let DeltaCodeBinding {
        ref code_def,
        code_layout,
        ref meaning_closure_blake3,
    } = *binding;
    let mut roots = BTreeSet::new();
    env.collect_expr_const_deps(target_type, &mut roots)?;
    let digest = compute_checked_meaning_closure(
        env,
        ov,
        roots.into_iter().collect(),
        code_def,
        code_layout,
        Some(exact_code),
    )?;
    ensure!(
        digest == *meaning_closure_blake3,
        kerr(
            E_DELTA_MEANING_CLOSURE_MISMATCH,
            format!(
                "meaning closure {} != {}",
                encode_hex(&digest),
                encode_hex(meaning_closure_blake3)
            )
        )
    );
    Ok(digest)
}
fn derive_meaning_closure(
    env: KernelEnvSource<'_>,
    ov: &DeltaEnvOverlay,
    statement: &OptionBNoStdExprAst,
    code_def: &str,
    code_layout: ByteListLayout,
) -> Result<[u8; 32], NoStdKernelError> {
    let mut roots = BTreeSet::new();
    statement.visit_consts(
        MAX_CLOSURE_NODES,
        || kerr(E_KERNEL_DEPTH_EXCEEDED, "statement AST > cap"),
        |n, _| {
            roots.insert(
                env.lookup_dotted_view(n).ok_or_else(|| {
                    kerr(E_KERNEL_UNKNOWN_CONST, format!("statement `{n}` absent"))
                })?,
            );
            Ok(false)
        },
    )?;
    compute_checked_meaning_closure(
        env,
        ov,
        roots.into_iter().collect(),
        code_def,
        code_layout,
        None,
    )
}
fn target_axiom_closure(
    env: KernelEnvSource<'_>,
    cp: &BaseEnvCheckpoint,
    ov: &DeltaEnvOverlay,
    root: u32,
) -> Result<Vec<String>, NoStdKernelError> {
    let (mut mask, mut seen_d, mut seen_e, mut dstack, mut estack) = (
        0u8,
        BTreeSet::new(),
        BTreeSet::new(),
        vec![root],
        Vec::new(),
    );
    while let Some(d) = dstack.pop() {
        if !seen_d.insert(d) {
            continue;
        }
        ensure!(
            seen_d.len() <= MAX_CLOSURE_NODES,
            kerr(E_KERNEL_DEPTH_EXCEEDED, "axiom closure decl limit")
        );
        let Some(decl) = ov.decls.get(&d) else {
            mask |= cp.base_axiom_masks.get(&d).copied().unwrap_or(0);
            continue;
        };
        if decl.kind == ExportDeclKind::Axiom {
            let nm = env.display_name_view(d);
            mask |= permitted_axiom_bit(&nm).ok_or_else(|| {
                kerr(
                    E_KERNEL_UNKNOWN_CONST,
                    format!("delta axiom `{nm}` forbidden"),
                )
            })?;
        }
        estack.push(decl.type_expr);
        if let Some(v) = decl.value_expr {
            estack.push(v);
        }
        push_decl_detail_edges(&decl.detail, &mut dstack, &mut estack);
        while let Some(e) = estack.pop() {
            let e = strip_mdata_in_env(&env, e);
            if seen_e.insert(e) {
                let mut deps = BTreeSet::new();
                env.collect_expr_const_deps(e, &mut deps)?;
                dstack.extend(deps);
            }
        }
    }
    Ok(axioms_from_mask(mask))
}
pub(super) fn build_delta_overlay(
    cp: &BaseEnvCheckpoint,
    delta: &BinaryDeltaExport,
    max_decls: usize,
) -> Result<DeltaEnvOverlay, NoStdKernelError> {
    ensure!(
        delta.base_closure_blake3() == cp.closure_blake3
            && (delta.base_decl_count() as usize) == cp.base_decl_count(),
        kerr(
            E_DELTA_BASE_CLOSURE_MISMATCH,
            "delta base closure disagrees with checkpoint"
        )
    );
    let strings = delta.strings();
    for &entry in delta.names() {
        if let DeltaNameEntry::Str { parent: _, str_idx } = entry {
            let seg = strings.get(str_idx as usize).ok_or_else(|| {
                kerr(
                    E_KERNEL_UNKNOWN_CONST,
                    format!("delta str idx {str_idx} OOB"),
                )
            })?;
            ensure!(
                is_valid_delta_str_segment(seg.as_bytes()),
                kerr(E_KERNEL_UNKNOWN_CONST, format!("illegal delta seg `{seg}`"))
            );
        }
    }
    let (mut name_map, mut delta_names, mut delta_name_by_display) = (
        Vec::with_capacity(delta.names().len() + 1),
        Vec::new(),
        BTreeMap::new(),
    );
    name_map.push(0);
    for idx in 1..=delta.names().len() {
        let disp = delta.display_name(idx as u32);
        let mapped = if let Some(id) = cp
            .lookup_name_by_display(&disp)
            .or_else(|| delta_name_by_display.get(&disp).copied())
        {
            id
        } else {
            let local = u32::try_from(delta_names.len())
                .map_err(|_| kerr(E_KERNEL_ALLOC_EXCEEDED, "delta name ID overflow"))?;
            ensure!(
                (local & DELTA_NAME_BIT) == 0,
                kerr(E_KERNEL_ALLOC_EXCEEDED, "delta name ID hit DELTA_NAME_BIT")
            );
            let id = DELTA_NAME_BIT | local;
            delta_names.push(disp.clone());
            delta_name_by_display.insert(disp, id);
            id
        };
        name_map.push(mapped);
    }
    let mut levels = Vec::with_capacity(delta.levels().len() + 1);
    levels.push(ExportLevel::Zero);
    levels.extend(delta.levels().iter().map(|&dl| match dl {
        DeltaLevel::Succ(a) => ExportLevel::Succ(d_id(a)),
        DeltaLevel::Max(a, b) => ExportLevel::Max(d_id(a), d_id(b)),
        DeltaLevel::IMax(a, b) => ExportLevel::IMax(d_id(a), d_id(b)),
        DeltaLevel::Param(nm) => ExportLevel::Param(name_map[nm as usize]),
    }));
    let exprs: Vec<ExportExpr> = delta
        .exprs()
        .iter()
        .map(|de| match *de {
            DeltaExpr::BVar(v) => ExportExpr::BVar(v),
            DeltaExpr::Sort(lid) => ExportExpr::Sort(d_id(lid)),
            DeltaExpr::Const { name, ref us } => ExportExpr::Const {
                name: name_map[name as usize],
                us: us.iter().map(|&u| d_id(u)).collect(),
            },
            DeltaExpr::App { fn_expr, arg_expr } => ExportExpr::App {
                fn_expr: d_id(fn_expr),
                arg_expr: d_id(arg_expr),
            },
            DeltaExpr::Lam {
                binder_name,
                binder_info,
                ty,
                body,
            } => ExportExpr::Lam {
                binder_name: name_map[binder_name as usize],
                binder_info: decode_bi(binder_info),
                ty: d_id(ty),
                body: d_id(body),
            },
            DeltaExpr::ForallE {
                binder_name,
                binder_info,
                ty,
                body,
            } => ExportExpr::ForallE {
                binder_name: name_map[binder_name as usize],
                binder_info: decode_bi(binder_info),
                ty: d_id(ty),
                body: d_id(body),
            },
            DeltaExpr::LetE {
                decl_name,
                ty,
                val,
                body,
                nondep,
            } => ExportExpr::LetE {
                decl_name: name_map[decl_name as usize],
                ty: d_id(ty),
                val: d_id(val),
                body: d_id(body),
                nondep,
            },
            DeltaExpr::NatLit(si) => {
                ExportExpr::Lit(ExportLit::NatVal(strings[si as usize].clone()))
            }
            DeltaExpr::StrLit(si) => {
                ExportExpr::Lit(ExportLit::StrVal(strings[si as usize].clone()))
            }
            DeltaExpr::Proj {
                type_name,
                idx,
                struct_expr,
            } => ExportExpr::Proj {
                type_name: name_map[type_name as usize],
                idx,
                struct_expr: d_id(struct_expr),
            },
        })
        .collect();
    let (mut decls, mut decl_order, reject_base) = (
        BTreeMap::new(),
        Vec::with_capacity(delta.decls().len()),
        |ids: &[u32], code: &'static str, msg: &str| -> Result<(), NoStdKernelError> {
            ensure!(
                ids.iter().all(|id| !cp.verified_base_decl_ids.contains(id)),
                kerr(code, msg)
            );
            Ok(())
        },
    );
    for &DeltaDecl {
        name: d_idx,
        kind,
        ref level_params,
        type_expr,
        value_expr,
        ref detail,
    } in delta.decls()
    {
        let (disp, mapped_name) = (delta.display_name(d_idx), name_map[d_idx as usize]);
        let expected_len = check_delta_decl_no_shadowing_and_budget(
            cp.base_decl_names.contains(&disp),
            cp.verified_base_decl_ids.contains(&mapped_name),
            decls.contains_key(&mapped_name),
            decl_order.len(),
            max_decls,
        )
        .map_err(|err| match err {
            LeanKernelLevelError::DeltaShadowsBaseDecl => kerr(
                E_DELTA_SHADOWS_BASE_DECL,
                format!("delta `{disp}` shadows base"),
            ),
            LeanKernelLevelError::DeltaDuplicateDecl => {
                kerr(E_DELTA_DUPLICATE_DECL, format!("dup delta `{disp}`"))
            }
            _ => kerr(
                E_KERNEL_DECL_LIMIT_EXCEEDED,
                format!("delta decls > {max_decls}"),
            ),
        })?;
        ensure!(
            kind != ExportDeclKind::Axiom
                || classify_permitted_axiom_name(disp.as_bytes()).is_some(),
            kerr(
                E_DELTA_FORBIDDEN_AXIOM,
                format!("forbidden delta axiom `{disp}`")
            )
        );
        let mapped_detail = match *detail {
            DeltaDeclDetail::Axiom => ExportDeclDetail::Axiom,
            DeltaDeclDetail::Def { hints } => ExportDeclDetail::Def { hints },
            DeltaDeclDetail::Thm => ExportDeclDetail::Thm,
            DeltaDeclDetail::Opaque => ExportDeclDetail::Opaque,
            DeltaDeclDetail::Quot { quot_kind } => ExportDeclDetail::Quot { quot_kind },
            DeltaDeclDetail::Ind {
                num_params,
                num_indices,
                ref all,
                ref ctors,
                is_rec,
                is_reflexive,
                num_nested,
            } => {
                verify_nested_inductive_admission(num_nested, is_rec, true, false, false).map_err(
                    |_| {
                        kerr(
                            E_DELTA_UNPINNED_NESTED_INDUCTIVE,
                            format!("unpinned delta nested ind `{disp}`"),
                        )
                    },
                )?;
                let (mall, mctors) = (map_names(&name_map, all), map_names(&name_map, ctors));
                reject_base(&mall, E_KERNEL_INVALID_IND, "delta ind refs base in `all`")?;
                reject_base(&mctors, E_KERNEL_INVALID_IND, "delta ind claims base ctor")?;
                ExportDeclDetail::Ind {
                    num_params,
                    num_indices,
                    all: mall,
                    ctors: mctors,
                    is_rec,
                    is_reflexive,
                    num_nested,
                }
            }
            DeltaDeclDetail::Ctor {
                induct,
                cidx,
                num_params,
                num_fields,
            } => {
                let mind = name_map[induct as usize];
                reject_base(&[mind], E_KERNEL_INVALID_CTOR, "delta ctor on base ind")?;
                ExportDeclDetail::Ctor {
                    induct: mind,
                    cidx,
                    num_params,
                    num_fields,
                }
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
                let mall = map_names(&name_map, all);
                reject_base(&mall, E_KERNEL_INVALID_REC, "delta rec on base ind")?;
                ExportDeclDetail::Rec {
                    all: mall,
                    num_params,
                    num_indices,
                    num_motives,
                    num_minors,
                    rules: rules
                        .iter()
                        .map(|&DeltaRecRule { ctor, nfields, rhs }| ExportRecRule {
                            ctor: name_map[ctor as usize],
                            nfields,
                            rhs: d_id(rhs),
                        })
                        .collect(),
                    k,
                }
            }
        };
        ensure!(
            decls
                .insert(
                    mapped_name,
                    ExportDecl {
                        name: mapped_name,
                        kind,
                        level_params: map_names(&name_map, level_params),
                        type_expr: d_id(type_expr),
                        value_expr: value_expr.map(d_id),
                        detail: mapped_detail
                    }
                )
                .is_none(),
            kerr(E_DELTA_DUPLICATE_DECL, format!("dup delta `{disp}`"))
        );
        decl_order.push(mapped_name);
        ensure!(
            decl_order.len() == expected_len,
            kerr(E_KERNEL_DECL_LIMIT_EXCEEDED, "delta budget diverged")
        );
    }
    let (mut p_by_ind, mut b_by_p, mut inductive_siblings): (
        BTreeMap<u32, u32>,
        BTreeMap<u32, Vec<u32>>,
        BTreeMap<u32, Vec<u32>>,
    ) = (BTreeMap::new(), BTreeMap::new(), BTreeMap::new());
    for (&nm, d) in &decls {
        if let ExportDeclDetail::Ind {
            num_params: _,
            num_indices: _,
            all,
            ctors,
            is_rec: _,
            is_reflexive: _,
            num_nested: _,
        } = &d.detail
        {
            let (p, e) = (
                all.first().copied().unwrap_or(nm),
                b_by_p
                    .entry(all.first().copied().unwrap_or(nm))
                    .or_default(),
            );
            for &a in all.iter().chain(core::iter::once(&nm)) {
                p_by_ind.insert(a, p);
                push_unique(e, a);
            }
            for &c in ctors {
                push_unique(e, c);
            }
        }
    }
    for (&nm, d) in &decls {
        if let Some(p) = match &d.detail {
            ExportDeclDetail::Ctor {
                induct,
                cidx: _,
                num_params: _,
                num_fields: _,
            } => Some(p_by_ind.get(induct).copied().unwrap_or(*induct)),
            ExportDeclDetail::Rec {
                all,
                num_params: _,
                num_indices: _,
                num_motives: _,
                num_minors: _,
                rules: _,
                k: _,
            } => Some(
                all.first()
                    .and_then(|a| p_by_ind.get(a).copied().or(Some(*a)))
                    .unwrap_or(nm),
            ),
            _ => None,
        } {
            push_unique(b_by_p.entry(p).or_default(), nm);
        }
    }
    for (&p, ms) in &b_by_p {
        let bt = decls
            .get(&p)
            .and_then(|d| match &d.detail {
                ExportDeclDetail::Ind {
                    num_params: _,
                    num_indices: _,
                    all,
                    ctors: _,
                    is_rec: _,
                    is_reflexive: _,
                    num_nested: _,
                } => Some(all.as_slice()),
                _ => None,
            })
            .unwrap_or(&[]);
        validate_ind_block_decls(&decls, bt, ms)
            .map_err(|m| kerr(E_KERNEL_INVALID_IND, format!("delta {m}")))?;
        for &m in bt {
            inductive_siblings.insert(m, ms.clone());
        }
    }
    let (sorted_delta_ids, delta_base_hash): (Vec<u32>, [u8; 32]) =
        (decls.keys().copied().collect(), delta.base_closure_blake3());
    validate_delta_non_shadowing(
        &cp.closure_blake3,
        &delta_base_hash,
        cp.base_decl_count() as u64,
        u64::from(delta.base_decl_count()),
        &cp.sorted_base_decl_ids,
        &sorted_delta_ids,
    )
    .map_err(|err| match err {
        LeanKernelLevelError::DeltaBaseHashMismatch
        | LeanKernelLevelError::DeltaBaseCountMismatch => kerr(
            E_DELTA_BASE_CLOSURE_MISMATCH,
            format!("Verus non-shadowing failed: {err:?}"),
        ),
        LeanKernelLevelError::DeltaDuplicateDecl => kerr(E_DELTA_DUPLICATE_DECL, "dup delta decl"),
        _ => kerr(
            E_DELTA_SHADOWS_BASE_DECL,
            format!("delta non-shadowing failed: {err:?}"),
        ),
    })?;
    Ok(DeltaEnvOverlay {
        delta_names,
        delta_name_by_display,
        levels,
        exprs,
        decls,
        decl_order,
        inductive_siblings,
    })
}
pub(super) fn build_delta_topo_order(
    cp: &BaseEnvCheckpoint,
    ov: &DeltaEnvOverlay,
    limits: &KernelCheckLimits,
) -> Result<Vec<Vec<u32>>, NoStdKernelError> {
    ensure!(
        ov.decl_order.len() <= limits.max_decls,
        kerr(
            E_KERNEL_DECL_LIMIT_EXCEEDED,
            format!("delta decls > {}", limits.max_decls)
        )
    );
    let (env, mut rep_of, mut bm) = (
        KernelEnvSource::DeltaOverlay {
            checkpoint: cp,
            overlay: ov,
        },
        BTreeMap::new(),
        BTreeMap::new(),
    );
    for (&nm, sibs) in &ov.inductive_siblings {
        if rep_of.contains_key(&nm) {
            continue;
        }
        let mut ms: Vec<u32> = sibs
            .iter()
            .copied()
            .filter(|&s| ov.decls.contains_key(&s) && !rep_of.contains_key(&s))
            .collect();
        for &m in &ms {
            rep_of.insert(m, nm);
        }
        ms.sort_by_key(|&m| scc_kind_rank(ov.decls.get(&m).map(|d| d.kind)));
        bm.insert(nm, ms);
    }
    for &nm in &ov.decl_order {
        if !rep_of.contains_key(&nm) && ov.decls.contains_key(&nm) {
            rep_of.insert(nm, nm);
            bm.insert(nm, vec![nm]);
        }
    }
    let collect_deps = |rep: u32| {
        collect_scc_block_deps(
            &env,
            rep,
            &rep_of,
            &bm,
            |d| cp.verified_base_decl_ids.contains(&d),
            |d| ov.decls.contains_key(&d),
            true,
        )
    };
    let topo = run_topo_dfs(
        &ov.decl_order,
        &rep_of,
        &bm,
        limits.max_decls,
        collect_deps,
        |id| env.display_name_view(id),
    )?;
    let (mut rep_to_idx, mut ranks, mut edge_src, mut edge_dst) = (
        BTreeMap::new(),
        Vec::with_capacity(topo.len()),
        Vec::new(),
        Vec::new(),
    );
    for (idx, ms) in topo.iter().enumerate() {
        ranks.push(idx);
        for &m in ms {
            rep_to_idx.insert(*rep_of.get(&m).unwrap_or(&m), idx);
        }
    }
    for (dst, ms) in topo.iter().enumerate() {
        if let Some(&fm) = ms.first() {
            for dep_rep in collect_deps(*rep_of.get(&fm).unwrap_or(&fm))? {
                edge_src.push(
                    rep_to_idx
                        .get(&dep_rep)
                        .copied()
                        .ok_or_else(|| kerr(E_KERNEL_CYCLIC_DECL, "missing topo rank"))?,
                );
                edge_dst.push(dst);
            }
        }
    }
    validate_delta_dag_acyclic_with_ranks(topo.len(), &edge_src, &edge_dst, &ranks).map_err(
        |err| {
            kerr(
                E_KERNEL_CYCLIC_DECL,
                format!("delta DAG rank failed: {err:?}"),
            )
        },
    )?;
    Ok(topo)
}
pub fn verify_binary_delta_export(
    cp: &BaseEnvCheckpoint,
    d: &[u8],
    p: &DeltaVerifyPolicy,
) -> Result<BinaryDeltaKernelReport, NoStdKernelError> {
    verify_binary_delta_export_with_mode(cp, d, p, KernelEvalMode::Standard)
}
pub fn verify_binary_delta_export_with_mode(
    cp: &BaseEnvCheckpoint,
    d: &[u8],
    p: &DeltaVerifyPolicy,
    m: KernelEvalMode,
) -> Result<BinaryDeltaKernelReport, NoStdKernelError> {
    verify_binary_delta_export_with_observer(cp, d, p, m, &mut NoOpUnfoldObserver)
}
pub fn verify_binary_delta_export_with_observer<O: UnfoldObserver>(
    cp: &BaseEnvCheckpoint,
    d: &[u8],
    p: &DeltaVerifyPolicy,
    m: KernelEvalMode,
    o: &mut O,
) -> Result<BinaryDeltaKernelReport, NoStdKernelError> {
    verify_delta_inner(cp, d, p, m, o, TargetBindingRequest::None)
}
pub fn verify_binary_delta_export_with_code_binding(
    cp: &BaseEnvCheckpoint,
    d: &[u8],
    p: &DeltaVerifyPolicy,
    m: KernelEvalMode,
    binding: &DeltaCodeBinding,
    exact_code: &[u8],
) -> Result<BinaryDeltaKernelReport, NoStdKernelError> {
    verify_delta_inner(
        cp,
        d,
        p,
        m,
        &mut NoOpUnfoldObserver,
        TargetBindingRequest::Verify {
            binding,
            exact_code,
        },
    )
}
pub fn derive_delta_meaning_closure_blake3(
    cp: &BaseEnvCheckpoint,
    spec_delta: &[u8],
    expected_statement: &OptionBNoStdExprAst,
    code_def: &str,
    code_layout: ByteListLayout,
    limits: KernelCheckLimits,
) -> Result<[u8; 32], NoStdKernelError> {
    let policy = DeltaVerifyPolicy {
        target_root: None,
        expected_statement: None,
        max_wire_bytes: MAX_DELTA_WIRE_BYTES,
        limits,
    };
    verify_delta_inner(
        cp,
        spec_delta,
        &policy,
        KernelEvalMode::Standard,
        &mut NoOpUnfoldObserver,
        TargetBindingRequest::Derive {
            expected_statement,
            code_def,
            code_layout,
        },
    )?
    .meaning_closure_blake3()
    .ok_or_else(|| {
        kerr(
            E_DELTA_CODE_BINDING_MISMATCH,
            "derivation produced no digest",
        )
    })
}
pub fn verify_delta_against_base_checkpoint(
    cp: &BaseEnvCheckpoint,
    d: &[u8],
    p: &DeltaVerifyPolicy,
) -> Result<BinaryDeltaKernelReport, NoStdKernelError> {
    verify_binary_delta_export(cp, d, p)
}
enum TargetBindingRequest<'b> {
    None,
    Verify {
        binding: &'b DeltaCodeBinding,
        exact_code: &'b [u8],
    },
    Derive {
        expected_statement: &'b OptionBNoStdExprAst,
        code_def: &'b str,
        code_layout: ByteListLayout,
    },
}
fn verify_delta_inner<O: UnfoldObserver>(
    cp: &BaseEnvCheckpoint,
    delta_bytes: &[u8],
    policy: &DeltaVerifyPolicy,
    eval_mode: KernelEvalMode,
    observer: &mut O,
    request: TargetBindingRequest<'_>,
) -> Result<BinaryDeltaKernelReport, NoStdKernelError> {
    let DeltaVerifyPolicy {
        ref target_root,
        ref expected_statement,
        max_wire_bytes,
        limits,
    } = *policy;
    validate_limits(&limits)?;
    let delta = decode_binary_delta_export_with_limit(delta_bytes, max_wire_bytes)
        .map_err(|e| kerr(e.code, e.message))?;
    let ov = build_delta_overlay(cp, &delta, limits.max_decls)?;
    let env = KernelEnvSource::DeltaOverlay {
        checkpoint: cp,
        overlay: &ov,
    };
    for (&nm, decl) in &ov.decls {
        if decl.kind == ExportDeclKind::Axiom {
            let (ax, actual) = (
                env.display_name_view(nm),
                env.compute_transitive_decl_digest_by_id(nm)
                    .map_err(|e| kerr(E_DELTA_FORBIDDEN_AXIOM, e.message))?,
            );
            verify_permitted_axiom_admission(ax.as_bytes(), &actual).map_err(|err| {
                kerr(
                    E_DELTA_FORBIDDEN_AXIOM,
                    if matches!(err, IndCoreError::ForgedAxiomDigest) {
                        format!("forged delta axiom `{ax}`")
                    } else {
                        format!("forbidden delta axiom `{ax}`")
                    },
                )
            })?;
        }
    }
    let topo = build_delta_topo_order(cp, &ov, &limits)?;
    let (mut checker, mut summaries, mut target_decl) = (
        KernelChecker::from_parts(env, limits, eval_mode, observer, Some(cp), ov.decls.len()),
        Vec::with_capacity(ov.decl_order.len()),
        None::<(u32, &ExportDecl)>,
    );
    for &nm in topo.iter().flatten() {
        summaries.push(checker.check_decl_with_ctx(
            ov.decls.get(&nm).ok_or_else(|| {
                kerr(
                    E_KERNEL_UNKNOWN_CONST,
                    format!("delta `{}` missing", env.display_name_view(nm)),
                )
            })?,
            "delta decl",
        )?);
    }
    let driver_target_policy = if let Some(ref root_str) = *target_root {
        let rid = env.lookup_dotted_view(root_str).ok_or_else(|| {
            kerr(
                E_KERNEL_UNKNOWN_CONST,
                format!("target `{root_str}` absent"),
            )
        })?;
        let rdecl = env.get_decl(rid).ok_or_else(|| {
            kerr(
                E_KERNEL_UNKNOWN_CONST,
                format!("target `{root_str}` unverified"),
            )
        })?;
        ensure!(
            rdecl.kind == ExportDeclKind::Thm
                && check_export_dag_decl_kind_and_binding(
                    rdecl.kind.tag(),
                    false,
                    true,
                    rdecl.value_expr.is_some(),
                    rdecl.level_params.len(),
                    true
                )
                .is_ok(),
            kerr(
                E_NOSTD_OPTB_STMT_MISMATCH,
                format!("target `{root_str}` must be monomorphic thm")
            )
        );
        target_decl = Some((rid, rdecl));
        if let Some(ref exp_ast) = *expected_statement {
            verify_exact_ast_in_env(
                &env,
                rdecl.type_expr,
                exp_ast,
                E_NOSTD_OPTB_STMT_MISMATCH,
                0,
            )
            .map_err(|e| kerr(e.code, e.message))?;
            TargetRootPolicy::TargetWithStmt {
                present_in_env: true,
                is_thm: true,
                level_params_empty: true,
                exact_ast_matched: true,
            }
        } else {
            TargetRootPolicy::TargetNoStmt {
                present_in_env: true,
            }
        }
    } else {
        ensure!(
            expected_statement.is_none(),
            kerr(
                E_NOSTD_OPTB_STMT_MISMATCH,
                "expected_statement requires target_root"
            )
        );
        TargetRootPolicy::NoTargetNoStmt
    };
    let (
        sorted_delta_ids,
        delta_base_hash,
        KernelCheckLimits {
            max_steps,
            max_depth,
            max_expr_nodes,
            max_decls,
        },
    ): (Vec<u32>, [u8; 32], _) = (
        ov.decls.keys().copied().collect(),
        delta.base_closure_blake3(),
        limits,
    );
    let VerifiedDeltaReceipt {
        base_decl_count,
        delta_checked_decls,
        delta_checked_theorems,
        delta_checked_defs,
        permitted_axiom_mask,
        steps_used,
        delta_expr_nodes,
        total_expr_nodes,
    } = verify_export_delta_driver(
        &cp.closure_blake3,
        &delta_base_hash,
        cp.base_decl_count() as u64,
        u64::from(delta.base_decl_count()),
        &cp.sorted_base_decl_ids,
        &sorted_delta_ids,
        cp.base_permitted_axiom_mask,
        &summaries,
        driver_target_policy,
        DriverLimits {
            max_steps,
            max_depth,
            max_expr_nodes,
            max_decls,
        },
        checker.steps,
        checker.exprs.base_len(),
        checker.exprs.nodes.len(),
    )
    .map_err(|err| map_driver_core_err(err, &limits, E_DELTA_FORBIDDEN_AXIOM, true))?;
    let meaning_closure_blake3 = match request {
        TargetBindingRequest::None => None,
        TargetBindingRequest::Verify {
            binding,
            exact_code,
        } => {
            let (Some((_, rd)), Some(_)) = (target_decl, expected_statement.as_ref()) else {
                return Err(kerr(
                    E_DELTA_CODE_BINDING_MISMATCH,
                    "code binding requires target_root + expected_statement",
                ));
            };
            Some(verify_code_binding(
                env,
                &ov,
                rd.type_expr,
                binding,
                exact_code,
            )?)
        }
        TargetBindingRequest::Derive {
            expected_statement: s,
            code_def,
            code_layout,
        } => Some(derive_meaning_closure(env, &ov, s, code_def, code_layout)?),
    };
    let target_axioms_used = match target_decl {
        Some((rid, _)) => Some(target_axiom_closure(env, cp, &ov, rid)?),
        None => None,
    };
    Ok(BinaryDeltaKernelReport {
        base_closure_blake3: delta_base_hash,
        delta_payload_blake3: delta.delta_payload_blake3(),
        target_root: target_root.clone(),
        base_decl_count: base_decl_count as usize,
        delta_checked_decls,
        delta_checked_theorems,
        delta_checked_defs,
        axioms_used: axioms_from_mask(permitted_axiom_mask),
        target_axioms_used,
        meaning_closure_blake3,
        steps_used,
        delta_expr_nodes_allocated: delta_expr_nodes,
        total_expr_nodes_in_env: total_expr_nodes,
        delta_wire_bytes: delta.wire_bytes_len(),
    })
}
