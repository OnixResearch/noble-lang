//! Binary Merkle-delta (`NLD1`) overlay, SCC, topo, binding & incremental `#![no_std]` kernel replay.
use super::*;
use crate::{
    binary_delta_export::*,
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
    tcb_parsers::export_dag_parse_core::check_export_dag_decl_kind_and_binding,
};
type KRes<T> = Result<T, NoStdKernelError>;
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
macro_rules! req_k {
    ($c:expr, $k:expr, $m:expr) => {
        ensure!($c, kerr($k, $m))
    };
}
#[inline]
fn uerr(msg: impl Into<String>) -> NoStdKernelError {
    kerr(E_KERNEL_UNKNOWN_CONST, msg)
}
fn map_lvl_err(err: LeanKernelLevelError, ctx: &str) -> NoStdKernelError {
    use LeanKernelLevelError as E;
    kerr(
        match err {
            E::DeltaBaseHashMismatch | E::DeltaBaseCountMismatch => E_DELTA_BASE_CLOSURE_MISMATCH,
            E::DeltaShadowsBaseDecl => E_DELTA_SHADOWS_BASE_DECL,
            E::DeltaDuplicateDecl => E_DELTA_DUPLICATE_DECL,
            _ => E_KERNEL_DECL_LIMIT_EXCEEDED,
        },
        format!("{ctx}: {err:?}"),
    )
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
) -> KRes<[u8; 32]> {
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
        (!ov.decls.contains_key(&nm) && env.get_decl(nm).is_some())
            .then_some(())
            .ok_or_else(|| {
                OptionBNoStdError::new(
                    E_DELTA_CODE_BINDING_MISMATCH,
                    format!("non-base `{}` in {r}", env.display_name_view(nm)),
                )
            })
    };
    let ev = ByteEval {
        env: &env,
        strict: true,
        chk: &auth,
    };
    ev.vlist(&(type_expr, None), code_layout, false)
        .map_err(|e| mismatch(e.message))?;
    if let Some(expected) = exact_code {
        let decoded = ev
            .decode(
                value_expr.ok_or_else(|| mismatch("code def has no value"))?,
                code_layout,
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
    let (mut cl, mut cref, mut pe, mut pd) = (BTreeSet::new(), false, Vec::new(), roots);
    loop {
        while let Some(e) = pe.pop() {
            let mut deps = BTreeSet::new();
            env.collect_expr_const_deps(e, &mut deps)?;
            pd.extend(deps);
        }
        let Some(d) = pd.pop() else { break };
        if d == code_id {
            if !cref {
                cref = true;
                pe.push(type_expr);
            }
            continue;
        }
        let Some(decl) = ov.decls.get(&d) else {
            continue;
        };
        if !cl.insert(d) {
            continue;
        }
        pe.push(decl.type_expr);
        if matches!(decl.kind, ExportDeclKind::Def | ExportDeclKind::Opaque) {
            pe.extend(decl.value_expr);
        }
        push_decl_detail_edges(&decl.detail, &mut pd, &mut pe);
    }
    req_k!(
        cref,
        E_DELTA_CODE_NOT_REFERENCED,
        format!("stmt never mentions `{code_def}`")
    );
    let (mut lm, mut em, mh) = (BTreeMap::new(), BTreeMap::new(), |e: OptionBNoStdError| {
        uerr(e.message)
    });
    let mut dh = DeclHasher::new(&env, blake3::Hasher::new(), &mut lm, &mut em);
    hash_slices(
        &mut dh.h,
        &[DELTA_MEANING_CLOSURE_DOMAIN.as_bytes(), &[0u8], b"code:"],
    );
    env.hash_name_view(code_id, &mut dh.h);
    dh.expr(type_expr, &mut None).map_err(mh)?;
    let mut ord: Vec<u32> = cl.into_iter().collect();
    ord.sort_by(|&a, &b| env.cmp_names_view(a, b));
    hash_u64(&mut dh.h, ord.len() as u64);
    for d in ord {
        let ExportDecl {
            name,
            kind,
            ref level_params,
            type_expr: dty,
            value_expr: dval,
            ref detail,
        } = *ov.decls.get(&d).ok_or_else(|| uerr("closure lost decl"))?;
        dh.h.update(b"decl:");
        env.hash_name_view(name, &mut dh.h);
        hash_slices(&mut dh.h, &[kind.as_str().as_bytes(), &[0u8]]);
        dh.names(level_params);
        dh.expr(dty, &mut None).map_err(mh)?;
        match matches!(kind, ExportDeclKind::Def | ExportDeclKind::Opaque)
            .then_some(dval)
            .flatten()
        {
            Some(v) => {
                dh.h.update(&[1u8]);
                dh.expr(v, &mut None).map_err(mh)?;
            }
            None => {
                dh.h.update(&[0u8]);
            }
        }
        dh.detail(detail, DeclDetailHashMode::MeaningClosure, &mut None)
            .map_err(mh)?;
    }
    Ok(dh.finish())
}
fn verify_code_binding(
    env: KernelEnvSource<'_>,
    ov: &DeltaEnvOverlay,
    target_type: u64,
    binding: &DeltaCodeBinding,
    exact_code: &[u8],
) -> KRes<[u8; 32]> {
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
) -> KRes<[u8; 32]> {
    let mut roots = BTreeSet::new();
    statement.visit_consts(
        MAX_CLOSURE_NODES,
        || kerr(E_KERNEL_DEPTH_EXCEEDED, "statement AST > cap"),
        |n, _| {
            roots.insert(
                env.lookup_dotted_view(n)
                    .ok_or_else(|| uerr(format!("statement `{n}` absent")))?,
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
) -> KRes<Vec<String>> {
    let (mut mask, mut sd, mut se, mut ds, mut es) = (
        0u8,
        BTreeSet::new(),
        BTreeSet::new(),
        vec![root],
        Vec::new(),
    );
    while let Some(d) = ds.pop() {
        if !sd.insert(d) {
            continue;
        }
        req_k!(
            sd.len() <= MAX_CLOSURE_NODES,
            E_KERNEL_DEPTH_EXCEEDED,
            "axiom closure limit"
        );
        let Some(decl) = ov.decls.get(&d) else {
            mask |= cp.base_axiom_masks.get(&d).copied().unwrap_or(0);
            continue;
        };
        if decl.kind == ExportDeclKind::Axiom {
            let nm = env.display_name_view(d);
            mask |= permitted_axiom_bit(&nm)
                .ok_or_else(|| uerr(format!("delta axiom `{nm}` forbidden")))?;
        }
        es.push(decl.type_expr);
        es.extend(decl.value_expr);
        push_decl_detail_edges(&decl.detail, &mut ds, &mut es);
        while let Some(e) = es.pop() {
            let e = strip_mdata_in_env(&env, e);
            if se.insert(e) {
                let mut deps = BTreeSet::new();
                env.collect_expr_const_deps(e, &mut deps)?;
                ds.extend(deps);
            }
        }
    }
    Ok(axioms_from_mask(mask))
}
pub(super) fn build_delta_overlay(
    cp: &BaseEnvCheckpoint,
    delta: &BinaryDeltaExport,
    max_decls: usize,
) -> KRes<DeltaEnvOverlay> {
    use DeltaDeclDetail as DD;
    use DeltaExpr as DE;
    use ExportDeclDetail as ED;
    use ExportExpr as EE;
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
            let seg = strings
                .get(str_idx as usize)
                .ok_or_else(|| uerr(format!("delta str idx {str_idx} OOB")))?;
            ensure!(
                is_valid_delta_str_segment(seg.as_bytes()),
                uerr(format!("illegal delta seg `{seg}`"))
            );
        }
    }
    let (mut nm, mut delta_names, mut by_d) = (
        Vec::with_capacity(delta.names().len() + 1),
        Vec::new(),
        BTreeMap::new(),
    );
    nm.push(0);
    for idx in 1..=delta.names().len() {
        let disp = delta.display_name(idx as u32);
        let mapped = if let Some(id) = cp
            .lookup_name_by_display(&disp)
            .or_else(|| by_d.get(&disp).copied())
        {
            id
        } else {
            let local = u32::try_from(delta_names.len())
                .map_err(|_| kerr(E_KERNEL_ALLOC_EXCEEDED, "name ID ovf"))?;
            req_k!(
                (local & DELTA_NAME_BIT) == 0,
                E_KERNEL_ALLOC_EXCEEDED,
                "name ID bit"
            );
            let id = DELTA_NAME_BIT | local;
            delta_names.push(disp.clone());
            by_d.insert(disp, id);
            id
        };
        nm.push(mapped);
    }
    let (mn, mns) = (|x: u32| nm[x as usize], |xs: &[u32]| map_names(&nm, xs));
    let mut levels = Vec::with_capacity(delta.levels().len() + 1);
    levels.push(ExportLevel::Zero);
    levels.extend(delta.levels().iter().map(|&dl| match dl {
        DeltaLevel::Succ(a) => ExportLevel::Succ(d_id(a)),
        DeltaLevel::Max(a, b) => ExportLevel::Max(d_id(a), d_id(b)),
        DeltaLevel::IMax(a, b) => ExportLevel::IMax(d_id(a), d_id(b)),
        DeltaLevel::Param(nm) => ExportLevel::Param(mn(nm)),
    }));
    let exprs: Vec<EE> = delta
        .exprs()
        .iter()
        .map(|de| match *de {
            DE::BVar(v) => EE::BVar(v),
            DE::Sort(lid) => EE::Sort(d_id(lid)),
            DE::Const { name, ref us } => EE::Const {
                name: mn(name),
                us: us.iter().map(|&u| d_id(u)).collect(),
            },
            DE::App { fn_expr, arg_expr } => EE::App {
                fn_expr: d_id(fn_expr),
                arg_expr: d_id(arg_expr),
            },
            DE::Lam {
                binder_name,
                binder_info,
                ty,
                body,
            } => EE::Lam {
                binder_name: mn(binder_name),
                binder_info: decode_bi(binder_info),
                ty: d_id(ty),
                body: d_id(body),
            },
            DE::ForallE {
                binder_name,
                binder_info,
                ty,
                body,
            } => EE::ForallE {
                binder_name: mn(binder_name),
                binder_info: decode_bi(binder_info),
                ty: d_id(ty),
                body: d_id(body),
            },
            DE::LetE {
                decl_name,
                ty,
                val,
                body,
                nondep,
            } => EE::LetE {
                decl_name: mn(decl_name),
                ty: d_id(ty),
                val: d_id(val),
                body: d_id(body),
                nondep,
            },
            DE::NatLit(si) => EE::Lit(ExportLit::NatVal(strings[si as usize].clone())),
            DE::StrLit(si) => EE::Lit(ExportLit::StrVal(strings[si as usize].clone())),
            DE::Proj {
                type_name,
                idx,
                struct_expr,
            } => EE::Proj {
                type_name: mn(type_name),
                idx,
                struct_expr: d_id(struct_expr),
            },
        })
        .collect();
    let (mut decls, mut decl_order, reject_base) = (
        BTreeMap::new(),
        Vec::with_capacity(delta.decls().len()),
        |ids: &[u32], code: &'static str, msg: &str| -> KRes<()> {
            req_k!(
                ids.iter().all(|id| !cp.verified_base_decl_ids.contains(id)),
                code,
                msg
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
        let (disp, mapped_name) = (delta.display_name(d_idx), mn(d_idx));
        let expected_len = check_delta_decl_no_shadowing_and_budget(
            cp.base_decl_names.contains(&disp),
            cp.verified_base_decl_ids.contains(&mapped_name),
            decls.contains_key(&mapped_name),
            decl_order.len(),
            max_decls,
        )
        .map_err(|err| map_lvl_err(err, &disp))?;
        if kind == ExportDeclKind::Axiom && classify_permitted_axiom_name(disp.as_bytes()).is_none()
        {
            return Err(NoStdKernelError::new(
                E_DELTA_FORBIDDEN_AXIOM,
                format!("forbidden delta axiom `{disp}`"),
            ));
        }
        let mapped_detail = match *detail {
            DD::Axiom => ED::Axiom,
            DD::Def { hints } => ED::Def { hints },
            DD::Thm => ED::Thm,
            DD::Opaque => ED::Opaque,
            DD::Quot { quot_kind } => ED::Quot { quot_kind },
            DD::Ind {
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
                let (all, ctors) = (mns(all), mns(ctors));
                reject_base(&all, E_KERNEL_INVALID_IND, "delta ind refs base in `all`")?;
                reject_base(&ctors, E_KERNEL_INVALID_IND, "delta ind claims base ctor")?;
                ED::Ind {
                    num_params,
                    num_indices,
                    all,
                    ctors,
                    is_rec,
                    is_reflexive,
                    num_nested,
                }
            }
            DD::Ctor {
                induct,
                cidx,
                num_params,
                num_fields,
            } => {
                let induct = mn(induct);
                reject_base(&[induct], E_KERNEL_INVALID_CTOR, "delta ctor on base ind")?;
                ED::Ctor {
                    induct,
                    cidx,
                    num_params,
                    num_fields,
                }
            }
            DD::Rec {
                ref all,
                num_params,
                num_indices,
                num_motives,
                num_minors,
                ref rules,
                k,
            } => {
                let all = mns(all);
                reject_base(&all, E_KERNEL_INVALID_REC, "delta rec on base ind")?;
                ED::Rec {
                    all,
                    num_params,
                    num_indices,
                    num_motives,
                    num_minors,
                    rules: rules
                        .iter()
                        .map(|&DeltaRecRule { ctor, nfields, rhs }| ExportRecRule {
                            ctor: mn(ctor),
                            nfields,
                            rhs: d_id(rhs),
                        })
                        .collect(),
                    k,
                }
            }
        };
        req_k!(
            decls
                .insert(
                    mapped_name,
                    ExportDecl {
                        name: mapped_name,
                        kind,
                        level_params: mns(level_params),
                        type_expr: d_id(type_expr),
                        value_expr: value_expr.map(d_id),
                        detail: mapped_detail,
                    }
                )
                .is_none(),
            E_DELTA_DUPLICATE_DECL,
            format!("dup delta `{disp}`")
        );
        decl_order.push(mapped_name);
        req_k!(
            decl_order.len() == expected_len,
            E_KERNEL_DECL_LIMIT_EXCEEDED,
            "delta budget diverged"
        );
    }
    let (mut p_by_ind, mut b_by_p, mut inductive_siblings) =
        (BTreeMap::new(), BTreeMap::new(), BTreeMap::new());
    for (&nm, d) in &decls {
        if let Some((_, all, ctors, _)) = d.detail.as_ind() {
            let p = all.first().copied().unwrap_or(nm);
            let e = b_by_p.entry(p).or_default();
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
        let p = d
            .detail
            .as_ctor()
            .map(|(i, _, _, _)| p_by_ind.get(&i).copied().unwrap_or(i))
            .or_else(|| {
                d.detail.as_rec().map(|(all, _, _)| {
                    all.first()
                        .and_then(|a| p_by_ind.get(a).copied().or(Some(*a)))
                        .unwrap_or(nm)
                })
            });
        if let Some(p) = p {
            push_unique(b_by_p.entry(p).or_default(), nm);
        }
    }
    for (&p, ms) in &b_by_p {
        let bt = decls
            .get(&p)
            .and_then(|d| d.detail.as_ind())
            .map_or(&[][..], |(_, all, _, _)| all);
        validate_ind_block_decls(&decls, bt, ms)
            .map_err(|m| kerr(E_KERNEL_INVALID_IND, format!("delta {m}")))?;
        for &m in bt {
            inductive_siblings.insert(m, ms.clone());
        }
    }
    let (sids, dhash): (Vec<u32>, [u8; 32]) =
        (decls.keys().copied().collect(), delta.base_closure_blake3());
    validate_delta_non_shadowing(
        &cp.closure_blake3,
        &dhash,
        cp.base_decl_count() as u64,
        u64::from(delta.base_decl_count()),
        &cp.sorted_base_decl_ids,
        &sids,
    )
    .map_err(|err| map_lvl_err(err, "delta non-shadowing"))?;
    Ok(DeltaEnvOverlay {
        delta_names,
        delta_name_by_display: by_d,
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
) -> KRes<Vec<Vec<u32>>> {
    req_k!(
        ov.decl_order.len() <= limits.max_decls,
        E_KERNEL_DECL_LIMIT_EXCEEDED,
        format!("delta decls > {}", limits.max_decls)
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
    let deps = |rep: u32| {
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
    let topo = run_topo_dfs(&ov.decl_order, &rep_of, &bm, limits.max_decls, deps, |id| {
        env.display_name_view(id)
    })?;
    let (rep, mut r2i, mut ranks, mut src, mut dst) = (
        |m| *rep_of.get(&m).unwrap_or(&m),
        BTreeMap::new(),
        Vec::with_capacity(topo.len()),
        Vec::new(),
        Vec::new(),
    );
    for (idx, ms) in topo.iter().enumerate() {
        ranks.push(idx);
        for &m in ms {
            r2i.insert(rep(m), idx);
        }
    }
    for (d, ms) in topo.iter().enumerate() {
        if let Some(&fm) = ms.first() {
            for dr in deps(rep(fm))? {
                src.push(
                    r2i.get(&dr)
                        .copied()
                        .ok_or_else(|| kerr(E_KERNEL_CYCLIC_DECL, "missing topo rank"))?,
                );
                dst.push(d);
            }
        }
    }
    validate_delta_dag_acyclic_with_ranks(topo.len(), &src, &dst, &ranks).map_err(|e| {
        kerr(
            E_KERNEL_CYCLIC_DECL,
            format!("delta DAG rank failed: {e:?}"),
        )
    })?;
    Ok(topo)
}
pub fn verify_binary_delta_export(
    cp: &BaseEnvCheckpoint,
    d: &[u8],
    p: &DeltaVerifyPolicy,
) -> KRes<BinaryDeltaKernelReport> {
    verify_binary_delta_export_with_mode(cp, d, p, KernelEvalMode::Standard)
}
pub fn verify_binary_delta_export_with_mode(
    cp: &BaseEnvCheckpoint,
    d: &[u8],
    p: &DeltaVerifyPolicy,
    m: KernelEvalMode,
) -> KRes<BinaryDeltaKernelReport> {
    verify_binary_delta_export_with_observer(cp, d, p, m, &mut NoOpUnfoldObserver)
}
pub fn verify_binary_delta_export_with_observer<O: UnfoldObserver>(
    cp: &BaseEnvCheckpoint,
    d: &[u8],
    p: &DeltaVerifyPolicy,
    m: KernelEvalMode,
    o: &mut O,
) -> KRes<BinaryDeltaKernelReport> {
    verify_delta_inner(cp, d, p, m, o, TargetBindingRequest::None)
}
pub fn verify_binary_delta_export_with_code_binding(
    cp: &BaseEnvCheckpoint,
    d: &[u8],
    p: &DeltaVerifyPolicy,
    m: KernelEvalMode,
    binding: &DeltaCodeBinding,
    exact_code: &[u8],
) -> KRes<BinaryDeltaKernelReport> {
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
) -> KRes<[u8; 32]> {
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
    .ok_or_else(|| mismatch("derivation produced no digest"))
}
pub fn verify_delta_against_base_checkpoint(
    cp: &BaseEnvCheckpoint,
    d: &[u8],
    p: &DeltaVerifyPolicy,
) -> KRes<BinaryDeltaKernelReport> {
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
    db: &[u8],
    policy: &DeltaVerifyPolicy,
    eval_mode: KernelEvalMode,
    observer: &mut O,
    request: TargetBindingRequest<'_>,
) -> KRes<BinaryDeltaKernelReport> {
    use TargetBindingRequest as Tbr;
    let DeltaVerifyPolicy {
        target_root: ref tr,
        expected_statement: ref es,
        max_wire_bytes,
        limits,
    } = *policy;
    validate_limits(&limits)?;
    let delta = decode_binary_delta_export_with_limit(db, max_wire_bytes)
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
    let (mut checker, mut sums, mut td) = (
        KernelChecker::from_parts(env, limits, eval_mode, observer, Some(cp), ov.decls.len()),
        Vec::with_capacity(ov.decl_order.len()),
        None::<(u32, &ExportDecl)>,
    );
    for &nm in topo.iter().flatten() {
        sums.push(
            checker.check_decl_with_ctx(
                ov.decls.get(&nm).ok_or_else(|| {
                    uerr(format!("delta `{}` missing", env.display_name_view(nm)))
                })?,
                "delta decl",
            )?,
        );
    }
    let tp = if let Some(ref root) = *tr {
        let rid = env
            .lookup_dotted_view(root)
            .ok_or_else(|| uerr(format!("target `{root}` absent")))?;
        let rd = env
            .get_decl(rid)
            .ok_or_else(|| uerr(format!("target `{root}` unverified")))?;
        req_k!(
            rd.kind == ExportDeclKind::Thm
                && check_export_dag_decl_kind_and_binding(
                    rd.kind.tag(),
                    false,
                    true,
                    rd.value_expr.is_some(),
                    rd.level_params.len(),
                    true
                )
                .is_ok(),
            E_NOSTD_OPTB_STMT_MISMATCH,
            format!("target `{root}` not monomorphic thm")
        );
        td = Some((rid, rd));
        if let Some(ref ast) = *es {
            verify_exact_ast_in_env(&env, rd.type_expr, ast, E_NOSTD_OPTB_STMT_MISMATCH, 0)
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
        req_k!(
            es.is_none(),
            E_NOSTD_OPTB_STMT_MISMATCH,
            "expected_statement requires target_root"
        );
        TargetRootPolicy::NoTargetNoStmt
    };
    let (
        sids,
        dhash,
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
        &dhash,
        cp.base_decl_count() as u64,
        u64::from(delta.base_decl_count()),
        &cp.sorted_base_decl_ids,
        &sids,
        cp.base_permitted_axiom_mask,
        &sums,
        tp,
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
        Tbr::None => None,
        Tbr::Verify {
            binding,
            exact_code,
        } => {
            let (Some((_, rd)), Some(_)) = (td, es.as_ref()) else {
                return Err(mismatch(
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
        Tbr::Derive {
            expected_statement: s,
            code_def,
            code_layout,
        } => Some(derive_meaning_closure(env, &ov, s, code_def, code_layout)?),
    };
    let target_axioms_used = match td {
        Some((rid, _)) => Some(target_axiom_closure(env, cp, &ov, rid)?),
        None => None,
    };
    Ok(BinaryDeltaKernelReport {
        base_closure_blake3: dhash,
        delta_payload_blake3: delta.delta_payload_blake3(),
        target_root: tr.clone(),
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
