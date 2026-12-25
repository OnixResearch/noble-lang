use super::*;
use noble_pcc_elf_core::tcb_parsers::{
    export_dag_parse_core::check_export_dag_decl_kind_and_binding,
    lean_kernel_policy_core::{
        verify_cic_delta_binding_policy, verify_cic_overlay_axiom_policy, CIC_PERMITTED_AXIOM_MASK,
    },
};
const _: () = assert!(CIC_PERMITTED_AXIOM_MASK == 0x07);
pub_codes!(
    E_DELTA_CODE_BINDING_MISMATCH => EB,
    E_DELTA_CODE_NOT_REFERENCED => ER,
    E_DELTA_MEANING_CLOSURE_MISMATCH => EMC,
);
const EC: &str = E_DELTA_BASE_CLOSURE_MISMATCH;
const ED: &str = E_DELTA_DUPLICATE_DECL;
const EF: &str = E_DELTA_FORBIDDEN_AXIOM;
const EST: &str = E_NOSTD_OPTB_STMT_MISMATCH;
pub const DELTA_MEANING_CLOSURE_DOMAIN: &str = "noble-npkg-v3-meaning-closure/v1";
const MAX_CL: U = 1 << 20;
der_eq! {
    pub struct DeltaCodeBinding {
        pub code_def: String,
        pub code_layout: ByteListLayout,
        pub meaning_closure_blake3: B3,
    }
}
fn di(x: u32) -> u64 {
    D_IBIT | x as u64
}
fn map_lvl_err(err: KLE) -> Ne {
    use KLE::*;
    let c = match err {
        DeltaBaseHashMismatch | DeltaBaseCountMismatch => EC,
        DeltaShadowsBaseDecl => E_DELTA_SHADOWS_BASE_DECL,
        DeltaDuplicateDecl => ED,
        _ => QM,
    };
    kerr(c, c)
}
fn compute_mc(
    env: Kes<'_>,
    ov: &Deo,
    roots: V3,
    cdef: &str,
    lay: ByteListLayout,
    exact: O<&[u8]>,
) -> R<B3> {
    let cid = env.lk(cdef).k(EB)?;
    let cd = ov.ds.get(&cid).k(EB)?;
    rk!(cd.kind == Ek::Def && lp(cd).is_empty() && hv(cd), EB);
    let auth = |nm: u32, _: &str| {
        (!ov.ds.contains_key(&nm) && env.gd(nm).is_some())
            .then_some(())
            .ok_or_else(|| OptionBNoStdError::new(EB, ""))
    };
    let ev = BE {
        env: &env,
        strict: true,
        chk: &auth,
    };
    ev.vlist(&(cd.type_expr, None), lay, false).k(EB)?;
    if let Some(exp) = exact {
        rk!(
            ev.decode(cd.value_expr.k(EB)?, lay).k(EB)?.as_slice() == exp,
            EB
        );
    }
    let (mut cl, mut cref, mut pe, mut pd) = (S::new(), false, vec![], roots);
    loop {
        while let Some(e) = pe.pop() {
            let mut deps = S::new();
            env.deps(e, &mut deps)?;
            pd.extend(deps);
        }
        let Some(d) = pd.pop() else { break };
        if d == cid {
            if !cref {
                cref = true;
                pe.push(cd.type_expr);
            }
            continue;
        }
        let Some(decl) = ov.ds.get(&d) else { continue };
        if !cl.insert(d) {
            continue;
        }
        pe.push(decl.type_expr);
        if matches!(decl.kind, Ek::Def | Ek::Opaque) {
            pe.extend(decl.value_expr);
        }
        push_dd(&decl.detail, &mut pd, &mut pe);
    }
    rk!(cref, ER);
    let (mut lm, mut em, mut n) = (M::new(), M::new(), None);
    let mut dh = DH::new(&env, blake3::Hasher::new(), &mut lm, &mut em);
    hash_slices(
        &mut dh.h,
        &[DELTA_MEANING_CLOSURE_DOMAIN.as_bytes(), &[0], b"code:"],
    );
    env.hn(cid, &mut dh.h);
    dh.expr(cd.type_expr, &mut n).k(QU)?;
    let mut ord: V3 = cl.into_iter().collect();
    ord.sort_by(|&a, &b| env.cn(a, b));
    hash_u64(&mut dh.h, ord.len() as u64);
    for d in ord {
        let dd = ov.ds.get(&d).k(QU)?;
        dh.h.update(b"decl:");
        env.hn(dd.name, &mut dh.h);
        hash_slices(&mut dh.h, &[dd.kind.as_str().as_bytes(), &[0]]);
        dh.names(lp(dd));
        dh.expr(dd.type_expr, &mut n).k(QU)?;
        dh.opt_expr(
            matches!(dd.kind, Ek::Def | Ek::Opaque)
                .then_some(dd.value_expr)
                .flatten(),
            &mut n,
        )
        .k(QU)?;
        dh.detail(&dd.detail, Dhm::MeaningClosure, &mut n).k(QU)?;
    }
    Ok(dh.finish())
}
fn target_axs(env: Kes<'_>, cp: &Bcp, ov: &Deo, root: u32) -> R<V<String>> {
    let (mut mask, mut sd, mut se, mut ds, mut es) = (0u8, S::new(), S::new(), vec![root], vec![]);
    while let Some(d) = ds.pop() {
        if !sd.insert(d) {
            continue;
        }
        rk!(sd.len() <= MAX_CL, QD);
        let Some(decl) = ov.ds.get(&d) else {
            mask |= cp.bam.get(&d).copied().unwrap_or(0);
            continue;
        };
        if decl.kind == Ek::Axiom {
            mask |= ax_bit(&env.dp(d)).k(QU)?;
        }
        es.push(decl.type_expr);
        es.extend(decl.value_expr);
        push_dd(&decl.detail, &mut ds, &mut es);
        while let Some(e) = es.pop() {
            let e = smdata(&env, e);
            if se.insert(e) {
                let mut deps = S::new();
                env.deps(e, &mut deps)?;
                ds.extend(deps);
            }
        }
    }
    Ok(ax_mask(mask))
}
fn build_overlay(cp: &Bcp, d: &BinaryDeltaExport, max_decls: U) -> R<Deo> {
    use {BinderInfo as Bi, DeltaDeclDetail as Dd, DeltaExpr as De, DeltaLevel::*};
    const BIS: [Bi; 4] = [
        Bi::Default,
        Bi::Implicit,
        Bi::StrictImplicit,
        Bi::InstImplicit,
    ];
    rk!(
        d.base_closure_blake3() == cp.closure_blake3
            && (d.base_decl_count() as U) == cp.base_decl_count(),
        EC
    );
    let ss = d.strings();
    let (mut nm, mut ns, mut by_d) = (vec![0], vec![], M::new());
    for idx in 1..=d.names().len() {
        let disp = d.display_name(idx as u32);
        let m = if let Some(id) = cp.lk_disp(&disp).or_else(|| by_d.get(&disp).copied()) {
            id
        } else {
            let loc = u32::try_from(ns.len()).k(QA)?;
            rk!((loc & D_NBIT) == 0, QA);
            let id = D_NBIT | loc;
            ns.push(disp.clone());
            by_d.insert(disp, id);
            id
        };
        nm.push(m);
    }
    let mn = |x: u32| nm[x as U];
    let mns = |xs: &[u32]| -> V3 { xs.iter().map(|&i| mn(i)).collect() };
    let mut lv = vec![El::Zero];
    lv.extend(d.levels().iter().map(|&dl| match dl {
        Succ(a) => El::Succ(di(a)),
        Max(a, b) => El::Max(di(a), di(b)),
        IMax(a, b) => El::IMax(di(a), di(b)),
        Param(p) => El::Param(mn(p)),
    }));
    let bi = |i: u8| BIS[U::from(i.min(3))];
    let ex: V<Ex> = d
        .exprs()
        .iter()
        .map(|de| match *de {
            De::BVar(v) => Ex::BVar(v),
            De::Sort(l) => Ex::Sort(di(l)),
            De::Const { name, ref us } => Ex::Const {
                name: mn(name),
                us: us.iter().map(|&u| di(u)).collect(),
            },
            De::App { fn_expr, arg_expr } => Ex::App {
                fn_expr: di(fn_expr),
                arg_expr: di(arg_expr),
            },
            De::Lam {
                binder_name: b,
                binder_info: i,
                ty,
                body,
            } => Ex::Lam {
                binder_name: mn(b),
                binder_info: bi(i),
                ty: di(ty),
                body: di(body),
            },
            De::ForallE {
                binder_name: b,
                binder_info: i,
                ty,
                body,
            } => Ex::ForallE {
                binder_name: mn(b),
                binder_info: bi(i),
                ty: di(ty),
                body: di(body),
            },
            De::LetE {
                decl_name: n,
                ty,
                val,
                body,
                nondep,
            } => Ex::LetE {
                decl_name: mn(n),
                ty: di(ty),
                val: di(val),
                body: di(body),
                nondep,
            },
            De::NatLit(si) => Ex::Lit(Elit::NatVal(ss[si as U].clone())),
            De::StrLit(si) => Ex::Lit(Elit::StrVal(ss[si as U].clone())),
            De::Proj {
                type_name: t,
                idx,
                struct_expr: s,
            } => Ex::Proj {
                type_name: mn(t),
                idx,
                struct_expr: di(s),
            },
        })
        .collect();
    let (mut ds, mut ord, rej) = (
        M::new(),
        V::with_capacity(d.decls().len()),
        |ids: &[u32], c: &'static str| -> R {
            rk!(ids.iter().all(|id| !cp.vids.contains(id)), c);
            Ok(())
        },
    );
    for dd in d.decls() {
        let (disp, name) = (d.display_name(dd.name), mn(dd.name));
        let exp_len = check_delta_decl_no_shadowing_and_budget(
            cp.base_decl_names.contains(&disp),
            cp.vids.contains(&name),
            ds.contains_key(&name),
            ord.len(),
            max_decls,
        )
        .map_err(map_lvl_err)?;
        if dd.kind == Ek::Axiom && classify_permitted_axiom_name(disp.as_bytes()).is_none() {
            return kf(EF);
        }
        let detail = match dd.detail {
            Dd::Axiom => DD::Axiom,
            Dd::Def { hints } => DD::Def { hints },
            Dd::Thm => DD::Thm,
            Dd::Opaque => DD::Opaque,
            Dd::Quot { quot_kind } => DD::Quot { quot_kind },
            Dd::Ind {
                num_params,
                num_indices,
                ref all,
                ref ctors,
                is_rec,
                is_reflexive,
                num_nested,
            } => {
                verify_nested_inductive_admission(num_nested, is_rec, true, false, false)
                    .k(E_DELTA_UNPINNED_NESTED_INDUCTIVE)?;
                let (all, ctors) = (mns(all), mns(ctors));
                rej(&all, QI)?;
                rej(&ctors, QI)?;
                DD::Ind {
                    num_params,
                    num_indices,
                    all,
                    ctors,
                    is_rec,
                    is_reflexive,
                    num_nested,
                }
            }
            Dd::Ctor {
                induct,
                cidx,
                num_params,
                num_fields,
            } => {
                let induct = mn(induct);
                rej(&[induct], QC)?;
                DD::Ctor {
                    induct,
                    cidx,
                    num_params,
                    num_fields,
                }
            }
            Dd::Rec {
                ref all,
                num_params,
                num_indices,
                num_motives,
                num_minors,
                ref rules,
                k,
            } => {
                let all = mns(all);
                rej(&all, QR)?;
                DD::Rec {
                    all,
                    num_params,
                    num_indices,
                    num_motives,
                    num_minors,
                    rules: rules
                        .iter()
                        .map(|&DeltaRecRule { ctor, nfields, rhs }| Rr {
                            ctor: mn(ctor),
                            nfields,
                            rhs: di(rhs),
                        })
                        .collect(),
                    k,
                }
            }
        };
        rk!(
            ds.insert(
                name,
                Ed {
                    name,
                    kind: dd.kind,
                    level_params: mns(&dd.level_params),
                    type_expr: di(dd.type_expr),
                    value_expr: dd.value_expr.map(di),
                    detail,
                }
            )
            .is_none(),
            ED
        );
        ord.push(name);
        rk!(ord.len() == exp_len, QM);
    }
    let (mut p_by, mut b_by, mut sibs) = (M::new(), M::new(), M::new());
    for (&nm, dl) in &ds {
        if let Some((_, all, cs, _)) = dl.detail.as_ind() {
            let p = all.first().copied().unwrap_or(nm);
            let e = b_by.entry(p).or_default();
            for &a in all.iter().chain([&nm]) {
                p_by.insert(a, p);
                push_unique(e, a);
            }
            for &c in cs {
                push_unique(e, c);
            }
        }
    }
    let gp = |x| p_by.get(&x).copied().unwrap_or(x);
    for (&nm, dl) in &ds {
        if let Some(p) = dl.detail.as_ctor().map(|(i, _, _, _)| gp(i)).or_else(|| {
            dl.detail
                .as_rec()
                .map(|(a, _, _)| a.first().map_or(nm, |&x| gp(x)))
        }) {
            push_unique(b_by.entry(p).or_default(), nm);
        }
    }
    for (&p, ms) in &b_by {
        let bt = ds
            .get(&p)
            .and_then(|dl| dl.detail.as_ind())
            .map_or(&[][..], |(_, a, _, _)| a);
        val_ind_blk(&ds, bt, ms).k(QI)?;
        for &m in bt {
            sibs.insert(m, ms.clone());
        }
    }
    let (sids, dhash): (V3, B3) = (ds.keys().copied().collect(), d.base_closure_blake3());
    validate_delta_non_shadowing(
        &cp.closure_blake3,
        &dhash,
        cp.base_decl_count() as u64,
        d.base_decl_count() as u64,
        &cp.sids,
        &sids,
    )
    .map_err(map_lvl_err)?;
    Ok(Deo {
        ns,
        by_d,
        lv,
        ex,
        ds,
        ord,
        sibs,
    })
}
fn build_topo(cp: &Bcp, ov: &Deo, lim: &Kl) -> R<V<V3>> {
    rk!(ov.ord.len() <= lim.max_decls, QM);
    let (env, has, mut rep_of, mut bm) = (
        Kes::Delta(cp, ov),
        |id| ov.ds.contains_key(&id),
        M::new(),
        M::new(),
    );
    for (&nm, sibs) in &ov.sibs {
        if rep_of.contains_key(&nm) {
            continue;
        }
        let mut ms: V3 = sibs
            .iter()
            .copied()
            .filter(|&s| has(s) && !rep_of.contains_key(&s))
            .collect();
        for &m in &ms {
            rep_of.insert(m, nm);
        }
        ms.sort_by_key(|&m| scc_kind_rank(ov.ds.get(&m).map(|d| d.kind)));
        bm.insert(nm, ms);
    }
    fill_singletons(&ov.ord, has, &mut rep_of, &mut bm);
    let deps = |rep: u32| scc_deps(&env, rep, &rep_of, &bm, |d| cp.vids.contains(&d), has, true);
    let topo = topo_dfs(&ov.ord, &rep_of, &bm, lim.max_decls, deps)?;
    let (rep, mut r2i, mut src, mut dst) =
        (|m| *rep_of.get(&m).unwrap_or(&m), M::new(), vec![], vec![]);
    for (idx, ms) in topo.iter().enumerate() {
        for &m in ms {
            r2i.insert(rep(m), idx);
        }
    }
    for (d, ms) in topo.iter().enumerate() {
        if let Some(&fm) = ms.first() {
            for dr in deps(rep(fm))? {
                src.push(r2i.get(&dr).copied().k(QY)?);
                dst.push(d);
            }
        }
    }
    let ranks: V<U> = (0..topo.len()).collect();
    validate_delta_dag_acyclic_with_ranks(topo.len(), &src, &dst, &ranks).k(QY)?;
    Ok(topo)
}
macro_rules! pub_vd {
    ($($f:ident $(<$g:ident: $b:path>)? ($($a:ident: $t:ty),*) => ($m:expr, $o:expr, $r:expr));+ $(;)?) => {
        $(pub fn $f$(<$g: $b>)?(cp: &Bcp, d: &[u8], p: &Dvp $(, $a: $t)*) -> R<Bdr> {
            verify_inner(cp, d, p, $m, $o, $r)
        })+
    };
}
pub_vd!(
    verify_binary_delta_export() => (Em::Standard, &mut NoOp, Req::None);
    verify_binary_delta_export_with_mode(m: Em) => (m, &mut NoOp, Req::None);
    verify_binary_delta_export_with_observer<O: UnfoldObserver>(m: Em, o: &mut O) => (m, o, Req::None);
    verify_binary_delta_export_with_code_binding(m: Em, b: &DeltaCodeBinding, c: &[u8]) => (m, &mut NoOp, Req::Ver(b, c));
    verify_delta_against_base_checkpoint() => (Em::Standard, &mut NoOp, Req::None);
);
pub fn derive_delta_meaning_closure_blake3(
    cp: &Bcp,
    spec_delta: &[u8],
    stmt: &OptionBNoStdExprAst,
    code_def: &str,
    code_layout: ByteListLayout,
    limits: Kl,
) -> R<B3> {
    let p = Dvp {
        target_root: None,
        expected_statement: None,
        max_wire_bytes: MAX_DELTA_WIRE_BYTES,
        limits,
    };
    verify_inner(
        cp,
        spec_delta,
        &p,
        Em::Standard,
        &mut NoOp,
        Req::Der(stmt, code_def, code_layout),
    )?
    .meaning_closure_blake3()
    .k(EB)
}
enum Req<'b> {
    None,
    Ver(&'b DeltaCodeBinding, &'b [u8]),
    Der(&'b OptionBNoStdExprAst, &'b str, ByteListLayout),
}
fn verify_inner<O: UnfoldObserver>(
    cp: &Bcp,
    db: &[u8],
    pol: &Dvp,
    em: Em,
    obs: &mut O,
    req: Req<'_>,
) -> R<Bdr> {
    use TargetRootPolicy::*;
    let lim = pol.limits;
    vlim(&lim)?;
    let delta = mk!(decode_binary_delta_export_with_limit(
        db,
        pol.max_wire_bytes
    ))?;
    let ov = build_overlay(cp, &delta, lim.max_decls)?;
    let env = Kes::Delta(cp, &ov);
    for (&nm, decl) in &ov.ds {
        if decl.kind == Ek::Axiom {
            let act = env.tdig_id(nm).map_err(|e| kerr(EF, e.message))?;
            verify_permitted_axiom_admission(env.dp(nm).as_bytes(), &act).k(EF)?;
        }
    }
    let topo = build_topo(cp, &ov, &lim)?;
    let (mut ch, mut sums, mut td) = (
        KC::new(env, lim, em, obs, Some(cp), ov.ds.len()),
        V::with_capacity(ov.ord.len()),
        None::<(u32, &Ed)>,
    );
    for &nm in topo.iter().flatten() {
        sums.push(ch.cdecl_ctx(ov.ds.get(&nm).k(QU)?)?);
    }
    let tp = if let Some(ref root) = pol.target_root {
        let rid = env.lk(root).k(QU)?;
        let rd = env.gd(rid).k(QU)?;
        rk!(rd.kind == Ek::Thm, EST);
        check_export_dag_decl_kind_and_binding(
            rd.kind.tag(),
            false,
            true,
            hv(rd),
            lp(rd).len(),
            true,
        )
        .k(EST)?;
        td = Some((rid, rd));
        if let Some(ref ast) = pol.expected_statement {
            mk!(vast(&env, rd.type_expr, ast, EST, 0))?;
            TargetWithStmt {
                present_in_env: true,
                is_thm: true,
                level_params_empty: true,
                exact_ast_matched: true,
            }
        } else {
            TargetNoStmt {
                present_in_env: true,
            }
        }
    } else {
        rk!(pol.expected_statement.is_none(), EST);
        NoTargetNoStmt
    };
    let (sids, dhash, dpay): (V3, B3, B3) = (
        ov.ds.keys().copied().collect(),
        delta.base_closure_blake3(),
        delta.delta_payload_blake3(),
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
        delta.base_decl_count() as u64,
        &cp.sids,
        &sids,
        cp.bmask,
        &sums,
        tp,
        dlim(lim),
        ch.st,
        ch.ex.base_len(),
        ch.ex.nodes.len(),
    )
    .map_err(|err| mdrv_err(err, EF, true))?;
    if td.is_some() {
        verify_cic_overlay_axiom_policy(
            true,
            false,
            false,
            u32::from(permitted_axiom_mask),
            nz32(&dhash),
            nz32(&dpay),
            false,
        )
        .k(EF)?;
    }
    let meaning_closure_blake3 = match req {
        Req::None => None,
        r => {
            let mut roots = S::new();
            let (cdef, lay, ver) = match r {
                Req::Ver(b, code) => {
                    let (Some((_, rd)), Some(_)) = (td, pol.expected_statement.as_ref()) else {
                        return kf(EB);
                    };
                    env.deps(rd.type_expr, &mut roots)?;
                    (
                        b.code_def.as_str(),
                        b.code_layout,
                        Some((code, b.meaning_closure_blake3)),
                    )
                }
                Req::Der(s, cdef, lay) => {
                    s.visit_consts(
                        MAX_CL,
                        || kerr(QD, ""),
                        |n, _| {
                            roots.insert(env.lk(n).k(QU)?);
                            Ok(false)
                        },
                    )?;
                    (cdef, lay, None)
                }
                Req::None => unreachable!(),
            };
            let dig = compute_mc(
                env,
                &ov,
                roots.into_iter().collect(),
                cdef,
                lay,
                ver.map(|(c, _)| c),
            )?;
            if let Some((code, exp)) = ver {
                verify_cic_delta_binding_policy(
                    code.len() as u64,
                    !code.is_empty(),
                    nz32(&exp),
                    true,
                    dig == exp,
                    true,
                )
                .k(EMC)?;
            }
            Some(dig)
        }
    };
    Ok(Bdr {
        base_closure_blake3: dhash,
        delta_payload_blake3: dpay,
        target_root: pol.target_root.clone(),
        base_decl_count: base_decl_count as U,
        delta_checked_decls,
        delta_checked_theorems,
        delta_checked_defs,
        axioms_used: ax_mask(permitted_axiom_mask),
        target_axioms_used: td
            .map(|(rid, _)| target_axs(env, cp, &ov, rid))
            .transpose()?,
        meaning_closure_blake3,
        steps_used,
        delta_expr_nodes_allocated: delta_expr_nodes,
        total_expr_nodes_in_env: total_expr_nodes,
        delta_wire_bytes: delta.wire_bytes_len(),
    })
}
