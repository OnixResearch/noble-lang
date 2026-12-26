use super::*;
use noble_pcc_elf_core::tcb_parsers::pilot_port_res_core::ops as p;
const EB: &str = E_DELTA_CODE_BINDING_MISMATCH;
const ED: &str = E_DELTA_DUPLICATE_DECL;
const EF: &str = E_DELTA_FORBIDDEN_AXIOM;
const EST: &str = E_NOSTD_OPTB_STMT_MISMATCH;
pub type DeltaCodeBinding = p::Dcb<String>;
fn di(x: u32) -> u64 {
    cic_delta_tag_id(x)
}
fn drain_e(env: Kes<'_>, pe: &mut V<u64>, pd: &mut V3, mut se: O<&mut S<u64>>) -> R {
    while let Some(e) = pe.pop() {
        let e = if let Some(s) = se.as_deref_mut() {
            let x = smdata(&env, e);
            if !s.insert(x) {
                continue;
            }
            x
        } else {
            e
        };
        let mut deps = S::new();
        env.deps(e, &mut deps)?;
        pd.extend(deps);
    }
    Ok(())
}
fn compute_mc(
    w: p::DlW,
    env: Kes<'_>,
    ov: &Deo,
    roots: V3,
    cdef: &str,
    lay: ByteListLayout,
    exact: O<&[u8]>,
) -> R<(B3, p::DlW)> {
    let cid = env.lk(cdef).k(EB)?;
    let cd = ov.4.get(&cid).k(EB)?;
    cic_delta_check_code_def_decl(cd.kind, lp(cd).len(), hv(cd))?;
    let auth = |nm: u32, _: &str| {
        (!ov.4.contains_key(&nm) && env.gd(nm).is_some())
            .then_some(())
            .ok_or_else(|| OptionBNoStdError::new(EB, ""))
    };
    let ev = BE(&env, true, &auth);
    ev.vlist(&(cd.type_expr, None), lay, false).k(EB)?;
    if let Some(exp) = exact {
        p::dl_bytes(&ev.decode(cd.value_expr.k(EB)?, lay).k(EB)?, exp)?;
    }
    let (mut cl, mut cref, mut pe, mut pd) = (S::new(), false, vec![], roots);
    loop {
        drain_e(env, &mut pe, &mut pd, None)?;
        let Some(d) = pd.pop() else { break };
        let ov_d = ov.4.get(&d);
        let newly = ov_d.is_some() && d != cid && cl.insert(d);
        match p::dl_mc_act(
            d,
            cid,
            cref,
            ov_d.is_some(),
            newly,
            ov_d.map_or(Ek::Axiom, |x| x.kind),
        ) {
            CicMcDeclAction::RecordCodeRef => {
                cref = true;
                pe.push(cd.type_expr);
            }
            CicMcDeclAction::Skip => {}
            CicMcDeclAction::Expand { include_value } => {
                let dl = ov_d.k(QU)?;
                pe.push(dl.type_expr);
                if include_value {
                    pe.extend(dl.value_expr);
                }
                push_dd(&dl.detail, &mut pd, &mut pe);
            }
        }
    }
    let (mut lm, mut em, mut n) = (M::new(), M::new(), None);
    let mut dh = DH::new(&env, H::raw(&[]), &mut lm, &mut em);
    dh.1.cs(DELTA_MEANING_CLOSURE_DOMAIN).u(b"code:");
    env.hn(cid, &mut dh.1);
    dh.expr(cd.type_expr, &mut n).k(QU)?;
    let mut ord: V3 = cl.into_iter().collect();
    ord.sort_by(|&a, &b| env.cn(a, b));
    dh.1.u64(ord.len() as u64);
    for d in ord {
        let dd = ov.4.get(&d).k(QU)?;
        dh.1.u(b"decl:");
        env.hn(dd.name, &mut dh.1);
        dh.1.cs(dd.kind.as_str());
        dh.names(lp(dd));
        dh.expr(dd.type_expr, &mut n).k(QU)?;
        dh.opt_expr(
            cic_decl_kind_mc_has_value(dd.kind)
                .then_some(dd.value_expr)
                .flatten(),
            &mut n,
        )
        .k(QU)?;
        dh.detail(&dd.detail, Dhm::MeaningClosure, &mut n).k(QU)?;
    }
    Ok(p::dl_mc_seal(
        w,
        cd.kind,
        lp(cd).len(),
        hv(cd),
        cref,
        dh.finish(),
    )?)
}
fn target_axs(env: Kes<'_>, cp: &Bcp, ov: &Deo, root: u32) -> R<V<String>> {
    let (mut mask, mut sd, mut se, mut ds, mut es) = (0u8, S::new(), S::new(), vec![root], vec![]);
    while let Some(d) = ds.pop() {
        if !sd.insert(d) {
            continue;
        }
        let ov_d = ov.4.get(&d);
        let kind = ov_d.map_or(Ek::Axiom, |x| x.kind);
        let bit = (ov_d.is_some() && kind == Ek::Axiom)
            .then(|| ax_bit(&env.dp(d)))
            .flatten();
        match cic_delta_target_ax_step(
            sd.len(),
            ov_d.is_some(),
            cp.5.get(&d).copied().unwrap_or(0),
            kind,
            bit,
        )? {
            CicTargetAxAction::BaseMask(bm) => mask |= bm,
            CicTargetAxAction::OverlayExpand { axiom_bit } => {
                mask |= axiom_bit;
                let dl = ov_d.k(QU)?;
                es.push(dl.type_expr);
                es.extend(dl.value_expr);
                push_dd(&dl.detail, &mut ds, &mut es);
                drain_e(env, &mut es, &mut ds, Some(&mut se))?;
            }
        }
    }
    Ok(ax_mask(mask))
}
fn build_overlay(cp: &Bcp, d: &BinaryDeltaExport, max_d: U) -> R<(Deo, p::DlW)> {
    use {BinderInfo as Bi, DeltaDeclDetail as Dd, DeltaExpr as De};
    let dhash = d.base_closure_blake3();
    cic_delta_check_base_header(
        &dhash,
        &cp.0,
        d.base_decl_count() as U,
        cp.base_decl_count(),
    )?;
    let ss = d.strings();
    let (mut nm, mut ns, mut by_d) = (vec![0], vec![], M::new());
    for idx in 1..=d.names().len() {
        let disp = d.display_name(idx as u32);
        let m = if let Some(id) = cp.lk_disp(&disp).or_else(|| by_d.get(&disp).copied()) {
            id
        } else {
            let id = p::dl_alloc(ns.len())?;
            ns.push(disp.clone());
            by_d.insert(disp, id);
            id
        };
        nm.push(m);
    }
    let mn = |x: u32| nm[x as U];
    let mns = |xs: &[u32]| -> R<V3> {
        let mut o = vec![0; xs.len()];
        p::dl_nms(xs, &nm, &mut o)?;
        Ok(o)
    };
    let mut lv = vec![El::Zero];
    for &dl in d.levels() {
        lv.push(p::dl_lv(dl, &nm)?);
    }
    let ex: V<Ex> = d
        .exprs()
        .iter()
        .map(|de| match *de {
            De::BVar(v) => Ex::BVar(v),
            De::Sort(l) => Ex::Sort(di(l)),
            De::Const { name: n, ref us } => Ex::Const {
                name: mn(n),
                us: us.iter().map(|&u| di(u)).collect(),
            },
            De::App {
                fn_expr: f,
                arg_expr: a,
            } => Ex::App {
                fn_expr: di(f),
                arg_expr: di(a),
            },
            De::Lam {
                binder_name: b,
                binder_info: i,
                ty: t,
                body: y,
            } => Ex::Lam {
                binder_name: mn(b),
                binder_info: Bi::from_tag(i),
                ty: di(t),
                body: di(y),
            },
            De::ForallE {
                binder_name: b,
                binder_info: i,
                ty: t,
                body: y,
            } => Ex::ForallE {
                binder_name: mn(b),
                binder_info: Bi::from_tag(i),
                ty: di(t),
                body: di(y),
            },
            De::LetE {
                decl_name: n,
                ty: t,
                val: v,
                body: y,
                nondep,
            } => Ex::LetE {
                decl_name: mn(n),
                ty: di(t),
                val: di(v),
                body: di(y),
                nondep,
            },
            De::NatLit(s) => Ex::Lit(Elit::NatVal(ss[s as U].clone())),
            De::StrLit(s) => Ex::Lit(Elit::StrVal(ss[s as U].clone())),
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
    let (mut ds, mut ord) = (M::new(), V::with_capacity(d.decls().len()));
    let dj = |ids: &[u32]| ids.iter().all(|id| !cp.2.contains(id));
    for dd in d.decls() {
        let (disp, name) = (d.display_name(dd.name), mn(dd.name));
        let (mut nr, mut ok, mut ek) = (None, true, Cce::InvalidInd);
        let detail = match &dd.detail {
            Dd::Axiom => DD::Axiom,
            &Dd::Def { hints } => DD::Def { hints },
            Dd::Thm => DD::Thm,
            Dd::Opaque => DD::Opaque,
            &Dd::Quot { quot_kind } => DD::Quot { quot_kind },
            &Dd::Ind {
                num_params,
                num_indices,
                ref all,
                ref ctors,
                is_rec,
                is_reflexive,
                num_nested,
            } => {
                let (all, ctors) = (mns(all)?, mns(ctors)?);
                (nr, ok) = (Some((num_nested, is_rec)), dj(&all) && dj(&ctors));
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
            &Dd::Ctor {
                induct,
                cidx,
                num_params,
                num_fields,
            } => {
                let induct = mn(induct);
                (ok, ek) = (dj(&[induct]), Cce::InvalidCtor);
                DD::Ctor {
                    induct,
                    cidx,
                    num_params,
                    num_fields,
                }
            }
            &Dd::Rec {
                ref all,
                num_params,
                num_indices,
                num_motives,
                num_minors,
                ref rules,
                k,
            } => {
                let all = mns(all)?;
                (ok, ek) = (dj(&all), Cce::InvalidRec);
                let rules = rules
                    .iter()
                    .map(|&DeltaRecRule { ctor, nfields, rhs }| Rr {
                        ctor: mn(ctor),
                        nfields,
                        rhs: di(rhs),
                    })
                    .collect();
                DD::Rec {
                    all,
                    num_params,
                    num_indices,
                    num_motives,
                    num_minors,
                    rules,
                    k,
                }
            }
        };
        let _ = p::dl_ov_d(
            cp.1.contains(&disp),
            cp.2.contains(&name),
            ds.contains_key(&name),
            ord.len(),
            max_d,
            dd.kind,
            disp.as_bytes(),
            nr,
            ok,
            ek,
        )?;
        let ed = Ed {
            name,
            kind: dd.kind,
            level_params: mns(&dd.level_params)?,
            type_expr: di(dd.type_expr),
            value_expr: dd.value_expr.map(di),
            detail,
        };
        ck!(ds.insert(name, ed).is_none(), ED);
        ord.push(name);
    }
    let (mut p_by, mut b_by, mut sibs) = (M::new(), M::new(), M::new());
    for (&nm, dl) in &ds {
        if let Some((_, all, cs, _)) = dl.detail.as_ind() {
            let pr = all.first().copied().unwrap_or(nm);
            let e = b_by.entry(pr).or_default();
            for &a in all.iter().chain([&nm]) {
                p_by.insert(a, pr);
                push_unique(e, a);
            }
            for &c in cs {
                push_unique(e, c);
            }
        }
    }
    let gp = |x| p_by.get(&x).copied().unwrap_or(x);
    for (&nm, dl) in &ds {
        if let Some(pr) = dl.detail.as_ctor().map(|(i, _, _, _)| gp(i)).or_else(|| {
            dl.detail
                .as_rec()
                .map(|(a, _, _)| a.first().map_or(nm, |&x| gp(x)))
        }) {
            push_unique(b_by.entry(pr).or_default(), nm);
        }
    }
    for (&pr, ms) in &b_by {
        let bt = ds
            .get(&pr)
            .and_then(|dl| dl.detail.as_ind())
            .map_or(&[][..], |(_, a, _, _)| a);
        val_ind_blk(&ds, bt, ms).k(QI)?;
        for &m in bt {
            sibs.insert(m, ms.clone());
        }
    }
    let sids: V3 = ds.keys().copied().collect();
    let w = p::dl_ov_b(
        &cp.0,
        &dhash,
        cp.base_decl_count() as u64,
        d.base_decl_count() as u64,
        &cp.3,
        &sids,
        max_d,
    )?;
    Ok((Deo(ns, by_d, lv, ex, ds, ord, sibs), w))
}
fn build_topo(cp: &Bcp, ov: &Deo, lim: &Kl, w: p::DlW) -> R<(V<V3>, p::DlW)> {
    let (env, has, mut rep_of, mut bm) = (
        Kes::Delta(cp, ov),
        |id| ov.4.contains_key(&id),
        M::new(),
        M::new(),
    );
    for (&nm, sibs) in &ov.6 {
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
        ms.sort_by_key(|&m| scc_kind_rank(ov.4.get(&m).map(|d| d.kind)));
        bm.insert(nm, ms);
    }
    let deps = |rep: u32| scc_deps(&env, rep, &rep_of, &bm, |d| cp.2.contains(&d), has, true);
    let topo = topo_dfs(&ov.5, &rep_of, &bm, lim.max_decls, deps)?;
    let rep = |m| *rep_of.get(&m).unwrap_or(&m);
    let r2i: M<_, _> = topo
        .iter()
        .enumerate()
        .filter_map(|(i, ms)| ms.first().map(|&f| (rep(f), i)))
        .collect();
    let (mut src, mut dst) = (vec![], vec![]);
    for (d, ms) in topo.iter().enumerate() {
        if let Some(&fm) = ms.first() {
            for dr in deps(rep(fm))? {
                src.push(r2i.get(&dr).copied().k(QY)?);
                dst.push(d);
            }
        }
    }
    let w = p::dl_top(w, ov.5.len(), lim.max_decls, topo.len(), &src, &dst)?;
    Ok((topo, w))
}
macro_rules! pub_vd {
    ($($f:ident $(<$g:ident: $b:path>)? ($($a:ident: $t:ty),*) => ($m:expr, $o:expr, $r:expr));+ $(;)?) => {
        $(pub fn $f$(<$g: $b>)?(cp: &Bcp, d: &[u8], pol: &Dvp $(, $a: $t)*) -> R<Bdr> {
            verify_inner(cp, d, pol, $m, $o, $r)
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
    let pol = Dvp {
        target_root: None,
        expected_statement: None,
        max_wire_bytes: MAX_DELTA_WIRE_BYTES,
        limits,
    };
    verify_inner(
        cp,
        spec_delta,
        &pol,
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
    let lim = pol.limits;
    vlim(&lim)?;
    let delta = decode_binary_delta_export_with_limit(db, pol.max_wire_bytes)?;
    let (ov, ov_w) = build_overlay(cp, &delta, lim.max_decls)?;
    let env = Kes::Delta(cp, &ov);
    for (&nm, decl) in &ov.4 {
        if decl.kind == Ek::Axiom {
            let act = env.tdig_id(nm).map_err(|e| Ne::new(EF, e.message))?;
            verify_permitted_axiom_admission(env.dp(nm).as_bytes(), &act).k(EF)?;
        }
    }
    let (topo, ov_w) = build_topo(cp, &ov, &lim, ov_w)?;
    let (mut ch, mut sums, mut td) = (
        KC::new(env, lim, em, obs, Some(cp), ov.4.len()),
        V::with_capacity(ov.5.len()),
        None::<(u32, &Ed)>,
    );
    for &nm in topo.iter().flatten() {
        sums.push(ch.cdecl_ctx(ov.4.get(&nm).k(QU)?)?);
    }
    let (has_tr, tr_k, tr_hv, tr_lp, ast_ok) = if let Some(ref root) = pol.target_root {
        let rid = env.lk(root).k(QU)?;
        let rd = env.gd(rid).k(QU)?;
        td = Some((rid, rd));
        let ok = pol
            .expected_statement
            .as_ref()
            .map(|a| vast(&env, rd.type_expr, a, EST, 0))
            .transpose()?
            .is_some();
        (true, rd.kind, hv(rd), lp(rd).len(), ok)
    } else {
        (false, Ek::Axiom, false, 0, false)
    };
    let (mut roots, req_mc) = (S::new(), !matches!(req, Req::None));
    let mc_job = match req {
        Req::None => None,
        Req::Ver(b, code) => {
            cic_delta_require_binding_target_and_stmt(
                td.is_some(),
                pol.expected_statement.is_some(),
            )?;
            env.deps(td.k(EB)?.1.type_expr, &mut roots)?;
            Some((
                true,
                code.len() as u64,
                Some(b.meaning_closure_blake3),
                b.code_def.as_str(),
                b.code_layout,
                Some(code),
            ))
        }
        Req::Der(s, cdef, lay) => {
            s.visit_consts(
                CIC_MAX_DELTA_CLOSURE,
                || Ne::ke(E_KERNEL_DEPTH_EXCEEDED),
                |n, _| {
                    roots.insert(env.lk(n).k(QU)?);
                    Ok(false)
                },
            )?;
            Some((false, 0u64, None, cdef, lay, None))
        }
    };
    let (vcb, clen, emc, cmc, ov_w) = match mc_job {
        None => (false, 0, None, None, ov_w),
        Some((vcb, cl, emc, cdef, lay, ex)) => {
            let (dig, ov_w) =
                compute_mc(ov_w, env, &ov, roots.into_iter().collect(), cdef, lay, ex)?;
            (vcb, cl, emc, Some(dig), ov_w)
        }
    };
    let (sids, dhash, dpay): (V3, B3, B3) = (
        ov.4.keys().copied().collect(),
        delta.base_closure_blake3(),
        delta.delta_payload_blake3(),
    );
    let w = p::dl_admit(
        &ov_w,
        &dhash,
        &dpay,
        delta.base_decl_count() as u64,
        &cp.3,
        &sids,
        &sums,
        (
            has_tr,
            pol.expected_statement.is_some(),
            tr_k,
            tr_hv,
            tr_lp,
            ast_ok,
            req_mc,
        ),
        (vcb, clen, emc, cmc),
        (cp.4, dlim(lim), ch.st, ch.ex.base_len(), ch.ex.1.len()),
    )?;
    Ok(Bdr(
        w.base_closure_blake3(),
        w.delta_payload_blake3(),
        pol.target_root.clone(),
        w.base_decl_count(),
        w.delta_checked_decls(),
        w.delta_checked_theorems(),
        w.delta_checked_defs(),
        ax_mask(w.permitted_axiom_mask()),
        td.map(|(rid, _)| target_axs(env, cp, &ov, rid))
            .transpose()?,
        w.meaning_closure_blake3(),
        w.steps_used(),
        w.delta_expr_nodes(),
        w.total_expr_nodes(),
        delta.wire_bytes_len(),
    ))
}
