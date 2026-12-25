//! Binary Merkle-delta (`NLD1`) overlay, SCC, topo, binding & incremental `#![no_std]` kernel replay.
use super::*;
use crate::{
    binary_delta_export::*,
    pqc_lms::encode_hex,
    recipe::{ensure, hash_slices, hash_u64, pub_err_codes},
};
use alloc::{format, string::String, vec, vec::Vec};
use noble_pcc_elf_core::tcb_parsers::{
    export_dag_parse_core::check_export_dag_decl_kind_and_binding,
    lean_kernel_policy_core::{
        verify_cic_delta_binding_policy, verify_cic_overlay_axiom_policy, CIC_PERMITTED_AXIOM_MASK,
    },
};
const _: () = assert!(CIC_PERMITTED_AXIOM_MASK == 0x07);
pub_err_codes!(
    E_DELTA_CODE_BINDING_MISMATCH,
    E_DELTA_CODE_NOT_REFERENCED,
    E_DELTA_MEANING_CLOSURE_MISMATCH
);
pub const DELTA_MEANING_CLOSURE_DOMAIN: &str = "noble-npkg-v3-meaning-closure/v1";
const MAX_CL: usize = 1 << 20;
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeltaCodeBinding {
    pub code_def: String,
    pub code_layout: ByteListLayout,
    pub meaning_closure_blake3: B3,
}
fn d_id(x: u32) -> u64 {
    D_IBIT | u64::from(x)
}
fn mismatch(msg: impl Into<String>) -> Ne {
    kerr(E_DELTA_CODE_BINDING_MISMATCH, msg)
}
fn uerr(msg: impl Into<String>) -> Ne {
    kerr(E_UNK, msg)
}
fn map_lvl_err(err: KLE, ctx: &str) -> Ne {
    kerr(
        match err {
            KLE::DeltaBaseHashMismatch | KLE::DeltaBaseCountMismatch => {
                E_DELTA_BASE_CLOSURE_MISMATCH
            }
            KLE::DeltaShadowsBaseDecl => E_DELTA_SHADOWS_BASE_DECL,
            KLE::DeltaDuplicateDecl => E_DELTA_DUPLICATE_DECL,
            _ => E_DLIM,
        },
        format!("{ctx}:{err:?}"),
    )
}
fn compute_mc(
    env: Kes<'_>,
    ov: &Deo,
    roots: Vec<u32>,
    cdef: &str,
    lay: ByteListLayout,
    exact: Option<&[u8]>,
) -> KRes<B3> {
    let cid = env
        .lk(cdef)
        .ok_or_else(|| mismatch(format!("`{cdef}` absent")))?;
    let cd = ov
        .ds
        .get(&cid)
        .ok_or_else(|| mismatch(format!("`{cdef}` not delta")))?;
    ensure!(
        cd.kind == DK::Def && cd.level_params.is_empty() && cd.value_expr.is_some(),
        mismatch("non-mono def")
    );
    let auth = |nm: u32, r: &str| {
        (!ov.ds.contains_key(&nm) && env.gd(nm).is_some())
            .then_some(())
            .ok_or_else(|| {
                OptionBNoStdError::new(E_DELTA_CODE_BINDING_MISMATCH, format!("non-base in {r}"))
            })
    };
    let ev = BE {
        env: &env,
        strict: true,
        chk: &auth,
    };
    ev.vlist(&(cd.type_expr, None), lay, false)
        .map_err(|e| mismatch(e.message))?;
    if let Some(exp) = exact {
        let dec = ev
            .decode(cd.value_expr.ok_or_else(|| mismatch("no val"))?, lay)
            .map_err(|e| mismatch(e.message))?;
        ensure!(
            dec.as_slice() == exp,
            mismatch(format!("{}B != {}B", dec.len(), exp.len()))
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
        if matches!(decl.kind, DK::Def | DK::Opaque) {
            pe.extend(decl.value_expr);
        }
        push_dd(&decl.detail, &mut pd, &mut pe);
    }
    req_k!(cref, E_DELTA_CODE_NOT_REFERENCED, format!("`{cdef}` unref"));
    let (mut lm, mut em, mh) = (M::new(), M::new(), |e: OptionBNoStdError| uerr(e.message));
    let mut dh = DH::new(&env, blake3::Hasher::new(), &mut lm, &mut em);
    hash_slices(
        &mut dh.h,
        &[DELTA_MEANING_CLOSURE_DOMAIN.as_bytes(), &[0], b"code:"],
    );
    env.hn(cid, &mut dh.h);
    dh.expr(cd.type_expr, &mut None).map_err(mh)?;
    let mut ord: Vec<u32> = cl.into_iter().collect();
    ord.sort_by(|&a, &b| env.cn(a, b));
    hash_u64(&mut dh.h, ord.len() as u64);
    for d in ord {
        let dd = ov.ds.get(&d).ok_or_else(|| uerr("cl"))?;
        dh.h.update(b"decl:");
        env.hn(dd.name, &mut dh.h);
        hash_slices(&mut dh.h, &[dd.kind.as_str().as_bytes(), &[0]]);
        dh.names(&dd.level_params);
        dh.expr(dd.type_expr, &mut None).map_err(mh)?;
        dh.opt_expr(
            matches!(dd.kind, DK::Def | DK::Opaque)
                .then_some(dd.value_expr)
                .flatten(),
            &mut None,
        )
        .map_err(mh)?;
        dh.detail(&dd.detail, Dhm::MeaningClosure, &mut None)
            .map_err(mh)?;
    }
    Ok(dh.finish())
}
fn target_axs(env: Kes<'_>, cp: &Bcp, ov: &Deo, root: u32) -> KRes<Vec<String>> {
    let (mut mask, mut sd, mut se, mut ds, mut es) = (0u8, S::new(), S::new(), vec![root], vec![]);
    while let Some(d) = ds.pop() {
        if !sd.insert(d) {
            continue;
        }
        req_k!(sd.len() <= MAX_CL, E_DEPTH, "ax lim");
        let Some(decl) = ov.ds.get(&d) else {
            mask |= cp.bam.get(&d).copied().unwrap_or(0);
            continue;
        };
        if decl.kind == DK::Axiom {
            let nm = env.dp(d);
            mask |= ax_bit(&nm).ok_or_else(|| uerr(format!("ax `{nm}`")))?;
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
fn build_overlay(cp: &Bcp, delta: &BinaryDeltaExport, max_decls: usize) -> KRes<Deo> {
    use BinderInfo as Bi;
    use DeltaDeclDetail as Dd;
    use DeltaExpr as De;
    const BIS: [Bi; 4] = [
        Bi::Default,
        Bi::Implicit,
        Bi::StrictImplicit,
        Bi::InstImplicit,
    ];
    req_k!(
        delta.base_closure_blake3() == cp.closure_blake3
            && (delta.base_decl_count() as usize) == cp.base_decl_count(),
        E_DELTA_BASE_CLOSURE_MISMATCH,
        "base mismatch"
    );
    let strings = delta.strings();
    let (mut nm, mut ns, mut by_d) = (vec![0], vec![], M::new());
    for idx in 1..=delta.names().len() {
        let disp = delta.display_name(idx as u32);
        let mapped = if let Some(id) = cp.lk_disp(&disp).or_else(|| by_d.get(&disp).copied()) {
            id
        } else {
            let local = u32::try_from(ns.len()).km(E_ALLOC, "nid")?;
            req_k!((local & D_NBIT) == 0, E_ALLOC, "nbit");
            let id = D_NBIT | local;
            ns.push(disp.clone());
            by_d.insert(disp, id);
            id
        };
        nm.push(mapped);
    }
    let mn = |x: u32| nm[x as usize];
    let mns = |xs: &[u32]| -> Vec<u32> { xs.iter().map(|&i| nm[i as usize]).collect() };
    let mut lv = vec![EL::Zero];
    lv.extend(delta.levels().iter().map(|&dl| match dl {
        DeltaLevel::Succ(a) => EL::Succ(d_id(a)),
        DeltaLevel::Max(a, b) => EL::Max(d_id(a), d_id(b)),
        DeltaLevel::IMax(a, b) => EL::IMax(d_id(a), d_id(b)),
        DeltaLevel::Param(p) => EL::Param(mn(p)),
    }));
    let bi = |i: u8| BIS[usize::from(i.min(3))];
    let ex: Vec<EE> = delta
        .exprs()
        .iter()
        .map(|de| match *de {
            De::BVar(v) => EE::BVar(v),
            De::Sort(l) => EE::Sort(d_id(l)),
            De::Const { name, ref us } => EE::Const {
                name: mn(name),
                us: us.iter().map(|&u| d_id(u)).collect(),
            },
            De::App {
                fn_expr: f,
                arg_expr: a,
            } => EE::App {
                fn_expr: d_id(f),
                arg_expr: d_id(a),
            },
            De::Lam {
                binder_name: b,
                binder_info: i,
                ty,
                body,
            } => EE::Lam {
                binder_name: mn(b),
                binder_info: bi(i),
                ty: d_id(ty),
                body: d_id(body),
            },
            De::ForallE {
                binder_name: b,
                binder_info: i,
                ty,
                body,
            } => EE::ForallE {
                binder_name: mn(b),
                binder_info: bi(i),
                ty: d_id(ty),
                body: d_id(body),
            },
            De::LetE {
                decl_name: n,
                ty,
                val,
                body,
                nondep,
            } => EE::LetE {
                decl_name: mn(n),
                ty: d_id(ty),
                val: d_id(val),
                body: d_id(body),
                nondep,
            },
            De::NatLit(si) => EE::Lit(ELit::NatVal(strings[si as usize].clone())),
            De::StrLit(si) => EE::Lit(ELit::StrVal(strings[si as usize].clone())),
            De::Proj {
                type_name: t,
                idx,
                struct_expr: s,
            } => EE::Proj {
                type_name: mn(t),
                idx,
                struct_expr: d_id(s),
            },
        })
        .collect();
    let (mut ds, mut ord, rej) = (
        M::new(),
        Vec::with_capacity(delta.decls().len()),
        |ids: &[u32], code: &'static str| -> KRes<()> {
            req_k!(
                ids.iter().all(|id| !cp.vids.contains(id)),
                code,
                "refs base"
            );
            Ok(())
        },
    );
    for dd in delta.decls() {
        let (disp, name) = (delta.display_name(dd.name), mn(dd.name));
        let exp_len = check_delta_decl_no_shadowing_and_budget(
            cp.base_decl_names.contains(&disp),
            cp.vids.contains(&name),
            ds.contains_key(&name),
            ord.len(),
            max_decls,
        )
        .map_err(|err| map_lvl_err(err, &disp))?;
        req_k!(
            dd.kind != DK::Axiom || classify_permitted_axiom_name(disp.as_bytes()).is_some(),
            E_DELTA_FORBIDDEN_AXIOM,
            format!("ax `{disp}`")
        );
        let det = match dd.detail {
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
                    .km(E_DELTA_UNPINNED_NESTED_INDUCTIVE, "nested")?;
                let (all, ctors) = (mns(all), mns(ctors));
                rej(&all, E_IND)?;
                rej(&ctors, E_IND)?;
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
                rej(&[induct], E_CTOR)?;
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
                rej(&all, E_REC)?;
                DD::Rec {
                    all,
                    num_params,
                    num_indices,
                    num_motives,
                    num_minors,
                    rules: rules
                        .iter()
                        .map(|&DeltaRecRule { ctor, nfields, rhs }| ERr {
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
            ds.insert(
                name,
                Ed {
                    name,
                    kind: dd.kind,
                    level_params: mns(&dd.level_params),
                    type_expr: d_id(dd.type_expr),
                    value_expr: dd.value_expr.map(d_id),
                    detail: det,
                }
            )
            .is_none(),
            E_DELTA_DUPLICATE_DECL,
            format!("dup `{disp}`")
        );
        ord.push(name);
        req_k!(ord.len() == exp_len, E_DLIM, "budget");
    }
    let (mut p_by, mut b_by, mut sibs) = (M::new(), M::new(), M::new());
    for (&nm, d) in &ds {
        if let Some((_, all, ctors, _)) = d.detail.as_ind() {
            let p = all.first().copied().unwrap_or(nm);
            let e = b_by.entry(p).or_default();
            for &a in all.iter().chain([&nm]) {
                p_by.insert(a, p);
                push_unique(e, a);
            }
            for &c in ctors {
                push_unique(e, c);
            }
        }
    }
    for (&nm, d) in &ds {
        let p = d
            .detail
            .as_ctor()
            .map(|(i, _, _, _)| p_by.get(&i).copied().unwrap_or(i))
            .or_else(|| {
                d.detail.as_rec().map(|(a, _, _)| {
                    a.first()
                        .and_then(|x| p_by.get(x).copied().or(Some(*x)))
                        .unwrap_or(nm)
                })
            });
        if let Some(p) = p {
            push_unique(b_by.entry(p).or_default(), nm);
        }
    }
    for (&p, ms) in &b_by {
        let bt = ds
            .get(&p)
            .and_then(|d| d.detail.as_ind())
            .map_or(&[][..], |(_, a, _, _)| a);
        val_ind_blk(&ds, bt, ms).map_err(|m| kerr(E_IND, format!("delta {m}")))?;
        for &m in bt {
            sibs.insert(m, ms.clone());
        }
    }
    let (sids, dhash): (Vec<u32>, B3) = (ds.keys().copied().collect(), delta.base_closure_blake3());
    validate_delta_non_shadowing(
        &cp.closure_blake3,
        &dhash,
        cp.base_decl_count() as u64,
        u64::from(delta.base_decl_count()),
        &cp.sids,
        &sids,
    )
    .map_err(|err| map_lvl_err(err, "shadow"))?;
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
fn build_topo(cp: &Bcp, ov: &Deo, lim: &Kl) -> KRes<Vec<Vec<u32>>> {
    req_k!(ov.ord.len() <= lim.max_decls, E_DLIM, "decls");
    let (env, mut rep_of, mut bm) = (Kes::Delta(cp, ov), M::new(), M::new());
    for (&nm, sibs) in &ov.sibs {
        if rep_of.contains_key(&nm) {
            continue;
        }
        let mut ms: Vec<u32> = sibs
            .iter()
            .copied()
            .filter(|&s| ov.ds.contains_key(&s) && !rep_of.contains_key(&s))
            .collect();
        for &m in &ms {
            rep_of.insert(m, nm);
        }
        ms.sort_by_key(|&m| scc_kind_rank(ov.ds.get(&m).map(|d| d.kind)));
        bm.insert(nm, ms);
    }
    for &nm in &ov.ord {
        if !rep_of.contains_key(&nm) && ov.ds.contains_key(&nm) {
            rep_of.insert(nm, nm);
            bm.insert(nm, vec![nm]);
        }
    }
    let deps = |rep: u32| {
        scc_deps(
            &env,
            rep,
            &rep_of,
            &bm,
            |d| cp.vids.contains(&d),
            |d| ov.ds.contains_key(&d),
            true,
        )
    };
    let topo = topo_dfs(&ov.ord, &rep_of, &bm, lim.max_decls, deps, |id| env.dp(id))?;
    let (rep, mut r2i, mut ranks, mut src, mut dst) = (
        |m| *rep_of.get(&m).unwrap_or(&m),
        M::new(),
        Vec::with_capacity(topo.len()),
        vec![],
        vec![],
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
                src.push(r2i.get(&dr).copied().km(E_CYC, "rank")?);
                dst.push(d);
            }
        }
    }
    validate_delta_dag_acyclic_with_ranks(topo.len(), &src, &dst, &ranks).km(E_CYC, "dag")?;
    Ok(topo)
}
macro_rules! pub_vd {
    ($($f:ident $(<$g:ident: $b:path>)? ($($a:ident: $t:ty),*) => ($m:expr, $o:expr, $r:expr));+ $(;)?) => {
        $(pub fn $f$(<$g: $b>)?(cp: &Bcp, d: &[u8], p: &Dvp $(, $a: $t)*) -> KRes<Bdr> {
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
) -> KRes<B3> {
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
    .ok_or_else(|| mismatch("no digest"))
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
) -> KRes<Bdr> {
    let lim = pol.limits;
    vlim(&lim)?;
    let delta = decode_binary_delta_export_with_limit(db, pol.max_wire_bytes)
        .map_err(|e| kerr(e.code, e.message))?;
    let ov = build_overlay(cp, &delta, lim.max_decls)?;
    let env = Kes::Delta(cp, &ov);
    for (&nm, decl) in &ov.ds {
        if decl.kind == DK::Axiom {
            let (ax, act) = (
                env.dp(nm),
                env.tdig_id(nm)
                    .map_err(|e| kerr(E_DELTA_FORBIDDEN_AXIOM, e.message))?,
            );
            verify_permitted_axiom_admission(ax.as_bytes(), &act)
                .km(E_DELTA_FORBIDDEN_AXIOM, "ax")?;
        }
    }
    let topo = build_topo(cp, &ov, &lim)?;
    let (mut ch, mut sums, mut td) = (
        KC::new(env, lim, em, obs, Some(cp), ov.ds.len()),
        Vec::with_capacity(ov.ord.len()),
        None::<(u32, &Ed)>,
    );
    for &nm in topo.iter().flatten() {
        sums.push(ch.cdecl_ctx(ov.ds.get(&nm).ok_or_else(|| uerr("missing"))?, "delta")?);
    }
    let tp = if let Some(ref root) = pol.target_root {
        let rid = env
            .lk(root)
            .ok_or_else(|| uerr(format!("`{root}` absent")))?;
        let rd = env
            .gd(rid)
            .ok_or_else(|| uerr(format!("`{root}` unverified")))?;
        req_k!(
            rd.kind == DK::Thm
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
            "not mono thm"
        );
        td = Some((rid, rd));
        if let Some(ref ast) = pol.expected_statement {
            vast(&env, rd.type_expr, ast, E_NOSTD_OPTB_STMT_MISMATCH, 0)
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
            pol.expected_statement.is_none(),
            E_NOSTD_OPTB_STMT_MISMATCH,
            "need root"
        );
        TargetRootPolicy::NoTargetNoStmt
    };
    let (sids, dhash): (Vec<u32>, B3) =
        (ov.ds.keys().copied().collect(), delta.base_closure_blake3());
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
    .map_err(|err| mdrv_err(err, &lim, E_DELTA_FORBIDDEN_AXIOM, true))?;
    if td.is_some() {
        let _ov_w = verify_cic_overlay_axiom_policy(
            true,
            false,
            false,
            u32::from(permitted_axiom_mask),
            dhash != [0u8; 32],
            delta.delta_payload_blake3() != [0u8; 32],
            false,
        )
        .map_err(|e| kerr(E_DELTA_FORBIDDEN_AXIOM, format!("cic_ov:{e:?}")))?;
    }
    let meaning_closure_blake3 = match req {
        Req::None => None,
        Req::Ver(
            DeltaCodeBinding {
                code_def,
                code_layout,
                meaning_closure_blake3: exp,
            },
            code,
        ) => {
            let (Some((_, rd)), Some(_)) = (td, pol.expected_statement.as_ref()) else {
                return Err(mismatch("need root+stmt"));
            };
            let mut roots = S::new();
            env.deps(rd.type_expr, &mut roots)?;
            let dig = compute_mc(
                env,
                &ov,
                roots.into_iter().collect(),
                code_def,
                *code_layout,
                Some(code),
            )?;
            let _db_w = verify_cic_delta_binding_policy(
                code.len() as u64,
                !code.is_empty(),
                *exp != [0u8; 32],
                true,
                dig == *exp,
                true,
            )
            .map_err(|e| {
                kerr(
                    E_DELTA_MEANING_CLOSURE_MISMATCH,
                    format!("{} != {} ({e:?})", encode_hex(&dig), encode_hex(exp)),
                )
            })?;
            Some(dig)
        }
        Req::Der(s, cdef, lay) => {
            let mut roots = S::new();
            s.visit_consts(
                MAX_CL,
                || kerr(E_DEPTH, "stmt"),
                |n, _| {
                    roots.insert(env.lk(n).ok_or_else(|| uerr(format!("`{n}` absent")))?);
                    Ok(false)
                },
            )?;
            Some(compute_mc(
                env,
                &ov,
                roots.into_iter().collect(),
                cdef,
                lay,
                None,
            )?)
        }
    };
    let target_axioms_used = match td {
        Some((rid, _)) => Some(target_axs(env, cp, &ov, rid)?),
        None => None,
    };
    Ok(Bdr {
        base_closure_blake3: dhash,
        delta_payload_blake3: delta.delta_payload_blake3(),
        target_root: pol.target_root.clone(),
        base_decl_count: base_decl_count as usize,
        delta_checked_decls,
        delta_checked_theorems,
        delta_checked_defs,
        axioms_used: ax_mask(permitted_axiom_mask),
        target_axioms_used,
        meaning_closure_blake3,
        steps_used,
        delta_expr_nodes_allocated: delta_expr_nodes,
        total_expr_nodes_in_env: total_expr_nodes,
        delta_wire_bytes: delta.wire_bytes_len(),
    })
}
