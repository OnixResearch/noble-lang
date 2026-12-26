use super::*;
use noble_pcc_elf_core::tcb_parsers::v3_delta_ev_core::delta_ops as de;
pub use noble_pcc_elf_core::tcb_parsers::v3_delta_ev_core::VerifiedDeltaReportWitness;
const EB: &str = E_DELTA_CODE_BINDING_MISMATCH;
const EF: &str = E_DELTA_FORBIDDEN_AXIOM;
const EST: &str = E_NOSTD_OPTB_STMT_MISMATCH;
pub type DeltaCodeBinding = de::Dcb<String>;
type Ast = OptionBNoStdExprAst;
type Bl = ByteListLayout;
type Bi = BinderInfo;
type Exp = BinaryDeltaExport;
type OE = OptionBNoStdError;
fn check_ax(env: &Kes<'_>, id: u32) -> R {
    let a = env.tdig_id(id).map_err(|e| Ne::new(EF, e.message))?;
    verify_permitted_axiom_admission(env.dp(id).as_bytes(), &a).k(EF)?;
    Ok(())
}
struct RunH<'a, 'b, Ob: Uo> {
    env: Kes<'a>,
    ov: &'a Deo,
    kc: KC<'a, &'b mut Ob>,
    pol: &'a Dvp,
    der: O<&'a Ast>,
}
impl<Ob: Uo> de::RunH<Rr, V3, Ne> for RunH<'_, '_, Ob> {
    im! {
        h;
        dr_strip_mdata(e: u64) -> u64 => smdata(&h.env, e);
        dr_expr_deps(e: u64, pd: &mut V3) -> R => {
            let mut deps = S::new();
            h.env.deps(e, &mut deps)?;
            pd.extend(deps);
            Ok(())
        };
        dr_ax_bit(id: u32) -> O<u8> => ax_bit(&h.env.dp(id));
        dr_verify_axiom(id: u32) -> R => check_ax(&h.env, id);
        dr_lk(name: &str) -> O<u32> => h.env.lk(name);
        dr_target_meta(rid: u32) -> R<(Ek, B, U, B)> => {
            let rd = h.env.gd(rid).k(QU)?;
            let ok = h.pol.expected_statement.as_ref().map(|a| vast(&h.env, rd.type_expr, a, EST, 0)).transpose()?.is_some();
            Ok((rd.kind, hv(rd), lp(rd).len(), ok))
        };
        dr_mc_roots(tgt: O<u32>) -> R<V3> => {
            let mut roots = S::new();
            if let Some(s) = h.der {
                s.visit_consts(CIC_MAX_DELTA_CLOSURE, || Ne::ke(E_KERNEL_DEPTH_EXCEEDED), |n, _| {
                    roots.insert(h.env.lk(n).k(QU)?);
                    Ok(false)
                })?;
            } else {
                h.env.deps(h.env.gd(tgt.k(EB)?).k(EB)?.type_expr, &mut roots)?;
            }
            Ok(roots.into_iter().collect())
        };
        dr_validate_code_list(cid: u32, lay: Bl, exact: O<&[u8]>) -> R => {
            let cd = h.ov.4.get(&cid).k(EB)?;
            let auth = |nm: u32, _: &str| {
                (!h.ov.4.contains_key(&nm) && h.env.gd(nm).is_some())
                    .then_some(())
                    .ok_or_else(|| OE::new(EB, ""))
            };
            let ev = BE(&h.env, true, &auth);
            ev.vlist(&(cd.type_expr, None), lay, false).k(EB)?;
            if let Some(exp) = exact { de::chk_bytes(&ev.decode(cd.value_expr.k(EB)?, lay).k(EB)?, exp)?; }
            Ok(())
        };
        dr_mc_hash(cid: u32, ord: &mut V3) -> R<B3> => {
            let cd = h.ov.4.get(&cid).k(EB)?;
            let (mut lm, mut em, mut n) = (M::new(), M::new(), None);
            let mut dh = DH::new(&h.env, H::raw(&[]), &mut lm, &mut em);
            dh.1.cs(DELTA_MEANING_CLOSURE_DOMAIN).u(b"code:");
            h.env.hn(cid, &mut dh.1);
            dh.expr(cd.type_expr, &mut n).k(QU)?;
            ord.sort_by(|&a, &b| h.env.cn(a, b));
            dh.1.u64(ord.len() as u64);
            for &d in ord.iter() {
                let dd = h.ov.4.get(&d).k(QU)?;
                dh.1.u(b"decl:");
                h.env.hn(dd.name, &mut dh.1);
                dh.1.cs(dd.kind.as_str());
                dh.names(lp(dd));
                dh.expr(dd.type_expr, &mut n).k(QU)?;
                dh.opt_expr(de::mc_has_val(dd.kind).then_some(dd.value_expr).flatten(), &mut n).k(QU)?;
                dh.detail(&dd.detail, Dhm::MeaningClosure, &mut n).k(QU)?;
            }
            Ok(dh.finish())
        };
        dr_steps_nodes() -> (u64, U) => (h.kc.st, h.kc.ex.1.len());
    }
    im! {
        _h;
        dr_rr_parts(r: &Rr) -> (u32, u64) => (r.ctor, r.rhs);
        dr_err(c: &'static str) -> Ne => Ne::ke(c);
    }
    im!(mut h; dr_check_decl(id: u32) -> R<Vs> => h.kc.cdecl_ctx(h.ov.4.get(&id).k(QU)?));
}
struct OvH<'a>(&'a Bcp, &'a Exp);
impl de::OvH<String, DeltaRecRule, Rr, M<u32, Ed>, Ne> for OvH<'_> {
    im! {
        h;
        ov_display_name(idx: u32) -> String => h.1.display_name(idx);
        ov_base_lk_disp(disp: &String) -> O<u32> => h.0.lk_disp(disp);
    }
    im! {
        _h;
        ov_map_rr(r: &DeltaRecRule) -> (u32, u64, u32) => (r.ctor, r.nfields, r.rhs);
        ov_mk_rr(ctor: u32, nfields: u64, rhs: u64) -> Rr => RecRule { ctor, nfields, rhs };
        ov_val_ind_blk(ds: &M<u32, Ed>, bt: &[u32], ms: &[u32]) -> R => val_ind_blk(ds, bt, ms).k(QI);
        ov_err(c: &'static str) -> Ne => Ne::ke(c);
    }
}
impl de::ExB<String, Ex, V<u64>> for OvH<'_> {
    im! {
        _h;
        ex_atom(k: u8, n: u32, a: u64, b: u64) -> Ex => match k {
            0 => Ex::BVar(a),
            1 => Ex::Sort(a),
            2 => Ex::App { fn_expr: a, arg_expr: b },
            _ => Ex::Proj { type_name: n, idx: a, struct_expr: b },
        };
        ex_const_lit(name: u32, us: O<V<u64>>, is_s: B, s: O<String>) -> Ex => match (us, s) {
            (Some(us), _) => Ex::Const { name, us },
            (_, Some(s)) => Ex::Lit(if is_s { Elit::StrVal(s) } else { Elit::NatVal(s) }),
            _ => Ex::BVar(0),
        };
        ex_binder(k: u8, n: u32, bi: Bi, ty: u64, val: u64, body: u64, nondep: B) -> Ex => match k {
            0 => Ex::Lam { binder_name: n, binder_info: bi, ty, body },
            1 => Ex::ForallE { binder_name: n, binder_info: bi, ty, body },
            _ => Ex::LetE { decl_name: n, ty, val, body, nondep },
        };
    }
}
struct TopoH<'a>(Kes<'a>, &'a Bcp, &'a Deo);
impl de::TopoH<M<u32, V3>, M<u32, u32>, V3, V<V3>, Ne> for TopoH<'_> {
    im! {
        h;
        tp_run_topo_dfs(rep_of: &M<u32, u32>, bm: &M<u32, V3>, max_d: U) -> R<V<V3>> => {
            topo_dfs(&h.2 .5, rep_of, bm, max_d, |rep| {
                de::TopoH::tp_scc_deps(h, rep, rep_of, bm)
            })
        };
        tp_scc_deps(rep: u32, rep_of: &M<u32, u32>, bm: &M<u32, V3>) -> R<V3> => {
            scc_deps(&h.0, rep, rep_of, bm, |d| h.1 .2.contains(&d), |id| h.2 .4.contains_key(&id), true)
        };
    }
    im!(_h; tp_err(c: &'static str) -> Ne => Ne::ke(c));
}
macro_rules! pub_vd {
    ($($f:ident $(<$g:ident: $b:path>)? ($($a:ident: $t:ty),*) => ($m:expr, $o:expr, $r:expr, $s:expr));+ $(;)?) => {
        $(pub fn $f$(<$g: $b>)?(cp: &Bcp, d: &[u8], pol: &Dvp $(, $a: $t)*) -> R<Bdr> {
            verify_inner(cp, d, pol, $m, $o, $r, $s)
        })+
    };
}
pub_vd!(
    verify_binary_delta_export() => (Em::Standard, &mut NoOp, de::McReq::None, None);
    verify_binary_delta_export_with_mode(m: Em) => (m, &mut NoOp, de::McReq::None, None);
    verify_binary_delta_export_with_observer<O: Uo>(m: Em, o: &mut O) => (m, o, de::McReq::None, None);
    verify_binary_delta_export_with_code_binding(m: Em, b: &DeltaCodeBinding, c: &[u8]) => (m, &mut NoOp, de::McReq::Verify(b, c), None);
    verify_delta_against_base_checkpoint() => (Em::Standard, &mut NoOp, de::McReq::None, None);
);
pub fn derive_delta_meaning_closure_blake3(
    cp: &Bcp,
    d: &[u8],
    s: &Ast,
    c: &str,
    l: Bl,
    lim: Kl,
) -> R<B3> {
    let mut pol = Dvp::default_nostd();
    pol.limits = lim;
    verify_inner(
        cp,
        d,
        &pol,
        Em::Standard,
        &mut NoOp,
        de::McReq::Derive(c, l),
        Some(s),
    )?
    .meaning_closure_blake3()
    .k(EB)
}
fn verify_inner<Ob: Uo>(
    cp: &Bcp,
    db: &[u8],
    pol: &Dvp,
    em: Em,
    obs: &mut Ob,
    req: de::McReq<'_, String>,
    der: O<&Ast>,
) -> R<Bdr> {
    let lim = pol.limits;
    vlim(&lim)?;
    let d = decode_binary_delta_export_with_limit(db, pol.max_wire_bytes)?;
    let (dh, dp) = (d.base_closure_blake3(), d.delta_payload_blake3());
    let mut osc = de::OvSc::<M<_, _>, M<_, _>>::default();
    let (ns, bd, lv, ex, ds, ord, sb, ow) = de::build_overlay(
        &Ops,
        &OvH(cp, &d),
        &cp.0,
        &dh,
        cp.base_decl_count(),
        d.base_decl_count() as U,
        &cp.1,
        &cp.2,
        &cp.3,
        d.strings(),
        d.names().len(),
        d.levels(),
        d.exprs(),
        d.decls(),
        lim.max_decls,
        &mut osc,
    )?;
    let ov = Deo(ns, bd, lv, ex, ds, ord, sb);
    let env = Kes::Delta(cp, &ov);
    let sk: V3 = ov.6.keys().copied().collect();
    let mut tsc = de::TpSc::<M<_, _>, M<_, _>, M<_, _>, V<_>>::default();
    let (topo, ow) = de::build_topo(
        &Ops,
        &TopoH(env, cp, &ov),
        &ov.4,
        &sk,
        &ov.6,
        ov.5.len(),
        lim.max_decls,
        ow,
        &mut tsc,
    )?;
    let (mut sums, mut sm, mut sa) = (
        V::with_capacity(ov.5.len()),
        de::DfsSc::default(),
        de::DfsSc::default(),
    );
    let kc = KC::new(env, lim, em, obs, Some(cp), ov.4.len());
    let bn = kc.ex.base_len();
    let mut rh = RunH {
        env,
        ov: &ov,
        kc,
        pol,
        der,
    };
    let (rw, tm) = de::run_checked(
        &Ops,
        &mut rh,
        &ov.4,
        &cp.5,
        ow,
        &dh,
        &dp,
        d.base_decl_count() as u64,
        &cp.3,
        &ov.5,
        &topo,
        pol.target_root.as_deref(),
        pol.expected_statement.is_some(),
        req,
        cp.4,
        dlim(lim),
        bn,
        d.wire_bytes_len(),
        &mut sums,
        &mut sm,
        &mut sa,
    )?;
    let (bc, dp, bdc, dd, dt, ddf, ax, mc, st, dn, tn, wb) = rw.into_parts();
    Ok(Bdr(
        bc,
        dp,
        pol.target_root.clone(),
        bdc,
        dd,
        dt,
        ddf,
        ax_mask(ax),
        tm.map(ax_mask),
        mc,
        st,
        dn,
        tn,
        wb,
    ))
}
