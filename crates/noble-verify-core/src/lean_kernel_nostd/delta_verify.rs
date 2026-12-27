use super::*;
use noble_pcc_elf_core::tcb_parsers::optb_dag_env_core::dag_ast_step;
use noble_pcc_elf_core::tcb_parsers::v3_delta_ev_core::delta_ops as de;
pub use noble_pcc_elf_core::tcb_parsers::v3_delta_ev_core::VerifiedDeltaReportWitness;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg_attr(verus_keep_ghost, verus_verify)]
const EB: &'static str = E_DELTA_CODE_BINDING_MISMATCH;
#[cfg_attr(verus_keep_ghost, verus_verify)]
const EF: &'static str = E_DELTA_FORBIDDEN_AXIOM;
#[cfg_attr(verus_keep_ghost, verus_verify)]
const EST: &'static str = E_NOSTD_OPTB_STMT_MISMATCH;
pub type DeltaCodeBinding = de::Dcb<String>;
type Ast = OptionBNoStdExprAst;
type Bl = ByteListLayout;
type Bi = BinderInfo;
type Exp = BinaryDeltaExport;
type Oce = OptionBDagCoreError;
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn mc_val_expr(kind: Ek, val: O<u64>) -> O<u64> {
    if de::mc_has_val(kind) {
        val
    } else {
        None
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn finish_delta_report(
    rw: &VerifiedDeltaReportWitness,
    target_root: O<String>,
    axioms: V<String>,
    target_axioms: O<V<String>>,
) -> Bdr {
    let (bc, dp, bdc, dd, dt, ddf, _ax, mc, st, dn, tn, wb) = rw.into_parts();
    Bdr(
        bc,
        dp,
        target_root,
        bdc,
        dd,
        dt,
        ddf,
        axioms,
        target_axioms,
        mc,
        st,
        dn,
        tn,
        wb,
    )
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn require_mc_blake3(report: &Bdr) -> R<B3> {
    match report.meaning_closure_blake3() {
        Some(dig) => Ok(dig),
        None => Err(Ne::ke(EB)),
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn rr_parts(r: &Rr) -> (u32, u64) {
    (r.ctor, r.rhs)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn map_delta_rr(r: &DeltaRecRule) -> (u32, u64, u32) {
    (r.ctor, r.nfields, r.rhs)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn mk_export_rr(ctor: u32, nfields: u64, rhs: u64) -> Rr {
    RecRule { ctor, nfields, rhs }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn check_ax(env: &Kes<'_>, id: u32) -> R {
    let a = match env.tdig_id(id) {
        Ok(dig) => dig,
        Err(e) => return Err(Ne::new(EF, e.message)),
    };
    let name = env.dp(id);
    match verify_permitted_axiom_admission(name.as_str().as_bytes(), &a) {
        Ok(_) => Ok(()),
        Err(_) => Err(Ne::ke(EF)),
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn insert_mc_root(env: &Kes<'_>, name: &str, roots: &mut S3) -> R {
    match env.lk(name) {
        Some(id) => {
            roots.insert(id);
            Ok(())
        }
        None => Err(Ne::ke(QU)),
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn collect_ast_mc_roots(env: &Kes<'_>, root: &Ast, roots: &mut S3) -> R {
    let mut stack: V<&Ast> = V::new();
    stack.push(root);
    let mut visited: U = 0;
    let mut fuel: U = CIC_MAX_DELTA_CLOSURE.saturating_add(1);
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases fuel))]
    while fuel > 0 {
        let node = match stack.pop() {
            Some(n) => n,
            None => return Ok(()),
        };
        fuel = fuel - 1;
        match dag_ast_step(visited, CIC_MAX_DELTA_CLOSURE) {
            Ok(nx) => visited = nx,
            Err(_) => return Err(Ne::ke(E_KERNEL_DEPTH_EXCEEDED)),
        }
        match node {
            Ast::App(a, b) => {
                stack.push(a);
                stack.push(b);
            }
            Ast::Lam { ty, body } => {
                stack.push(ty);
                stack.push(body);
            }
            Ast::ForallE { ty, body } => {
                stack.push(ty);
                stack.push(body);
            }
            Ast::LetE { ty, val, body } => {
                stack.push(ty);
                stack.push(val);
                stack.push(body);
            }
            Ast::Const(s) => {
                insert_mc_root(env, s.as_str(), roots)?;
            }
            Ast::ConstLevels(s, _) => {
                insert_mc_root(env, s.as_str(), roots)?;
            }
            Ast::Proj {
                type_name,
                idx: _,
                struct_expr,
            } => {
                insert_mc_root(env, type_name.as_str(), roots)?;
                stack.push(struct_expr);
            }
            Ast::BVar(_) | Ast::Sort(_) | Ast::NatVal(_) | Ast::StrVal(_) => {}
        }
    }
    Err(Ne::ke(E_KERNEL_DEPTH_EXCEEDED))
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct DeltaCodeAuth<'a>(&'a Kes<'a>, &'a Deo);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl dce::CoreBeAuthHost for DeltaCodeAuth<'_> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn be_auth_const(&self, nm: u32, _dp: &str) -> Result<(), Oce> {
        if !self.1 .4.contains_key(&nm) && self.0.gd(nm).is_some() {
            Ok(())
        } else {
            Err(Oce::BaseDigestMismatch)
        }
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct RunH<'a, 'b, Ob: Uo> {
    env: Kes<'a>,
    ov: &'a Deo,
    kc: KC<'a, &'b mut Ob>,
    pol: &'a Dvp,
    der: O<&'a Ast>,
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<Ob: Uo> de::RunH<Rr, V3, Ne> for RunH<'_, '_, Ob> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn dr_strip_mdata(&self, e: u64) -> u64 {
        smdata(&self.env, e)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn dr_expr_deps(&self, e: u64, pd: &mut V3) -> R {
        {
            let mut deps: S3 = S::new();
            self.env.deps(e, &mut deps)?;
            let mut it = deps.iter();
            drain_copy(&mut it, pd);
            Ok(())
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn dr_ax_bit(&self, id: u32) -> O<u8> {
        ax_bit(self.env.dp(id).as_str())
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn dr_verify_axiom(&self, id: u32) -> R {
        check_ax(&self.env, id)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn dr_lk(&self, name: &str) -> O<u32> {
        self.env.lk(name)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn dr_target_meta(&self, rid: u32) -> R<(Ek, B, U, B)> {
        {
            let rd = match self.env.gd(rid) {
                Some(d) => d,
                None => return Err(Ne::ke(QU)),
            };
            let ok = match &self.pol.expected_statement {
                Some(a) => match vast(&self.env, rd.type_expr, a, EST, 0) {
                    Ok(()) => true,
                    Err(e) => return Err(Ne::from(e)),
                },
                None => false,
            };
            Ok((rd.kind, hv(rd), lp(rd).len(), ok))
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn dr_mc_roots(&self, tgt: O<u32>) -> R<V3> {
        {
            let mut roots: S3 = S::new();
            if let Some(s) = self.der {
                collect_ast_mc_roots(&self.env, s, &mut roots)?;
            } else {
                let tid = match tgt {
                    Some(id) => id,
                    None => return Err(Ne::ke(EB)),
                };
                let td = match self.env.gd(tid) {
                    Some(d) => d,
                    None => return Err(Ne::ke(EB)),
                };
                self.env.deps(td.type_expr, &mut roots)?;
            }
            let mut out: V3 = V::new();
            let mut it = roots.iter();
            drain_copy(&mut it, &mut out);
            Ok(out)
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn dr_validate_code_list(&self, cid: u32, lay: Bl, exact: O<&[u8]>) -> R {
        let cd = self.ov.4.get(&cid).ek::<Ne>(EB)?;
        let auth = DeltaCodeAuth(&self.env, self.ov);
        let env_w = Ew(&self.env);
        let check_task = BeTask::check_list(cd.type_expr, lay, false);
        let _ = dcl::dag_be_run_env_ops::<H, String, _, _, _, V<BeTask>, V<BeLetNode>, V<u8>>(
            &Ops, &env_w, &auth, true, check_task, false,
        )
        .ek::<Ne>(EB)?;
        if let Some(exp) = exact {
            let vid = cd.value_expr.ek::<Ne>(EB)?;
            let dec_task = BeTask::decode_list(vid, lay);
            let actual =
                dcl::dag_be_run_env_ops::<H, String, _, _, _, V<BeTask>, V<BeLetNode>, V<u8>>(
                    &Ops, &env_w, &auth, true, dec_task, true,
                )
                .ek::<Ne>(EB)?;
            de::chk_bytes(actual.as_slice(), exp)?;
        }
        Ok(())
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn dr_mc_hash(&self, cid: u32, ord: &mut V3) -> R<B3> {
        let cd = self.ov.4.get(&cid).ek::<Ne>(EB)?;
        let (mut lm, mut em, mut n) = (M::new(), M::new(), None);
        let mut dh = DH::new(&self.env, H::raw(&[]), &mut lm, &mut em);
        dh.hm().cs(DELTA_MEANING_CLOSURE_DOMAIN);
        dh.hm().u("code:".as_bytes());
        self.env.hn(cid, dh.hm());
        dh.expr(cd.type_expr, &mut n).ek::<Ne>(QU)?;
        dce::dag_sort_names_by_env(&Ew(&self.env), ord.as_mut_slice());
        dh.u64(ord.len() as u64);
        let mut i: U = 0;
        #[cfg_attr(
            verus_keep_ghost,
            verus_spec(
                invariant
                    i <= ord@.len(),
                decreases ord@.len() - i,
            )
        )]
        while i < ord.len() {
            let d = ord[i];
            let dd = self.ov.4.get(&d).ek::<Ne>(QU)?;
            dh.hm().u("decl:".as_bytes());
            self.env.hn(dd.name, dh.hm());
            dh.hm().cs(dd.kind.as_str());
            dh.names(lp(dd));
            dh.expr(dd.type_expr, &mut n).ek::<Ne>(QU)?;
            dh.opt_expr(mc_val_expr(dd.kind, dd.value_expr), &mut n)
                .ek::<Ne>(QU)?;
            dh.detail(&dd.detail, Dhm::MeaningClosure, &mut n)
                .ek::<Ne>(QU)?;
            i = i + 1;
        }
        Ok(dh.finish())
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn dr_steps_nodes(&self) -> (u64, U) {
        (self.kc.core().st, self.kc.core().ex.1.len())
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn dr_rr_parts(&self, r: &Rr) -> (u32, u64) {
        rr_parts(r)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn dr_err(&self, c: &'static str) -> Ne {
        Ne::ke(c)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn dr_check_decl(&mut self, id: u32) -> R<Vs> {
        let decl = self.ov.4.get(&id).ek::<Ne>(QU)?;
        self.kc.cdecl_ctx(decl)
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct OvH<'a>(&'a Bcp, &'a Exp);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl de::OvH<String, DeltaRecRule, Rr, M<u32, Ed>, Ne> for OvH<'_> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn ov_display_name(&self, idx: u32) -> String {
        self.1.display_name(idx)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn ov_base_lk_disp(&self, disp: &String) -> O<u32> {
        self.0.lk_disp(disp.as_str())
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn ov_map_rr(&self, r: &DeltaRecRule) -> (u32, u64, u32) {
        map_delta_rr(r)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn ov_mk_rr(&self, ctor: u32, nfields: u64, rhs: u64) -> Rr {
        mk_export_rr(ctor, nfields, rhs)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn ov_val_ind_blk(&self, ds: &M<u32, Ed>, bt: &[u32], ms: &[u32]) -> R {
        match val_ind_blk(ds, bt, ms) {
            Ok(()) => Ok(()),
            Err(_) => Err(Ne::ke(QI)),
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn ov_err(&self, c: &'static str) -> Ne {
        Ne::ke(c)
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl de::ExB<String, Ex, V<u64>> for OvH<'_> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn ex_atom(&self, k: u8, n: u32, a: u64, b: u64) -> Ex {
        match k {
            0 => Ex::BVar(a),
            1 => Ex::Sort(a),
            2 => Ex::App {
                fn_expr: a,
                arg_expr: b,
            },
            _ => Ex::Proj {
                type_name: n,
                idx: a,
                struct_expr: b,
            },
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn ex_const_lit(&self, name: u32, us: O<V<u64>>, is_s: B, s: O<String>) -> Ex {
        match (us, s) {
            (Some(us), _) => Ex::Const { name, us },
            (_, Some(s)) => Ex::Lit(if is_s {
                Elit::StrVal(s)
            } else {
                Elit::NatVal(s)
            }),
            _ => Ex::BVar(0),
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn ex_binder(&self, k: u8, n: u32, bi: Bi, ty: u64, val: u64, body: u64, nondep: B) -> Ex {
        dce::CoreDagExprFactory::<String, Ex, V6, V<Rr>>::ef_binder(
            &crate::option_b_dag::ExFac,
            k,
            n,
            bi,
            ty,
            val,
            body,
            nondep,
        )
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct DeltaSccF<'a>(&'a Bcp, &'a Deo);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl dce::CoreSccFilter for DeltaSccF<'_> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn scc_skip(&self, d: u32) -> B {
        self.0 .2.contains(&d)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn scc_has_local(&self, d: u32) -> B {
        self.1 .4.contains_key(&d)
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct DeltaTopoDeps<'a, 'b>(&'a TopoH<'b>, &'a M<u32, u32>, &'a M<u32, V3>);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl dce::CoreTopoDepsHost<V3, Ne> for DeltaTopoDeps<'_, '_> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn topo_deps(&mut self, rep: u32) -> R<V3> {
        de::TopoH::tp_scc_deps(self.0, rep, self.1, self.2)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn map_exec_err(&self, e: Cce) -> Ne {
        Ne::from(e)
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct TopoH<'a>(Kes<'a>, &'a Bcp, &'a Deo);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl de::TopoH<M<u32, V3>, M<u32, u32>, V3, V<V3>, Ne> for TopoH<'_> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn tp_run_topo_dfs(&self, rep_of: &M<u32, u32>, bm: &M<u32, V3>, max_d: U) -> R<V<V3>> {
        {
            let mut host = DeltaTopoDeps(self, rep_of, bm);
            CicBdl::topo_dfs(&Ops, self.2 .5.as_slice(), rep_of, bm, max_d, &mut host)
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn tp_scc_deps(&self, rep: u32, rep_of: &M<u32, u32>, bm: &M<u32, V3>) -> R<V3> {
        {
            let filt = DeltaSccF(self.1, self.2);
            match CicBdl::scc_deps(&Ops, &Ew(&self.0), &filt, rep, rep_of, bm, true) {
                Ok(v) => Ok(v),
                Err(e) => Err(Ne::from(e)),
            }
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn tp_err(&self, c: &'static str) -> Ne {
        Ne::ke(c)
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_binary_delta_export(cp: &Bcp, d: &[u8], pol: &Dvp) -> R<Bdr> {
    verify_binary_delta_export_with_mode(cp, d, pol, Em::Standard)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_binary_delta_export_with_mode(cp: &Bcp, d: &[u8], pol: &Dvp, m: Em) -> R<Bdr> {
    verify_binary_delta_export_with_observer(cp, d, pol, m, &mut NoOp)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_binary_delta_export_with_observer<O: Uo>(
    cp: &Bcp,
    d: &[u8],
    pol: &Dvp,
    m: Em,
    o: &mut O,
) -> R<Bdr> {
    verify_inner(cp, d, pol, m, o, de::McReq::None, None)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_binary_delta_export_with_code_binding(
    cp: &Bcp,
    d: &[u8],
    pol: &Dvp,
    m: Em,
    b: &DeltaCodeBinding,
    c: &[u8],
) -> R<Bdr> {
    verify_inner(cp, d, pol, m, &mut NoOp, de::McReq::Verify(b, c), None)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_delta_against_base_checkpoint(cp: &Bcp, d: &[u8], pol: &Dvp) -> R<Bdr> {
    verify_binary_delta_export(cp, d, pol)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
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
    let mut noop = NoOp;
    let report = verify_inner(
        cp,
        d,
        &pol,
        Em::Standard,
        &mut noop,
        de::McReq::Derive(c, l),
        Some(s),
    )?;
    require_mc_blake3(&report)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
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
    let mut osc: de::OvSc<M<u32, u32>, M<u32, V3>> = de::OvSc {
        p_by: M::new(),
        b_by: M::new(),
    };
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
    let mut sk: V3 = V::new();
    let mut sb_keys = ov.6.keys();
    drain_copy(&mut sb_keys, &mut sk);
    let mut tsc: de::TpSc<M<u32, u32>, M<u32, V3>, M<u32, U>, V<U>> = de::TpSc {
        rep_of: M::new(),
        bm: M::new(),
        r2i: M::new(),
        src: V::new(),
        dst: V::new(),
    };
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
        de::DfsSc::<V3, V6, S3, S6> {
            v3: V::new(),
            v6: V::new(),
            s3: S::new(),
            s6: S::new(),
        },
        de::DfsSc::<V3, V6, S3, S6> {
            v3: V::new(),
            v6: V::new(),
            s3: S::new(),
            s6: S::new(),
        },
    );
    let kc = KC::new(env, lim, em, obs, Some(cp), ov.4.len());
    let bn = kc.core().ex.base_len();
    let mut rh = RunH {
        env,
        ov: &ov,
        kc,
        pol,
        der,
    };
    let target_root_opt = match &pol.target_root {
        Some(s) => Some(s.as_str()),
        None => None,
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
        target_root_opt,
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
    let ax_list = ax_mask(rw.into_parts().6);
    let tm_list = match tm {
        Some(m) => Some(ax_mask(m)),
        None => None,
    };
    Ok(finish_delta_report(
        &rw,
        pol.target_root.clone(),
        ax_list,
        tm_list,
    ))
}
