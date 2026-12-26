#![forbid(unsafe_code)]
use crate::{evidence::*, recipe::*, resource_bound::*};
use alloc::{boxed::Box, format};
use noble_pcc_elf_core::tcb_parsers::cic_ev_wc_core as cw;
pub use noble_pcc_elf_core::tcb_parsers::evidence_admit_core::*;
use noble_pcc_elf_core::{admission_core::*, bound_dominance_core::*, linked_window_core::*};
define_coded_error!(LinkedAdmissionError, k);
pub type CalleeLeakageContract = cw::CoreCalleeLeakageContract<V<Sl>, Sl, Tr>;
pub type EntryPreconditionBinding = cw::CoreEntryPreconditionBinding<String, Tr>;
pub type ExecFnBinding = cw::CoreExecFnBinding<String, Tr>;
pub type DeclaredCallSite = cw::CoreDeclaredCallSite<V<Sl>, Be>;
pub type NestedCalleeLayout = cw::CoreNestedCalleeLayout<Be, V<Dcs>>;
pub type PeakStackFnBinding = cw::CorePeakStackFnBinding<String, Tr>;
pub type CallerLinkedSpec =
    cw::CoreCallerLinkedSpec<String, Em, Be, Id, V<u8>, V<Dcs>, ConsumerAuthorityToken>;
pub type LinkedCalleeBindingSpec =
    cw::CoreLinkedCalleeBindingSpec<String, Tr, V<u8>, Be, V<Sl>, V<Dcs>>;
use {
    BoundExpr as Be, BuiltinCalleeKind as BK, CallableCalleeWitness as Ccw,
    CalleeLeakageContract as Clc, CallerLeakageContext as Ctx, DeclaredCallSite as Dcs,
    ExecutionModel as Em, InputDomain as Id, LeakagePolicyEvidence as Lpe,
    LinkedAdmissionError as E, LinkedCalleeBindingSpec as Lbs, NestedCalleeLayout as Ncl,
    PeakStackFnBinding as Psf, ProvenBound as Pb, ResolvedLinkedCallee as Rlc, SecrecyLabel as Sl,
    TheoremRef as Tr, ValidatedLinkedGraph as Vlg, VerifiedCallEdge as Vce,
    E_BOUND_OVERFLOW as OVF, E_LINKED_PLACEMENT_MISMATCH as PM,
    E_LINKED_STACK_BUDGET_EXCEEDED as SB, E_LINKED_TRANSITIVE_INCOMPATIBLE as TR,
};
type R<T = ()> = Result<T, E>;
fn vnp(e: &Be) -> R {
    Ok(e.validate_no_placeholder()?)
}
fn vvd(e: &Be, d: &Id) -> R {
    Ok(e.validate_vars_declared(d)?)
}
fn mw(d: U, sc: &'static str) -> impl FnOnce(LinkedWindowError) -> E {
    move |err| E::ke(map_linked_window_error_code(err, d, sc))
}
impl_from_err!(E; ResourceBoundError, AdmissionPolicyError);
macro_rules! def_rlc_g {
    ($($k:tt $f:ident : $r:ty),+ $(,)?) => { impl Rlc { $(def_rlc_g!(@g $k $f : $r);)+ } };
    (@g c $f:ident : $r:ty) => { pub const fn $f(&self) -> $r { self.0.$f } };
    (@g r $f:ident : $r:ty) => { pub fn $f(&self) -> &$r { &self.0.$f } };
    (@g o $f:ident : $r:ty) => { pub fn $f(&self) -> O<&$r> { self.0.$f.as_ref() } };
}
def_rlc_g!(
    c kind: BK, c arity: U, r lean_contract_ident: str, r lean_linked_callee_ident: str,
    r entry_precondition: EntryPreconditionBinding, c target_offset: u64, r placed_bytes: [u8],
    c placed_bytes_blake3: B3, c contract_id: B3, c sw_import_id: B3, c ssa_blake3: B3,
    c memory_effect: LinkedMemoryEffect, c abi_id: B3, r exec_fn: ExecFnBinding,
    r peak_stack_fn: Psf, c required_isa_mask: u32, o leakage_contract: Clc, o nested_layout: Ncl,
);
pub fn check_call_site_leakage_compatibility(
    cctx: &Ctx,
    cargs: &[Sl],
    ct: &Clc,
    prov: O<&Lpe>,
) -> R<Sl> {
    ct.check_compat(cctx, cargs, &ct.arg_labels, prov.map(|l| l.policy))
        .map_err(E::ke)
}
sealed_record! {
    pub struct ResolvedLinkedCallee(
        0 raw spec: Lbs, 1 copy static_peak_stack_bytes: u64, 2 ref inclusive_bound: Pb,
        3 ref execution_model: Em, 4 copy checker_digest: B3,
        5 opt callee_proven_leakage: O<Lpe> => Lpe, 6 copy callee_witness_blake3: B3,
        7 copy binding_blake3: B3,
    )
}
fn id4(s: &Lbs) -> [&str; 4] {
    [
        &s.lean_contract_ident,
        &s.lean_linked_callee_ident,
        &s.entry_precondition.lean_def_name,
        &s.exec_fn.fn_name,
    ]
}
impl Rlc {
    pub fn from_callee_witness(w: &Ccw, spec: Lbs) -> R<Self> {
        use {AccountingRule::*, ResourceUnit::*};
        let (ids, props, em) = (w.identities(), w.properties(), w.execution_model().clone());
        let (cd, ib, cpl) = (
            ids.checker_digest,
            w.proven_bound().clone(),
            props.leakage.clone(),
        );
        spec.verify_from_witness(
            &em,
            id4(&spec),
            &spec.placed_bytes,
            &cd,
            &ids.source_ssa_blake3,
            &ids.artifact_blake3,
            ib.unit() == InclusiveNativeInstructions
                && ib.accounting_rule() == InclusiveNativeInsnCount,
            spec.leakage_contract
                .as_ref()
                .map(|c| c.arg_labels.as_slice()),
            cpl.as_ref().map(|e| e.policy),
        )
        .map_err(E::ke)?;
        let sb = props
            .final_memory
            .stack_bound
            .as_established()
            .k(E_LINKED_ZERO_PEAK_STACK)?;
        let peak = match spec.peak_stack_fn.concrete_name_and_bytes() {
            Some((n, x)) => cw::la_val_ps(
                Some(n.as_bytes()),
                x,
                spec.kind,
                eval_u64(sb.expr(), sb.input_domain(), true, SB)?,
            ),
            None => cw::la_val_ps(None, 0, spec.kind, 0),
        }
        .map_err(E::ke)?;
        if let Some(n) = &spec.nested_layout {
            vnp(&n.local_non_call_insns)?;
            n.call_sites
                .iter()
                .try_for_each(|c| vnp(&c.invocation_count))?;
        }
        let mut out = Self(
            spec,
            peak,
            ib,
            em,
            cd,
            cpl,
            w.callee_witness_blake3(),
            [0; 32],
        );
        out.7 = out.compute_binding_blake3();
        Ok(out)
    }
    im!(s; compute_binding_blake3() -> B3 => {
        let Self(sp, spk, ib, em, cd, cp, cw_, _) = s;
        let mut h = sp.hash_binding_head(
            id4(sp),
            sp.peak_stack_fn.concrete_name_and_bytes().map(|(n, _)| n.as_str()),
            *spk, &ib.digest_blake3(), &em.digest_blake3(), cd, cw_,
            sp.leakage_contract.as_ref().map(|c| c.arg_labels.as_slice()),
            cp.as_ref().map(|l| (l.policy, &l.theorem_ref)),
        );
        if let Some(n) = &sp.nested_layout {
            let (c, lf, ln, cs, lx) = n.tup();
            update_callee_nested_header_core(&mut h, *c, *lf, &ln.to_canonical_json(), *lx, cs.len());
            for d in cs {
                let (o, i, c_, a_, t, l, inv) = d.tup();
                update_callee_nested_site_core(&mut h, *o, i, c_, a_, *t, l.is_some(), l.as_deref().unwrap_or(&[]), &inv.to_canonical_json());
            }
        }
        h.finalize()
    });
}
sealed_record! {
    pub struct ValidatedLinkedGraph(
        0 ref caller_name: String => str, 1 copy caller_ssa_blake3: B3, 2 copy caller_contract_id: B3,
        3 copy caller_abi_id: B3, 4 copy caller_spec_id: O<B3>, 5 ref execution_model: Em,
        6 copy checker_digest: B3, 7 copy caller_code_len: U, 8 copy caller_code_blake3: B3,
        9 copy linked_image_len: U, 10 copy linked_image_blake3: B3, 11 ref direct_callees: V<Rlc> => [Rlc],
        12 ref transitive_topo_order: V<B3> => [B3], 13 ref verified_edges: V<Vce> => [Vce],
        14 copy effective_isa_mask: u32, 15 copy target_isa_mask: u32, 16 ref composed_inclusive_bound: Pb,
        17 copy composed_stack_bytes: u64, 18 ref composed_stack_bound: Pb, 19 copy max_stack_bytes: u64,
        20 copy leakage_checked: B, 21 copy graph_blake3: B3,
    )
}
impl Vlg {
    im!(s; compute_graph_blake3() -> B3 => {
        let Self(n, ss, c, a, p, m, d, l, cb, il, ib, dc, to, ve, ei, ti, ci, cs, ct, ms, lc, _) = s;
        let dbs: V<B3> = dc.iter().map(|x| x.7).collect();
        hash_linked_graph_digest_core(
            n, ss, c, a, *p, &m.digest_blake3(), d, *l, cb, *il, ib, &dbs, to, ve,
            *ei, *ti, &ci.digest_blake3(), *cs, &ct.digest_blake3(), *ms, *lc,
        )
    });
}
fn sum_terms(mut ts: V<Be>) -> Be {
    if ts.len() == 1 {
        ts.remove(0)
    } else {
        Be::Sum(ts)
    }
}
pub struct ConsumerLinkedGraph;
impl ConsumerLinkedGraph {
    pub fn derive_and_bind(c: &CallerLinkedSpec, catalog: &M<B3, Rlc>) -> R<Vlg> {
        use {AccountingRule::*, ResourceUnit::*};
        let (m, dm, ig, nc, au) = (
            &c.execution_model,
            &c.input_domain,
            &c.linked_image_bytes,
            &c.caller_non_call_insns,
            &c.statement_authority,
        );
        let (cb3, ib3) = c
            .verify_hdr_and_digests(
                c.caller_name.as_bytes(),
                c.bound_theorem_ref.as_bytes(),
                m.is_model_only(),
                au.is_consumer_owned(),
                &au.statement_blake3(),
                ig,
            )
            .map_err(E::ke)?;
        dm.validate()?;
        vnp(nc)?;
        vvd(nc, dm)?;
        let mut ctx = DfsCtx(
            c.caller_ssa_blake3,
            m,
            c.checker_digest,
            dm,
            ig,
            catalog,
            S::from([c.caller_ssa_blake3]),
            S::new(),
            V::new(),
            V::new(),
            c.caller_isa_mask,
            c.leakage_context.is_some(),
            LinkedMemoryEffect::ReadOnly,
        );
        let (dc, ts, msk) = verify_batch(
            &mut ctx,
            Win(1, 0, c.caller_code_len, ig.len()),
            nc,
            &c.call_sites,
            c.leakage_context.as_ref(),
            None,
            SB,
        )?;
        let pw = cw::cic_verify_linked_graph_policy(
            c.target_isa_mask,
            ctx.10,
            c.caller_frame_bytes,
            msk,
            c.max_stack_bytes,
            c.checker_digest,
            au.statement_blake3(),
            ctx.11,
        )
        .map_err(E::ke)?;
        let sbb = pw.composed_stack_bytes();
        let ib = Pb::new(
            InclusiveNativeInstructions,
            dm.clone(),
            sum_terms(ts),
            m.clone(),
            InclusiveNativeInsnCount,
            c.bound_theorem_ref.clone(),
        )?;
        chk_no_u64_ovf(&ib)?;
        let sb = Pb::new(
            StackBytes,
            Id::new("static_linked_stack", M::new())?,
            Be::Const(sbb),
            m.clone(),
            StaticPeakStackBytes,
            format!("{}_stack", c.bound_theorem_ref),
        )?;
        let mut g = Vlg(
            c.caller_name.clone(),
            c.caller_ssa_blake3,
            c.caller_contract_id,
            c.caller_abi_id,
            c.caller_spec_id,
            m.clone(),
            pw.checker_digest(),
            c.caller_code_len,
            cb3,
            ig.len(),
            ib3,
            dc,
            ctx.8,
            ctx.9,
            pw.effective_isa_mask(),
            c.target_isa_mask,
            ib,
            sbb,
            sb,
            pw.max_stack_bytes(),
            pw.leakage_checked(),
            [0; 32],
        );
        g.21 = g.compute_graph_blake3();
        Ok(g)
    }
}
sealed_record! {
    pub struct ConsumerLinkedAdmissionBundle(0 ref capability: AdmissionCapability, 1 ref linked_graph: Vlg, 2 copy bundle_blake3: B3)
}
impl ConsumerLinkedAdmissionBundle {
    pub fn bind(cap: &AdmissionCapability, g: Vlg) -> R<Self> {
        let (ids, pb) = (cap.identities(), cap.proven_bound());
        let (b3, _pw) = cw::la_bind_bundle(
            [
                &ids.source_ssa_blake3,
                &g.1,
                &ids.artifact_blake3,
                &g.10,
                &ids.checker_digest,
                &g.6,
            ],
            ids.spec_id,
            g.4,
            cap.execution_model(),
            &g.5,
            pb.unit() == ResourceUnit::InclusiveNativeInstructions,
            &pb.digest_blake3(),
            &g.16.digest_blake3(),
            cap.profile(),
            g.20,
            &cap.capability_blake3(),
            &g.21,
            ids.statement_authority.statement_blake3(),
        )
        .map_err(E::ke)?;
        Ok(Self(cap.clone(), g, b3))
    }
    im! {
        s;
        pub to_slot_binding() -> R<AdmissionSlotBinding> => Ok(AdmissionSlotBinding::from_capability(&s.0)?);
        pub to_callable_callee_witness() -> R<Ccw> => Ok(Ccw::from_capability(&s.0)?);
    }
}
pub fn decode_call_rel32_at(code: &[u8], o64: u64) -> R<u64> {
    decode_call_rel32_core(code, o64).map_err(E::ke)
}
pub fn encode_call_rel32(off: u64, tgt: u64) -> R<[u8; 5]> {
    encode_call_rel32_core(off, tgt).map_err(E::ke)
}
#[derive(Clone, Copy)]
struct Win(U, u64, U, U);
struct DfsCtx<'a>(
    B3,
    &'a Em,
    B3,
    &'a Id,
    &'a [u8],
    &'a M<B3, Rlc>,
    S<B3>,
    S<B3>,
    V<B3>,
    V<Vce>,
    u32,
    B,
    LinkedMemoryEffect,
);
fn verify_batch<'a>(
    ctx: &mut DfsCtx<'a>,
    w: Win,
    lnc: &Be,
    sites: &[Dcs],
    el: O<&Ctx>,
    sl: O<&Ctx>,
    serr: &'static str,
) -> R<(V<Rlc>, V<Be>, u64)> {
    let (mut ms, mut offs, mut seen, mut dist, mut ts, bx) = (
        0u64,
        S::new(),
        M::new(),
        V::new(),
        vec![lnc.clone()],
        Box::new,
    );
    for site in sites {
        ck!(offs.insert(site.call_insn_offset), PM);
        if let (Some(&e), Some(&s)) = (el, sl) {
            check_caller_leakage_context_monotone_core(e, s).map_err(E::ke)?;
        }
        let c = verify_edge(ctx, w, site, sl.or(el))?;
        let (si, to) = (c.0.sw_import_id, c.0.target_offset);
        if cw::cic_check_batch_site_dedup(w.0, seen.get(&si).copied(), to).map_err(E::ke)? {
            seen.insert(si, to);
            dist.push(c.clone());
        }
        for (p, cr) in &c.2.input_domain().params {
            let r = ctx.3.params.get(p).k(TR)?;
            ck!(
                check_param_domain_subsumes_opt(r.min, r.max, cr.min, cr.max),
                TR
            );
        }
        if w.0 == 1 {
            vnp(&site.invocation_count)?;
            vvd(&site.invocation_count, ctx.3)?;
        }
        let cp = Be::Add(bx(Be::Const(1)), bx(c.2.expr().clone()));
        ts.push(match &site.invocation_count {
            Be::Const(1) => cp,
            o => Be::Mul(bx(o.clone()), bx(cp)),
        });
        ms = ms.max(check_inclusive_step_sum(8, c.1).map_err(mw(w.0, serr))?);
    }
    let (mut ov, mut lv) = (vec![], vec![]);
    for c in &dist {
        ov.push(c.0.target_offset);
        lv.push(u64::try_from(c.0.placed_bytes.len()).k(OVF)?);
    }
    prove_nested_siblings_non_overlapping(&ov, &lv).k(PM)?;
    Ok((dist, ts, ms))
}
fn verify_edge<'a>(
    ctx: &mut DfsCtx<'a>,
    Win(d, base, cl, wl): Win,
    site: &Dcs,
    el: O<&Ctx>,
) -> R<&'a Rlc> {
    let i = &site.callee_import_id;
    let c = ctx.5.get(i).k(E_LINKED_MISSING_CALLEE)?;
    let sp = &c.0;
    let (gt, dw, lkc_ok) = sp
        .verify_edge_against(
            [d, cl, wl],
            base,
            site,
            ctx.10,
            ctx.12,
            &c.3,
            ctx.1,
            ctx.6.contains(i),
            sp.ssa_blake3 == ctx.0 || ctx.6.contains(&sp.ssa_blake3),
            c.4 == ctx.2,
            ctx.4,
            &sp.placed_bytes,
            el.copied(),
            site.caller_arg_labels.as_deref(),
            sp.leakage_contract
                .as_ref()
                .map(|x| x.arg_labels.as_slice()),
            c.5.as_ref().map(|x| x.policy),
        )
        .map_err(E::ke)?;
    ctx.11 |= lkc_ok;
    (ctx.10, ctx.12) = (dw.effective_isa_mask(), dw.composed_memory_effect());
    let si = sp.sw_import_id;
    ctx.9.push(Vce {
        depth: dw.depth(),
        call_insn_offset: site.call_insn_offset,
        resolved_global_target: gt,
        callee_import_id: si,
        callee_contract_id: sp.contract_id,
        callee_binding_blake3: c.7,
        callee_kind: sp.kind,
    });
    ctx.6.insert(si);
    let nested = match &sp.nested_layout {
        Some(n) => {
            let (ccl, lfb, lnc, cs, lctx) = n.tup();
            let (_, ts, ms) = verify_batch(
                ctx,
                Win(d + 1, gt, *ccl, sp.placed_bytes.len()),
                lnc,
                cs,
                el,
                lctx.as_ref(),
                TR,
            )?;
            check_composed_stack_budget(*lfb, ms, c.1).map_err(mw(d, TR))?;
            verify_nested_dom(ctx.3, &c.2, &sum_terms(ts))
        }
        None => Ok(()),
    };
    ctx.6.remove(&si);
    nested?;
    if ctx.7.insert(si) {
        ctx.8.push(si);
    }
    Ok(c)
}
impl<'a> cw::CicBeTree<&'a Be> for &'a Id {
    fn be_node(&self, e: &'a Be) -> cw::CicBeNode<&'a Be> {
        match e {
            Be::Add(x, y) => cw::CicBeNode::Add(x, y),
            Be::Mul(x, y) => cw::CicBeNode::Mul(x, y),
            Be::Max(x, y) => cw::CicBeNode::Max(x, y),
            Be::Sum(xs) => cw::CicBeNode::Sum(xs.len()),
            _ => cw::CicBeNode::Leaf,
        }
    }
    fn be_leaf(&self, e: &'a Be, max: B) -> Result<O<u128>, &'static str> {
        let (f, ts) = e.leaf().ok_or(TR)?;
        let (mut cs, mut mns, mut mxs) = (vec![], vec![], vec![]);
        for (v, c) in ts.into_iter().flatten() {
            let r = self.params.get(v).ok_or(TR)?;
            cs.push(c);
            mns.push(r.min);
            mxs.push(r.max);
        }
        cw::cic_eval_linear_leaf_u128(f, &cs, &mns, &mxs, max)
    }
    fn be_sum_at(&self, e: &'a Be, idx: U) -> &'a Be {
        match e {
            Be::Sum(xs) => &xs[idx],
            _ => e,
        }
    }
    fn be_poly_dom(&self, decl: &'a Be, rec: &'a Be) -> Result<B, &'static str> {
        let (Some(pd), Some(pr)) = (poly(decl), poly(rec)) else {
            return Ok(false);
        };
        if let (Some((dc, dco)), Some((rc, rco))) = (extract_aff(&pd, self), extract_aff(&pr, self))
        {
            let (mins, maxs, hmax) = box_slices(self);
            return prove_affine_dominates_mapped_core(dc, &dco, rc, &rco, &mins, &maxs, &hmax);
        }
        let em = |m: &Monomial, mx: B| {
            m.iter().try_fold(1u128, |a, (v, &d)| {
                let r = self.params.get(v)?;
                checked_u128_mul_pow(a, if mx { r.max? } else { r.min }, d)
            })
        };
        let (mut dc, mut rc, mut lo, mut hi, mut hm) = (vec![], vec![], vec![], vec![], vec![]);
        for m in pd.keys().chain(pr.keys()).collect::<S<_>>() {
            dc.push(pd.get(m).copied().unwrap_or(0));
            rc.push(pr.get(m).copied().unwrap_or(0));
            lo.push(em(m, false).unwrap_or(0));
            let mx = em(m, true);
            hi.push(mx.unwrap_or(0));
            hm.push(mx.is_some());
        }
        Ok(prove_poly_surplus_deficit_core(&dc, &rc, &lo, &hi, &hm))
    }
}
fn poly(e: &Be) -> O<PolyU128> {
    try_to_poly_u128(e, 0, 64, 128)
}
fn eval_u64(e: &Be, dom: &Id, max: B, c: &'static str) -> R<u64> {
    cw::cic_eval_u128_to_u64(cw::cic_exec_be_eval(&dom, e, max, 0, 65).map_err(E::ke)?, c)
        .map_err(E::ke)
}
fn extract_aff(poly: &PolyU128, dom: &Id) -> O<(u128, V<u128>)> {
    let (c0, map) = try_extract_affine_u128(poly)?;
    let mut cs = vec![0; dom.params.len()];
    for (v, c) in map {
        cs[dom.params.keys().position(|k| k == &v)?] = c;
    }
    Some((c0, cs))
}
fn box_slices(dom: &Id) -> (V<u64>, V<u64>, V<B>) {
    dom.params
        .values()
        .fold((vec![], vec![], vec![]), |(mut a, mut b, mut c), r| {
            a.push(r.min);
            b.push(r.max.unwrap_or(0));
            c.push(r.max.is_some());
            (a, b, c)
        })
}
fn chk_no_u64_ovf(b: &Pb) -> R {
    let dom = b.input_domain();
    let lo = cw::cic_exec_be_eval(&dom, b.expr(), false, 0, 65).map_err(E::ke)?;
    if let Some((c0, cs)) = poly(b.expr()).and_then(|p| extract_aff(&p, dom)) {
        let (_, maxs, hmax) = box_slices(dom);
        cw::cic_verify_bound_no_u64_ovf(lo, true, c0, &cs, &maxs, &hmax, None)
    } else {
        let hi = cw::cic_exec_be_eval(&dom, b.expr(), true, 0, 65).map_err(E::ke)?;
        cw::cic_verify_bound_no_u64_ovf(lo, false, 0, &[], &[], &[], hi)
    }
    .map(|_| ())
    .map_err(E::ke)
}
struct Ce<'a>(&'a [(&'a String, u64, u64)], &'a Pb, &'a Be);
impl cw::CicCornerEval for Ce<'_> {
    fn corner_ge(&self, m: U) -> Result<B, &'static str> {
        let pt = self
            .0
            .iter()
            .enumerate()
            .map(|(i, &(k, lo, hi))| (k.clone(), cw::cic_corner_pick_u64(m, i, lo, hi)))
            .collect();
        Ok(
            self.1.eval_u64(&pt).map_err(|e| e.code)?
                >= self.2.eval_u64(&pt).map_err(|e| e.code)?,
        )
    }
}
fn verify_nested_dom(dom: &Id, decl: &Pb, rec: &Be) -> R {
    vvd(decl.expr(), dom)?;
    vvd(rec, dom)?;
    let bnd: V<_> = dom
        .params
        .iter()
        .filter_map(|(k, r)| r.max.map(|hi| (k, r.min, hi)))
        .collect();
    cw::cic_exec_nested_dom(
        &dom,
        decl.expr(),
        rec,
        bnd.len(),
        dom.params.len(),
        &Ce(&bnd, decl, rec),
    )
    .map_err(E::ke)
}
impl From<AdmissionCoreError> for E {
    fn from(err: AdmissionCoreError) -> Self {
        Self::ke(map_linked_admission_core_error(err))
    }
}
