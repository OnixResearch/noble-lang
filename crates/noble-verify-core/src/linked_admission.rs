#![forbid(unsafe_code)]
use crate::{evidence::*, recipe::*, resource_bound::*};
use alloc::{boxed::Box, format};
use noble_pcc_elf_core::admission_core::AdmissionCoreError;
pub use noble_pcc_elf_core::tcb_parsers::evidence_admit_core::*;
use noble_pcc_elf_core::tcb_parsers::{cic_ev_wc_core as cw, pilot_port_res_core::ops as p};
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
fn with_box<T>(
    dom: &Id,
    f: impl FnOnce(&BeView<'_>, &p::BeBox<'_, BeView<'_>>) -> Result<T, &'static str>,
) -> R<T> {
    let (mut mn, mut mx, mut hm, mut om) = (vec![], vec![], vec![], vec![]);
    for r in dom.params.values() {
        mn.push(r.min);
        mx.push(r.max.unwrap_or(0));
        hm.push(r.max.is_some());
        om.push(r.max);
    }
    let vw = BeView(Some(dom), None, None);
    let bx = p::BeBox {
        view: &vw,
        mins: &mn,
        maxs: &mx,
        has_max: &hm,
        opt_maxs: &om,
    };
    f(&vw, &bx).map_err(E::ke)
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
        let sb = props
            .final_memory
            .stack_bound
            .as_established()
            .k(E_LINKED_ZERO_PEAK_STACK)?;
        let (pn, pb) = spec
            .peak_stack_fn
            .concrete_name_and_bytes()
            .map_or((None, 0), |(n, x)| (Some(n.as_bytes()), x));
        let ns = spec
            .nested_layout
            .as_ref()
            .map_or(&[][..], |n| n.call_sites.as_slice());
        let peak = with_box(sb.input_domain(), |_, bx| {
            p::la_cal_w(
                &spec,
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
                pn,
                pb,
                bx,
                sb.expr(),
                ns,
            )
        })?;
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
        0 raw meta: p::Lgm, 1 ref caller_name: String => str, 2 ref execution_model: Em,
        3 ref direct_callees: V<Rlc> => [Rlc], 4 ref transitive_topo_order: V<B3> => [B3],
        5 ref verified_edges: V<Vce> => [Vce], 6 ref composed_inclusive_bound: Pb,
        7 ref composed_stack_bound: Pb,
    )
}
delegate_getters!(Vlg => 0 {
    copy caller_ssa_blake3: B3, copy caller_contract_id: B3, copy caller_abi_id: B3,
    copy caller_spec_id: O<B3>, copy checker_digest: B3, copy caller_code_len: U,
    copy caller_code_blake3: B3, copy linked_image_len: U, copy linked_image_blake3: B3,
    copy effective_isa_mask: u32, copy target_isa_mask: u32, copy composed_stack_bytes: u64,
    copy max_stack_bytes: u64, copy leakage_checked: B, copy graph_blake3: B3,
});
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
            p::Lds::init(
                c.caller_ssa_blake3,
                c.checker_digest,
                c.caller_isa_mask,
                c.leakage_context.is_some(),
            ),
            m,
            dm,
            ig,
            catalog,
            S::from([c.caller_ssa_blake3]),
            S::new(),
            V::new(),
            V::new(),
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
        let epw = p::la_pol_s(c, &ctx.0, msk, au.statement_blake3()).map_err(E::ke)?;
        let sbb = noble_pcc_elf_core::linked_window_core::check_composed_stack_budget(
            epw.stack_budget_bytes(),
            0,
            c.max_stack_bytes,
        )
        .map_err(|_| E::ke(E_LINKED_STACK_BUDGET_EXCEEDED))?;
        let ib = Pb::new(
            InclusiveNativeInstructions,
            dm.clone(),
            sum_terms(ts),
            m.clone(),
            InclusiveNativeInsnCount,
            c.bound_theorem_ref.clone(),
        )?;
        let _w = with_box(dm, |vw, bx| {
            p::la_ovf(vw, bx, ib.expr(), bx.maxs, bx.has_max)
        })?;
        let sb = Pb::new(
            StackBytes,
            Id::new("static_linked_stack", M::new())?,
            Be::Const(sbb),
            m.clone(),
            StaticPeakStackBytes,
            format!("{}_stack", c.bound_theorem_ref),
        )?;
        let dbs: V<B3> = dc.iter().map(|x| x.7).collect();
        let meta = p::la_fin_s(
            c,
            &epw,
            &ctx.0,
            &c.caller_name,
            &m.digest_blake3(),
            cb3,
            ig.len(),
            ib3,
            &dbs,
            &ctx.7,
            &ctx.8,
            &ib.digest_blake3(),
            &sb.digest_blake3(),
        );
        Ok(Vlg(
            meta,
            c.caller_name.clone(),
            m.clone(),
            dc,
            ctx.7,
            ctx.8,
            ib,
            sb,
        ))
    }
}
sealed_record! {
    pub struct ConsumerLinkedAdmissionBundle(0 ref capability: AdmissionCapability, 1 ref linked_graph: Vlg, 2 copy bundle_blake3: B3)
}
impl ConsumerLinkedAdmissionBundle {
    pub fn bind(cap: &AdmissionCapability, g: Vlg) -> R<Self> {
        let (ids, pb) = (cap.identities(), cap.proven_bound());
        let (b3, _pw) = p::la_bind_m(
            &ids.source_ssa_blake3,
            &ids.artifact_blake3,
            &ids.checker_digest,
            ids.spec_id,
            cap.execution_model(),
            &g.2,
            pb.unit() == ResourceUnit::InclusiveNativeInstructions,
            &pb.digest_blake3(),
            &g.6.digest_blake3(),
            cap.profile(),
            &cap.capability_blake3(),
            ids.statement_authority.statement_blake3(),
            &g.0,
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
    p::Lds,
    &'a Em,
    &'a Id,
    &'a [u8],
    &'a M<B3, Rlc>,
    S<B3>,
    S<B3>,
    V<B3>,
    V<Vce>,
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
        let c = verify_edge(ctx, w, site, sl.or(el))?;
        let (si, to) = (c.0.sw_import_id, c.0.target_offset);
        let (is_new, nms) = p::la_site(
            w.0,
            seen.get(&si).copied(),
            to,
            serr,
            el.copied(),
            sl.copied(),
            c.1,
            ms,
        )
        .map_err(E::ke)?;
        ms = nms;
        if is_new {
            seen.insert(si, to);
            dist.push(c.clone());
        }
        for (k, cr) in &c.2.input_domain().params {
            let r = ctx.2.params.get(k).k(TR)?;
            p::la_sub1(r.min, r.max, cr.min, cr.max).map_err(E::ke)?;
        }
        if w.0 == 1 {
            vnp(&site.invocation_count)?;
            vvd(&site.invocation_count, ctx.2)?;
        }
        let cp = Be::Add(bx(Be::Const(1)), bx(c.2.expr().clone()));
        ts.push(match &site.invocation_count {
            Be::Const(1) => cp,
            o => Be::Mul(bx(o.clone()), bx(cp)),
        });
    }
    let (mut ov, mut lv) = (vec![], vec![]);
    for c in &dist {
        ov.push(c.0.target_offset);
        lv.push(u64::try_from(c.0.placed_bytes.len()).k(OVF)?);
    }
    p::la_sib(&ov, &lv, false, 0, 0, 0, w.0).map_err(E::ke)?;
    Ok((dist, ts, ms))
}
fn verify_edge<'a>(
    ctx: &mut DfsCtx<'a>,
    Win(d, base, cl, wl): Win,
    site: &Dcs,
    el: O<&Ctx>,
) -> R<&'a Rlc> {
    let i = &site.callee_import_id;
    let c = ctx.4.get(i).k(E_LINKED_MISSING_CALLEE)?;
    let sp = &c.0;
    let (gt, edge) = p::la_estep(
        &mut ctx.0,
        sp,
        site,
        [d, cl, wl],
        base,
        &c.3,
        ctx.1,
        ctx.5.contains(i),
        ctx.5.contains(&sp.ssa_blake3),
        &c.4,
        ctx.3,
        &sp.placed_bytes,
        el.copied(),
        site.caller_arg_labels.as_deref(),
        sp.leakage_contract
            .as_ref()
            .map(|x| x.arg_labels.as_slice()),
        c.5.as_ref().map(|x| x.policy),
        c.7,
    )
    .map_err(E::ke)?;
    let si = sp.sw_import_id;
    ctx.8.push(edge);
    ctx.5.insert(si);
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
            p::la_sib(&[], &[], true, *lfb, ms, c.1, d).map_err(E::ke)?;
            verify_nested_dom(ctx.2, &c.2, &sum_terms(ts))
        }
        None => Ok(()),
    };
    ctx.5.remove(&si);
    nested?;
    if ctx.6.insert(si) {
        ctx.7.push(si);
    }
    Ok(c)
}
fn verify_nested_dom(dom: &Id, decl: &Pb, rec: &Be) -> R {
    with_box(dom, |_, bx| p::la_dom(bx, decl.expr(), rec))
}
impl From<AdmissionCoreError> for E {
    fn from(err: AdmissionCoreError) -> Self {
        Self::ke(map_linked_admission_core_error(err))
    }
}
