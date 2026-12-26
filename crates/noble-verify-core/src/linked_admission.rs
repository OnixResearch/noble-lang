#![forbid(unsafe_code)]
use crate::{evidence::*, option_b_dag::Ops, recipe::*, resource_bound::*};
use alloc::{boxed::Box, format};
use core::ops::Deref;
use noble_pcc_elf_core::admission_core::AdmissionCoreError;
use noble_pcc_elf_core::blake3_core::Blake3CoreHasher;
pub use noble_pcc_elf_core::tcb_parsers::dag_cic_link_core::VerifiedLinkedCallsiteWitness;
pub use noble_pcc_elf_core::tcb_parsers::evidence_admit_core::*;
use noble_pcc_elf_core::tcb_parsers::{
    cic_ev_wc_core as cw, dag_cic_link_core as dcl, pilot_port_res_core::ops as p,
};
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
type CoreRlc =
    dcl::CoreResolvedLinkedCallee<Ops, String, Tr, V<u8>, Be, V<Sl>, V<Dcs>, Pb, Em, Lpe>;
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResolvedLinkedCallee(CoreRlc);
impl Deref for ResolvedLinkedCallee {
    type Target = CoreRlc;
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}
pub type ValidatedLinkedGraph =
    dcl::CoreValidatedLinkedGraph<Ops, String, Em, Rlc, V<Rlc>, V<B3>, V<Vce>, Pb>;
type CoreBundle = dcl::CoreConsumerLinkedAdmissionBundle<AdmissionCapability, Vlg>;
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConsumerLinkedAdmissionBundle(CoreBundle);
impl Deref for ConsumerLinkedAdmissionBundle {
    type Target = CoreBundle;
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}
use {
    BoundExpr as Be, CallableCalleeWitness as Ccw, CalleeLeakageContract as Clc,
    CallerLeakageContext as Ctx, DeclaredCallSite as Dcs, ExecutionModel as Em, InputDomain as Id,
    LeakagePolicyEvidence as Lpe, LinkedAdmissionError as E, LinkedCalleeBindingSpec as Lbs,
    ProvenBound as Pb, ResolvedLinkedCallee as Rlc, SecrecyLabel as Sl, TheoremRef as Tr,
    ValidatedLinkedGraph as Vlg, VerifiedCallEdge as Vce, E_LINKED_TRANSITIVE_INCOMPATIBLE as TR,
};
type R<T = ()> = Result<T, E>;
type LinkBdl = dcl::CoreLinkBundle<V<Rlc>, V<Be>, V<Vce>, V<B3>, S<B3>, S<u64>, M<B3, u64>, V<u64>>;
fn vnp(e: &Be) -> R {
    Ok(e.validate_no_placeholder()?)
}
fn vvd(e: &Be, d: &Id) -> R {
    Ok(e.validate_vars_declared(d)?)
}
impl_from_err!(E; ResourceBoundError, AdmissionPolicyError);
pub fn check_call_site_leakage_compatibility(
    cctx: &Ctx,
    cargs: &[Sl],
    ct: &Clc,
    prov: O<&Lpe>,
) -> R<Sl> {
    ct.check_compat(cctx, cargs, &ct.arg_labels, prov.map(|l| l.policy))
        .map_err(E::ke)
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
struct SiteHashView;
impl dcl::CoreLinkSiteHashView<V<Sl>, Be> for SiteHashView {
    fn sh_labels<'a>(&self, ls: &'a O<V<Sl>>) -> (B, &'a [Sl]) {
        (ls.is_some(), ls.as_deref().unwrap_or(&[]))
    }
    fn sh_hash_site_with_inv(&self, h: &mut Blake3CoreHasher, d: &Dcs, hl: B, ls: &[Sl]) {
        dcl::link_hash_one_nested_site(h, d, hl, ls, &d.invocation_count.to_canonical_json());
    }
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
        let cw_b3 = w.callee_witness_blake3();
        let mut h = spec.hash_binding_head(
            id4(&spec),
            spec.peak_stack_fn
                .concrete_name_and_bytes()
                .map(|(n, _)| n.as_str()),
            peak,
            &ib.digest_blake3(),
            &em.digest_blake3(),
            &cd,
            &cw_b3,
            spec.leakage_contract
                .as_ref()
                .map(|c| c.arg_labels.as_slice()),
            cpl.as_ref().map(|l| (l.policy, &l.theorem_ref)),
        );
        if let Some(n) = &spec.nested_layout {
            let (c, lf, ln, cs, lx) = n.tup();
            dcl::link_hash_nested_sites_ops(
                &mut h,
                *c,
                *lf,
                &ln.to_canonical_json(),
                *lx,
                cs,
                &SiteHashView,
            );
        }
        Ok(Self(CoreRlc::from_verified_parts(
            Ops,
            spec,
            peak,
            ib,
            em,
            cd,
            cpl,
            cw_b3,
            h.finalize(),
        )))
    }
}
fn sum_terms(mut ts: V<Be>) -> Be {
    if ts.len() == 1 {
        ts.remove(0)
    } else {
        Be::Sum(ts)
    }
}
struct LinkHost<'a>(&'a Id);
impl<'a> dcl::CoreLinkDfsHost<'a, Rlc, Ops, String, Tr, V<u8>, Be, V<Sl>, V<Dcs>, Pb, Lpe>
    for LinkHost<'a>
{
    fn lh_core(&self, c: &'a Rlc) -> &'a CoreRlc {
        &c.0
    }
    fn lh_prov_policy(&self, l: &'a Lpe) -> LeakagePolicyKind {
        l.policy
    }
    fn lh_callee_clone(&self, c: &'a Rlc) -> Rlc {
        c.clone()
    }
    fn lh_check_callee_domain_subsumed(&self, c: &'a Rlc) -> Result<(), &'static str> {
        for (k, cr) in &c.inclusive_bound().input_domain().params {
            let r = self.0.params.get(k).ok_or(TR)?;
            p::la_sub1(r.min, r.max, cr.min, cr.max)?;
        }
        Ok(())
    }
    fn lh_validate_invocation(&self, inv: &Be) -> Result<(), &'static str> {
        vnp(inv).map_err(|e| e.code)?;
        vvd(inv, self.0).map_err(|e| e.code)
    }
    fn lh_clone_bound(&self, b: &Be) -> Be {
        b.clone()
    }
    fn lh_build_call_term(&self, c: &'a Rlc, inv: &Be) -> Be {
        let cp = Be::Add(
            Box::new(Be::Const(1)),
            Box::new(c.inclusive_bound().expr().clone()),
        );
        match inv {
            Be::Const(1) => cp,
            o => Be::Mul(Box::new(o.clone()), Box::new(cp)),
        }
    }
    fn lh_sum_terms_and_check_nested_dom(
        &self,
        c: &'a Rlc,
        terms: &[Be],
    ) -> Result<(), &'static str> {
        let rec = sum_terms(terms.to_vec());
        with_box(self.0, |_, bx| {
            p::la_dom(bx, c.inclusive_bound().expr(), &rec)
        })
        .map_err(|e| e.code)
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
        let (dc, ts, topo, edges, st, cw, epw, sbb) = LinkBdl::run_graph_dfs_and_policy(
            &Ops,
            &LinkHost(dm),
            c,
            catalog,
            au.statement_blake3(),
        )
        .map_err(E::ke)?;
        let sbb = noble_pcc_elf_core::linked_window_core::check_composed_stack_budget(
            sbb,
            0,
            c.max_stack_bytes,
        )
        .k(E_LINKED_STACK_BUDGET_EXCEEDED)?;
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
        let dbs: V<B3> = dc.iter().map(|x| x.binding_blake3()).collect();
        let meta = p::la_fin_s(
            c,
            &epw,
            &st,
            &c.caller_name,
            &m.digest_blake3(),
            cb3,
            ig.len(),
            ib3,
            &dbs,
            &topo,
            &edges,
            &ib.digest_blake3(),
            &sb.digest_blake3(),
        );
        Ok(Vlg::from_verified_witness(
            Ops,
            &cw,
            &epw,
            meta,
            c.caller_name.clone(),
            m.clone(),
            dc,
            topo,
            edges,
            ib,
            sb,
        ))
    }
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
            g.execution_model(),
            pb.unit() == ResourceUnit::InclusiveNativeInstructions,
            &pb.digest_blake3(),
            &g.composed_inclusive_bound().digest_blake3(),
            cap.profile(),
            &cap.capability_blake3(),
            ids.statement_authority.statement_blake3(),
            g.meta_ref(),
        )
        .map_err(E::ke)?;
        Ok(Self(CoreBundle::from_verified_parts(cap.clone(), g, b3)))
    }
    im! {
        s;
        pub to_slot_binding() -> R<AdmissionSlotBinding> => Ok(AdmissionSlotBinding::from_capability(s.capability())?);
        pub to_callable_callee_witness() -> R<Ccw> => Ok(Ccw::from_capability(s.capability())?);
    }
}
pub fn decode_call_rel32_at(code: &[u8], o64: u64) -> R<u64> {
    decode_call_rel32_core(code, o64).map_err(E::ke)
}
pub fn encode_call_rel32(off: u64, tgt: u64) -> R<[u8; 5]> {
    encode_call_rel32_core(off, tgt).map_err(E::ke)
}
impl From<AdmissionCoreError> for E {
    fn from(err: AdmissionCoreError) -> Self {
        Self::ke(map_linked_admission_core_error(err))
    }
}
