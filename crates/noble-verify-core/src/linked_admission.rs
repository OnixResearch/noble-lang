#![forbid(unsafe_code)]
use crate::{evidence::*, option_b_dag::Ops, recipe::*, resource_bound::*};
use alloc::{boxed::Box, string::ToString};
use core::ops::Deref;
use noble_pcc_elf_core::admission_core::AdmissionCoreError;
use noble_pcc_elf_core::blake3_core::Blake3CoreHasher;
pub use noble_pcc_elf_core::tcb_parsers::dag_cic_link_core::VerifiedLinkedCallsiteWitness;
pub use noble_pcc_elf_core::tcb_parsers::evidence_admit_core::*;
use noble_pcc_elf_core::tcb_parsers::{
    cic_ev_wc_core as cw, dag_cic_link_core as dcl, pilot_port_res_core::ops as p,
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
pub type LinkedAdmissionError = crate::recipe::CodedError<5>;
#[cfg_attr(verus_keep_ghost, verus_verify)]
trait _Ek<T>: crate::recipe::ToEk<T> + Sized {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn k(self, k: &'static str) -> Result<T, LinkedAdmissionError> {
        self.ek(k)
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<T, I: crate::recipe::ToEk<T>> _Ek<T> for I {}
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
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResolvedLinkedCallee(CoreRlc);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Deref for ResolvedLinkedCallee {
    type Target = CoreRlc;
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}
pub type ValidatedLinkedGraph =
    dcl::CoreValidatedLinkedGraph<Ops, String, Em, Rlc, V<Rlc>, V<B3>, V<Vce>, Pb>;
type CoreBundle = dcl::CoreConsumerLinkedAdmissionBundle<AdmissionCapability, Vlg>;
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConsumerLinkedAdmissionBundle(CoreBundle);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Deref for ConsumerLinkedAdmissionBundle {
    type Target = CoreBundle;
    #[cfg_attr(verus_keep_ghost, verus_verify)]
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
type DomBoxVecs = (V<u64>, V<u64>, V<B>, V<O<u64>>);
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct SuffixedStr<'a>(&'a str, &'a str);
impl core::fmt::Display for SuffixedStr<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(self.0)?;
        f.write_str(self.1)
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn vnp(e: &Be) -> R {
    match e.validate_no_placeholder() {
        Ok(()) => Ok(()),
        Err(err) => Err(E::from(err)),
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn vvd(e: &Be, d: &Id) -> R {
    match e.validate_vars_declared(d) {
        Ok(()) => Ok(()),
        Err(err) => Err(E::from(err)),
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl From<ResourceBoundError> for E {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn from(e: ResourceBoundError) -> Self {
        Self {
            code: e.code,
            message: e.message,
        }
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl From<AdmissionPolicyError> for E {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn from(e: AdmissionPolicyError) -> Self {
        Self {
            code: e.code,
            message: e.message,
        }
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn check_call_site_leakage_compatibility(
    cctx: &Ctx,
    cargs: &[Sl],
    ct: &Clc,
    prov: O<&Lpe>,
) -> R<Sl> {
    let pol = match prov {
        Some(l) => Some(l.policy),
        None => None,
    };
    match ct.check_compat(cctx, cargs, ct.arg_labels.as_slice(), pol) {
        Ok(sl) => Ok(sl),
        Err(c) => Err(E::ke(c)),
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn id4(s: &Lbs) -> [&str; 4] {
    [
        s.lean_contract_ident.as_str(),
        s.lean_linked_callee_ident.as_str(),
        s.entry_precondition.lean_def_name.as_str(),
        s.exec_fn.fn_name.as_str(),
    ]
}
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.0@.len() == res.1@.len(),
        res.1@.len() == res.2@.len(),
        res.2@.len() == res.3@.len(),
))]
fn dom_box_vecs(dom: &Id) -> DomBoxVecs {
    let mut mn: V<u64> = V::new();
    let mut mx: V<u64> = V::new();
    let mut hm: V<B> = V::new();
    let mut om: V<O<u64>> = V::new();
    let mut it = dom.params.values();
    let mut rem = dom.params.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            mn@.len() == mx@.len(),
            mx@.len() == hm@.len(),
            hm@.len() == om@.len(),
        decreases rem,
    ))]
    while rem > 0 {
        match next_item(&mut it) {
            Some(r) => {
                mn.push(r.min);
                match r.max {
                    Some(v) => {
                        mx.push(v);
                        hm.push(true);
                    }
                    None => {
                        mx.push(0);
                        hm.push(false);
                    }
                }
                om.push(r.max);
                rem = rem - 1;
            }
            None => break,
        }
    }
    (mn, mx, hm, om)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct SiteHashView;
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl dcl::CoreLinkSiteHashView<V<Sl>, Be> for SiteHashView {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn sh_labels<'a>(&self, ls: &'a O<V<Sl>>) -> (B, &'a [Sl]) {
        match ls {
            Some(v) => (true, v.as_slice()),
            None => (false, &[]),
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn sh_hash_site_with_inv(&self, h: &mut Blake3CoreHasher, d: &Dcs, hl: B, ls: &[Sl]) {
        let j = d.invocation_count.to_canonical_json();
        dcl::link_hash_one_nested_site(h, d, hl, ls, j.as_str());
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn verify_and_hash_callee_spec(
    w: &Ccw,
    spec: &Lbs,
    em: &Em,
    ib: &Pb,
    cpl: &O<Lpe>,
) -> R<(u64, B3)> {
    use {AccountingRule::*, ResourceUnit::*};
    let (ids, props) = (w.identities(), w.properties());
    let cd = ids.checker_digest;
    let sb = match props.final_memory.stack_bound.as_established() {
        Some(b) => b,
        None => return Err(E::ke(E_LINKED_ZERO_PEAK_STACK)),
    };
    let (pn, pb) = match spec.peak_stack_fn.concrete_name_and_bytes() {
        Some((n, x)) => (Some(n.as_str().as_bytes()), x),
        None => (None, 0),
    };
    let ns: &[Dcs] = match &spec.nested_layout {
        Some(n) => n.call_sites.as_slice(),
        None => &[],
    };
    let dom = sb.input_domain();
    let (mn, mx, hm, om) = dom_box_vecs(dom);
    let vw = BeView(Some(dom), None, None);
    let bx = p::BeBox {
        view: &vw,
        mins: mn.as_slice(),
        maxs: mx.as_slice(),
        has_max: hm.as_slice(),
        opt_maxs: om.as_slice(),
    };
    let ok_bound = (ib.unit() as u8) == (InclusiveNativeInstructions as u8)
        && (ib.accounting_rule() as u8) == (InclusiveNativeInsnCount as u8);
    let lc_args = match &spec.leakage_contract {
        Some(c) => Some(c.arg_labels.as_slice()),
        None => None,
    };
    let cpl_pol = match cpl {
        Some(e) => Some(e.policy),
        None => None,
    };
    let peak = match p::la_cal_w(
        spec,
        em,
        id4(spec),
        spec.placed_bytes.as_slice(),
        &cd,
        &ids.source_ssa_blake3,
        &ids.artifact_blake3,
        ok_bound,
        lc_args,
        cpl_pol,
        pn,
        pb,
        &bx,
        sb.expr(),
        ns,
    ) {
        Ok(pk) => pk,
        Err(c) => return Err(E::ke(c)),
    };
    let cw_b3 = w.callee_witness_blake3();
    let pn_str = match spec.peak_stack_fn.concrete_name_and_bytes() {
        Some((n, _)) => Some(n.as_str()),
        None => None,
    };
    let cpl_ref = match cpl {
        Some(l) => Some((l.policy, &l.theorem_ref)),
        None => None,
    };
    let mut h = spec.hash_binding_head(
        id4(spec),
        pn_str,
        peak,
        &ib.digest_blake3(),
        &em.digest_blake3(),
        &cd,
        &cw_b3,
        lc_args,
        cpl_ref,
    );
    if let Some(n) = &spec.nested_layout {
        let (c, lf, ln, cs, lx) = n.tup();
        let ln_json = ln.to_canonical_json();
        dcl::link_hash_nested_sites_ops(
            &mut h,
            *c,
            *lf,
            ln_json.as_str(),
            *lx,
            cs.as_slice(),
            &SiteHashView,
        );
    }
    Ok((peak, h.finalize()))
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Rlc {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn from_callee_witness(w: &Ccw, spec: Lbs) -> R<Self> {
        let em = w.execution_model().clone();
        let cd = w.identities().checker_digest;
        let ib = w.proven_bound().clone();
        let cpl = w.properties().leakage.clone();
        let (peak, b3) = verify_and_hash_callee_spec(w, &spec, &em, &ib, &cpl)?;
        Ok(Self(CoreRlc::from_verified_parts(
            Ops,
            spec,
            peak,
            ib,
            em,
            cd,
            cpl,
            w.callee_witness_blake3(),
            b3,
        )))
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn sum_terms(mut ts: V<Be>) -> Be {
    if ts.len() == 1 {
        ts.remove(0)
    } else {
        Be::Sum(ts)
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn check_dom_subsumed(caller_dom: &Id, callee_dom: &Id) -> Result<(), &'static str> {
    let mut it = callee_dom.params.iter();
    let mut rem = callee_dom.params.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases rem))]
    while rem > 0 {
        match next_item(&mut it) {
            Some((k, cr)) => {
                let r = match caller_dom.params.get(k) {
                    Some(v) => v,
                    None => return Err(TR),
                };
                p::la_sub1(r.min, r.max, cr.min, cr.max)?;
                rem = rem - 1;
            }
            None => break,
        }
    }
    Ok(())
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn build_call_term_expr(callee_expr: &Be, inv: &Be) -> Be {
    let cp = Be::Add(Box::new(Be::Const(1)), Box::new(callee_expr.clone()));
    match inv {
        Be::Const(1) => cp,
        o => Be::Mul(Box::new(o.clone()), Box::new(cp)),
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn check_nested_dom_terms(dom: &Id, decl: &Be, terms: &[Be]) -> Result<(), &'static str> {
    let mut v: V<Be> = V::new();
    v.extend_from_slice(terms);
    let rec = sum_terms(v);
    let (mn, mx, hm, om) = dom_box_vecs(dom);
    let vw = BeView(Some(dom), None, None);
    let bx = p::BeBox {
        view: &vw,
        mins: mn.as_slice(),
        maxs: mx.as_slice(),
        has_max: hm.as_slice(),
        opt_maxs: om.as_slice(),
    };
    p::la_dom(&bx, decl, &rec)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct LinkHost<'a>(&'a Id);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> dcl::CoreLinkDfsHost<'a, Rlc, Ops, String, Tr, V<u8>, Be, V<Sl>, V<Dcs>, Pb, Lpe>
    for LinkHost<'a>
{
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn lh_core(&self, c: &'a Rlc) -> &'a CoreRlc {
        &c.0
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn lh_prov_policy(&self, l: &'a Lpe) -> LeakagePolicyKind {
        l.policy
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn lh_callee_clone(&self, c: &'a Rlc) -> Rlc {
        c.clone()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn lh_check_callee_domain_subsumed(&self, c: &'a Rlc) -> Result<(), &'static str> {
        check_dom_subsumed(self.0, c.0.inclusive_bound().input_domain())
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn lh_validate_invocation(&self, inv: &Be) -> Result<(), &'static str> {
        if let Err(e) = vnp(inv) {
            return Err(e.code);
        }
        match vvd(inv, self.0) {
            Ok(()) => Ok(()),
            Err(e) => Err(e.code),
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn lh_clone_bound(&self, b: &Be) -> Be {
        b.clone()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn lh_build_call_term(&self, c: &'a Rlc, inv: &Be) -> Be {
        build_call_term_expr(c.0.inclusive_bound().expr(), inv)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn lh_sum_terms_and_check_nested_dom(
        &self,
        c: &'a Rlc,
        terms: &[Be],
    ) -> Result<(), &'static str> {
        check_nested_dom_terms(self.0, c.0.inclusive_bound().expr(), terms)
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn check_caller_spec_pre(c: &CallerLinkedSpec) -> R<(B3, B3)> {
    let (m, dm, ig, nc, au) = (
        &c.execution_model,
        &c.input_domain,
        &c.linked_image_bytes,
        &c.caller_non_call_insns,
        &c.statement_authority,
    );
    let pair = match c.verify_hdr_and_digests(
        c.caller_name.as_str().as_bytes(),
        c.bound_theorem_ref.as_str().as_bytes(),
        m.is_model_only(),
        au.is_consumer_owned(),
        &au.statement_blake3(),
        ig.as_slice(),
    ) {
        Ok(p) => p,
        Err(code) => return Err(E::ke(code)),
    };
    match dm.validate() {
        Ok(()) => {}
        Err(err) => return Err(E::from(err)),
    }
    vnp(nc)?;
    vvd(nc, dm)?;
    Ok(pair)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn build_composed_bounds(c: &CallerLinkedSpec, ts: V<Be>, sbb_raw: u64) -> R<(Pb, Pb)> {
    use {AccountingRule::*, ResourceUnit::*};
    let (m, dm) = (&c.execution_model, &c.input_domain);
    let sbb = match noble_pcc_elf_core::linked_window_core::check_composed_stack_budget(
        sbb_raw,
        0,
        c.max_stack_bytes,
    ) {
        Ok(v) => v,
        Err(_) => return Err(E::ke(E_LINKED_STACK_BUDGET_EXCEEDED)),
    };
    let ib = match Pb::new(
        InclusiveNativeInstructions,
        dm.clone(),
        sum_terms(ts),
        m.clone(),
        InclusiveNativeInsnCount,
        c.bound_theorem_ref.clone(),
    ) {
        Ok(b) => b,
        Err(err) => return Err(E::from(err)),
    };
    let (mn, mx, hm, om) = dom_box_vecs(dm);
    let vw = BeView(Some(dm), None, None);
    let bx = p::BeBox {
        view: &vw,
        mins: mn.as_slice(),
        maxs: mx.as_slice(),
        has_max: hm.as_slice(),
        opt_maxs: om.as_slice(),
    };
    let (ovf_mx, ovf_hm): (&[u64], &[B]) = if mx.len() <= p::POLY_V {
        (mx.as_slice(), hm.as_slice())
    } else {
        (&[], &[])
    };
    match p::la_ovf(&vw, &bx, ib.expr(), ovf_mx, ovf_hm) {
        Ok(_) => {}
        Err(code) => return Err(E::ke(code)),
    }
    let stack_dom = match Id::new("static_linked_stack", M::new()) {
        Ok(d) => d,
        Err(err) => return Err(E::from(err)),
    };
    let stack_tr = SuffixedStr(c.bound_theorem_ref.as_str(), "_stack").to_string();
    let sb = match Pb::new(
        StackBytes,
        stack_dom,
        Be::Const(sbb),
        m.clone(),
        StaticPeakStackBytes,
        stack_tr,
    ) {
        Ok(b) => b,
        Err(err) => return Err(E::from(err)),
    };
    Ok((ib, sb))
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub struct ConsumerLinkedGraph;
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl ConsumerLinkedGraph {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn derive_and_bind(c: &CallerLinkedSpec, catalog: &M<B3, Rlc>) -> R<Vlg> {
        let (cb3, ib3) = check_caller_spec_pre(c)?;
        let (dc, ts, topo, edges, st, cw, epw, sbb) = match LinkBdl::run_graph_dfs_and_policy(
            &Ops,
            &LinkHost(&c.input_domain),
            c,
            catalog,
            c.statement_authority.statement_blake3(),
        ) {
            Ok(res) => res,
            Err(code) => return Err(E::ke(code)),
        };
        let (ib, sb) = build_composed_bounds(c, ts, sbb)?;
        let mut dbs: V<B3> = V::new();
        let mut i: U = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= dc@.len(), decreases dc@.len() - i))]
        while i < dc.len() {
            dbs.push(dc[i].0.binding_blake3());
            i = i + 1;
        }
        let meta = p::la_fin_s(
            c,
            &epw,
            &st,
            c.caller_name.as_str(),
            &c.execution_model.digest_blake3(),
            cb3,
            c.linked_image_bytes.len(),
            ib3,
            dbs.as_slice(),
            topo.as_slice(),
            edges.as_slice(),
            &ib.digest_blake3(),
            &sb.digest_blake3(),
        );
        Ok(Vlg::from_verified_witness(
            Ops,
            &cw,
            &epw,
            meta,
            c.caller_name.clone(),
            c.execution_model.clone(),
            dc,
            topo,
            edges,
            ib,
            sb,
        ))
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl ConsumerLinkedAdmissionBundle {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn bind(cap: &AdmissionCapability, g: Vlg) -> R<Self> {
        let (ids, pb) = (cap.identities(), cap.proven_bound());
        let ok_unit = (pb.unit() as u8) == (ResourceUnit::InclusiveNativeInstructions as u8);
        let (b3, _pw) = match p::la_bind_m(
            &ids.source_ssa_blake3,
            &ids.artifact_blake3,
            &ids.checker_digest,
            ids.spec_id,
            cap.execution_model(),
            g.execution_model(),
            ok_unit,
            &pb.digest_blake3(),
            &g.composed_inclusive_bound().digest_blake3(),
            cap.profile(),
            &cap.capability_blake3(),
            ids.statement_authority.statement_blake3(),
            g.meta_ref(),
        ) {
            Ok(v) => v,
            Err(code) => return Err(E::ke(code)),
        };
        Ok(Self(CoreBundle::from_verified_parts(cap.clone(), g, b3)))
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn to_slot_binding(&self) -> R<AdmissionSlotBinding> {
        Ok(AdmissionSlotBinding::from_capability(self.0.capability())?)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn to_callable_callee_witness(&self) -> R<Ccw> {
        Ok(Ccw::from_capability(self.0.capability())?)
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn decode_call_rel32_at(code: &[u8], o64: u64) -> R<u64> {
    match decode_call_rel32_core(code, o64) {
        Ok(v) => Ok(v),
        Err(c) => Err(E::ke(c)),
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn encode_call_rel32(off: u64, tgt: u64) -> R<[u8; 5]> {
    match encode_call_rel32_core(off, tgt) {
        Ok(v) => Ok(v),
        Err(c) => Err(E::ke(c)),
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl From<AdmissionCoreError> for E {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn from(err: AdmissionCoreError) -> Self {
        Self::ke(map_linked_admission_core_error(err))
    }
}
#[cfg(verus_keep_ghost)]
verus! {
impl vstd::std_specs::convert::FromSpecImpl<ResourceBoundError> for E {
    open spec fn obeys_from_spec() -> bool {
        false
    }
    open spec fn from_spec(v: ResourceBoundError) -> Self {
        arbitrary()
    }
}
impl vstd::std_specs::convert::FromSpecImpl<AdmissionPolicyError> for E {
    open spec fn obeys_from_spec() -> bool {
        false
    }
    open spec fn from_spec(v: AdmissionPolicyError) -> Self {
        arbitrary()
    }
}
impl vstd::std_specs::convert::FromSpecImpl<AdmissionCoreError> for E {
    open spec fn obeys_from_spec() -> bool {
        false
    }
    open spec fn from_spec(v: AdmissionCoreError) -> Self {
        arbitrary()
    }
}
}
