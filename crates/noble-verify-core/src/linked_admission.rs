#![forbid(unsafe_code)]
use crate::{evidence::*, recipe::*, resource_bound::*};
use alloc::{boxed::Box, format};
pub use noble_pcc_elf_core::tcb_parsers::evidence_admit_core::*;
use noble_pcc_elf_core::{admission_core::*, bound_dominance_core::*, linked_window_core::*};
define_coded_error!(LinkedAdmissionError, k);
use {
    BoundExpr as Be, BuiltinCalleeKind as BK, CallableCalleeWitness as Ccw,
    CalleeLeakageContract as Clc, CallerLeakageContext as Ctx, DeclaredCallSite as Dcs,
    ExecutionModel as Em, InputDomain as Id, LeakagePolicyEvidence as Lpe,
    LeakagePolicyKind as Lpk, LinkedAdmissionError as E, LinkedCalleeBindingSpec as Lbs,
    NestedCalleeLayout as Ncl, ObserverModel as Om, PeakStackFnBinding as Psf, ProvenBound as Pb,
    ResolvedLinkedCallee as Rlc, SecrecyLabel as Sl, TheoremRef as Tr, ValidatedLinkedGraph as Vlg,
    VerifiedCallEdge as Vce, E_BOUND_OVERFLOW as OVF, E_LINKED_PLACEMENT_MISMATCH as PM,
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
pub_tup! {
    pub struct CalleeLeakageContract {
        arg_labels: V<Sl>, output_label: Sl, permitted_declassification: B,
        observer_model: Om, policy_kind: Lpk, non_evasion_theorem: Tr,
    }
    pub struct EntryPreconditionBinding {
        lean_def_name: String, nonvacuous_theorem: Tr, pre_digest_blake3: B3,
    }
    pub struct ExecFnBinding { fn_name: String, soundness_theorem: Tr }
    pub struct DeclaredCallSite {
        call_insn_offset: u64, callee_import_id: B3, expected_contract_id: B3,
        expected_abi_id: B3, expected_target_offset: u64,
        caller_arg_labels: O<V<Sl>>, invocation_count: Be,
    }
    pub struct NestedCalleeLayout {
        caller_code_len: U, local_frame_bytes: u64, local_non_call_insns: Be,
        call_sites: V<Dcs>, leakage_context: O<Ctx>,
    }
    pub struct CallerLinkedSpec {
        caller_name: String, caller_ssa_blake3: B3, caller_contract_id: B3,
        caller_abi_id: B3, caller_spec_id: O<B3>, execution_model: Em,
        checker_digest: B3, caller_frame_bytes: u64, max_stack_bytes: u64,
        caller_non_call_insns: Be, input_domain: Id, bound_theorem_ref: String,
        caller_isa_mask: u32, target_isa_mask: u32, caller_code_len: U,
        linked_image_bytes: V<u8>, call_sites: V<Dcs>, leakage_context: O<Ctx>,
        statement_authority: ConsumerAuthorityToken,
    }
}
macro_rules! def_spec_and_delegates {
    ($($k:tt $f:ident : $t:ty $(=> $r:ty)?),+ $(,)?) => {
        pub_tup! { pub struct LinkedCalleeBindingSpec { $($f: $t,)+ } }
        impl Rlc { $(def_spec_and_delegates!(@g $k $f : $t $(=> $r)?);)+ }
    };
    (@g c $f:ident : $t:ty) => { pub const fn $f(&self) -> $t { self.0.$f } };
    (@g r $f:ident : $t:ty) => { pub fn $f(&self) -> &$t { &self.0.$f } };
    (@g r $f:ident : $t:ty => $r:ty) => { pub fn $f(&self) -> &$r { &self.0.$f } };
    (@g o $f:ident : $t:ty => $r:ty) => { pub fn $f(&self) -> O<&$r> { self.0.$f.as_ref() } };
}
def_spec_and_delegates!(
    c kind: BK, c arity: U, r lean_contract_ident: String => str,
    r lean_linked_callee_ident: String => str, r entry_precondition: EntryPreconditionBinding,
    c target_offset: u64, r placed_bytes: V<u8> => [u8], c placed_bytes_blake3: B3,
    c contract_id: B3, c sw_import_id: B3, c ssa_blake3: B3, c memory_effect: LinkedMemoryEffect,
    c abi_id: B3, r exec_fn: ExecFnBinding, r peak_stack_fn: Psf, c required_isa_mask: u32,
    o leakage_contract: O<Clc> => Clc, o nested_layout: O<Ncl> => Ncl,
);
pub fn check_call_site_leakage_compatibility(
    cctx: &Ctx,
    cargs: &[Sl],
    ct: &Clc,
    prov: O<&Lpe>,
) -> R<Sl> {
    let (ea, out, pd, eo, pk, _) = ct.tup();
    verify_call_site_leakage_core(
        cctx.observer_model,
        cctx.required_policy,
        cctx.allow_callee_declassification,
        cargs,
        ea,
        *out,
        *pd,
        *eo,
        *pk,
        prov.is_some(),
        prov.map_or(*pk, |l| l.policy),
    )
    .map_err(E::ke)
}
der_eq! {
    pub enum PeakStackFnBinding {
        Concrete { fn_name: String, soundness_theorem: Tr, static_peak_stack_bytes: u64 },
        FakeZeroStub,
    }
}
impl Psf {
    cim!(s; pub static_peak_stack_bytes() -> O<u64> => match s {
        Self::Concrete { fn_name: _, soundness_theorem: _, static_peak_stack_bytes: x } => Some(*x),
        Self::FakeZeroStub => None,
    });
    im!(s; validate(k: BK, ws: u64) -> R<u64> => {
        let Self::Concrete { fn_name: n, soundness_theorem: _, static_peak_stack_bytes: x } = s else {
            return Err(E::ke(E_LINKED_ZERO_PEAK_STACK));
        };
        verify_peak_stack_binding_core(n.as_bytes(), *x, k, ws).map_err(E::ke)
    });
}
sealed_record! {
    pub struct ResolvedLinkedCallee(
        0 raw spec: Lbs, 1 copy static_peak_stack_bytes: u64, 2 ref inclusive_bound: Pb,
        3 ref execution_model: Em, 4 copy checker_digest: B3,
        5 opt callee_proven_leakage: O<Lpe> => Lpe, 6 copy callee_witness_blake3: B3,
        7 copy binding_blake3: B3,
    )
}
impl Rlc {
    pub fn from_callee_witness(w: &Ccw, spec: Lbs) -> R<Self> {
        use {AccountingRule::*, ResourceUnit::*};
        let (ids, props, em) = (w.identities(), w.properties(), w.execution_model().clone());
        let (kk, ar, lc, ll, ep, to, pbs, pb3, ci, si, ss, _me, ab, ef, ps, ri, lkc, nl) =
            spec.tup();
        let ((ld, _, pd), cd, ib) = (ep.tup(), ids.checker_digest, w.proven_bound().clone());
        let b3 = blake3_bytes(pbs);
        verify_resolved_callee_core(
            em.is_model_only(),
            &cd,
            [lc, ll, ld, &ef.fn_name]
                .iter()
                .all(|x| is_ascii_graphic_bytes(x.as_bytes())),
            pd,
            ci,
            si,
            ab,
            *ss == ids.source_ssa_blake3,
            pbs.len(),
            *to,
            b3 == *pb3,
            b3 == ids.artifact_blake3,
            ib.unit() == InclusiveNativeInstructions
                && ib.accounting_rule() == InclusiveNativeInsnCount,
            *ri,
            *kk,
        )
        .map_err(E::ke)?;
        let sb = props
            .final_memory
            .stack_bound
            .as_established()
            .k(E_LINKED_ZERO_PEAK_STACK)?;
        let ws = eval_u64(sb.expr(), sb.input_domain(), true, SB)?;
        let (peak, cpl) = (ps.validate(*kk, ws)?, props.leakage.clone());
        if let Some(c) = lkc {
            ck!(
                c.arg_labels.len() == *ar && (!c.arg_labels.contains(&Sl::Secret) || cpl.is_some()),
                E_LINKED_LEAKAGE_POLICY_WEAKENED
            );
        }
        if let Some(n) = nl {
            let (ccl, _, lnc, cs, lctx) = n.tup();
            verify_resolved_callee_nested_core(
                *kk,
                *ccl,
                pbs.len(),
                *lctx,
                cpl.as_ref().map(|e| e.policy),
                lkc.as_ref().map(|c| {
                    (
                        c.observer_model,
                        c.policy_kind,
                        c.permitted_declassification,
                    )
                }),
            )
            .map_err(E::ke)?;
            vnp(lnc)?;
            cs.iter().try_for_each(|c| vnp(&c.invocation_count))?;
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
        let Self(sp, spk, ib, em, cd, cp, cw, _) = s;
        let (kk, a, lc, ll, ep, to, _, pb, ci, si, ss, me, ab, ef, ps, ri, lkc, nl) = sp.tup();
        let ((ld, nv, pd), (f, st)) = (ep.tup(), ef.tup());
        let pk = match ps {
            Psf::Concrete { fn_name: n, soundness_theorem: t, static_peak_stack_bytes: x } => Some((n.as_str(), t.b(), *x)),
            Psf::FakeZeroStub => None,
        };
        let mut h = start_callee_binding_hasher_core(
            *kk, *me, *a, lc, ll, ld, nv.b(), pd, *to, pb, ci, si, ss, ab, f, st.b(), pk,
            *spk, &ib.digest_blake3(), &em.digest_blake3(), cd, *ri,
        );
        update_callee_binding_leakage_core(
            &mut h,
            lkc.as_ref().map(|c| {
                let (a, o, d, m, k, t) = c.tup();
                (a.as_slice(), *o, *d, *m, *k, t.b())
            }),
            cp.as_ref().map(|l| (l.policy, l.theorem_ref.b())),
            cw, nl.is_some(),
        );
        if let Some(n) = nl {
            let (c, lf, ln, cs, lx) = n.tup();
            update_callee_nested_header_core(&mut h, *c, *lf, &ln.to_canonical_json(), *lx, cs.len());
            for d in cs {
                let (o, i, c_, a_, t, l, inv) = d.tup();
                update_callee_nested_site_core(
                    &mut h, *o, i, c_, a_, *t, l.is_some(),
                    l.as_deref().unwrap_or(&[]), &inv.to_canonical_json(),
                );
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
    pub fn derive_and_bind(caller: &CallerLinkedSpec, catalog: &M<B3, Rlc>) -> R<Vlg> {
        use {AccountingRule::*, ResourceUnit::*};
        let (cn, ss, ci, ab, sp, m, chk, fb, ms, nc, dm, tr, im_, tm, cl, ig, cs, lx, au) =
            caller.tup();
        verify_linked_caller_header_core(
            cn.as_bytes(),
            tr.as_bytes(),
            m.is_model_only(),
            chk,
            au.is_consumer_owned(),
            &au.statement_blake3(),
            *cl,
            ig.len(),
        )
        .map_err(E::ke)?;
        dm.validate()?;
        vnp(nc)?;
        vvd(nc, dm)?;
        let mut ctx = DfsCtx(
            *ss,
            m,
            *chk,
            dm,
            ig,
            catalog,
            S::from([*ss]),
            S::new(),
            V::new(),
            V::new(),
            *im_,
            lx.is_some(),
            LinkedMemoryEffect::ReadOnly,
        );
        let (dc, ts, msk) = verify_batch(
            &mut ctx,
            Win(1, 0, *cl, ig.len()),
            nc,
            cs,
            lx.as_ref(),
            None,
            SB,
        )?;
        let sbb = verify_linked_graph_finalize_core(*tm, ctx.10, *fb, msk, *ms).map_err(E::ke)?;
        let ib = Pb::new(
            InclusiveNativeInstructions,
            dm.clone(),
            sum_terms(ts),
            m.clone(),
            InclusiveNativeInsnCount,
            tr.clone(),
        )?;
        chk_no_u64_ovf(&ib)?;
        let sb = Pb::new(
            StackBytes,
            Id::new("static_linked_stack", M::new())?,
            Be::Const(sbb),
            m.clone(),
            StaticPeakStackBytes,
            format!("{tr}_stack"),
        )?;
        let mut g = Vlg(
            cn.clone(),
            *ss,
            *ci,
            *ab,
            *sp,
            m.clone(),
            *chk,
            *cl,
            blake3_bytes(&ig[..*cl]),
            ig.len(),
            blake3_bytes(ig),
            dc,
            ctx.8,
            ctx.9,
            ctx.10,
            *tm,
            ib,
            sbb,
            sb,
            *ms,
            ctx.11,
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
        verify_linked_bundle_binding_core(
            ids.source_ssa_blake3 == g.1,
            g.4.is_none_or(|s| ids.spec_id == Some(s)),
            ids.artifact_blake3 == g.10,
            ids.checker_digest == g.6,
            cap.execution_model().eam() == g.5.eam(),
            pb.unit() == ResourceUnit::InclusiveNativeInstructions
                && pb.digest_blake3() == g.16.digest_blake3(),
            cap.profile(),
            g.20,
        )
        .map_err(E::ke)?;
        let b3 = hash_linked_bundle_digest_core(&cap.capability_blake3(), &g.21);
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
        if let Some(&prior) = seen.get(&si) {
            ck!(w.0 == 1 || prior == to, PM);
        } else {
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
    let (o, i, ec, ea, et, al, _) = site.tup();
    ck!(
        d <= MAX_LINKED_GRAPH_DEPTH && !ctx.6.contains(i),
        E_LINKED_DEPENDENCY_CYCLE
    );
    let c = ctx.5.get(i).k(E_LINKED_MISSING_CALLEE)?;
    let (kk, _, _, _, _, to, pbs, pb3, ci, si, ss, me, ab, _, _, ri, lkc, nl) = c.0.tup();
    verify_linked_edge_preconditions_core(
        d,
        *ss == ctx.0 || ctx.6.contains(ss),
        si == i && ci == ec && ab == ea,
        c.3.is_model_only(),
        c.3.eam() == ctx.1.eam(),
        c.4 == ctx.2,
        cl,
        wl,
    )
    .map_err(E::ke)?;
    let (gt, gtu, geu, dw) = verify_linked_edge_decode_and_dag_core(
        d,
        base,
        cl,
        wl,
        ctx.4,
        *o,
        *et,
        *to,
        pbs.len(),
        pb3,
        ci,
        si,
        ab,
        ctx.10,
        *ri,
        ctx.12,
        *me,
    )
    .map_err(E::ke)?;
    let sl = &ctx.4[gtu..geu];
    ck!(
        sl == pbs.as_slice() && blake3_bytes(sl) == *pb3,
        E_LINKED_CALLEE_SUBSTITUTION
    );
    if let Some(lctx) = el {
        check_call_site_leakage_compatibility(
            lctx,
            al.as_ref().k(E_LINKED_LEAKAGE_MISSING_CALLER_ARG_LABELS)?,
            lkc.as_ref().k(E_LINKED_LEAKAGE_MISSING_CALLEE_CONTRACT)?,
            Some(c.5.as_ref().k(E_LINKED_LEAKAGE_UNPROVEN)?),
        )?;
        ctx.11 = true;
    } else {
        verify_edge_unlabeled_secret_refusal_core(
            al.as_ref().is_some_and(|ls| ls.contains(&Sl::Secret)),
            lkc.is_some(),
        )
        .map_err(E::ke)?;
    }
    ctx.10 = dw.effective_isa_mask();
    ctx.12 = dw.composed_memory_effect();
    ctx.9.push(Vce {
        depth: dw.depth(),
        call_insn_offset: *o,
        resolved_global_target: gt,
        callee_import_id: *si,
        callee_contract_id: *ci,
        callee_binding_blake3: c.7,
        callee_kind: *kk,
    });
    ctx.6.insert(*si);
    let nested = match nl {
        Some(n) => {
            let (ccl, lfb, lnc, cs, lctx) = n.tup();
            let (_, ts, ms) = verify_batch(
                ctx,
                Win(d + 1, gt, *ccl, pbs.len()),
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
    ctx.6.remove(si);
    nested?;
    if ctx.7.insert(*si) {
        ctx.8.push(*si);
    }
    Ok(c)
}
fn to_poly(e: &Be) -> O<PolyU128> {
    try_to_poly_u128(e, 0, 64, 128)
}
fn eval_u64(e: &Be, dom: &Id, max: B, c: &'static str) -> R<u64> {
    u64::try_from(eval_u128(e, dom, max, 0)?.k(c)?).k(c)
}
fn eval_u128(e: &Be, dom: &Id, max: B, d: U) -> R<O<u128>> {
    use Be::*;
    ck!(d <= 64, TR);
    let add = |x, y| checked_u128_add_opt(x, y).map_err(E::ke);
    let mul = |x, y| checked_u128_mul_opt(x, y).map_err(E::ke);
    if let Some((f, ts)) = e.leaf() {
        let mut acc = Some(u128::from(f));
        for (v, c) in ts.into_iter().flatten() {
            let r = dom.params.get(v).k(TR)?;
            let vb = if max { r.max } else { Some(r.min) }.map(u128::from);
            acc = add(acc, mul(Some(u128::from(c)), vb)?)?;
        }
        return Ok(acc);
    }
    let rec = |x| eval_u128(x, dom, max, d + 1);
    match e {
        Add(x, y) => add(rec(x)?, rec(y)?),
        Sum(xs) => xs.iter().try_fold(Some(0), |a, x| add(a, rec(x)?)),
        Mul(x, y) => mul(rec(x)?, rec(y)?),
        Max(x, y) => Ok(rec(x)?.zip(rec(y)?).map(|(p, q)| p.max(q))),
        _ => unreachable!(),
    }
}
fn eval_mono(m: &Monomial, dom: &Id, max: B) -> O<u128> {
    m.iter().try_fold(1u128, |a, (v, &d)| {
        let r = dom.params.get(v)?;
        checked_u128_mul_pow(a, if max { r.max? } else { r.min }, d)
    })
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
    let (mut a, mut b, mut c) = (vec![], vec![], vec![]);
    for r in dom.params.values() {
        a.push(r.min);
        b.push(r.max.unwrap_or(0));
        c.push(r.max.is_some());
    }
    (a, b, c)
}
fn prove_dom(dom: &Id, decl: &Be, rec: &Be, d: U) -> R<B> {
    if d > 64 {
        return Ok(false);
    }
    let pd_ = |x, y| prove_dom(dom, x, y, d + 1);
    if let Be::Max(r1, r2) = rec {
        return Ok(pd_(decl, r1)? && pd_(decl, r2)?);
    }
    if let Be::Max(d1, d2) = decl {
        if pd_(d1, rec)? || pd_(d2, rec)? {
            return Ok(true);
        }
    }
    if let (Some(pd), Some(pr)) = (to_poly(decl), to_poly(rec)) {
        if let (Some((dc, dco)), Some((rc, rco))) = (extract_aff(&pd, dom), extract_aff(&pr, dom)) {
            let (mins, maxs, hmax) = box_slices(dom);
            if prove_affine_dominates_mapped_core(dc, &dco, rc, &rco, &mins, &maxs, &hmax)
                .map_err(E::ke)?
            {
                return Ok(true);
            }
        } else {
            let (mut dc, mut rc, mut lo, mut hi, mut hm) = (vec![], vec![], vec![], vec![], vec![]);
            for m in pd.keys().chain(pr.keys()).collect::<S<_>>() {
                dc.push(pd.get(m).copied().unwrap_or(0));
                rc.push(pr.get(m).copied().unwrap_or(0));
                lo.push(eval_mono(m, dom, false).unwrap_or(0));
                let mx = eval_mono(m, dom, true);
                hi.push(mx.unwrap_or(0));
                hm.push(mx.is_some());
            }
            if prove_poly_surplus_deficit_core(&dc, &rc, &lo, &hi, &hm) {
                return Ok(true);
            }
        }
    }
    Ok(eval_u128(rec, dom, true, 0)?
        .zip(eval_u128(decl, dom, false, 0).ok().flatten())
        .is_some_and(|(r, l)| l >= r))
}
fn chk_no_u64_ovf(b: &Pb) -> R {
    let dom = b.input_domain();
    check_inclusive_step_sum(eval_u64(b.expr(), dom, false, OVF)?, 0).map_err(mw(1, SB))?;
    if let Some((c0, cs)) = to_poly(b.expr()).and_then(|p| extract_aff(&p, dom)) {
        let (_, maxs, hmax) = box_slices(dom);
        verify_affine_no_u64_ovf_core(c0, &cs, &maxs, &hmax).map_err(E::ke)?;
    } else {
        check_inclusive_step_sum(eval_u64(b.expr(), dom, true, OVF)?, 0).map_err(mw(1, SB))?;
    }
    Ok(())
}
fn verify_nested_dom(dom: &Id, decl: &Pb, rec: &Be) -> R {
    vvd(decl.expr(), dom)?;
    vvd(rec, dom)?;
    ck!(prove_dom(dom, decl.expr(), rec, 0)?, TR);
    let bnd: V<_> = dom
        .params
        .iter()
        .filter_map(|(k, r)| r.max.map(|hi| (k, r.min, hi)))
        .collect();
    if bnd.len() == dom.params.len() && bnd.len() <= 8 {
        for m in 0..(1usize << bnd.len()) {
            let pt = bnd
                .iter()
                .enumerate()
                .map(|(i, &(k, lo, hi))| (k.clone(), if (m >> i) & 1 == 0 { lo } else { hi }))
                .collect();
            ck!(decl.eval_u64(&pt)? >= rec.eval_u64(&pt)?, TR);
        }
    }
    Ok(())
}
impl From<AdmissionCoreError> for E {
    fn from(err: AdmissionCoreError) -> Self {
        Self::ke(map_linked_admission_core_error(err))
    }
}
