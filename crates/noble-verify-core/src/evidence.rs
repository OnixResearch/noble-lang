#![forbid(unsafe_code)]
use crate::{
    lean_kernel_nostd::BinaryDeltaKernelReport as Bd, ports::CheckedExportReceipt as Cr, recipe::*,
    resource_bound::*,
};
use noble_pcc_elf_core::admission_core::*;
pub use noble_pcc_elf_core::tcb_parsers::evidence_admit_core::*;
pub type ProofScope = CoreEvidenceProofScope;
define_coded_error!(AdmissionPolicyError);
use {
    AdapterSoundnessMeta as Am, AdmissionCapability as Ac, AdmissionPolicyError as E,
    AdmittedTargetModel as At, BorrowedTheoremRef as Btr, BridgeTransferredProperty as Bp,
    BridgedSourceModel as Bs, CallerVisibleMemoryObligations as Cm, ConsumerAdmissionPolicy as Cp,
    ConsumerAuthorityToken as Ca, EntryPreconditionWitness as Ew, EstablishedProperties as Ep,
    EvidenceIdentities as Ei, ExecutionModel as Em, LeakagePolicyEvidence as Lp,
    LeakagePolicyKind as Lk, ProjectionChoice as Pc, ProofScope as Sc, PropertyProjection as Pp,
    PropertyStatus as PS, ProvenBound as Pb, ReleaseProfile as Rp, ResearchEvidence as Re,
    ResourceEvidence as Rv, ResourceObserverKind as Rk, SpecAgreementEvidence as Sa,
    StackInitialStateAssumption as Si, TheoremRef as Tr, TrustedBridgeRule as Tb,
    VerifiedTheoremRef as Vt,
};
type R<T = ()> = Result<T, E>;
sealed_record! {
    #[derive(PartialOrd, Ord, Hash)]
    pub struct TheoremRef(0 ref module: String => str, 1 ref theorem_name: String => str, 2 copy statement_blake3: B3)
}
impl Tr {
    pub fn new(m: impl Into<String>, tn: impl Into<String>, sb: B3) -> R<Self> {
        let (a, b) = (m.into(), tn.into());
        verify_theorem_ref_fields(a.as_bytes(), b.as_bytes(), &sb).map_err(E::ke)?;
        Ok(Self(a, b, sb))
    }
    pub fn from_checked_export(r: &Cr, m: &str) -> R<Self> {
        Ok(Vt::from_checked_export(r, m)?.theorem_ref)
    }
    pub fn from_binary_delta_report(r: &Bd, m: &str, s: B3) -> R<Self> {
        Ok(Vt::from_binary_delta_report(r, m, s)?.theorem_ref)
    }
    pub(crate) fn b(&self) -> Btr<'_> {
        Btr {
            module: &self.0,
            theorem_name: &self.1,
            statement_blake3: self.2,
        }
    }
}
/// ```compile_fail,E0451
/// use noble_verify_core::*;
/// let _ = VerifiedTheoremRef { theorem_ref: todo!(), replay_digest_blake3: [1; 32] };
/// ```
/// ```compile_fail,E0308
/// use noble_verify_core::*;
/// let t: &TheoremRef = todo!();
/// let _: &VerifiedTheoremRef = t;
/// ```
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct VerifiedTheoremRef {
    theorem_ref: TheoremRef,
    replay_digest_blake3: [u8; 32],
}
impl Vt {
    pub fn from_checked_export(r: &Cr, m: &str) -> R<Self> {
        let (rd, w) = verify_and_hash_export_theorem_ref_core(
            r.checked_decls(),
            r.checked_theorems(),
            &r.export_blake3(),
            &r.theorem_type_blake3(),
            m.as_bytes(),
            r.theorem_name().as_bytes(),
        )
        .map_err(E::ke)?;
        Ok(Self {
            theorem_ref: Tr(m.into(), r.theorem_name().into(), w.statement_blake3()),
            replay_digest_blake3: rd,
        })
    }
    pub fn from_binary_delta_report(r: &Bd, m: &str, s: B3) -> R<Self> {
        let (root, mc) = r
            .target_root()
            .zip(r.meaning_closure_blake3())
            .ek(E_THEOREM_REF_UNVERIFIED_REPLAY)?;
        let (rd, w) = verify_and_hash_delta_theorem_ref_core(
            r.delta_checked_decls(),
            r.delta_checked_theorems(),
            &r.base_closure_blake3(),
            &r.delta_payload_blake3(),
            &mc,
            &s,
            m.as_bytes(),
            root.as_bytes(),
        )
        .map_err(E::ke)?;
        Ok(Self {
            theorem_ref: Tr(m.into(), root.into(), w.statement_blake3()),
            replay_digest_blake3: rd,
        })
    }
    cim! {
        s;
        pub as_theorem_ref() -> &Tr => &s.theorem_ref;
        pub replay_digest_blake3() -> B3 => s.replay_digest_blake3;
    }
}
delegate_getters!(VerifiedTheoremRef => theorem_ref {
    fn module: &str,
    fn theorem_name: &str,
    const statement_blake3: B3,
});
macro_rules! def_mem_obligations {
    ($($f:ident : $i:literal),+ $(,)?) => {
        der_eq! { pub struct CallerVisibleMemoryObligations { $(pub $f: PS<Tr>,)+ pub stack_bound: PS<Pb> } }
        impl Cm {
            pub const fn none_established() -> Self { Self { $($f: PS::NotEstablished,)+ stack_bound: PS::NotEstablished } }
            im! {
                s;
                fields() -> [&PS<Tr>; 6] => { let Self { $($f,)+ stack_bound: _ } = s; [$($f,)+] };
                proj(cs: &[Pc]) -> Self => {
                    let Self { $($f,)+ stack_bound } = s;
                    Self { $($f: $f.clone().project_choice(cs[$i]),)+ stack_bound: stack_bound.clone().project_choice(cs[6]) }
                };
            }
        }
    };
}
def_mem_obligations!(
    output_bytes_match_source: 0,
    preservation_outside_write_footprint: 1,
    private_frame_extent: 2,
    stack_safety: 3,
    return_slot_integrity: 4,
    region_frame_disjointness: 5,
);
pub_structs! {
    pub struct SpecAgreementEvidence { spec_id: B3, behavioral_spec_ref: Tr }
    pub struct LeakagePolicyEvidence { policy: Lk, theorem_ref: Tr }
    pub struct AdapterSoundnessMeta { stack_mem_initial: Si, entry_precondition: Ew, resource_observer: Rk }
}
pub_tup! {
    pub struct EstablishedProperties {
        return_value: PS<Tr>, final_memory: Cm, spec_agreement: PS<Sa>, termination: PS<Tr>,
        execution_bound: Rv, access_safety: PS<Tr>, abi_restoration: PS<Tr>, leakage: O<Lp>,
    }
    pub struct EvidenceIdentities {
        kernel_name: String, artifact_blake3: B3, source_ssa_blake3: B3,
        spec_id: O<B3>, checker_digest: B3, statement_authority: Ca,
    }
    pub struct ConsumerAdmissionPolicy {
        admitted_models: S<At>, trusted_bridges: S<Tb>, required_pinned_spec_id: O<B3>,
        required_leakage_policy: O<Lk>, required_checker_digest: B3,
        allow_bounded_domain: B, allowed_bounded_domain: O<u64>,
    }
}
impl Cm {
    im! {
        s;
        sb() -> O<&Pb> => s.stack_bound.as_established();
        unit_ok() -> B => s.sb().is_none_or(|b| b.unit() == ResourceUnit::StackBytes);
        pub validate_units() -> R => verify_caller_visible_mem_core(s.unit_ok(), false, false, false).map_err(E::ke);
        ok() -> R => verify_caller_visible_mem_core(
            s.unit_ok(), s.fields().iter().all(|p| p.is_established()), s.stack_bound.is_established(), true
        ).map_err(E::ke);
        pub check_complete_for_callable_callee() -> R => s.ok();
    }
}
der_c! { enum AuthorityKind { ConsumerOwned, UntrustedExternal } }
der_eq! { pub enum EntryPreconditionWitness { Inhabited(Tr), UnverifiedOrVacuous } }
impl Am {
    im!(s; pub validate() -> R => verify_adapter_soundness_core(
        s.stack_mem_initial, s.entry_precondition != Ew::UnverifiedOrVacuous, s.resource_observer
    ).map_err(E::ke));
}
sealed_record! {
    #[derive(PartialOrd, Ord, Hash)]
    pub struct TrustedBridgeRule(0 copy source_model: Bs, 1 copy target_model: At, 2 copy bridge_theorem_digest: B3, 3 ref transferred_properties: S<Bp>)
}
impl Tb {
    pub fn new(s: Bs, t: At, d: B3, ps: S<Bp>) -> R<Self> {
        verify_trusted_bridge_rule_core(&d, ps.len()).map_err(E::ke)?;
        Ok(Self(s, t, d, ps))
    }
    pub fn full_transfer(s: Bs, t: At, d: B3) -> R<Self> {
        Self::new(
            s,
            t,
            d,
            Bp::required_for_profile(Rp::SecretHandlingExecution)
                .iter()
                .copied()
                .collect(),
        )
    }
    im! {
        s;
        pub transfers(p: Bp) -> B => s.3.contains(&p);
        pub matches_bridge(src: Bs, tgt: At, thm: &Tr) -> B => {
            s.0 == src && s.1 == tgt && is_digest32_nonzero(&s.2) && s.2 == thm.2
        };
    }
}
der_eq! {
    pub enum ExecutionModel {
        NobleRegionMachine, X86_64StoreWorld, X86_64RegAllocLinked, X86_64NativeAdmitted,
        BridgedToAdmitted { source_model: Bs, target_model: At, bridge_theorem: Tr },
    }
}
impl Em {
    cim! {
        s;
        split() -> (O<At>, O<(Bs, At, &Tr)>) => match s {
            Self::NobleRegionMachine => (None, None),
            Self::X86_64StoreWorld => (Some(At::X86_64StoreWorld), None),
            Self::X86_64RegAllocLinked => (Some(At::X86_64RegAllocLinked), None),
            Self::X86_64NativeAdmitted => (Some(At::X86_64NativeAdmitted), None),
            Self::BridgedToAdmitted { source_model: a, target_model: t, bridge_theorem: b } => (None, Some((*a, *t, b))),
        };
        bridged() -> O<(Bs, At, &Tr)> => s.split().1;
        pub label() -> &'static str => execution_model_label_core(s.eam());
        pub is_model_only() -> B => matches!(s, Self::NobleRegionMachine);
        pub as_direct_bridged_source() -> O<Bs> => execution_model_direct_source_core(s.is_model_only());
        pub as_direct_admitted_target() -> O<At> => s.split().0;
        pub(crate) eam() -> O<At> => match s.split() { (Some(t), _) | (_, Some((_, t, _))) => Some(t), _ => None };
        pub effective_admitted_model() -> O<At> => s.eam();
    }
    im! {
        s;
        compat(o: &Self, src: B, tb: O<&Tb>, b_chk: B, stk: B) -> B => {
            let b_ok = !b_chk || s.bridged().is_none_or(|(a, t, b)| tb.is_some_and(|r| {
                r.matches_bridge(a, t, b) && r.transfers(Bp::ResourceAccounting) && (!stk || r.transfers(Bp::FinalMemory))
            }));
            check_execution_model_compat_core(
                s.bridged().is_some(), s.bridged().map_or(0, |(_, t, _)| t.digest_tag()),
                o.is_model_only(), o.split().0.map_or(0, At::digest_tag), s == o, src, b_ok, stk,
            )
        };
        pub matches_bound_model(o: &Self, tb: O<&Tb>) -> B => s.compat(o, true, tb, true, false);
        pub matches_stack_bound_model(o: &Self, tb: O<&Tb>) -> B => s.compat(o, true, tb, true, true);
        pub digest_blake3() -> B3 => match s.split() {
            (_, Some((a, t, b))) => compute_execution_model_digest_core(0, true, a.as_str(), t.as_str(), &b.0, &b.1, &b.2),
            (d, None) => compute_execution_model_digest_core(d.map_or(0, At::digest_tag), false, "", "", "", "", &[0u8; 32]),
        };
    }
}
/// ```compile_fail,E0451
/// use noble_verify_core::*;
/// let _ = ConsumerAuthorityToken { kind: todo!(), statement_blake3: [7; 32] };
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConsumerAuthorityToken {
    kind: AuthorityKind,
    statement_blake3: [u8; 32],
}
impl Ca {
    pub const fn untrusted_external() -> Self {
        Self {
            kind: AuthorityKind::UntrustedExternal,
            statement_blake3: [0u8; 32],
        }
    }
    pub(crate) fn mint_consumer_owned(sb: B3) -> R<Self> {
        ck!(
            is_digest32_nonzero(&sb),
            E_ADMISSION_STATEMENT_NOT_CONSUMER_OWNED
        );
        Ok(Self {
            kind: AuthorityKind::ConsumerOwned,
            statement_blake3: sb,
        })
    }
    cim! {
        s;
        pub is_consumer_owned() -> B => matches!(s.kind, AuthorityKind::ConsumerOwned);
        pub statement_blake3() -> B3 => s.statement_blake3;
    }
}
sealed_record! {
    pub struct ResearchEvidence(
        0 ref identities: Ei, 1 ref execution_model: Em, 2 copy proof_scope: Sc,
        3 ref adapter_meta: Am, 4 ref properties: Ep,
    )
}
impl Re {
    pub fn new(i: Ei, em: Em, ps: Sc, am: Am, p: Ep) -> R<Self> {
        let ok =
            |x: O<&Pb>, s| x.is_none_or(|b| em.compat(b.execution_model(), s, None, false, false));
        verify_research_evidence_core(
            i.kernel_name.len(),
            am.stack_mem_initial,
            am.entry_precondition != Ew::UnverifiedOrVacuous,
            am.resource_observer,
            p.final_memory.unit_ok(),
            ok(p.execution_bound.as_proven(), true),
            ok(p.final_memory.sb(), false),
        )
        .map_err(E::ke)?;
        Ok(Self(i, em, ps, am, p))
    }
}
pub fn repackage_evidence(src: &Re, p: &Pp, meta: &Am) -> R<Re> {
    meta.validate()?;
    src.3.validate()?;
    let (a, (rv, fm, sa, tm, eb, as_, ab, lk), k) = (p.as_choices(), src.4.tup(), Pc::Keep);
    let proj = Ep {
        return_value: rv.clone().project_choice(a[0]),
        final_memory: fm.proj(&a[1..8]),
        spec_agreement: sa.clone().project_choice(a[8]),
        termination: tm.clone().project_choice(a[9]),
        execution_bound: if a[10] == k {
            eb.clone()
        } else {
            Rv::NotEstablished
        },
        access_safety: as_.clone().project_choice(a[11]),
        abi_restoration: ab.clone().project_choice(a[12]),
        leakage: lk.clone().filter(|_| a[13] == k),
    };
    verify_repackage_monotone(&src.4, &proj)?;
    Re::new(src.0.clone(), src.1.clone(), src.2, meta.clone(), proj)
}
pub fn verify_repackage_monotone(src: &Ep, tgt: &Ep) -> R {
    let ((sr, sfm, ss, st, sb, sa, sab, sl), (tr, tfm, ts, tt, tb, ta, tab, tl)) =
        (src.tup(), tgt.tup());
    let (mut pm, mut em) = (0u16, 0u16);
    for (i, (p, eq)) in [(sr, tr), (st, tt), (sa, ta), (sab, tab)]
        .into_iter()
        .chain(sfm.fields().into_iter().zip(tfm.fields()))
        .map(|(s, t)| (t.is_established(), s == t))
        .chain([
            (
                tfm.stack_bound.is_established(),
                sfm.stack_bound == tfm.stack_bound,
            ),
            (ts.is_established(), ss == ts),
            (*tb != Rv::NotEstablished, sb == tb),
            (tl.is_some(), sl == tl),
        ])
        .enumerate()
    {
        pm |= u16::from(p) << i;
        em |= u16::from(eq) << i;
    }
    check_monotone_repackage_mask(pm, em).map_err(E::ke)
}
impl Cp {
    pub fn strict(cd: B3) -> R<Self> {
        use At::*;
        ck!(is_digest32_nonzero(&cd), E_POLICY_CHECKER_DIGEST_REQUIRED);
        Ok(Self {
            admitted_models: S::from([
                X86_64NativeAdmitted,
                X86_64StoreWorld,
                X86_64RegAllocLinked,
            ]),
            trusted_bridges: S::new(),
            required_pinned_spec_id: None,
            required_leakage_policy: None,
            required_checker_digest: cd,
            allow_bounded_domain: false,
            allowed_bounded_domain: None,
        })
    }
    pub fn with_trusted_bridge(mut self, r: Tb) -> Self {
        self.trusted_bridges.insert(r);
        self
    }
    im!(s; pub mint_verified_authority(sb: B3) -> R<Ca> => {
        ck!(is_digest32_nonzero(&s.required_checker_digest), E_POLICY_CHECKER_DIGEST_REQUIRED);
        Ca::mint_consumer_owned(sb)
    });
    pub fn authorize(&self, ev: &Re, profile: Rp) -> R<Ac> {
        let ((ms, brs, ps, rlp, rc, abd, abv), Re(ids, m, sc, am, pr)) = (self.tup(), ev);
        let (kn, _, _, isp, icd, isa) = ids.tup();
        let (rv, fm, sa, tm, eb, as_, ab, lk) = pr.tup();
        let (mk, hlp, ro, eo, rr, er) = verify_authorize_pre_and_leakage_core(
            rc,
            kn.len(),
            am.stack_mem_initial,
            am.entry_precondition != Ew::UnverifiedOrVacuous,
            am.resource_observer,
            fm.unit_ok(),
            m.bridged().is_some(),
            m.is_model_only(),
            lk.as_ref().map(|l| l.policy),
            *rlp,
        )
        .map_err(E::ke)?;
        let br = m
            .bridged()
            .and_then(|(s, t, b)| brs.iter().find(|r| r.matches_bridge(s, t, b)));
        let (hpb, bsv, bmm) = eb.as_proven().map_or((false, 0, false), |b| {
            let e = b.expr();
            let v = e.validate_no_placeholder().map_or(u64::MAX, |()| match *e {
                BoundExpr::Const(v) => v,
                _ => 0,
            });
            (true, v, m.matches_bound_model(b.execution_model(), br))
        });
        let (hsa, sim) = sa.as_established().map_or((false, false), |s| {
            (
                true,
                *isp == Some(s.spec_id) && ps.is_none_or(|p| s.spec_id == p),
            )
        });
        let fl = [
            rv.is_established(),
            as_.is_established(),
            ab.is_established(),
            tm.is_established(),
            hsa,
            sim,
            fm.ok().is_ok(),
            hlp,
        ]
        .iter()
        .enumerate()
        .fold(0u8, |a, (i, &b)| a | (u8::from(b) << i));
        admit_policy_decision(&build_admission_policy_input_core(
            profile,
            icd == rc,
            isa.is_consumer_owned() && is_digest32_nonzero(&isa.statement_blake3),
            *sc,
            *abd,
            abv.unwrap_or(0),
            mk,
            m.eam().is_some_and(|t| ms.contains(&t)),
            br.is_some(),
            br.map_or(0, |r| r.3.iter().fold(0, |x, p| x | p.bit())),
            hpb,
            bsv,
            bmm,
            fm.sb()
                .is_none_or(|sb| m.matches_stack_bound_model(sb.execution_model(), br)),
            fl,
            ro,
            eo,
            rr,
            er,
        ))
        .map_err(|e| map_core_err(e, fm))?;
        let proven_bound = eb.as_proven().cloned().ek(E_ADMISSION_BOUND_REQUIRED)?;
        let mut cap = Ac {
            profile,
            identities: ids.clone(),
            execution_model: m.clone(),
            proof_scope: *sc,
            adapter_meta: am.clone(),
            properties: pr.clone(),
            proven_bound,
            capability_blake3: [0u8; 32],
        };
        cap.capability_blake3 = cap.hash_with(ADMISSION_CAPABILITY_DIGEST_DOMAIN, None);
        Ok(cap)
    }
}
fn map_core_err(err: AdmissionCoreError, fm: &Cm) -> E {
    if err == AdmissionCoreError::IncompleteFinalMemory {
        if let Err(e) = fm.ok() {
            return e;
        }
    }
    E::ke(map_admission_core_error_code(err))
}
/// ```compile_fail,E0451
/// use noble_verify_core::*;
/// let _ = AdmissionCapability { profile: todo!(), identities: todo!(), execution_model: todo!(), proof_scope: todo!(), adapter_meta: todo!(), properties: todo!(), proven_bound: todo!(), capability_blake3: [9; 32] };
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdmissionCapability {
    profile: ReleaseProfile,
    identities: Ei,
    execution_model: Em,
    proof_scope: Sc,
    adapter_meta: Am,
    properties: Ep,
    proven_bound: Pb,
    capability_blake3: [u8; 32],
}
impl_getters!(AdmissionCapability {
    copy profile: Rp, ref identities: Ei, ref execution_model: Em, copy proof_scope: Sc,
    ref adapter_meta: Am, ref properties: Ep, ref proven_bound: Pb, copy capability_blake3: B3,
});
impl Ac {
    fn hash_with(&self, dom: &str, pfx: O<B3>) -> B3 {
        let Self {
            profile: p,
            identities: i,
            execution_model: em,
            proof_scope: ps,
            adapter_meta: am,
            properties: pr,
            proven_bound: pb,
            capability_blake3: _,
        } = self;
        let (k, a, x, sp, c, sa) = i.tup();
        let (rv, fm, sa_, tm, eb, as_, ab, lk) = pr.tup();
        let ep = match &am.entry_precondition {
            Ew::Inhabited(t) => Some(t.b()),
            Ew::UnverifiedOrVacuous => None,
        };
        fn th(x: &PS<Tr>) -> O<Btr<'_>> {
            x.as_established().map(Tr::b)
        }
        hash_admission_capability_core(
            dom,
            pfx,
            *p,
            k,
            a,
            x,
            *sp,
            c,
            sa.is_consumer_owned(),
            &sa.statement_blake3,
            &em.digest_blake3(),
            *ps,
            am.stack_mem_initial,
            ep,
            am.resource_observer,
            th(rv),
            fm.fields().map(th),
            fm.sb().map(Pb::digest_blake3),
            sa_.as_established()
                .map(|s| (s.spec_id, s.behavioral_spec_ref.b())),
            th(tm),
            eb.as_proven().map(Pb::digest_blake3),
            th(as_),
            th(ab),
            lk.as_ref().map(|l| (l.policy, l.theorem_ref.b())),
            &pb.digest_blake3(),
        )
    }
    /// ```compile_fail,E0308
    /// use noble_verify_core::*;
    /// let t: &TheoremRef = todo!();
    /// let _ = AdmissionCapability::from_verified_replay(todo!(), todo!(), ReleaseProfile::CompilationVerified, t);
    /// ```
    pub fn from_verified_replay(
        p: &Cp,
        e: &Re,
        rp: Rp,
        verified_theorem: &VerifiedTheoremRef,
    ) -> R<Self> {
        let Vt {
            theorem_ref: tr,
            replay_digest_blake3: rd,
        } = verified_theorem;
        verify_theorem_replay_authority_match(rd, &tr.2, &e.0.statement_authority.statement_blake3)
            .map_err(E::ke)?;
        p.authorize(e, rp)
    }
}
macro_rules! cap_wrapper {
    ($name:ident, $field:ident, $dom:expr) => {
        sealed_record! { pub struct $name(0 raw cap: Ac, 1 copy $field: B3) }
        delegate_getters!($name => 0 {
            const profile: Rp,
            fn identities: &Ei,
            fn execution_model: &Em,
            const proof_scope: Sc,
            fn adapter_meta: &Am,
            fn properties: &Ep,
            fn proven_bound: &Pb,
            const capability_blake3: B3,
        });
        impl $name {
            fn wrap(cap: &Ac) -> Self {
                Self(
                    cap.clone(),
                    cap.hash_with($dom, Some(cap.capability_blake3)),
                )
            }
        }
    };
}
cap_wrapper!(
    AdmissionSlotBinding,
    slot_binding_blake3,
    ADMISSION_SLOT_BINDING_DIGEST_DOMAIN
);
impl AdmissionSlotBinding {
    pub fn from_capability(cap: &Ac) -> R<Self> {
        Ok(Self::wrap(cap))
    }
}
cap_wrapper!(
    CallableCalleeWitness,
    callee_witness_blake3,
    CALLABLE_CALLEE_WITNESS_DIGEST_DOMAIN
);
impl CallableCalleeWitness {
    pub fn from_capability(cap: &Ac) -> R<Self> {
        check_callable_callee_profile_core(cap.profile).map_err(E::ke)?;
        cap.properties.final_memory.ok()?;
        Ok(Self::wrap(cap))
    }
}
