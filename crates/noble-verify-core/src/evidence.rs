#![forbid(unsafe_code)]
use crate::{
    lean_kernel_nostd::BinaryDeltaKernelReport as Bd, ports::CheckedExportReceipt as Cr, recipe::*,
    resource_bound::*,
};
use noble_pcc_elf_core::admission_core::*;
use noble_pcc_elf_core::tcb_parsers::cic_ev_wc_core as cw;
pub use noble_pcc_elf_core::tcb_parsers::cic_ev_wc_core::VerifiedEvidencePolicyWitness;
pub use noble_pcc_elf_core::tcb_parsers::evidence_admit_core::*;
pub type ProofScope = CoreEvidenceProofScope;
pub type SpecAgreementEvidence = cw::CoreSpecAgreementEvidence<Tr>;
pub type LeakagePolicyEvidence = cw::CoreLeakagePolicyEvidence<Tr>;
pub type EntryPreconditionWitness = cw::CoreEntryPreconditionWitness<Tr>;
pub type ExecutionModel = cw::CoreExecutionModel<Tr>;
pub type CallerVisibleMemoryObligations = cw::CoreCallerVisibleMemoryObligations<Tr, Pb>;
pub type AdapterSoundnessMeta = cw::CoreAdapterSoundnessMeta<Tr>;
pub type EstablishedProperties = cw::CoreEstablishedProperties<Tr, Pb, Rv>;
pub type EvidenceIdentities = cw::CoreEvidenceIdentities<String, Ca>;
define_coded_error!(AdmissionPolicyError);
use {
    AdapterSoundnessMeta as Am, AdmissionCapability as Ac, AdmissionPolicyError as E,
    AdmittedTargetModel as At, BorrowedTheoremRef as Btr, BridgeTransferredProperty as Bp,
    BridgedSourceModel as Bs, CallerVisibleMemoryObligations as Cm, ConsumerAdmissionPolicy as Cp,
    ConsumerAuthorityToken as Ca, EstablishedProperties as Ep, EvidenceIdentities as Ei,
    ExecutionModel as Em, ProofScope as Sc, ProvenBound as Pb, ReleaseProfile as Rp,
    ResearchEvidence as Re, ResourceEvidence as Rv, TheoremRef as Tr, TrustedBridgeRule as Tb,
    VerifiedTheoremRef as Vt,
};
type R<T = ()> = Result<T, E>;
sealed_record! {
    #[derive(PartialOrd, Ord, Hash)]
    pub struct TheoremRef(0 ref module: String => str, 1 ref theorem_name: String => str, 2 copy statement_blake3: B3)
}
impl cw::CoreTheoremRefView for Tr {
    im! {
        s;
        thm_module() -> &str => &s.0;
        thm_name() -> &str => &s.1;
        thm_stmt_b3() -> &B3 => &s.2;
        thm_eq(o: &Self) -> B => s == o;
        thm_clone() -> Self => s.clone();
        thm_borrowed() -> Btr<'_> => s.b();
    }
}
impl cw::CoreProvenBoundView<Tr> for Pb {
    im! {
        s;
        pb_is_stack_bytes() -> B => s.unit() == ResourceUnit::StackBytes;
        pb_model() -> &Em => s.execution_model();
        pb_digest_b3() -> B3 => s.digest_blake3();
        pb_policy_scalar() -> u64 => {
            let e = s.expr();
            cw::cic_bound_expr_policy_scalar(e.validate_no_placeholder().is_ok(), match *e { BoundExpr::Const(v) => Some(v), _ => None })
        };
        pb_eq(o: &Self) -> B => s == o;
        pb_clone() -> Self => s.clone();
    }
}
impl cw::CoreResourceEvidenceView<Pb> for Rv {
    fn rv_not_established() -> Self {
        Self::NotEstablished
    }
    im! {
        s;
        rv_is_established() -> B => *s != Self::NotEstablished;
        rv_as_proven() -> O<&Pb> => s.as_proven();
        rv_eq(o: &Self) -> B => s == o;
        rv_clone() -> Self => s.clone();
    }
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
    fn mk(
        m: &str,
        tn: &str,
        r: Result<(B3, VerifiedTheoremBindingWitness), &'static str>,
    ) -> R<Self> {
        let (replay_digest_blake3, w) = r.map_err(E::ke)?;
        Ok(Self {
            theorem_ref: Tr(m.into(), tn.into(), w.statement_blake3()),
            replay_digest_blake3,
        })
    }
    pub fn from_checked_export(r: &Cr, m: &str) -> R<Self> {
        let tn = r.theorem_name();
        Self::mk(
            m,
            tn,
            verify_and_hash_export_theorem_ref_core(
                r.checked_decls(),
                r.checked_theorems(),
                &r.export_blake3(),
                &r.theorem_type_blake3(),
                m.as_bytes(),
                tn.as_bytes(),
            ),
        )
    }
    pub fn from_binary_delta_report(r: &Bd, m: &str, s: B3) -> R<Self> {
        let (rt, mc) = r
            .target_root()
            .zip(r.meaning_closure_blake3())
            .ek(E_THEOREM_REF_UNVERIFIED_REPLAY)?;
        Self::mk(
            m,
            rt,
            verify_and_hash_delta_theorem_ref_core(
                r.delta_checked_decls(),
                r.delta_checked_theorems(),
                &r.base_closure_blake3(),
                &r.delta_payload_blake3(),
                &mc,
                &s,
                m.as_bytes(),
                rt.as_bytes(),
            ),
        )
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
pub_tup! {
    pub struct ConsumerAdmissionPolicy {
        admitted_models: S<At>, trusted_bridges: S<Tb>, required_pinned_spec_id: O<B3>,
        required_leakage_policy: O<LeakagePolicyKind>, required_checker_digest: B3,
        allow_bounded_domain: B, allowed_bounded_domain: O<u64>,
    }
}
der_c! { enum AuthorityKind { ConsumerOwned, UntrustedExternal } }
sealed_record! {
    #[derive(PartialOrd, Ord, Hash)]
    pub struct TrustedBridgeRule(0 copy source_model: Bs, 1 copy target_model: At, 2 copy bridge_theorem_digest: B3, 3 ref transferred_properties: S<Bp>)
}
impl cw::CoreBridgeRuleView<Tr> for Tb {
    im! {
        s;
        rule_matches(src: Bs, tgt: At, thm: &Tr) -> B => s.matches_bridge(src, tgt, thm);
        rule_transfers(p: Bp) -> B => s.transfers(p);
    }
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
        pub matches_bridge(src: Bs, tgt: At, thm: &Tr) -> B => cw::cic_verify_trusted_bridge_match(s.0, s.1, &s.2, src, tgt, &thm.2);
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
            statement_blake3: [0; 32],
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
        p.verify_for_new::<Tb>(i.kernel_name.len(), &em, &am)
            .map_err(E::ke)?;
        Ok(Self(i, em, ps, am, p))
    }
}
pub fn repackage_evidence(src: &Re, p: &PropertyProjection, meta: &Am) -> R<Re> {
    let proj = src
        .4
        .verify_and_project_repackage::<Tb>(p, &src.3, meta, src.0.kernel_name.len(), &src.1)
        .map_err(E::ke)?;
    Ok(ResearchEvidence(
        src.0.clone(),
        src.1.clone(),
        src.2,
        meta.clone(),
        proj,
    ))
}
pub fn verify_repackage_monotone(src: &Ep, tgt: &Ep) -> R {
    let _pw: VerifiedEvidencePolicyWitness = src.verify_repackage_monotone(tgt).map_err(E::ke)?;
    Ok(())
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
        Ca::mint_consumer_owned(cw::cic_verify_consumer_authority_mint(&s.required_checker_digest, &sb).map_err(E::ke)?)
    });
    pub fn authorize(&self, ev: &Re, profile: Rp) -> R<Ac> {
        let ((ms, brs, ps, rlp, rc, abd, abv), Re(ids, m, sc, am, pr)) = (self.tup(), ev);
        let (kn, _, _, isp, icd, isa) = ids.tup();
        let br = m
            .bridged()
            .and_then(|(s, t, b)| brs.iter().find(|r| r.matches_bridge(s, t, b)));
        let inp = pr
            .prepare_auth_input(
                m,
                am,
                br,
                rc,
                isp.as_ref(),
                ps.as_ref(),
                *rlp,
                profile,
                *sc,
                kn.len(),
                abv.unwrap_or(0),
                br.map_or(0, |r| r.3.iter().fold(0, |x, p| x | p.bit())),
                [
                    icd == rc,
                    isa.is_consumer_owned() && is_digest32_nonzero(&isa.statement_blake3),
                    *abd,
                    m.effective_admitted_model()
                        .is_some_and(|t| ms.contains(&t)),
                ],
            )
            .map_err(E::ke)?;
        admit_policy_decision(&inp).map_err(|e| map_core_err(e, &pr.final_memory))?;
        let pw = cw::cic_verify_evidence_policy_witness(&inp, *icd, isa.statement_blake3)
            .map_err(E::ke)?;
        let proven_bound = pr
            .execution_bound
            .as_proven()
            .cloned()
            .ek(E_ADMISSION_BOUND_REQUIRED)?;
        let mut cap = Ac {
            profile,
            identities: ids.clone(),
            execution_model: m.clone(),
            proof_scope: *sc,
            adapter_meta: am.clone(),
            properties: pr.clone(),
            proven_bound,
            capability_blake3: pw.checker_digest(),
        };
        cap.capability_blake3 = cap.hash_with(ADMISSION_CAPABILITY_DIGEST_DOMAIN, None);
        Ok(cap)
    }
}
fn map_core_err(err: AdmissionCoreError, fm: &Cm) -> E {
    if err == AdmissionCoreError::IncompleteFinalMemory {
        if let Err(c) = fm.ok_code() {
            return E::ke(c);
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
        pr.hash_cap_core(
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
            em,
            *ps,
            am,
            pb,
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
                Self(cap.clone(), cap.hash_with($dom, Some(cap.capability_blake3)))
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
        cap.properties.final_memory.ok_code().map_err(E::ke)?;
        Ok(Self::wrap(cap))
    }
}
