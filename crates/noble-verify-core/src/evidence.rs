#![forbid(unsafe_code)]
use crate::{
    lean_kernel_nostd::BinaryDeltaKernelReport as Bd, ports::CheckedExportReceipt as Cr, recipe::*,
    resource_bound::*,
};
use noble_pcc_elf_core::tcb_parsers::v3_delta_ev_core::ev_ops as eo;
pub use noble_pcc_elf_core::tcb_parsers::{
    cic_ev_wc_core::VerifiedEvidencePolicyWitness, evidence_admit_core::*,
    v3_delta_ev_core::VerifiedEvidenceDigestWitness,
};
pub type ProofScope = CoreEvidenceProofScope;
pub type SpecAgreementEvidence = eo::Sae<Tr>;
pub type LeakagePolicyEvidence = eo::Lpe<Tr>;
pub type EntryPreconditionWitness = eo::Epw<Tr>;
pub type ExecutionModel = eo::Exm<Tr>;
pub type CallerVisibleMemoryObligations = eo::Cvm<Tr, Pb>;
pub type AdapterSoundnessMeta = eo::Asm<Tr>;
pub type EstablishedProperties = eo::Esp<Tr, Pb, Rv>;
pub type EvidenceIdentities = eo::Evi<String, Ca>;
define_coded_error!(AdmissionPolicyError);
use {
    AdapterSoundnessMeta as Am, AdmissionCapability as Ac, AdmissionPolicyError as E,
    AdmittedTargetModel as At, AuthorityKind as Ak, BorrowedTheoremRef as Btr, BoundExpr as Be,
    BridgeTransferredProperty as Bp, BridgedSourceModel as Bs, ConsumerAdmissionPolicy as Cp,
    ConsumerAuthorityToken as Ca, EstablishedProperties as Ep, EvidenceIdentities as Ei,
    ExecutionModel as Em, LeakagePolicyKind as Lpk, ProofScope as Sc, PropertyProjection as Pp,
    ProvenBound as Pb, ReleaseProfile as Rp, ResearchEvidence as Re, ResourceEvidence as Rv,
    ResourceUnit as Ru, TheoremRef as Tr, TrustedBridgeRule as Tb, VerifiedTheoremRef as Vt,
};
type R<T = ()> = Result<T, E>;
sealed_record! {
    #[derive(PartialOrd, Ord, Hash)]
    pub struct TheoremRef(0 ref module: String => str, 1 ref theorem_name: String => str, 2 copy statement_blake3: B3)
}
impl eo::Trv for Tr {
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
impl eo::Pbv<Tr> for Pb {
    im! {
        s;
        pb_is_stack_bytes() -> B => s.unit() == Ru::StackBytes;
        pb_model() -> &Em => s.execution_model();
        pb_digest_b3() -> B3 => s.digest_blake3();
        pb_policy_scalar() -> u64 => {
            let e = s.expr();
            eo::bound_scalar(e.validate_no_placeholder().is_ok(), match *e { Be::Const(v) => Some(v), _ => None })
        };
        pb_eq(o: &Self) -> B => s == o;
        pb_clone() -> Self => s.clone();
    }
}
impl eo::Rvv<Pb> for Rv {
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
        eo::chk_thm_ref(a.as_bytes(), b.as_bytes(), &sb).map_err(E::ke)?;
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
    fn mk(m: &str, tn: &str, r: Result<(B3, eo::Vtbw), &'static str>) -> R<Self> {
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
            eo::hash_exp_ref(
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
            .ek(eo::E_UNVER_REPLAY)?;
        Self::mk(
            m,
            rt,
            eo::hash_delta_ref(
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
        required_leakage_policy: O<Lpk>, required_checker_digest: B3,
        allow_bounded_domain: B, allowed_bounded_domain: O<u64>,
    }
}
der_c! { enum AuthorityKind { ConsumerOwned, UntrustedExternal } }
sealed_record! {
    #[derive(PartialOrd, Ord, Hash)]
    pub struct TrustedBridgeRule(0 copy source_model: Bs, 1 copy target_model: At, 2 copy bridge_theorem_digest: B3, 3 ref transferred_properties: S<Bp>)
}
impl eo::Brv<Tr> for Tb {
    im! {
        s;
        rule_matches(src: Bs, tgt: At, thm: &Tr) -> B => s.matches_bridge(src, tgt, thm);
        rule_transfers(p: Bp) -> B => s.transfers(p);
    }
}
impl Tb {
    pub fn new(s: Bs, t: At, d: B3, ps: S<Bp>) -> R<Self> {
        eo::chk_br_rule(&d, ps.len()).map_err(E::ke)?;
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
        pub matches_bridge(src: Bs, tgt: At, thm: &Tr) -> B => eo::br_match(s.0, s.1, &s.2, src, tgt, &thm.2);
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
            kind: Ak::UntrustedExternal,
            statement_blake3: [0; 32],
        }
    }
    pub(crate) fn mint_consumer_owned(sb: B3) -> R<Self> {
        Ok(Self {
            kind: Ak::ConsumerOwned,
            statement_blake3: eo::verify_tok(&sb).map_err(E::ke)?,
        })
    }
    cim! {
        s;
        pub is_consumer_owned() -> B => matches!(s.kind, Ak::ConsumerOwned);
        pub statement_blake3() -> B3 => s.statement_blake3;
    }
}
impl eo::Atv for Ca {
    im! {
        s;
        tok_is_consumer_owned() -> B => s.is_consumer_owned();
        tok_stmt_b3() -> B3 => s.statement_blake3;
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
pub fn repackage_evidence(src: &Re, p: &Pp, meta: &Am) -> R<Re> {
    let proj = src
        .4
        .verify_and_project_repackage::<Tb>(p, &src.3, meta, src.0.kernel_name.len(), &src.1)
        .map_err(E::ke)?;
    Ok(Re(src.0.clone(), src.1.clone(), src.2, meta.clone(), proj))
}
pub fn verify_repackage_monotone(src: &Ep, tgt: &Ep) -> R {
    let _pw: VerifiedEvidencePolicyWitness = src.verify_repackage_monotone(tgt).map_err(E::ke)?;
    Ok(())
}
impl Cp {
    pub fn strict(cd: B3) -> R<Self> {
        Ok(Self {
            admitted_models: S::from(eo::strict_pol(&cd).map_err(E::ke)?),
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
        Ca::mint_consumer_owned(eo::mint_auth(&s.required_checker_digest, &sb).map_err(E::ke)?)
    });
    pub fn authorize(&self, ev: &Re, profile: Rp) -> R<Ac> {
        let ((ms, brs, ps, rlp, rc, abd, abv), Re(ids, m, sc, am, pr)) = (self.tup(), ev);
        let br = m
            .bridged()
            .and_then(|(s, t, b)| brs.iter().find(|r| r.matches_bridge(s, t, b)));
        let bmask = br.map_or(0, |r| {
            eo::fold_br_mask(&r.3.iter().copied().collect::<V<_>>())
        });
        let in_m = m
            .effective_admitted_model()
            .is_some_and(|t| ms.contains(&t));
        let inp = eo::prep_auth(
            ids,
            &ids.kernel_name,
            m,
            *sc,
            am,
            pr,
            br,
            bmask,
            rc,
            ps.as_ref(),
            *rlp,
            profile,
            *abd,
            abv.unwrap_or(0),
            in_m,
        )
        .map_err(E::ke)?;
        let dec = eo::admit_policy_decision(&inp);
        let (pb, dw) = eo::fin_auth(&inp, dec, ids, &ids.kernel_name, m, *sc, am, pr, profile)
            .map_err(E::ke)?;
        Ok(Ac {
            profile,
            identities: ids.clone(),
            execution_model: m.clone(),
            proof_scope: *sc,
            adapter_meta: am.clone(),
            properties: pr.clone(),
            proven_bound: pb,
            capability_blake3: dw.digest_blake3(),
        })
    }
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
    fn wrap_dw(&self, k: eo::Edk, dom: &str) -> R<VerifiedEvidenceDigestWitness> {
        let Self {
            profile: p,
            identities: i,
            execution_model: m,
            proof_scope: s,
            adapter_meta: a,
            properties: pr,
            proven_bound: pb,
            capability_blake3: c,
        } = self;
        eo::wrap_cap(k, dom, *c, *p, i, &i.kernel_name, m, *s, a, pr, pb).map_err(E::ke)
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
        eo::chk_replay_auth(rd, &tr.2, &e.0.statement_authority.statement_blake3).map_err(E::ke)?;
        p.authorize(e, rp)
    }
}
macro_rules! cap_wrapper {
    ($name:ident, $field:ident, $kind:ident, $dom:expr) => {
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
            pub fn from_capability(cap: &Ac) -> R<Self> {
                Ok(Self(cap.clone(), cap.wrap_dw(eo::Edk::$kind, $dom)?.digest_blake3()))
            }
        }
    };
}
cap_wrapper!(
    AdmissionSlotBinding,
    slot_binding_blake3,
    SlotBinding,
    eo::DOM_SLOT
);
cap_wrapper!(
    CallableCalleeWitness,
    callee_witness_blake3,
    CallableCallee,
    eo::DOM_CALLEE
);
