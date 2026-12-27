#![forbid(unsafe_code)]
use crate::{
    lean_kernel_nostd::BinaryDeltaKernelReport as Bd, ports::CheckedExportReceipt as Cr, recipe::*,
    resource_bound::*,
};
use alloc::borrow::ToOwned;
use noble_pcc_elf_core::tcb_parsers::v3_delta_ev_core::ev_ops as eo;
pub use noble_pcc_elf_core::tcb_parsers::{
    cic_ev_wc_core::VerifiedEvidencePolicyWitness, evidence_admit_core::*,
    v3_delta_ev_core::VerifiedEvidenceDigestWitness,
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;
pub type ProofScope = CoreEvidenceProofScope;
pub type SpecAgreementEvidence = eo::Sae<Tr>;
pub type LeakagePolicyEvidence = eo::Lpe<Tr>;
pub type EntryPreconditionWitness = eo::Epw<Tr>;
pub type ExecutionModel = eo::Exm<Tr>;
pub type CallerVisibleMemoryObligations = eo::Cvm<Tr, Pb>;
pub type AdapterSoundnessMeta = eo::Asm<Tr>;
pub type EstablishedProperties = eo::Esp<Tr, Pb, Rv>;
pub type EvidenceIdentities = eo::Evi<String, Ca>;
define_coded_error!(@v AdmissionPolicyError);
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
    @v
    #[derive(PartialOrd, Ord, Hash)]
    pub struct TheoremRef(0 ref module: String => str, 1 ref theorem_name: String => str, 2 copy statement_blake3: B3)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl eo::Trv for Tr {
    im! {
        @v s;
        thm_module() -> &str => s.0.as_str();
        thm_name() -> &str => s.1.as_str();
        thm_stmt_b3() -> &B3 => &s.2;
        thm_eq(o: &Self) -> B => s == o;
        thm_clone() -> Self => s.clone();
        thm_borrowed() -> Btr<'_> => s.b();
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl eo::Pbv<Tr> for Pb {
    im! {
        @v s;
        pb_is_stack_bytes() -> B => (s.unit() as u8) == (Ru::StackBytes as u8);
        pb_model() -> &Em => s.execution_model();
        pb_digest_b3() -> B3 => s.digest_blake3();
        pb_policy_scalar() -> u64 => {
            let e = s.expr();
            let cv = match *e {
                Be::Const(v) => Some(v),
                _ => None,
            };
            eo::bound_scalar(e.validate_no_placeholder().is_ok(), cv)
        };
        pb_eq(o: &Self) -> B => s == o;
        pb_clone() -> Self => s.clone();
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl eo::Rvv<Pb> for Rv {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn rv_not_established() -> Self {
        Self::NotEstablished
    }
    im! {
        @v s;
        rv_is_established() -> B => *s != Self::NotEstablished;
        rv_as_proven() -> O<&Pb> => s.as_proven();
        rv_eq(o: &Self) -> B => s == o;
        rv_clone() -> Self => s.clone();
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Tr {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn new(m: impl Into<String>, tn: impl Into<String>, sb: B3) -> R<Self> {
        let (a, b) = (m.into(), tn.into());
        match eo::chk_thm_ref(a.as_str().as_bytes(), b.as_str().as_bytes(), &sb) {
            Ok(()) => Ok(Self(a, b, sb)),
            Err(c) => Err(E::ke(c)),
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn from_checked_export(r: &Cr, m: &str) -> R<Self> {
        Ok(Vt::from_checked_export(r, m)?.theorem_ref)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn from_binary_delta_report(r: &Bd, m: &str, s: B3) -> R<Self> {
        Ok(Vt::from_binary_delta_report(r, m, s)?.theorem_ref)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(crate) fn b(&self) -> Btr<'_> {
        Btr {
            module: self.0.as_str(),
            theorem_name: self.1.as_str(),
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
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct VerifiedTheoremRef {
    theorem_ref: TheoremRef,
    replay_digest_blake3: [u8; 32],
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn map_ke<T>(r: Result<T, &'static str>) -> R<T> {
    match r {
        Ok(v) => Ok(v),
        Err(c) => Err(E::ke(c)),
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Vt {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn mk(m: &str, tn: &str, r: Result<(B3, eo::Vtbw), &'static str>) -> R<Self> {
        let (replay_digest_blake3, w) = map_ke(r)?;
        Ok(Self {
            theorem_ref: Tr(m.to_owned(), tn.to_owned(), w.statement_blake3()),
            replay_digest_blake3,
        })
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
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
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn from_binary_delta_report(r: &Bd, m: &str, s: B3) -> R<Self> {
        let (rt, mc) = match (r.target_root(), r.meaning_closure_blake3()) {
            (Some(rt), Some(mc)) => (rt, mc),
            _ => return Err(E::ke(eo::E_UNVER_REPLAY)),
        };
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
        @v s;
        pub as_theorem_ref() -> &Tr => &s.theorem_ref;
        pub replay_digest_blake3() -> B3 => s.replay_digest_blake3;
    }
}
delegate_getters!(@v VerifiedTheoremRef => theorem_ref {
    fn module: &str,
    fn theorem_name: &str,
    const statement_blake3: B3,
});
pub_tup! {
    @v
    pub struct ConsumerAdmissionPolicy {
        admitted_models: S<At>, trusted_bridges: S<Tb>, required_pinned_spec_id: O<B3>,
        required_leakage_policy: O<Lpk>, required_checker_digest: B3,
        allow_bounded_domain: B, allowed_bounded_domain: O<u64>,
    }
}
der_c! { @v enum AuthorityKind { ConsumerOwned, UntrustedExternal } }
sealed_record! {
    @v
    #[derive(PartialOrd, Ord, Hash)]
    pub struct TrustedBridgeRule(0 copy source_model: Bs, 1 copy target_model: At, 2 copy bridge_theorem_digest: B3, 3 ref transferred_properties: S<Bp>)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl eo::Brv<Tr> for Tb {
    im! {
        @v s;
        rule_matches(src: Bs, tgt: At, thm: &Tr) -> B => s.matches_bridge(src, tgt, thm);
        rule_transfers(p: Bp) -> B => s.transfers(p);
    }
}
impl Tb {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn new(s: Bs, t: At, d: B3, ps: S<Bp>) -> R<Self> {
        match eo::chk_br_rule(&d, ps.len()) {
            Ok(()) => Ok(Self(s, t, d, ps)),
            Err(c) => Err(E::ke(c)),
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn full_transfer(s: Bs, t: At, d: B3) -> R<Self> {
        let req = Bp::required_for_profile(Rp::SecretHandlingExecution);
        let mut ps: S<Bp> = S::new();
        let mut i: U = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= req@.len(), decreases req@.len() - i))]
        while i < req.len() {
            ps.insert(req[i]);
            i = i + 1;
        }
        Self::new(s, t, d, ps)
    }
    im! {
        @v s;
        pub transfers(p: Bp) -> B => s.3.contains(&p);
        pub matches_bridge(src: Bs, tgt: At, thm: &Tr) -> B => eo::br_match(s.0, s.1, &s.2, src, tgt, &thm.2);
    }
}
/// ```compile_fail,E0451
/// use noble_verify_core::*;
/// let _ = ConsumerAuthorityToken { kind: todo!(), statement_blake3: [7; 32] };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConsumerAuthorityToken {
    kind: AuthorityKind,
    statement_blake3: [u8; 32],
}
impl Ca {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn untrusted_external() -> Self {
        Self {
            kind: Ak::UntrustedExternal,
            statement_blake3: [0; 32],
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(crate) fn mint_consumer_owned(sb: B3) -> R<Self> {
        match eo::verify_tok(&sb) {
            Ok(statement_blake3) => Ok(Self {
                kind: Ak::ConsumerOwned,
                statement_blake3,
            }),
            Err(c) => Err(E::ke(c)),
        }
    }
    cim! {
        @v s;
        pub is_consumer_owned() -> B => match s.kind { Ak::ConsumerOwned => true, Ak::UntrustedExternal => false };
        pub statement_blake3() -> B3 => s.statement_blake3;
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl eo::Atv for Ca {
    im! {
        @v s;
        tok_is_consumer_owned() -> B => s.is_consumer_owned();
        tok_stmt_b3() -> B3 => s.statement_blake3;
    }
}
sealed_record! {
    @v
    pub struct ResearchEvidence(
        0 ref identities: Ei, 1 ref execution_model: Em, 2 copy proof_scope: Sc,
        3 ref adapter_meta: Am, 4 ref properties: Ep,
    )
}
impl Re {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn new(i: Ei, em: Em, ps: Sc, am: Am, p: Ep) -> R<Self> {
        match p.verify_for_new::<Tb>(i.kernel_name.as_str().len(), &em, &am) {
            Ok(()) => Ok(Self(i, em, ps, am, p)),
            Err(c) => Err(E::ke(c)),
        }
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn repackage_evidence(src: &Re, p: &Pp, meta: &Am) -> R<Re> {
    let proj = match src.4.verify_and_project_repackage::<Tb>(
        p,
        &src.3,
        meta,
        src.0.kernel_name.as_str().len(),
        &src.1,
    ) {
        Ok(v) => v,
        Err(c) => return Err(E::ke(c)),
    };
    Ok(Re(src.0.clone(), src.1.clone(), src.2, meta.clone(), proj))
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_repackage_monotone(src: &Ep, tgt: &Ep) -> R {
    match src.verify_repackage_monotone(tgt) {
        Ok(_pw) => Ok(()),
        Err(c) => Err(E::ke(c)),
    }
}
impl Cp {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn strict(cd: B3) -> R<Self> {
        let arr = map_ke(eo::strict_pol(&cd))?;
        let mut admitted_models: S<At> = S::new();
        admitted_models.insert(arr[0]);
        admitted_models.insert(arr[1]);
        admitted_models.insert(arr[2]);
        Ok(Self {
            admitted_models,
            trusted_bridges: S::new(),
            required_pinned_spec_id: None,
            required_leakage_policy: None,
            required_checker_digest: cd,
            allow_bounded_domain: false,
            allowed_bounded_domain: None,
        })
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn with_trusted_bridge(self, r: Tb) -> Self {
        let mut s = self;
        s.trusted_bridges.insert(r);
        s
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn mint_verified_authority(&self, sb: B3) -> R<Ca> {
        match eo::mint_auth(&self.required_checker_digest, &sb) {
            Ok(d) => Ca::mint_consumer_owned(d),
            Err(c) => Err(E::ke(c)),
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn authorize(&self, ev: &Re, profile: Rp) -> R<Ac> {
        let ((ms, brs, ps, rlp, rc, abd, abv), Re(ids, m, sc, am, pr)) = (self.tup(), ev);
        let mut br: O<&Tb> = None;
        if let Some((s, t, b)) = m.bridged() {
            let mut it = brs.iter();
            let mut rem = brs.len();
            #[cfg_attr(verus_keep_ghost, verus_spec(decreases rem))]
            while rem > 0 {
                match next_item(&mut it) {
                    Some(r) => {
                        if r.matches_bridge(s, t, b) {
                            br = Some(r);
                            break;
                        }
                        rem = rem - 1;
                    }
                    None => break,
                }
            }
        }
        let bmask = match br {
            Some(r) => {
                let mut pv: V<Bp> = V::new();
                let mut it = r.3.iter();
                let mut rem = r.3.len();
                #[cfg_attr(verus_keep_ghost, verus_spec(decreases rem))]
                while rem > 0 {
                    match next_item(&mut it) {
                        Some(p) => {
                            pv.push(*p);
                            rem = rem - 1;
                        }
                        None => break,
                    }
                }
                eo::fold_br_mask(pv.as_slice())
            }
            None => 0,
        };
        let in_m = match m.effective_admitted_model() {
            Some(t) => ms.contains(&t),
            None => false,
        };
        let ab_val = match *abv {
            Some(v) => v,
            None => 0,
        };
        let inp = match eo::prep_auth(
            ids,
            ids.kernel_name.as_str(),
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
            ab_val,
            in_m,
        ) {
            Ok(v) => v,
            Err(c) => return Err(E::ke(c)),
        };
        let dec = eo::admit_policy_decision(&inp);
        let (pb, dw) = match eo::fin_auth(
            &inp,
            dec,
            ids,
            ids.kernel_name.as_str(),
            m,
            *sc,
            am,
            pr,
            profile,
        ) {
            Ok(v) => v,
            Err(c) => return Err(E::ke(c)),
        };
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
#[cfg_attr(verus_keep_ghost, verus_verify)]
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
impl_getters!(@v AdmissionCapability {
    copy profile: Rp, ref identities: Ei, ref execution_model: Em, copy proof_scope: Sc,
    ref adapter_meta: Am, ref properties: Ep, ref proven_bound: Pb, copy capability_blake3: B3,
});
impl Ac {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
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
        match eo::wrap_cap(k, dom, *c, *p, i, i.kernel_name.as_str(), m, *s, a, pr, pb) {
            Ok(w) => Ok(w),
            Err(code) => Err(E::ke(code)),
        }
    }
    /// ```compile_fail,E0308
    /// use noble_verify_core::*;
    /// let t: &TheoremRef = todo!();
    /// let _ = AdmissionCapability::from_verified_replay(todo!(), todo!(), ReleaseProfile::CompilationVerified, t);
    /// ```
    #[cfg_attr(verus_keep_ghost, verus_verify)]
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
        match eo::chk_replay_auth(rd, &tr.2, &e.0.statement_authority.statement_blake3) {
            Ok(()) => {}
            Err(c) => return Err(E::ke(c)),
        }
        p.authorize(e, rp)
    }
}
macro_rules! cap_wrapper {
    ($name:ident, $field:ident, $kind:ident, $dom:expr) => {
        sealed_record! { @v pub struct $name(0 raw cap: Ac, 1 copy $field: B3) }
        delegate_getters!(@v $name => 0 {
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
            #[cfg_attr(verus_keep_ghost, verus_verify)]
            pub fn from_capability(cap: &Ac) -> R<Self> {
                let w = cap.wrap_dw(eo::Edk::$kind, $dom)?;
                Ok(Self(cap.clone(), w.digest_blake3()))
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
