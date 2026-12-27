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
pub type AdmissionPolicyError = crate::recipe::CodedError<3>;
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
#[derive(PartialOrd, Ord, Hash)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TheoremRef(String, String, B3);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl TheoremRef {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn module(&self) -> &str {
        &self.0
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn theorem_name(&self) -> &str {
        &self.1
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn statement_blake3(&self) -> B3 {
        self.2
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl eo::Trv for Tr {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn thm_module(&self) -> &str {
        self.0.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn thm_name(&self) -> &str {
        self.1.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn thm_stmt_b3(&self) -> &B3 {
        &self.2
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn thm_eq(&self, o: &Self) -> B {
        self == o
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn thm_clone(&self) -> Self {
        self.clone()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn thm_borrowed(&self) -> Btr<'_> {
        self.b()
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl eo::Pbv<Tr> for Pb {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn pb_is_stack_bytes(&self) -> B {
        (self.unit() as u8) == (Ru::StackBytes as u8)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn pb_model(&self) -> &Em {
        self.execution_model()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn pb_digest_b3(&self) -> B3 {
        self.digest_blake3()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn pb_policy_scalar(&self) -> u64 {
        {
            let e = self.expr();
            let cv = match *e {
                Be::Const(v) => Some(v),
                _ => None,
            };
            eo::bound_scalar(e.validate_no_placeholder().is_ok(), cv)
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn pb_eq(&self, o: &Self) -> B {
        self == o
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn pb_clone(&self) -> Self {
        self.clone()
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl eo::Rvv<Pb> for Rv {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn rv_not_established() -> Self {
        Self::NotEstablished
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn rv_is_established(&self) -> B {
        *self != Self::NotEstablished
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn rv_as_proven(&self) -> O<&Pb> {
        self.as_proven()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn rv_eq(&self, o: &Self) -> B {
        self == o
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn rv_clone(&self) -> Self {
        self.clone()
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
use crate::recipe::map_ke;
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
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn as_theorem_ref(&self) -> &Tr {
        &self.theorem_ref
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn replay_digest_blake3(&self) -> B3 {
        self.replay_digest_blake3
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedTheoremRef {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn module(&self) -> &str {
        self.theorem_ref.module()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn theorem_name(&self) -> &str {
        self.theorem_ref.theorem_name()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn statement_blake3(&self) -> B3 {
        self.theorem_ref.statement_blake3()
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConsumerAdmissionPolicy {
    pub admitted_models: S<At>,
    pub trusted_bridges: S<Tb>,
    pub required_pinned_spec_id: O<B3>,
    pub required_leakage_policy: O<Lpk>,
    pub required_checker_digest: B3,
    pub allow_bounded_domain: B,
    pub allowed_bounded_domain: O<u64>,
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl ConsumerAdmissionPolicy {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(crate) fn tup(&self) -> (&S<At>, &S<Tb>, &O<B3>, &O<Lpk>, &B3, &B, &O<u64>) {
        let Self {
            admitted_models,
            trusted_bridges,
            required_pinned_spec_id,
            required_leakage_policy,
            required_checker_digest,
            allow_bounded_domain,
            allowed_bounded_domain,
        } = self;
        (
            admitted_models,
            trusted_bridges,
            required_pinned_spec_id,
            required_leakage_policy,
            required_checker_digest,
            allow_bounded_domain,
            allowed_bounded_domain,
        )
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum AuthorityKind {
    ConsumerOwned,
    UntrustedExternal,
}
#[derive(PartialOrd, Ord, Hash)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TrustedBridgeRule(Bs, At, B3, S<Bp>);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl TrustedBridgeRule {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn source_model(&self) -> Bs {
        self.0
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn target_model(&self) -> At {
        self.1
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn bridge_theorem_digest(&self) -> B3 {
        self.2
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn transferred_properties(&self) -> &S<Bp> {
        &self.3
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl eo::Brv<Tr> for Tb {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn rule_matches(&self, src: Bs, tgt: At, thm: &Tr) -> B {
        self.matches_bridge(src, tgt, thm)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn rule_transfers(&self, p: Bp) -> B {
        self.transfers(p)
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
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn transfers(&self, p: Bp) -> B {
        self.3.contains(&p)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn matches_bridge(&self, src: Bs, tgt: At, thm: &Tr) -> B {
        eo::br_match(self.0, self.1, &self.2, src, tgt, &thm.2)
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
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn is_consumer_owned(&self) -> B {
        match self.kind {
            Ak::ConsumerOwned => true,
            Ak::UntrustedExternal => false,
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn statement_blake3(&self) -> B3 {
        self.statement_blake3
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl eo::Atv for Ca {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn tok_is_consumer_owned(&self) -> B {
        self.is_consumer_owned()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn tok_stmt_b3(&self) -> B3 {
        self.statement_blake3
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResearchEvidence(Ei, Em, Sc, Am, Ep);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl ResearchEvidence {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn identities(&self) -> &Ei {
        &self.0
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn execution_model(&self) -> &Em {
        &self.1
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn proof_scope(&self) -> Sc {
        self.2
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn adapter_meta(&self) -> &Am {
        &self.3
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn properties(&self) -> &Ep {
        &self.4
    }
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
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl AdmissionCapability {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn profile(&self) -> Rp {
        self.profile
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn identities(&self) -> &Ei {
        &self.identities
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn execution_model(&self) -> &Em {
        &self.execution_model
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn proof_scope(&self) -> Sc {
        self.proof_scope
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn adapter_meta(&self) -> &Am {
        &self.adapter_meta
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn properties(&self) -> &Ep {
        &self.properties
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn proven_bound(&self) -> &Pb {
        &self.proven_bound
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn capability_blake3(&self) -> B3 {
        self.capability_blake3
    }
}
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
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdmissionSlotBinding {
    cap: Ac,
    slot_binding_blake3: B3,
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl AdmissionSlotBinding {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn slot_binding_blake3(&self) -> B3 {
        self.slot_binding_blake3
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn from_capability(cap: &Ac) -> R<Self> {
        Ok(Self {
            cap: cap.clone(),
            slot_binding_blake3: cap
                .wrap_dw(eo::Edk::SlotBinding, eo::DOM_SLOT)?
                .digest_blake3(),
        })
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl AdmissionSlotBinding {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn profile(&self) -> Rp {
        self.cap.profile()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn identities(&self) -> &Ei {
        self.cap.identities()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn execution_model(&self) -> &Em {
        self.cap.execution_model()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn proof_scope(&self) -> Sc {
        self.cap.proof_scope()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn adapter_meta(&self) -> &Am {
        self.cap.adapter_meta()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn properties(&self) -> &Ep {
        self.cap.properties()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn proven_bound(&self) -> &Pb {
        self.cap.proven_bound()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn capability_blake3(&self) -> B3 {
        self.cap.capability_blake3()
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CallableCalleeWitness {
    cap: Ac,
    callee_witness_blake3: B3,
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl CallableCalleeWitness {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn callee_witness_blake3(&self) -> B3 {
        self.callee_witness_blake3
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn from_capability(cap: &Ac) -> R<Self> {
        Ok(Self {
            cap: cap.clone(),
            callee_witness_blake3: cap
                .wrap_dw(eo::Edk::CallableCallee, eo::DOM_CALLEE)?
                .digest_blake3(),
        })
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl CallableCalleeWitness {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn profile(&self) -> Rp {
        self.cap.profile()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn identities(&self) -> &Ei {
        self.cap.identities()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn execution_model(&self) -> &Em {
        self.cap.execution_model()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn proof_scope(&self) -> Sc {
        self.cap.proof_scope()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn adapter_meta(&self) -> &Am {
        self.cap.adapter_meta()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn properties(&self) -> &Ep {
        self.cap.properties()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn proven_bound(&self) -> &Pb {
        self.cap.proven_bound()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn capability_blake3(&self) -> B3 {
        self.cap.capability_blake3()
    }
}
