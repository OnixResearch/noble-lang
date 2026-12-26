#![forbid(unsafe_code)]
use crate::{
    lean_kernel_nostd::BinaryDeltaKernelReport as Bd, option_b_dag::t::*,
    ports::CheckedExportReceipt as Cr, pqc_lms::ct_root_eq as ceq, recipe::*, resource_bound::*,
};
use noble_pcc_elf_core::admission_core::*;
pub_strs!(
    EXECUTION_MODEL_DIGEST_DOMAIN => D_EM = "noble-execution-model-digest/v1",
    ADMISSION_CAPABILITY_DIGEST_DOMAIN => D_AC = "noble-admission-capability-digest/v1",
    ADMISSION_SLOT_BINDING_DIGEST_DOMAIN => D_SB = "noble-admission-slot-binding-digest/v1",
    CALLABLE_CALLEE_WITNESS_DIGEST_DOMAIN => D_CW = "noble-callable-callee-witness-digest/v1",
    VERIFIED_THEOREM_REF_EXPORT_DOMAIN => D_VX = "noble-verified-theorem-ref-export/v1",
    VERIFIED_THEOREM_REF_DELTA_DOMAIN => D_VD = "noble-verified-theorem-ref-delta/v1",
);
pub_codes!(
    E_ADAPTER_ZEROED_STACK_ASSUMPTION => ZS,
    E_ADAPTER_VACUOUS_ENTRY_PRECONDITION => VP,
    E_ADAPTER_UNCONSTRAINED_RESOURCE_OBSERVER => UR,
    E_ADAPTER_WIDENED_GUARANTEE => WD,
    E_ADMISSION_BOUND_REQUIRED => BR,
    E_ADMISSION_MODEL_ONLY_NOT_ADMITTED => MO,
    E_ADMISSION_STATEMENT_NOT_CONSUMER_OWNED => SC,
    E_ADMISSION_CHECKER_DIGEST_MISMATCH => CM,
    E_ADMISSION_MISSING_RETURN_VALUE => RV,
    E_ADMISSION_MISSING_ACCESS_SAFETY => AS,
    E_ADMISSION_MISSING_ABI_RESTORATION => AB,
    E_ADMISSION_MISSING_TERMINATION => TM,
    E_ADMISSION_MISSING_SPEC_AGREEMENT => SA,
    E_ADMISSION_SPEC_ID_MISMATCH => SI,
    E_ADMISSION_INCOMPLETE_FINAL_MEMORY => FM,
    E_ADMISSION_MISSING_LEAKAGE_POLICY => LP,
    E_ADMISSION_LEAKAGE_POLICY_MISMATCH => LM,
    E_ADMISSION_PROFILE_TOO_WEAK_FOR_CALLEE => PW,
    E_EVIDENCE_BOUND_MODEL_MISMATCH => BM,
    E_EVIDENCE_STACK_BOUND_WRONG_UNIT => SU,
    E_EVIDENCE_INVALID_IDENTIFIER => ID,
    E_THEOREM_REF_INVALID => TI,
    E_THEOREM_REF_UNVERIFIED_REPLAY => UP,
    E_ADMISSION_UNTRUSTED_BRIDGE => UB,
    E_ADMISSION_BRIDGE_PROPERTY_NOT_TRANSFERRED => BP,
    E_ADMISSION_BOUNDED_DOMAIN_REJECTED => BD,
    E_POLICY_CHECKER_DIGEST_REQUIRED => CR,
    E_ADMISSION_STACK_BOUND_MODEL_MISMATCH => SM,
);
define_coded_error!(AdmissionPolicyError);
use {
    AdapterSoundnessMeta as Am, AdmissionCapability as Ac, AdmissionPolicyError as E,
    AdmittedTargetModel as At, BridgeTransferredProperty as Bp, BridgedSourceModel as Bs,
    CallerVisibleMemoryObligations as Cm, ConsumerAdmissionPolicy as Cp,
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
    pub struct TheoremRef(
        0 ref module: String => str,
        1 ref theorem_name: String => str,
        2 copy statement_blake3: B3,
    )
}
impl Hi for Tr {
    fn hi(&self, h: &mut H) {
        h.ls(&self.0).ls(&self.1).u(&self.2);
    }
}
impl Tr {
    pub fn new(m: impl Into<String>, tn: impl Into<String>, sb: B3) -> R<Self> {
        let (a, b) = (m.into(), tn.into());
        ck!(
            nz32(&sb) && is_ascii_graphic_ident(&a) && is_ascii_graphic_ident(&b),
            TI
        );
        Ok(Self(a, b, sb))
    }
    pub fn from_checked_export(r: &Cr, m: &str) -> R<Self> {
        Ok(Vt::from_checked_export(r, m)?.theorem_ref)
    }
    pub fn from_binary_delta_report(r: &Bd, m: &str, s: B3) -> R<Self> {
        Ok(Vt::from_binary_delta_report(r, m, s)?.theorem_ref)
    }
}
fn vtr_mk(
    d: U,
    t: U,
    a: &B3,
    b: &B3,
    dom: &str,
    m: &str,
    n: &str,
    sb: B3,
    f: impl FnOnce(&mut H),
) -> R<(Tr, B3)> {
    ck!(d != 0 && t != 0 && nz32(a) && nz32(b), UP);
    let tr = Tr::new(m, n, sb)?;
    let mut h = H::dom(dom);
    f(&mut h);
    let rd = h.hi(&tr).fin();
    Ok((tr, rd))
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
        let (eb, tb, cd, ct) = (
            r.export_blake3(),
            r.theorem_type_blake3(),
            r.checked_decls(),
            r.checked_theorems(),
        );
        let (theorem_ref, replay_digest_blake3) =
            vtr_mk(cd, ct, &eb, &tb, D_VX, m, r.theorem_name(), tb, |h| {
                h.bs(&[&eb, &tb]).u64s(&[cd as u64, ct as u64]);
            })?;
        Ok(Self {
            theorem_ref,
            replay_digest_blake3,
        })
    }
    pub fn from_binary_delta_report(r: &Bd, m: &str, s: B3) -> R<Self> {
        let (bb, db) = (r.base_closure_blake3(), r.delta_payload_blake3());
        let (root, mc) = r.target_root().zip(r.meaning_closure_blake3()).ek(UP)?;
        let (theorem_ref, replay_digest_blake3) = vtr_mk(
            r.delta_checked_decls(),
            r.delta_checked_theorems(),
            &bb,
            &db,
            D_VD,
            m,
            root,
            s,
            |h| {
                h.bs(&[&bb, &db, &mc, &s]);
            },
        )?;
        Ok(Self {
            theorem_ref,
            replay_digest_blake3,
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
der_eq! {
    pub enum PropertyStatus<T> {
        Established(T),
        NotEstablished,
    }
}
impl<T> PS<T> {
    cim! {
        s;
        ok() -> B => matches!(s, Self::Established(_));
        pub is_established() -> B => s.ok();
    }
    im!(s; pub as_established() -> O<&T> => match s { Self::Established(v) => Some(v), Self::NotEstablished => None });
    fn proj(&self, c: Pc) -> Self
    where
        T: Clone,
    {
        if c == Pc::Keep {
            self.clone()
        } else {
            Self::NotEstablished
        }
    }
}
macro_rules! def_mem_obligations {
    ($($f:ident : $i:literal),+ $(,)?) => {
        der_eq! {
            pub struct CallerVisibleMemoryObligations {
                $(pub $f: PS<Tr>,)+
                pub stack_bound: PS<Pb>,
            }
        }
        impl Cm {
            pub const fn none_established() -> Self {
                Self { $($f: PS::NotEstablished,)+ stack_bound: PS::NotEstablished }
            }
            im! {
                s;
                fields() -> [(&'static str, &PS<Tr>); 6] => {
                    let Self { $($f,)+ stack_bound: _ } = s;
                    [$((stringify!($f), $f),)+]
                };
                proj(cs: [Pc; 7]) -> Self => {
                    let Self { $($f,)+ stack_bound } = s;
                    Self { $($f: $f.proj(cs[$i]),)+ stack_bound: stack_bound.proj(cs[6]) }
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
macro_rules! def_projection {
    ($($f:ident),+ $(,)?) => {
        der_c! {
            pub struct PropertyProjection {
                $(pub $f: Pc,)+
            }
        }
        impl Pp {
            pub const fn keep_all() -> Self {
                Self { $($f: Pc::Keep,)+ }
            }
            fn arr(self) -> [Pc; 14] {
                let Self { $($f,)+ } = self;
                [$($f,)+]
            }
        }
    };
}
def_projection!(
    return_value,
    final_memory_output_bytes,
    final_memory_preservation,
    final_memory_private_frame,
    final_memory_stack_safety,
    final_memory_return_slot,
    final_memory_region_disjointness,
    final_memory_stack_bound,
    spec_agreement,
    termination,
    execution_bound,
    access_safety,
    abi_restoration,
    leakage,
);
pub_tup! {
    pub struct SpecAgreementEvidence { spec_id: B3, behavioral_spec_ref: Tr }
    pub struct LeakagePolicyEvidence { policy: Lk, theorem_ref: Tr }
    pub struct AdapterSoundnessMeta {
        stack_mem_initial: Si,
        entry_precondition: Ew,
        resource_observer: Rk,
    }
    pub struct EstablishedProperties {
        return_value: PS<Tr>,
        final_memory: Cm,
        spec_agreement: PS<Sa>,
        termination: PS<Tr>,
        execution_bound: Rv,
        access_safety: PS<Tr>,
        abi_restoration: PS<Tr>,
        leakage: O<Lp>,
    }
    pub struct EvidenceIdentities {
        kernel_name: String,
        artifact_blake3: B3,
        source_ssa_blake3: B3,
        spec_id: O<B3>,
        checker_digest: B3,
        statement_authority: Ca,
    }
    pub struct ConsumerAdmissionPolicy {
        admitted_models: S<At>,
        trusted_bridges: S<Tb>,
        required_pinned_spec_id: O<B3>,
        required_leakage_policy: O<Lk>,
        required_checker_digest: B3,
        allow_bounded_domain: B,
        allowed_bounded_domain: O<u64>,
    }
}
impl Hi for Sa {
    fn hi(&self, h: &mut H) {
        let (id, b) = self.tup();
        h.u(id).hi(b);
    }
}
impl Hi for Lp {
    fn hi(&self, h: &mut H) {
        let (p, t) = self.tup();
        h.hl(p.as_str(), t);
    }
}
impl Hi for Cm {
    fn hi(&self, h: &mut H) {
        for (l, p) in self.fields() {
            hp(h, l.as_bytes(), p);
        }
        h.u(b"stack_bound")
            .oh(self.sb().map(Pb::digest_blake3).as_ref());
    }
}
impl Cm {
    im! {
        s;
        sb() -> O<&Pb> => s.stack_bound.as_established();
        pub validate_units() -> R => { ck!(s.sb().is_none_or(|b| b.unit() == ResourceUnit::StackBytes), SU); Ok(()) };
        ok() -> R => {
            s.validate_units()?;
            ck!(s.fields().iter().all(|(_, p)| p.ok()) && s.stack_bound.ok(), FM);
            Ok(())
        };
        pub check_complete_for_callable_callee() -> R => s.ok();
    }
}
str_enum! {
    pub enum LeakagePolicyKind {
        ConstantTimeControlAndAddress => "ct_control_and_address",
        ConstantTimeFullMicroarchFence => "ct_full_microarch_fence",
    }
}
impl Lk {
    cim!(val s; pub(crate) observer_and_rank() -> (u8, u8) => match s {
        Self::ConstantTimeControlAndAddress => (1, 1),
        Self::ConstantTimeFullMicroarchFence => (2, 2),
    });
}
der_c! {
    pub enum StackInitialStateAssumption { ArbitraryStackMem0, Zeroed }
    pub enum ResourceObserverKind { ConcreteComputable, ExistentialPeakOrSteps }
    pub enum ProjectionChoice { Keep, Drop }
    enum AuthorityKind { ConsumerOwned, UntrustedExternal }
}
der_eq! {
    pub enum EntryPreconditionWitness {
        Inhabited(Tr),
        UnverifiedOrVacuous,
    }
}
impl Hi for Am {
    fn hi(&self, h: &mut H) {
        let (sm, ep, ro) = self.tup();
        let o = match ep {
            Ew::Inhabited(t) => Some(t),
            Ew::UnverifiedOrVacuous => None,
        };
        h.fl(*sm == Si::ArbitraryStackMem0)
            .oh(o)
            .fl(*ro == Rk::ConcreteComputable);
    }
}
impl Am {
    im!(s; pub validate() -> R => {
        let (sm, ep, ro) = s.tup();
        ck!(*sm != Si::Zeroed, ZS);
        ck!(*ep != Ew::UnverifiedOrVacuous, VP);
        ck!(*ro != Rk::ExistentialPeakOrSteps, UR);
        Ok(())
    });
}
impl Hi for Ep {
    fn hi(&self, h: &mut H) {
        let (rv, fm, sa, tm, eb, as_, ab, lk) = self.tup();
        hp(h, b"return_value", rv);
        h.hi(fm).u(b"spec_agreement").oh(sa.as_established());
        hp(h, b"termination", tm);
        h.u(b"execution_bound")
            .oh(eb.as_proven().map(Pb::digest_blake3).as_ref());
        hp(h, b"access_safety", as_);
        hp(h, b"abi_restoration", ab);
        h.u(b"leakage").oh(lk.as_ref());
    }
}
str_enum! {
    pub enum BridgedSourceModel { NobleRegionMachine => "noble_region_machine" }
}
str_enum! {
    pub enum AdmittedTargetModel {
        X86_64StoreWorld => "x86_64_store_world",
        X86_64RegAllocLinked => "x86_64_regalloc_linked",
        X86_64NativeAdmitted => "x86_64_native_admitted",
    }
}
str_enum! {
    pub enum BridgeTransferredProperty {
        ReturnValue => "return_value",
        AccessSafety => "access_safety",
        AbiRestoration => "abi_restoration",
        Termination => "termination",
        SpecAgreement => "spec_agreement",
        FinalMemory => "final_memory",
        ResourceAccounting => "resource_accounting",
        Leakage => "leakage",
    }
}
impl Bp {
    cim!(val s; bit() -> u32 => [
        PROP_RETURN_VALUE, PROP_ACCESS_SAFETY, PROP_ABI_RESTORATION, PROP_TERMINATION,
        PROP_SPEC_AGREEMENT, PROP_FINAL_MEMORY, PROP_RESOURCE_ACCOUNTING, PROP_LEAKAGE,
    ][s as U]);
    pub const fn required_for_profile(p: Rp) -> &'static [Self] {
        use Bp::*;
        const ALL: [Bp; 8] = [
            ReturnValue,
            AccessSafety,
            AbiRestoration,
            Termination,
            ResourceAccounting,
            SpecAgreement,
            FinalMemory,
            Leakage,
        ];
        ALL.split_at(5 + p as U).0
    }
}
sealed_record! {
    #[derive(PartialOrd, Ord, Hash)]
    pub struct TrustedBridgeRule(
        0 copy source_model: Bs,
        1 copy target_model: At,
        2 copy bridge_theorem_digest: B3,
        3 ref transferred_properties: S<Bp>,
    )
}
impl Tb {
    pub fn new(s: Bs, t: At, d: B3, ps: S<Bp>) -> R<Self> {
        ck!(nz32(&d), TI);
        ck!(!ps.is_empty(), BP);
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
            let Self(sm, tm, d, _) = s;
            *sm == src && *tm == tgt && nz32(d) && *d == thm.2
        };
    }
}
der_eq! {
    pub enum ExecutionModel {
        NobleRegionMachine,
        X86_64StoreWorld,
        X86_64RegAllocLinked,
        X86_64NativeAdmitted,
        BridgedToAdmitted {
            source_model: Bs,
            target_model: At,
            bridge_theorem: Tr,
        },
    }
}
impl Em {
    cim! {
        s;
        split() -> (O<At>, O<(Bs, At, &Tr)>) => {
            use Em::*;
            match s {
                NobleRegionMachine => (None, None),
                X86_64StoreWorld => (Some(At::X86_64StoreWorld), None),
                X86_64RegAllocLinked => (Some(At::X86_64RegAllocLinked), None),
                X86_64NativeAdmitted => (Some(At::X86_64NativeAdmitted), None),
                BridgedToAdmitted { source_model: a, target_model: t, bridge_theorem: b } => (None, Some((*a, *t, b))),
            }
        };
        bridged() -> O<(Bs, At, &Tr)> => s.split().1;
        pub label() -> &'static str => match s.eam() { Some(t) => t.as_str(), None => "noble_region_machine" };
        pub is_model_only() -> B => matches!(s, Self::NobleRegionMachine);
        pub as_direct_bridged_source() -> O<Bs> => if s.is_model_only() { Some(Bs::NobleRegionMachine) } else { None };
        pub as_direct_admitted_target() -> O<At> => s.split().0;
        pub(crate) eam() -> O<At> => match s.split() { (Some(t), _) | (_, Some((_, t, _))) => Some(t), _ => None };
        pub effective_admitted_model() -> O<At> => s.eam();
    }
    im! {
        s;
        matches_structural(o: &Self, src: B) -> B => match s.bridged() {
            Some((_, t, _)) => (src || !o.is_model_only())
                && (o == s || o.split().0 == Some(t) || (src && o.is_model_only())),
            None => s == o,
        };
        matches_model(m: &Self, tb: O<&Tb>, stk: B) -> B => {
            let ok = s.bridged().is_none_or(|(a, t, b)| tb.is_some_and(|r| {
                r.matches_bridge(a, t, b) && r.transfers(Bp::ResourceAccounting) && (!stk || r.transfers(Bp::FinalMemory))
            }));
            ok && s.matches_structural(m, !stk)
        };
        pub matches_bound_model(o: &Self, tb: O<&Tb>) -> B => s.matches_model(o, tb, false);
        pub matches_stack_bound_model(o: &Self, tb: O<&Tb>) -> B => s.matches_model(o, tb, true);
        pub digest_blake3() -> B3 => {
            let mut h = H::dom(D_EM);
            match s.split() {
                (_, Some((a, t, b))) => h.b(4).css(&[a.as_str(), t.as_str()]).hi(b).fin(),
                (d, None) => h.b(d.map_or(0, |t| t as u8 + 1)).fin(),
            }
        };
    }
}
der_c! {
    #[derive(PartialOrd, Ord, Hash)]
    pub enum ProofScope {
        UnboundedSymbolic,
        BoundedDomain { max_input_measure: u64 },
    }
}
impl Hi for Sc {
    fn hi(&self, h: &mut H) {
        match *self {
            Self::UnboundedSymbolic => {
                h.b(0);
            }
            Self::BoundedDomain {
                max_input_measure: m,
            } => {
                h.b(1).u64(m);
            }
        }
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
impl Hi for Ca {
    fn hi(&self, h: &mut H) {
        let Self {
            kind,
            statement_blake3: b,
        } = self;
        h.fl(*kind == AuthorityKind::ConsumerOwned).u(b);
    }
}
impl Ca {
    pub const fn untrusted_external() -> Self {
        Self {
            kind: AuthorityKind::UntrustedExternal,
            statement_blake3: [0u8; 32],
        }
    }
    pub(crate) fn mint_consumer_owned(sb: B3) -> R<Self> {
        ck!(nz32(&sb), SC);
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
impl Hi for Ei {
    fn hi(&self, h: &mut H) {
        let (k, a, x, sp, c, sa) = self.tup();
        h.ls(k).bs(&[a, x]).oh(sp.as_ref()).u(c).hi(sa);
    }
}
impl Ei {
    im!(s; validate() -> R => { ck!(!s.kernel_name.is_empty(), ID); Ok(()) });
}
sealed_record! {
    pub struct ResearchEvidence(
        0 ref identities: Ei,
        1 ref execution_model: Em,
        2 copy proof_scope: Sc,
        3 ref adapter_meta: Am,
        4 ref properties: Ep,
    )
}
impl Re {
    pub fn new(i: Ei, em: Em, ps: Sc, am: Am, p: Ep) -> R<Self> {
        i.validate()?;
        am.validate()?;
        p.final_memory.validate_units()?;
        let ok = |x: O<&Pb>, s| x.is_none_or(|b| em.matches_structural(b.execution_model(), s));
        ck!(ok(p.execution_bound.as_proven(), true), BM);
        ck!(ok(p.final_memory.sb(), false), SM);
        Ok(Self(i, em, ps, am, p))
    }
}
pub fn repackage_evidence(src: &Re, p: &Pp, meta: &Am) -> R<Re> {
    meta.validate()?;
    src.3.validate()?;
    let [pr, f0, f1, f2, f3, f4, f5, f6, ps, pt, pb, pa, pabi, pl] = p.arr();
    let ((rv, fm, sa, tm, eb, as_, ab, lk), k) = (src.4.tup(), Pc::Keep);
    let proj = Ep {
        return_value: rv.proj(pr),
        final_memory: fm.proj([f0, f1, f2, f3, f4, f5, f6]),
        spec_agreement: sa.proj(ps),
        termination: tm.proj(pt),
        execution_bound: if pb == k {
            eb.clone()
        } else {
            Rv::NotEstablished
        },
        access_safety: as_.proj(pa),
        abi_restoration: ab.proj(pabi),
        leakage: lk.clone().filter(|_| pl == k),
    };
    verify_repackage_monotone(&src.4, &proj)?;
    Re::new(src.0.clone(), src.1.clone(), src.2, meta.clone(), proj)
}
pub fn verify_repackage_monotone(src: &Ep, tgt: &Ep) -> R {
    let ((sr, sfm, ss, st, sb, sa, sab, sl), (tr, tfm, ts, tt, tb, ta, tab, tl)) =
        (src.tup(), tgt.tup());
    [(sr, tr), (st, tt), (sa, ta), (sab, tab)]
        .into_iter()
        .chain(
            sfm.fields()
                .into_iter()
                .zip(tfm.fields())
                .map(|(a, b)| (a.1, b.1)),
        )
        .try_for_each(|(s, t)| chk_mono(s, t))?;
    chk_mono(&sfm.stack_bound, &tfm.stack_bound)?;
    chk_mono(ss, ts)?;
    ck!(
        (*tb == Rv::NotEstablished || sb == tb) && (tl.is_none() || sl == tl),
        WD
    );
    Ok(())
}
fn chk_mono<T: PartialEq>(s: &PS<T>, t: &PS<T>) -> R {
    ck!(*t == PS::NotEstablished || s == t, WD);
    Ok(())
}
str_enum! {
    pub enum ReleaseProfile,
    parse E,
    ID,
    "release profile" {
        CompilationVerified => "compilation_verified",
        SpecVerified => "spec_verified",
        CallableCallee => "callable_callee",
        SecretHandlingExecution => "secret_handling_execution",
    }
}
impl Rp {
    cim!(val s; to_core() -> CoreReleaseProfile => {
        use CoreReleaseProfile as C;
        [C::CompilationVerified, C::SpecVerified, C::CallableCallee, C::SecretHandlingExecution][s as U]
    });
}
impl Cp {
    pub fn strict(cd: B3) -> R<Self> {
        use At::*;
        ck!(nz32(&cd), CR);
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
        ck!(nz32(&s.required_checker_digest), CR);
        Ca::mint_consumer_owned(sb)
    });
    pub fn authorize(&self, ev: &Re, profile: Rp) -> R<Ac> {
        use {CoreExecutionModelKind as CK, CoreProofScope as CS};
        let ((ms, brs, ps, rlp, rc, abd, abv), Re(ids, m, sc, am, pr)) = (self.tup(), ev);
        let (_, _, _, isp, icd, isa) = ids.tup();
        ck!(nz32(rc), CR);
        ids.validate()?;
        am.validate()?;
        pr.final_memory.validate_units()?;
        let tma = m.eam().is_some_and(|t| ms.contains(&t));
        let (mk, br) = match m.bridged() {
            Some((s, t, b)) => (
                CK::BridgedToAdmitted,
                brs.iter().find(|r| r.matches_bridge(s, t, b)),
            ),
            None => (
                if m.is_model_only() {
                    CK::ModelOnly
                } else {
                    CK::DirectAdmitted
                },
                None,
            ),
        };
        let (rv, fm, sa, tm, eb, as_, ab, lk) = pr.tup();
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
        let (hlp, (eo, er)) = lk
            .as_ref()
            .map_or((false, (0, 0)), |l| (true, l.policy.observer_and_rank()));
        let (ro, rr) = rlp.map_or((eo, 1), Lk::observer_and_rank);
        admit_policy_decision(&AdmissionPolicyInput {
            profile: profile.to_core(),
            checker_digest_nonzero: true,
            checker_digest_matches: icd == rc,
            consumer_owned_statement: isa.is_consumer_owned() && nz32(&isa.statement_blake3),
            proof_scope: match *sc {
                Sc::UnboundedSymbolic => CS::UnboundedSymbolic,
                Sc::BoundedDomain { max_input_measure } => CS::BoundedDomain { max_input_measure },
            },
            allow_bounded_domain: *abd,
            allowed_bounded_domain: abv.unwrap_or(0),
            model_kind: mk,
            target_model_admitted: tma,
            bridge_registered: br.is_some(),
            bridge_transferred_mask: br.map_or(0, |r| r.3.iter().fold(0, |x, p| x | p.bit())),
            has_proven_bound: hpb,
            bound_sample_value: bsv,
            bound_model_matches: bmm,
            stack_bound_model_matches: fm
                .sb()
                .is_none_or(|sb| m.matches_stack_bound_model(sb.execution_model(), br)),
            has_return_value: rv.ok(),
            has_access_safety: as_.ok(),
            has_abi_restoration: ab.ok(),
            has_termination: tm.ok(),
            has_spec_agreement: hsa,
            spec_id_matches: sim,
            has_complete_final_memory: fm.ok().is_ok(),
            has_leakage_policy: hlp,
            required_leakage_observer: ro,
            evidence_leakage_observer: eo,
            required_leakage_rank: rr,
            evidence_leakage_rank: er,
        })
        .map_err(|e| map_core_err(e, fm))?;
        let proven_bound = eb.as_proven().cloned().ek(BR)?;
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
        cap.capability_blake3 = H::dom(D_AC).hi(&cap).fin();
        Ok(cap)
    }
}
fn map_core_err(err: AdmissionCoreError, fm: &Cm) -> E {
    use AdmissionCoreError::*;
    if err == IncompleteFinalMemory {
        if let Err(e) = fm.ok() {
            return e;
        }
    }
    E::ke(match err {
        CheckerDigestRequired => CR,
        StatementNotConsumerOwned => SC,
        CheckerDigestMismatch => CM,
        BoundedDomainRejected => BD,
        ModelNotAdmitted => MO,
        UntrustedBridge => UB,
        BridgePropertyNotTransferred => BP,
        BoundModelMismatch => BM,
        BoundRequired | BoundPlaceholderForbidden | BoundOverflow | PlaceholderSentinel => BR,
        StackBoundModelMismatch => SM,
        MissingReturnValue => RV,
        MissingAccessSafety => AS,
        MissingAbiRestoration => AB,
        MissingTermination => TM,
        MissingSpecAgreement => SA,
        SpecIdMismatch => SI,
        IncompleteFinalMemory => FM,
        MissingLeakagePolicy => LP,
        LeakageObserverMismatch | LeakagePolicyWeakened | LeakageDeclassificationEscalation => LM,
    })
}
fn hp(h: &mut H, l: &[u8], s: &PS<Tr>) {
    h.u(l).oh(s.as_established());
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
    copy profile: Rp,
    ref identities: Ei,
    ref execution_model: Em,
    copy proof_scope: Sc,
    ref adapter_meta: Am,
    ref properties: Ep,
    ref proven_bound: Pb,
    copy capability_blake3: B3,
});
impl Hi for Ac {
    fn hi(&self, h: &mut H) {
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
        h.ls(p.as_str())
            .hi(i)
            .u(&em.digest_blake3())
            .hi(ps)
            .hi(am)
            .hi(pr)
            .u(&pb.digest_blake3());
    }
}
impl Ac {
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
        ck!(
            nz32(rd) && nz32(&tr.2) && ceq(&tr.2, &e.0.statement_authority.statement_blake3),
            UP
        );
        p.authorize(e, rp)
    }
}
macro_rules! cap_wrapper {
    ($name:ident, $field:ident, $dom:expr) => {
        sealed_record! {
            pub struct $name(
                0 raw cap: Ac,
                1 copy $field: B3,
            )
        }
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
                    H::dom($dom).u(&cap.capability_blake3).hi(cap).fin(),
                )
            }
        }
    };
}
cap_wrapper!(AdmissionSlotBinding, slot_binding_blake3, D_SB);
impl AdmissionSlotBinding {
    pub fn from_capability(cap: &Ac) -> R<Self> {
        Ok(Self::wrap(cap))
    }
}
cap_wrapper!(CallableCalleeWitness, callee_witness_blake3, D_CW);
impl CallableCalleeWitness {
    pub fn from_capability(cap: &Ac) -> R<Self> {
        ck!(
            matches!(
                cap.profile,
                Rp::CallableCallee | Rp::SecretHandlingExecution
            ),
            PW
        );
        cap.properties.final_memory.ok()?;
        Ok(Self::wrap(cap))
    }
}
