#![forbid(unsafe_code)]
use crate::{recipe::*, resource_bound::*};
use alloc::{collections::BTreeSet as BSet, string::String};
use noble_pcc_elf_core::admission_core::*;
macro_rules! estrs {
    ($($a:ident : $n:ident = $v:literal),* $(,)?) => {
        $(pub const $n: &str = $v; const $a: &str = $n;)*
    };
}
estrs!(
    D_EM: EXECUTION_MODEL_DIGEST_DOMAIN = "noble-execution-model-digest/v1",
    D_AC: ADMISSION_CAPABILITY_DIGEST_DOMAIN = "noble-admission-capability-digest/v1",
    D_SB: ADMISSION_SLOT_BINDING_DIGEST_DOMAIN = "noble-admission-slot-binding-digest/v1",
    D_CW: CALLABLE_CALLEE_WITNESS_DIGEST_DOMAIN = "noble-callable-callee-witness-digest/v1",
    D_VX: VERIFIED_THEOREM_REF_EXPORT_DOMAIN = "noble-verified-theorem-ref-export/v1",
    D_VD: VERIFIED_THEOREM_REF_DELTA_DOMAIN = "noble-verified-theorem-ref-delta/v1",
);
macro_rules! ecodes {
    ($($a:ident = $c:ident),* $(,)?) => {
        $(pub const $c: &str = stringify!($c); const $a: &str = $c;)*
    };
}
ecodes!(
    E_ZS = E_ADAPTER_ZEROED_STACK_ASSUMPTION,
    E_VP = E_ADAPTER_VACUOUS_ENTRY_PRECONDITION,
    E_UR = E_ADAPTER_UNCONSTRAINED_RESOURCE_OBSERVER,
    E_WD = E_ADAPTER_WIDENED_GUARANTEE,
    E_BR = E_ADMISSION_BOUND_REQUIRED,
    E_MO = E_ADMISSION_MODEL_ONLY_NOT_ADMITTED,
    E_SC = E_ADMISSION_STATEMENT_NOT_CONSUMER_OWNED,
    E_CM = E_ADMISSION_CHECKER_DIGEST_MISMATCH,
    E_RV = E_ADMISSION_MISSING_RETURN_VALUE,
    E_AS = E_ADMISSION_MISSING_ACCESS_SAFETY,
    E_AB = E_ADMISSION_MISSING_ABI_RESTORATION,
    E_TM = E_ADMISSION_MISSING_TERMINATION,
    E_SA = E_ADMISSION_MISSING_SPEC_AGREEMENT,
    E_SI = E_ADMISSION_SPEC_ID_MISMATCH,
    E_FM = E_ADMISSION_INCOMPLETE_FINAL_MEMORY,
    E_LP = E_ADMISSION_MISSING_LEAKAGE_POLICY,
    E_LM = E_ADMISSION_LEAKAGE_POLICY_MISMATCH,
    E_PW = E_ADMISSION_PROFILE_TOO_WEAK_FOR_CALLEE,
    E_BM = E_EVIDENCE_BOUND_MODEL_MISMATCH,
    E_SU = E_EVIDENCE_STACK_BOUND_WRONG_UNIT,
    E_ID = E_EVIDENCE_INVALID_IDENTIFIER,
    E_TI = E_THEOREM_REF_INVALID,
    E_URP = E_THEOREM_REF_UNVERIFIED_REPLAY,
    E_UB = E_ADMISSION_UNTRUSTED_BRIDGE,
    E_BP = E_ADMISSION_BRIDGE_PROPERTY_NOT_TRANSFERRED,
    E_BD = E_ADMISSION_BOUNDED_DOMAIN_REJECTED,
    E_CR = E_POLICY_CHECKER_DIGEST_REQUIRED,
    E_SM = E_ADMISSION_STACK_BOUND_MODEL_MISMATCH,
);
define_coded_error!(AdmissionPolicyError, fn aerr);
type APE = AdmissionPolicyError;
type B3 = [u8; 32];
type R<T> = Result<T, APE>;
type O<T> = Option<T>;
type Tr = TheoremRef;
type Vtr = VerifiedTheoremRef;
type Cmo = CallerVisibleMemoryObligations;
type Pp = PropertyProjection;
type Sae = SpecAgreementEvidence;
type Lpe = LeakagePolicyEvidence;
type Asm = AdapterSoundnessMeta;
type Ep = EstablishedProperties;
type Eid = EvidenceIdentities;
type Cap = ConsumerAdmissionPolicy;
type Lpk = LeakagePolicyKind;
type Sis = StackInitialStateAssumption;
type Epw = EntryPreconditionWitness;
type Rok = ResourceObserverKind;
type Pc = ProjectionChoice;
type Bsm = BridgedSourceModel;
type Atm = AdmittedTargetModel;
use BridgeTransferredProperty as Btp;
type Tbr = TrustedBridgeRule;
type Em = ExecutionModel;
type Psc = ProofScope;
type Cat = ConsumerAuthorityToken;
type Re = ResearchEvidence;
type Rp = ReleaseProfile;
type Ac = AdmissionCapability;
type Pb = ProvenBound;
type Rve = ResourceEvidence;
macro_rules! ac {
    ($c:expr, $k:expr) => {
        ensure!($c, aerr($k, ""))
    };
}
macro_rules! c_enums {
    ($($v:vis enum $t:ident { $($x:ident),+ $(,)? })+) => {
        $(#[derive(Clone, Copy, Debug, PartialEq, Eq)] $v enum $t { $($x),+ })+
    };
}
sealed_record! {
    #[derive(PartialOrd, Ord, Hash)]
    pub struct TheoremRef {
        ref module: String => str,
        ref theorem_name: String => str,
        copy statement_blake3: B3,
    }
}
impl Tr {
    pub fn new(m: impl Into<String>, tn: impl Into<String>, sb: B3) -> R<Self> {
        let (module, theorem_name) = (m.into(), tn.into());
        ac!(
            nz32(&sb) && is_ascii_graphic_ident(&module) && is_ascii_graphic_ident(&theorem_name),
            E_TI
        );
        Ok(Self {
            module,
            theorem_name,
            statement_blake3: sb,
        })
    }
    pub fn from_checked_export(r: &crate::ports::CheckedExportReceipt, m: &str) -> R<Self> {
        Ok(Vtr::from_checked_export(r, m)?.theorem_ref)
    }
    pub fn from_binary_delta_report(
        r: &crate::lean_kernel_nostd::BinaryDeltaKernelReport,
        m: &str,
        s: B3,
    ) -> R<Self> {
        Ok(Vtr::from_binary_delta_report(r, m, s)?.theorem_ref)
    }
    pub(crate) fn hash_into(&self, h: &mut H) {
        let Self {
            module: m,
            theorem_name: t,
            statement_blake3: s,
        } = self;
        h.ls(m).ls(t).u(s);
    }
    pub(crate) fn hash_labeled(&self, h: &mut H, l: &str) {
        h.ls(l);
        self.hash_into(h);
    }
}
/// ```compile_fail,E0451
/// use noble_verify_core::evidence::{TheoremRef, VerifiedTheoremRef}; fn forge(tr: TheoremRef) -> VerifiedTheoremRef { VerifiedTheoremRef { theorem_ref: tr, replay_digest_blake3: [0x11u8; 32] } }
/// ```
#[doc = "```compile_fail,E0308\nuse noble_verify_core::evidence::{TheoremRef, VerifiedTheoremRef}; fn needs_verified(_: &VerifiedTheoremRef) {} fn unverified(t: &TheoremRef) { needs_verified(t); }\n```"]
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct VerifiedTheoremRef {
    theorem_ref: TheoremRef,
    replay_digest_blake3: [u8; 32],
}
impl Vtr {
    fn fin(dom: &str, tr: Tr, f: impl FnOnce(&mut H)) -> Self {
        let mut h = H::dom(dom);
        f(&mut h);
        tr.hash_into(&mut h);
        Self {
            theorem_ref: tr,
            replay_digest_blake3: h.fin(),
        }
    }
    pub fn from_checked_export(r: &crate::ports::CheckedExportReceipt, m: &str) -> R<Self> {
        let (eb, tb, cd, ct) = (
            r.export_blake3(),
            r.theorem_type_blake3(),
            r.checked_decls(),
            r.checked_theorems(),
        );
        ac!(cd != 0 && ct != 0 && nz32(&eb) && nz32(&tb), E_URP);
        Ok(Self::fin(D_VX, Tr::new(m, r.theorem_name(), tb)?, |h| {
            h.bs(&[&eb, &tb]).u64s(&[cd as u64, ct as u64]);
        }))
    }
    pub fn from_binary_delta_report(
        r: &crate::lean_kernel_nostd::BinaryDeltaKernelReport,
        m: &str,
        s: B3,
    ) -> R<Self> {
        let (bb, db) = (r.base_closure_blake3(), r.delta_payload_blake3());
        ac!(
            r.delta_checked_decls() != 0
                && r.delta_checked_theorems() != 0
                && nz32(&bb)
                && nz32(&db),
            E_URP
        );
        let (root, mc) = r
            .target_root()
            .zip(r.meaning_closure_blake3())
            .ok_or_else(|| aerr(E_URP, ""))?;
        Ok(Self::fin(D_VD, Tr::new(m, root, s)?, |h| {
            h.bs(&[&bb, &db, &mc, &s]);
        }))
    }
    pub const fn as_theorem_ref(&self) -> &Tr {
        &self.theorem_ref
    }
    pub const fn replay_digest_blake3(&self) -> B3 {
        self.replay_digest_blake3
    }
}
delegate_getters!(VerifiedTheoremRef => theorem_ref {
    fn module: &str,
    fn theorem_name: &str,
    const statement_blake3: B3,
});
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PropertyStatus<T> {
    Established(T),
    NotEstablished,
}
use PropertyStatus as PS;
impl<T> PS<T> {
    pub const fn is_established(&self) -> bool {
        matches!(self, Self::Established(_))
    }
    pub fn as_established(&self) -> O<&T> {
        match self {
            Self::Established(v) => Some(v),
            Self::NotEstablished => None,
        }
    }
    fn proj(&self, c: Pc) -> Self
    where
        T: Clone,
    {
        match c {
            Pc::Keep => self.clone(),
            Pc::Drop => Self::NotEstablished,
        }
    }
}
macro_rules! def_mem_obligations {
    ($($f:ident : $i:literal),+ $(,)?) => {
        #[derive(Clone, Debug, PartialEq, Eq)]
        pub struct CallerVisibleMemoryObligations {
            $(pub $f: PS<Tr>,)+
            pub stack_bound: PS<Pb>,
        }
        impl Cmo {
            pub const fn none_established() -> Self {
                Self { $($f: PS::NotEstablished,)+ stack_bound: PS::NotEstablished }
            }
            fn fields(&self) -> [(&'static str, &PS<Tr>); 6] {
                let Self { $($f,)+ stack_bound: _ } = self;
                [$((stringify!($f), $f),)+]
            }
            fn proj(&self, cs: [Pc; 7]) -> Self {
                let Self { $($f,)+ stack_bound } = self;
                Self { $($f: $f.proj(cs[$i]),)+ stack_bound: stack_bound.proj(cs[6]) }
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
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub struct PropertyProjection { $(pub $f: Pc,)+ }
        impl Pp {
            pub const fn keep_all() -> Self { Self { $($f: Pc::Keep,)+ } }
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
pub_structs! {
    pub struct SpecAgreementEvidence { spec_id: B3, behavioral_spec_ref: Tr }
    pub struct LeakagePolicyEvidence { policy: Lpk, theorem_ref: Tr }
    pub struct AdapterSoundnessMeta {
        stack_mem_initial: Sis,
        entry_precondition: Epw,
        resource_observer: Rok,
    }
    pub struct EstablishedProperties {
        return_value: PS<Tr>,
        final_memory: Cmo,
        spec_agreement: PS<Sae>,
        termination: PS<Tr>,
        execution_bound: Rve,
        access_safety: PS<Tr>,
        abi_restoration: PS<Tr>,
        leakage: O<Lpe>,
    }
    pub struct EvidenceIdentities {
        kernel_name: String,
        artifact_blake3: B3,
        source_ssa_blake3: B3,
        spec_id: O<B3>,
        checker_digest: B3,
        statement_authority: Cat,
    }
    pub struct ConsumerAdmissionPolicy {
        admitted_models: BSet<Atm>,
        trusted_bridges: BSet<Tbr>,
        required_pinned_spec_id: O<B3>,
        required_leakage_policy: O<Lpk>,
        required_checker_digest: B3,
        allow_bounded_domain: bool,
        allowed_bounded_domain: O<u64>,
    }
}
impl Cmo {
    fn sb(&self) -> O<&Pb> {
        self.stack_bound.as_established()
    }
    pub fn validate_units(&self) -> R<()> {
        ac!(
            self.sb()
                .is_none_or(|b| b.unit() == ResourceUnit::StackBytes),
            E_SU
        );
        Ok(())
    }
    pub fn check_complete_for_callable_callee(&self) -> R<()> {
        self.validate_units()?;
        ac!(
            self.fields().iter().all(|(_, p)| p.is_established())
                && self.stack_bound.is_established(),
            E_FM
        );
        Ok(())
    }
    fn hash_into(&self, h: &mut H) {
        for (l, p) in self.fields() {
            hprop(h, l.as_bytes(), p);
        }
        h.u(b"stack_bound")
            .opt32(self.sb().map(Pb::digest_blake3).as_ref());
    }
}
str_enum! {
    pub enum LeakagePolicyKind {
        ConstantTimeControlAndAddress => "ct_control_and_address",
        ConstantTimeFullMicroarchFence => "ct_full_microarch_fence",
    }
}
impl Lpk {
    pub(crate) const fn observer_and_rank(self) -> (u8, u8) {
        match self {
            Self::ConstantTimeControlAndAddress => (1, 1),
            Self::ConstantTimeFullMicroarchFence => (2, 2),
        }
    }
}
c_enums! {
    pub enum StackInitialStateAssumption { ArbitraryStackMem0, Zeroed }
    pub enum ResourceObserverKind { ConcreteComputable, ExistentialPeakOrSteps }
    pub enum ProjectionChoice { Keep, Drop }
    enum AuthorityKind { ConsumerOwned, UntrustedExternal }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EntryPreconditionWitness {
    Inhabited(Tr),
    UnverifiedOrVacuous,
}
impl Asm {
    pub fn validate(&self) -> R<()> {
        let Self {
            stack_mem_initial: sm,
            entry_precondition: ep,
            resource_observer: ro,
        } = self;
        ac!(!matches!(sm, Sis::Zeroed), E_ZS);
        ac!(!matches!(ep, Epw::UnverifiedOrVacuous), E_VP);
        ac!(!matches!(ro, Rok::ExistentialPeakOrSteps), E_UR);
        Ok(())
    }
    fn hash_into(&self, h: &mut H) {
        let Self {
            stack_mem_initial: sm,
            entry_precondition: ep,
            resource_observer: ro,
        } = self;
        h.b(u8::from(matches!(sm, Sis::ArbitraryStackMem0)))
            .opt(
                match ep {
                    Epw::Inhabited(tr) => Some(tr),
                    Epw::UnverifiedOrVacuous => None,
                },
                |h, tr| tr.hash_into(h),
            )
            .b(u8::from(matches!(ro, Rok::ConcreteComputable)));
    }
}
impl Ep {
    fn unpack(
        &self,
    ) -> (
        &PS<Tr>,
        &Cmo,
        &PS<Sae>,
        &PS<Tr>,
        &Rve,
        &PS<Tr>,
        &PS<Tr>,
        &O<Lpe>,
    ) {
        let Self {
            return_value: rv,
            final_memory: fm,
            spec_agreement: sa,
            termination: tm,
            execution_bound: eb,
            access_safety: as_,
            abi_restoration: ab,
            leakage: lk,
        } = self;
        (rv, fm, sa, tm, eb, as_, ab, lk)
    }
    fn hash_into(&self, h: &mut H) {
        let (rv, fm, sa, tm, eb, as_, ab, lk) = self.unpack();
        hprop(h, b"return_value", rv);
        fm.hash_into(h);
        h.u(b"spec_agreement").opt(
            sa.as_established(),
            |h,
             Sae {
                 spec_id: s,
                 behavioral_spec_ref: b,
             }| {
                h.u(s);
                b.hash_into(h);
            },
        );
        hprop(h, b"termination", tm);
        h.u(b"execution_bound")
            .opt32(eb.as_proven().map(Pb::digest_blake3).as_ref());
        hprop(h, b"access_safety", as_);
        hprop(h, b"abi_restoration", ab);
        h.u(b"leakage").opt(
            lk.as_ref(),
            |h,
             Lpe {
                 policy: p,
                 theorem_ref: t,
             }| t.hash_labeled(h, p.as_str()),
        );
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
impl Btp {
    const fn bit(self) -> u32 {
        [
            PROP_RETURN_VALUE,
            PROP_ACCESS_SAFETY,
            PROP_ABI_RESTORATION,
            PROP_TERMINATION,
            PROP_SPEC_AGREEMENT,
            PROP_FINAL_MEMORY,
            PROP_RESOURCE_ACCOUNTING,
            PROP_LEAKAGE,
        ][self as usize]
    }
    pub const fn required_for_profile(p: Rp) -> &'static [Self] {
        use Btp::*;
        const ALL: [Btp; 8] = [
            ReturnValue,
            AccessSafety,
            AbiRestoration,
            Termination,
            ResourceAccounting,
            SpecAgreement,
            FinalMemory,
            Leakage,
        ];
        ALL.split_at(match p {
            Rp::CompilationVerified => 5,
            Rp::SpecVerified => 6,
            Rp::CallableCallee => 7,
            Rp::SecretHandlingExecution => 8,
        })
        .0
    }
}
sealed_record! {
    #[derive(PartialOrd, Ord, Hash)]
    pub struct TrustedBridgeRule {
        copy source_model: Bsm,
        copy target_model: Atm,
        copy bridge_theorem_digest: B3,
        ref transferred_properties: BSet<Btp>,
    }
}
impl Tbr {
    pub fn new(s: Bsm, t: Atm, d: B3, ps: BSet<Btp>) -> R<Self> {
        ac!(nz32(&d), E_TI);
        ac!(!ps.is_empty(), E_BP);
        Ok(Self {
            source_model: s,
            target_model: t,
            bridge_theorem_digest: d,
            transferred_properties: ps,
        })
    }
    pub fn full_transfer(s: Bsm, t: Atm, d: B3) -> R<Self> {
        Self::new(
            s,
            t,
            d,
            Btp::required_for_profile(Rp::SecretHandlingExecution)
                .iter()
                .copied()
                .collect(),
        )
    }
    pub fn transfers(&self, p: Btp) -> bool {
        self.transferred_properties.contains(&p)
    }
    pub fn matches_bridge(&self, s: Bsm, t: Atm, thm: &Tr) -> bool {
        let Self {
            source_model: sm,
            target_model: tm,
            bridge_theorem_digest: d,
            transferred_properties: _,
        } = self;
        *sm == s && *tm == t && nz32(d) && *d == thm.statement_blake3()
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExecutionModel {
    NobleRegionMachine,
    X86_64StoreWorld,
    X86_64RegAllocLinked,
    X86_64NativeAdmitted,
    BridgedToAdmitted {
        source_model: Bsm,
        target_model: Atm,
        bridge_theorem: Tr,
    },
}
macro_rules! mm_fns {
    ($($m:ident : $s:expr),+ $(,)?) => {
        $(pub fn $m(&self, o: &Self, tb: O<&Tbr>) -> bool { self.matches_model(o, tb, $s) })+
    };
}
impl Em {
    const fn bridged(&self) -> O<(Bsm, Atm, &Tr)> {
        match self {
            Self::BridgedToAdmitted {
                source_model: s,
                target_model: t,
                bridge_theorem: b,
            } => Some((*s, *t, b)),
            Self::NobleRegionMachine
            | Self::X86_64StoreWorld
            | Self::X86_64RegAllocLinked
            | Self::X86_64NativeAdmitted => None,
        }
    }
    pub const fn label(&self) -> &'static str {
        match self.effective_admitted_model() {
            Some(t) => t.as_str(),
            None => "noble_region_machine",
        }
    }
    pub const fn is_model_only(&self) -> bool {
        matches!(self, Self::NobleRegionMachine)
    }
    pub const fn as_direct_bridged_source(&self) -> O<Bsm> {
        match self {
            Self::NobleRegionMachine => Some(Bsm::NobleRegionMachine),
            _ => None,
        }
    }
    pub const fn as_direct_admitted_target(&self) -> O<Atm> {
        match self {
            Self::X86_64StoreWorld => Some(Atm::X86_64StoreWorld),
            Self::X86_64RegAllocLinked => Some(Atm::X86_64RegAllocLinked),
            Self::X86_64NativeAdmitted => Some(Atm::X86_64NativeAdmitted),
            _ => None,
        }
    }
    pub const fn effective_admitted_model(&self) -> O<Atm> {
        match self.bridged() {
            Some((_, t, _)) => Some(t),
            None => self.as_direct_admitted_target(),
        }
    }
    fn matches_structural(&self, o: &Self, allow_src: bool) -> bool {
        match self.bridged() {
            Some((s, t, _)) => {
                (allow_src || !o.is_model_only())
                    && (o == self
                        || o.as_direct_admitted_target() == Some(t)
                        || (allow_src && o.as_direct_bridged_source() == Some(s)))
            }
            None => self == o,
        }
    }
    fn matches_model(&self, m: &Self, tb: O<&Tbr>, stack: bool) -> bool {
        let ok = self.bridged().is_none_or(|(s, t, b)| {
            tb.is_some_and(|r| {
                r.matches_bridge(s, t, b)
                    && r.transfers(Btp::ResourceAccounting)
                    && (!stack || r.transfers(Btp::FinalMemory))
            })
        });
        ok && self.matches_structural(m, !stack)
    }
    mm_fns!(matches_bound_model: false, matches_stack_bound_model: true);
    pub fn digest_blake3(&self) -> B3 {
        let mut h = H::dom(D_EM);
        let tag = match self {
            Self::NobleRegionMachine => 0,
            Self::X86_64StoreWorld => 1,
            Self::X86_64RegAllocLinked => 2,
            Self::X86_64NativeAdmitted => 3,
            Self::BridgedToAdmitted {
                source_model: s,
                target_model: t,
                bridge_theorem: b,
            } => {
                h.b(4).cs(s.as_str()).cs(t.as_str());
                b.hash_into(&mut h);
                return h.fin();
            }
        };
        h.b(tag).fin()
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ProofScope {
    UnboundedSymbolic,
    BoundedDomain { max_input_measure: u64 },
}
impl Psc {
    fn hash_into(self, h: &mut H) {
        match self {
            Self::UnboundedSymbolic => {
                h.b(0);
            }
            Self::BoundedDomain { max_input_measure } => {
                h.b(1).u64(max_input_measure);
            }
        }
    }
}
#[doc = "```compile_fail,E0451\nuse noble_verify_core::evidence::ConsumerAuthorityToken; fn forge() { let _ = ConsumerAuthorityToken { kind: todo!(), statement_blake3: [7u8; 32] }; }\n```"]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConsumerAuthorityToken {
    kind: AuthorityKind,
    statement_blake3: [u8; 32],
}
impl Cat {
    pub const fn untrusted_external() -> Self {
        Self {
            kind: AuthorityKind::UntrustedExternal,
            statement_blake3: [0u8; 32],
        }
    }
    pub const fn is_consumer_owned(&self) -> bool {
        matches!(self.kind, AuthorityKind::ConsumerOwned)
    }
    pub const fn statement_blake3(&self) -> B3 {
        self.statement_blake3
    }
    pub(crate) fn mint_consumer_owned(sb: B3) -> R<Self> {
        ac!(nz32(&sb), E_SC);
        Ok(Self {
            kind: AuthorityKind::ConsumerOwned,
            statement_blake3: sb,
        })
    }
    fn hash_into(&self, h: &mut H) {
        let Self {
            kind,
            statement_blake3: s,
        } = self;
        h.b(u8::from(matches!(kind, AuthorityKind::ConsumerOwned)))
            .u(s);
    }
}
impl Eid {
    fn validate(&self) -> R<()> {
        ac!(!self.kernel_name.is_empty(), E_ID);
        Ok(())
    }
    fn hash_into(&self, h: &mut H) {
        let Self {
            kernel_name: k,
            artifact_blake3: a,
            source_ssa_blake3: s,
            spec_id: sp,
            checker_digest: c,
            statement_authority: sa,
        } = self;
        h.ls(k).bs(&[a, s]).opt32(sp.as_ref()).u(c);
        sa.hash_into(h);
    }
}
sealed_record! {
    pub struct ResearchEvidence {
        ref identities: Eid,
        ref execution_model: Em,
        copy proof_scope: Psc,
        ref adapter_meta: Asm,
        ref properties: Ep,
    }
}
impl Re {
    pub fn new(i: Eid, em: Em, ps: Psc, am: Asm, p: Ep) -> R<Self> {
        i.validate()?;
        am.validate()?;
        p.final_memory.validate_units()?;
        ac!(
            p.execution_bound
                .as_proven()
                .is_none_or(|b| em.matches_structural(b.execution_model(), true)),
            E_BM
        );
        ac!(
            p.final_memory
                .sb()
                .is_none_or(|sb| em.matches_structural(sb.execution_model(), false)),
            E_SM
        );
        Ok(Self {
            identities: i,
            execution_model: em,
            proof_scope: ps,
            adapter_meta: am,
            properties: p,
        })
    }
}
pub fn repackage_evidence(src: &Re, p: &Pp, meta: &Asm) -> R<Re> {
    meta.validate()?;
    src.adapter_meta.validate()?;
    let Pp {
        return_value: pr,
        final_memory_output_bytes: f0,
        final_memory_preservation: f1,
        final_memory_private_frame: f2,
        final_memory_stack_safety: f3,
        final_memory_return_slot: f4,
        final_memory_region_disjointness: f5,
        final_memory_stack_bound: f6,
        spec_agreement: ps,
        termination: pt,
        execution_bound: pb,
        access_safety: pa,
        abi_restoration: pabi,
        leakage: pl,
    } = *p;
    let (rv, fm, sa, tm, eb, as_, ab, lk) = src.properties.unpack();
    let proj = Ep {
        return_value: rv.proj(pr),
        final_memory: fm.proj([f0, f1, f2, f3, f4, f5, f6]),
        spec_agreement: sa.proj(ps),
        termination: tm.proj(pt),
        execution_bound: match pb {
            Pc::Keep => eb.clone(),
            Pc::Drop => Rve::NotEstablished,
        },
        access_safety: as_.proj(pa),
        abi_restoration: ab.proj(pabi),
        leakage: match pl {
            Pc::Keep => lk.clone(),
            Pc::Drop => None,
        },
    };
    verify_repackage_monotone(&src.properties, &proj)?;
    Re::new(
        src.identities.clone(),
        src.execution_model.clone(),
        src.proof_scope,
        meta.clone(),
        proj,
    )
}
pub fn verify_repackage_monotone(src: &Ep, tgt: &Ep) -> R<()> {
    let ((sr, sfm, ss, st, sb, sa, sab, sl), (tr, tfm, ts, tt, tb, ta, tab, tl)) =
        (src.unpack(), tgt.unpack());
    for (s, t) in [(sr, tr), (st, tt), (sa, ta), (sab, tab)]
        .into_iter()
        .chain(
            sfm.fields()
                .into_iter()
                .zip(tfm.fields())
                .map(|(a, b)| (a.1, b.1)),
        )
    {
        chk_mono(s, t)?;
    }
    chk_mono(&sfm.stack_bound, &tfm.stack_bound)?;
    chk_mono(ss, ts)?;
    ac!(
        (matches!(tb, Rve::NotEstablished) || sb == tb) && (tl.is_none() || sl == tl),
        E_WD
    );
    Ok(())
}
fn chk_mono<T: PartialEq>(s: &PS<T>, t: &PS<T>) -> R<()> {
    ac!(matches!(t, PS::NotEstablished) || s == t, E_WD);
    Ok(())
}
str_enum! {
    pub enum ReleaseProfile,
    parse APE,
    E_ID,
    "release profile" {
        CompilationVerified => "compilation_verified",
        SpecVerified => "spec_verified",
        CallableCallee => "callable_callee",
        SecretHandlingExecution => "secret_handling_execution",
    }
}
impl Rp {
    const fn to_core(self) -> CoreReleaseProfile {
        use CoreReleaseProfile as C;
        match self {
            Self::CompilationVerified => C::CompilationVerified,
            Self::SpecVerified => C::SpecVerified,
            Self::CallableCallee => C::CallableCallee,
            Self::SecretHandlingExecution => C::SecretHandlingExecution,
        }
    }
}
impl Cap {
    pub fn strict(cd: B3) -> R<Self> {
        ac!(nz32(&cd), E_CR);
        Ok(Self {
            admitted_models: [
                Atm::X86_64NativeAdmitted,
                Atm::X86_64StoreWorld,
                Atm::X86_64RegAllocLinked,
            ]
            .into_iter()
            .collect(),
            trusted_bridges: BSet::new(),
            required_pinned_spec_id: None,
            required_leakage_policy: None,
            required_checker_digest: cd,
            allow_bounded_domain: false,
            allowed_bounded_domain: None,
        })
    }
    pub fn with_trusted_bridge(mut self, r: Tbr) -> Self {
        self.trusted_bridges.insert(r);
        self
    }
    pub fn mint_verified_authority(&self, sb: B3) -> R<Cat> {
        ac!(nz32(&self.required_checker_digest), E_CR);
        Cat::mint_consumer_owned(sb)
    }
    pub fn authorize(&self, ev: &Re, profile: Rp) -> R<Ac> {
        use CoreExecutionModelKind as CK;
        let (
            Self {
                admitted_models: ms,
                trusted_bridges: brs,
                required_pinned_spec_id: ps,
                required_leakage_policy: rlp,
                required_checker_digest: rc,
                allow_bounded_domain: abd,
                allowed_bounded_domain: abv,
            },
            Re {
                identities: ids,
                execution_model: m,
                proof_scope: sc,
                adapter_meta: am,
                properties: pr,
            },
        ) = (self, ev);
        ac!(nz32(rc), E_CR);
        ids.validate()?;
        am.validate()?;
        pr.final_memory.validate_units()?;
        let (mk, tma, br) = match m.bridged() {
            Some((s, t, b)) => (
                CK::BridgedToAdmitted,
                ms.contains(&t),
                brs.iter().find(|r| r.matches_bridge(s, t, b)),
            ),
            None => match m.as_direct_admitted_target() {
                Some(t) => (CK::DirectAdmitted, ms.contains(&t), None),
                None => (CK::ModelOnly, false, None),
            },
        };
        let (rv, fm, sa, tm, eb, as_, ab, lk) = pr.unpack();
        let (hpb, bsv, bmm) = eb.as_proven().map_or((false, 0, false), |b| {
            (
                true,
                if b.expr().validate_no_placeholder().is_err() {
                    u64::MAX
                } else if let BoundExpr::Const(v) = b.expr() {
                    *v
                } else {
                    0
                },
                m.matches_bound_model(b.execution_model(), br),
            )
        });
        let (hsa, sim) = sa.as_established().map_or((false, false), |s| {
            (
                true,
                ids.spec_id == Some(s.spec_id) && ps.is_none_or(|p| s.spec_id == p),
            )
        });
        let (hlp, (eo, er)) = lk
            .as_ref()
            .map_or((false, (0, 0)), |l| (true, l.policy.observer_and_rank()));
        let (ro, rr) = rlp.map_or((eo, 1), Lpk::observer_and_rank);
        admit_policy_decision(&AdmissionPolicyInput {
            profile: profile.to_core(),
            checker_digest_nonzero: true,
            checker_digest_matches: ids.checker_digest == *rc,
            consumer_owned_statement: ids.statement_authority.is_consumer_owned()
                && nz32(&ids.statement_authority.statement_blake3()),
            proof_scope: match *sc {
                Psc::UnboundedSymbolic => CoreProofScope::UnboundedSymbolic,
                Psc::BoundedDomain { max_input_measure } => {
                    CoreProofScope::BoundedDomain { max_input_measure }
                }
            },
            allow_bounded_domain: *abd,
            allowed_bounded_domain: abv.unwrap_or(0),
            model_kind: mk,
            target_model_admitted: tma,
            bridge_registered: br.is_some(),
            bridge_transferred_mask: br.map_or(0, |r| {
                r.transferred_properties.iter().fold(0, |m, p| m | p.bit())
            }),
            has_proven_bound: hpb,
            bound_sample_value: bsv,
            bound_model_matches: bmm,
            stack_bound_model_matches: fm
                .sb()
                .is_none_or(|sb| m.matches_stack_bound_model(sb.execution_model(), br)),
            has_return_value: rv.is_established(),
            has_access_safety: as_.is_established(),
            has_abi_restoration: ab.is_established(),
            has_termination: tm.is_established(),
            has_spec_agreement: hsa,
            spec_id_matches: sim,
            has_complete_final_memory: fm.check_complete_for_callable_callee().is_ok(),
            has_leakage_policy: hlp,
            required_leakage_observer: ro,
            evidence_leakage_observer: eo,
            required_leakage_rank: rr,
            evidence_leakage_rank: er,
        })
        .map_err(|e| map_core_err(e, fm))?;
        let proven_bound = eb.as_proven().cloned().ok_or_else(|| aerr(E_BR, ""))?;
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
        let mut h = H::dom(D_AC);
        cap.hash_fields(&mut h);
        cap.capability_blake3 = h.fin();
        Ok(cap)
    }
}
fn map_core_err(err: AdmissionCoreError, fm: &Cmo) -> APE {
    use AdmissionCoreError as E;
    if matches!(err, E::IncompleteFinalMemory) {
        if let Err(e) = fm.check_complete_for_callable_callee() {
            return e;
        }
    }
    aerr(
        match err {
            E::CheckerDigestRequired => E_CR,
            E::StatementNotConsumerOwned => E_SC,
            E::CheckerDigestMismatch => E_CM,
            E::BoundedDomainRejected => E_BD,
            E::ModelNotAdmitted => E_MO,
            E::UntrustedBridge => E_UB,
            E::BridgePropertyNotTransferred => E_BP,
            E::BoundModelMismatch => E_BM,
            E::BoundRequired
            | E::BoundPlaceholderForbidden
            | E::BoundOverflow
            | E::PlaceholderSentinel => E_BR,
            E::StackBoundModelMismatch => E_SM,
            E::MissingReturnValue => E_RV,
            E::MissingAccessSafety => E_AS,
            E::MissingAbiRestoration => E_AB,
            E::MissingTermination => E_TM,
            E::MissingSpecAgreement => E_SA,
            E::SpecIdMismatch => E_SI,
            E::IncompleteFinalMemory => E_FM,
            E::MissingLeakagePolicy => E_LP,
            E::LeakageObserverMismatch
            | E::LeakagePolicyWeakened
            | E::LeakageDeclassificationEscalation => E_LM,
        },
        "",
    )
}
fn hprop(h: &mut H, l: &[u8], s: &PS<Tr>) {
    h.u(l).opt(s.as_established(), |h, tr| tr.hash_into(h));
}
#[doc = "```compile_fail,E0451\nuse noble_verify_core::evidence::AdmissionCapability; fn forge() { let _ = AdmissionCapability { profile: todo!(), identities: todo!(), execution_model: todo!(), proof_scope: todo!(), adapter_meta: todo!(), properties: todo!(), proven_bound: todo!(), capability_blake3: [9u8; 32] }; }\n```"]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdmissionCapability {
    profile: ReleaseProfile,
    identities: Eid,
    execution_model: Em,
    proof_scope: Psc,
    adapter_meta: Asm,
    properties: Ep,
    proven_bound: Pb,
    capability_blake3: [u8; 32],
}
impl_getters!(AdmissionCapability {
    copy profile: Rp,
    ref identities: Eid,
    ref execution_model: Em,
    copy proof_scope: Psc,
    ref adapter_meta: Asm,
    ref properties: Ep,
    ref proven_bound: Pb,
    copy capability_blake3: B3,
});
impl Ac {
    fn hash_fields(&self, h: &mut H) {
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
        h.ls(p.as_str());
        i.hash_into(h);
        h.u(&em.digest_blake3());
        ps.hash_into(h);
        am.hash_into(h);
        pr.hash_into(h);
        h.u(&pb.digest_blake3());
    }
    #[doc = "```compile_fail,E0308\nuse noble_verify_core::evidence::{AdmissionCapability, ConsumerAdmissionPolicy, ReleaseProfile, ResearchEvidence, TheoremRef}; fn reject_raw(p: &ConsumerAdmissionPolicy, e: &ResearchEvidence, raw: &TheoremRef) { let _ = AdmissionCapability::from_verified_replay(p, e, ReleaseProfile::CompilationVerified, raw); }\n```"]
    pub fn from_verified_replay(
        p: &Cap,
        e: &Re,
        rp: Rp,
        verified_theorem: &VerifiedTheoremRef,
    ) -> R<Self> {
        let Vtr {
            theorem_ref: tr,
            replay_digest_blake3: rd,
        } = verified_theorem;
        ac!(
            nz32(rd)
                && nz32(&tr.statement_blake3())
                && crate::pqc_lms::ct_root_eq(
                    &tr.statement_blake3(),
                    &e.identities().statement_authority.statement_blake3()
                ),
            E_URP
        );
        p.authorize(e, rp)
    }
}
macro_rules! cap_wrapper {
    ($name:ident, $field:ident, $dom:expr) => {
        sealed_record! {
            pub struct $name {
                raw cap: Ac,
                copy $field: B3,
            }
        }
        delegate_getters!($name => cap {
            const profile: Rp,
            fn identities: &Eid,
            fn execution_model: &Em,
            const proof_scope: Psc,
            fn adapter_meta: &Asm,
            fn properties: &Ep,
            fn proven_bound: &Pb,
            const capability_blake3: B3,
        });
        impl $name {
            fn wrap(cap: &Ac) -> Self {
                let mut h = H::dom($dom);
                h.u(&cap.capability_blake3);
                cap.hash_fields(&mut h);
                Self {
                    $field: h.fin(),
                    cap: cap.clone(),
                }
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
        ac!(
            matches!(
                cap.profile,
                Rp::CallableCallee | Rp::SecretHandlingExecution
            ),
            E_PW
        );
        cap.properties
            .final_memory
            .check_complete_for_callable_callee()?;
        Ok(Self::wrap(cap))
    }
}
