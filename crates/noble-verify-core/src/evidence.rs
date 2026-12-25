#![forbid(unsafe_code)]
use crate::{recipe::*, resource_bound::*};
use alloc::{collections::BTreeSet as BSet, format, string::String};
use noble_pcc_elf_core::admission_core::*;
pub_strs!(
    EXECUTION_MODEL_DIGEST_DOMAIN = "noble-execution-model-digest/v1",
    ADMISSION_CAPABILITY_DIGEST_DOMAIN = "noble-admission-capability-digest/v1",
    ADMISSION_SLOT_BINDING_DIGEST_DOMAIN = "noble-admission-slot-binding-digest/v1",
    CALLABLE_CALLEE_WITNESS_DIGEST_DOMAIN = "noble-callable-callee-witness-digest/v1",
    VERIFIED_THEOREM_REF_EXPORT_DOMAIN = "noble-verified-theorem-ref-export/v1",
    VERIFIED_THEOREM_REF_DELTA_DOMAIN = "noble-verified-theorem-ref-delta/v1",
);
pub_err_codes!(
    E_ADAPTER_ZEROED_STACK_ASSUMPTION,
    E_ADAPTER_VACUOUS_ENTRY_PRECONDITION,
    E_ADAPTER_UNCONSTRAINED_RESOURCE_OBSERVER,
    E_ADAPTER_WIDENED_GUARANTEE,
    E_ADMISSION_BOUND_REQUIRED,
    E_ADMISSION_MODEL_ONLY_NOT_ADMITTED,
    E_ADMISSION_STATEMENT_NOT_CONSUMER_OWNED,
    E_ADMISSION_CHECKER_DIGEST_MISMATCH,
    E_ADMISSION_MISSING_RETURN_VALUE,
    E_ADMISSION_MISSING_ACCESS_SAFETY,
    E_ADMISSION_MISSING_ABI_RESTORATION,
    E_ADMISSION_MISSING_TERMINATION,
    E_ADMISSION_MISSING_SPEC_AGREEMENT,
    E_ADMISSION_SPEC_ID_MISMATCH,
    E_ADMISSION_INCOMPLETE_FINAL_MEMORY,
    E_ADMISSION_MISSING_LEAKAGE_POLICY,
    E_ADMISSION_LEAKAGE_POLICY_MISMATCH,
    E_ADMISSION_PROFILE_TOO_WEAK_FOR_CALLEE,
    E_EVIDENCE_BOUND_MODEL_MISMATCH,
    E_EVIDENCE_STACK_BOUND_WRONG_UNIT,
    E_EVIDENCE_INVALID_IDENTIFIER,
    E_THEOREM_REF_INVALID,
    E_THEOREM_REF_UNVERIFIED_REPLAY,
    E_ADMISSION_UNTRUSTED_BRIDGE,
    E_ADMISSION_BRIDGE_PROPERTY_NOT_TRANSFERRED,
    E_ADMISSION_BOUNDED_DOMAIN_REJECTED,
    E_POLICY_CHECKER_DIGEST_REQUIRED,
    E_ADMISSION_STACK_BOUND_MODEL_MISMATCH
);
const E_UNV: &str = E_THEOREM_REF_UNVERIFIED_REPLAY;
const E_WID: &str = E_ADAPTER_WIDENED_GUARANTEE;
const E_CHK: &str = E_POLICY_CHECKER_DIGEST_REQUIRED;
const E_INC: &str = E_ADMISSION_INCOMPLETE_FINAL_MEMORY;
define_coded_error!(AdmissionPolicyError, fn aerr);
type APE = AdmissionPolicyError;
type B3 = [u8; 32];
type R<T> = Result<T, APE>;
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
type Btp = BridgeTransferredProperty;
type Tbr = TrustedBridgeRule;
type Em = ExecutionModel;
type Psc = ProofScope;
type Cat = ConsumerAuthorityToken;
type Re = ResearchEvidence;
type Rp = ReleaseProfile;
type Ac = AdmissionCapability;
type Pb = ProvenBound;
type Rve = ResourceEvidence;
macro_rules! achk {
    ($c:expr, $k:expr, $m:expr) => {
        ensure!($c, aerr($k, $m))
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
        achk!(
            nz32(&sb) && is_ascii_graphic_ident(&module) && is_ascii_graphic_ident(&theorem_name),
            E_THEOREM_REF_INVALID,
            "bad TheoremRef"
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
            module,
            theorem_name,
            statement_blake3,
        } = self;
        h.ls(module).ls(theorem_name).u(statement_blake3);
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
    pub fn from_checked_export(r: &crate::ports::CheckedExportReceipt, m: &str) -> R<Self> {
        let (eb, tb) = (r.export_blake3(), r.theorem_type_blake3());
        achk!(
            r.checked_decls() != 0 && r.checked_theorems() != 0 && nz32(&eb) && nz32(&tb),
            E_UNV,
            "unverified export"
        );
        let tr = Tr::new(m, r.theorem_name(), tb)?;
        let mut h = H::dom(VERIFIED_THEOREM_REF_EXPORT_DOMAIN);
        h.bs(&[&eb, &tb])
            .u64s(&[r.checked_decls() as u64, r.checked_theorems() as u64]);
        tr.hash_into(&mut h);
        Ok(Self {
            theorem_ref: tr,
            replay_digest_blake3: h.fin(),
        })
    }
    pub fn from_binary_delta_report(
        r: &crate::lean_kernel_nostd::BinaryDeltaKernelReport,
        m: &str,
        s: B3,
    ) -> R<Self> {
        let (bb, db) = (r.base_closure_blake3(), r.delta_payload_blake3());
        achk!(
            r.delta_checked_decls() != 0
                && r.delta_checked_theorems() != 0
                && nz32(&bb)
                && nz32(&db),
            E_UNV,
            "unverified delta"
        );
        let root = r.target_root().ok_or_else(|| aerr(E_UNV, "target_root"))?;
        let mc = r
            .meaning_closure_blake3()
            .ok_or_else(|| aerr(E_UNV, "meaning"))?;
        let tr = Tr::new(m, root, s)?;
        let mut h = H::dom(VERIFIED_THEOREM_REF_DELTA_DOMAIN);
        h.bs(&[&bb, &db, &mc, &s]);
        tr.hash_into(&mut h);
        Ok(Self {
            theorem_ref: tr,
            replay_digest_blake3: h.fin(),
        })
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
    pub fn as_established(&self) -> Option<&T> {
        match self {
            Self::Established(v) => Some(v),
            Self::NotEstablished => None,
        }
    }
    fn project(&self, c: Pc) -> Self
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
            fn project(&self, cs: [Pc; 7]) -> Self {
                let Self { $($f,)+ stack_bound } = self;
                Self { $($f: $f.project(cs[$i]),)+ stack_bound: stack_bound.project(cs[6]) }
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
        leakage: Option<Lpe>,
    }
    pub struct EvidenceIdentities {
        kernel_name: String,
        artifact_blake3: B3,
        source_ssa_blake3: B3,
        spec_id: Option<B3>,
        checker_digest: B3,
        statement_authority: Cat,
    }
    pub struct ConsumerAdmissionPolicy {
        admitted_models: BSet<Atm>,
        trusted_bridges: BSet<Tbr>,
        required_pinned_spec_id: Option<B3>,
        required_leakage_policy: Option<Lpk>,
        required_checker_digest: B3,
        allow_bounded_domain: bool,
        allowed_bounded_domain: Option<u64>,
    }
}
impl Cmo {
    pub fn validate_units(&self) -> R<()> {
        if let PS::Established(ref b) = self.stack_bound {
            achk!(
                b.unit() == ResourceUnit::StackBytes,
                E_EVIDENCE_STACK_BOUND_WRONG_UNIT,
                "unit"
            );
        }
        Ok(())
    }
    pub fn check_complete_for_callable_callee(&self) -> R<()> {
        self.validate_units()?;
        for (f, p) in self.fields() {
            achk!(
                p.is_established(),
                E_INC,
                format!("missing final_memory.{f}")
            );
        }
        achk!(
            self.stack_bound.is_established(),
            E_INC,
            "missing stack_bound"
        );
        Ok(())
    }
    fn hash_into(&self, h: &mut H) {
        for (l, p) in self.fields() {
            hash_prop(h, l.as_bytes(), p);
        }
        h.u(b"stack_bound").opt32(
            self.stack_bound
                .as_established()
                .map(Pb::digest_blake3)
                .as_ref(),
        );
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
        achk!(
            !matches!(sm, Sis::Zeroed),
            E_ADAPTER_ZEROED_STACK_ASSUMPTION,
            "zeroed"
        );
        achk!(
            !matches!(ep, Epw::UnverifiedOrVacuous),
            E_ADAPTER_VACUOUS_ENTRY_PRECONDITION,
            "vacuous"
        );
        achk!(
            !matches!(ro, Rok::ExistentialPeakOrSteps),
            E_ADAPTER_UNCONSTRAINED_RESOURCE_OBSERVER,
            "existential"
        );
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
    fn hash_into(&self, h: &mut H) {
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
        hash_prop(h, b"return_value", rv);
        fm.hash_into(h);
        h.u(b"spec_agreement").opt(
            sa.as_established(),
            |h,
             Sae {
                 spec_id,
                 behavioral_spec_ref,
             }| {
                h.u(spec_id);
                behavioral_spec_ref.hash_into(h);
            },
        );
        hash_prop(h, b"termination", tm);
        h.u(b"execution_bound")
            .opt32(eb.as_proven().map(Pb::digest_blake3).as_ref());
        hash_prop(h, b"access_safety", as_);
        hash_prop(h, b"abi_restoration", ab);
        h.u(b"leakage").opt(
            lk.as_ref(),
            |h,
             Lpe {
                 policy,
                 theorem_ref,
             }| {
                theorem_ref.hash_labeled(h, policy.as_str());
            },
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
        const ALL: [Btp; 8] = [
            Btp::ReturnValue,
            Btp::AccessSafety,
            Btp::AbiRestoration,
            Btp::Termination,
            Btp::ResourceAccounting,
            Btp::SpecAgreement,
            Btp::FinalMemory,
            Btp::Leakage,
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
        achk!(nz32(&d), E_THEOREM_REF_INVALID, "zero bridge");
        achk!(
            !ps.is_empty(),
            E_ADMISSION_BRIDGE_PROPERTY_NOT_TRANSFERRED,
            "empty"
        );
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
            source_model,
            target_model,
            bridge_theorem_digest: d,
            transferred_properties: _,
        } = self;
        *source_model == s && *target_model == t && nz32(d) && *d == thm.statement_blake3()
    }
    fn mask(&self) -> u32 {
        self.transferred_properties
            .iter()
            .fold(0, |m, p| m | p.bit())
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
macro_rules! model_match_fns {
    ($($m:ident : $s:expr),+ $(,)?) => {
        $(pub fn $m(&self, o: &Self, tb: Option<&Tbr>) -> bool { self.matches_model(o, tb, $s) })+
    };
}
impl Em {
    pub const fn label(&self) -> &'static str {
        match self.effective_admitted_model() {
            Some(t) => t.as_str(),
            None => "noble_region_machine",
        }
    }
    pub const fn is_model_only(&self) -> bool {
        matches!(self, Self::NobleRegionMachine)
    }
    pub const fn as_direct_bridged_source(&self) -> Option<Bsm> {
        match self {
            Self::NobleRegionMachine => Some(Bsm::NobleRegionMachine),
            _ => None,
        }
    }
    pub const fn as_direct_admitted_target(&self) -> Option<Atm> {
        match self {
            Self::X86_64StoreWorld => Some(Atm::X86_64StoreWorld),
            Self::X86_64RegAllocLinked => Some(Atm::X86_64RegAllocLinked),
            Self::X86_64NativeAdmitted => Some(Atm::X86_64NativeAdmitted),
            Self::NobleRegionMachine
            | Self::BridgedToAdmitted {
                source_model: _,
                target_model: _,
                bridge_theorem: _,
            } => None,
        }
    }
    pub const fn effective_admitted_model(&self) -> Option<Atm> {
        match self {
            Self::BridgedToAdmitted {
                source_model: _,
                target_model,
                bridge_theorem: _,
            } => Some(*target_model),
            o => o.as_direct_admitted_target(),
        }
    }
    fn matches_structural(&self, o: &Self, allow_src: bool) -> bool {
        match self {
            Self::BridgedToAdmitted {
                source_model: s,
                target_model: t,
                bridge_theorem: _,
            } => {
                (allow_src || !o.is_model_only())
                    && (o == self
                        || o.as_direct_admitted_target() == Some(*t)
                        || (allow_src && o.as_direct_bridged_source() == Some(*s)))
            }
            _ => self == o,
        }
    }
    fn matches_model(&self, m: &Self, tb: Option<&Tbr>, stack: bool) -> bool {
        let ok = match self {
            Self::BridgedToAdmitted {
                source_model: s,
                target_model: t,
                bridge_theorem: b,
            } => tb.is_some_and(|r| {
                r.matches_bridge(*s, *t, b)
                    && r.transfers(Btp::ResourceAccounting)
                    && (!stack || r.transfers(Btp::FinalMemory))
            }),
            _ => true,
        };
        ok && self.matches_structural(m, !stack)
    }
    model_match_fns!(matches_bound_model: false, matches_stack_bound_model: true);
    pub fn digest_blake3(&self) -> B3 {
        let mut h = H::dom(EXECUTION_MODEL_DIGEST_DOMAIN);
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
        achk!(
            nz32(&sb),
            E_ADMISSION_STATEMENT_NOT_CONSUMER_OWNED,
            "zero stmt"
        );
        Ok(Self {
            kind: AuthorityKind::ConsumerOwned,
            statement_blake3: sb,
        })
    }
    fn hash_into(&self, h: &mut H) {
        let Self {
            kind,
            statement_blake3,
        } = self;
        h.b(u8::from(matches!(kind, AuthorityKind::ConsumerOwned)))
            .u(statement_blake3);
    }
}
impl Eid {
    fn validate(&self) -> R<()> {
        achk!(
            !self.kernel_name.is_empty(),
            E_EVIDENCE_INVALID_IDENTIFIER,
            "empty"
        );
        Ok(())
    }
    fn hash_into(&self, h: &mut H) {
        let Self {
            kernel_name,
            artifact_blake3,
            source_ssa_blake3,
            spec_id,
            checker_digest,
            statement_authority,
        } = self;
        h.ls(kernel_name)
            .bs(&[artifact_blake3, source_ssa_blake3])
            .opt32(spec_id.as_ref())
            .u(checker_digest);
        statement_authority.hash_into(h);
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
        if let Rve::Proven(ref b) = p.execution_bound {
            achk!(
                em.matches_structural(b.execution_model(), true),
                E_EVIDENCE_BOUND_MODEL_MISMATCH,
                "bound model"
            );
        }
        if let PS::Established(ref sb) = p.final_memory.stack_bound {
            achk!(
                em.matches_structural(sb.execution_model(), false),
                E_ADMISSION_STACK_BOUND_MODEL_MISMATCH,
                "stack model"
            );
        }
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
    let Ep {
        return_value: rv,
        final_memory: fm,
        spec_agreement: sa,
        termination: tm,
        execution_bound: eb,
        access_safety: as_,
        abi_restoration: ab,
        leakage: lk,
    } = &src.properties;
    let proj = Ep {
        return_value: rv.project(pr),
        final_memory: fm.project([f0, f1, f2, f3, f4, f5, f6]),
        spec_agreement: sa.project(ps),
        termination: tm.project(pt),
        execution_bound: match pb {
            Pc::Keep => eb.clone(),
            Pc::Drop => Rve::NotEstablished,
        },
        access_safety: as_.project(pa),
        abi_restoration: ab.project(pabi),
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
    let (
        Ep {
            return_value: sr,
            final_memory: sfm,
            spec_agreement: ss,
            termination: st,
            execution_bound: sb,
            access_safety: sa,
            abi_restoration: sab,
            leakage: sl,
        },
        Ep {
            return_value: tr,
            final_memory: tfm,
            spec_agreement: ts,
            termination: tt,
            execution_bound: tb,
            access_safety: ta,
            abi_restoration: tab,
            leakage: tl,
        },
    ) = (src, tgt);
    for (n, s, t) in [
        ("return_value", sr, tr),
        ("termination", st, tt),
        ("access_safety", sa, ta),
        ("abi_restoration", sab, tab),
    ] {
        chk_mono(n, s, t)?;
    }
    for ((n, s), (_, t)) in sfm.fields().into_iter().zip(tfm.fields()) {
        chk_mono(n, s, t)?;
    }
    chk_mono(
        "final_memory.stack_bound",
        &sfm.stack_bound,
        &tfm.stack_bound,
    )?;
    chk_mono("spec_agreement", ss, ts)?;
    achk!(
        matches!(tb, Rve::NotEstablished) || sb == tb,
        E_WID,
        "bound"
    );
    achk!(tl.is_none() || sl == tl, E_WID, "leakage");
    Ok(())
}
fn chk_mono<T: PartialEq>(f: &str, s: &PS<T>, t: &PS<T>) -> R<()> {
    match (s, t) {
        (_, PS::NotEstablished) => Ok(()),
        (PS::Established(a), PS::Established(b)) if a == b => Ok(()),
        _ => Err(aerr(E_WID, format!("widened `{f}`"))),
    }
}
str_enum! {
    pub enum ReleaseProfile,
    parse APE,
    E_EVIDENCE_INVALID_IDENTIFIER,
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
        achk!(nz32(&cd), E_CHK, "zero");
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
        achk!(nz32(&self.required_checker_digest), E_CHK, "zero");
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
        achk!(nz32(rc), E_CHK, "zero");
        ids.validate()?;
        am.validate()?;
        pr.final_memory.validate_units()?;
        let (mk, tma, br) = match m {
            Em::NobleRegionMachine => (CK::ModelOnly, false, None),
            Em::X86_64StoreWorld | Em::X86_64RegAllocLinked | Em::X86_64NativeAdmitted => (
                CK::DirectAdmitted,
                m.as_direct_admitted_target()
                    .is_some_and(|t| ms.contains(&t)),
                None,
            ),
            Em::BridgedToAdmitted {
                source_model: s,
                target_model: t,
                bridge_theorem: b,
            } => (
                CK::BridgedToAdmitted,
                ms.contains(t),
                brs.iter().find(|r| r.matches_bridge(*s, *t, b)),
            ),
        };
        let Ep {
            return_value: rv,
            final_memory: fm,
            spec_agreement: sa,
            termination: tm,
            execution_bound: eb,
            access_safety: as_,
            abi_restoration: ab,
            leakage: lk,
        } = pr;
        let (hpb, bsv, bmm) = match eb {
            Rve::NotEstablished => (false, 0, false),
            Rve::Proven(b) => (
                true,
                if b.expr().validate_no_placeholder().is_err() {
                    u64::MAX
                } else if let BoundExpr::Const(v) = b.expr() {
                    *v
                } else {
                    0
                },
                m.matches_bound_model(b.execution_model(), br),
            ),
        };
        let (hsa, sim) = sa.as_established().map_or((false, false), |s| {
            (
                true,
                ids.spec_id == Some(s.spec_id) && ps.is_none_or(|p| s.spec_id == p),
            )
        });
        let (hlp, eo, er) = lk.as_ref().map_or((false, 0, 0), |l| {
            let (o, r) = l.policy.observer_and_rank();
            (true, o, r)
        });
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
            bridge_transferred_mask: br.map_or(0, Tbr::mask),
            has_proven_bound: hpb,
            bound_sample_value: bsv,
            bound_model_matches: bmm,
            stack_bound_model_matches: fm
                .stack_bound
                .as_established()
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
        .map_err(|e| map_core_err(e, profile, m, fm))?;
        let proven_bound = eb
            .as_proven()
            .cloned()
            .ok_or_else(|| aerr(E_ADMISSION_BOUND_REQUIRED, "bound"))?;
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
        let mut h = H::dom(ADMISSION_CAPABILITY_DIGEST_DOMAIN);
        cap.hash_fields(&mut h);
        cap.capability_blake3 = h.fin();
        Ok(cap)
    }
}
fn map_core_err(err: AdmissionCoreError, p: Rp, m: &Em, fm: &Cmo) -> APE {
    use AdmissionCoreError as E;
    if matches!(err, E::IncompleteFinalMemory) {
        if let Err(e) = fm.check_complete_for_callable_callee() {
            return e;
        }
    }
    aerr(
        match err {
            E::CheckerDigestRequired => E_CHK,
            E::StatementNotConsumerOwned => E_ADMISSION_STATEMENT_NOT_CONSUMER_OWNED,
            E::CheckerDigestMismatch => E_ADMISSION_CHECKER_DIGEST_MISMATCH,
            E::BoundedDomainRejected => E_ADMISSION_BOUNDED_DOMAIN_REJECTED,
            E::ModelNotAdmitted => E_ADMISSION_MODEL_ONLY_NOT_ADMITTED,
            E::UntrustedBridge => E_ADMISSION_UNTRUSTED_BRIDGE,
            E::BridgePropertyNotTransferred => E_ADMISSION_BRIDGE_PROPERTY_NOT_TRANSFERRED,
            E::BoundModelMismatch => E_EVIDENCE_BOUND_MODEL_MISMATCH,
            E::BoundRequired
            | E::BoundPlaceholderForbidden
            | E::BoundOverflow
            | E::PlaceholderSentinel => E_ADMISSION_BOUND_REQUIRED,
            E::StackBoundModelMismatch => E_ADMISSION_STACK_BOUND_MODEL_MISMATCH,
            E::MissingReturnValue => E_ADMISSION_MISSING_RETURN_VALUE,
            E::MissingAccessSafety => E_ADMISSION_MISSING_ACCESS_SAFETY,
            E::MissingAbiRestoration => E_ADMISSION_MISSING_ABI_RESTORATION,
            E::MissingTermination => E_ADMISSION_MISSING_TERMINATION,
            E::MissingSpecAgreement => E_ADMISSION_MISSING_SPEC_AGREEMENT,
            E::SpecIdMismatch => E_ADMISSION_SPEC_ID_MISMATCH,
            E::IncompleteFinalMemory => E_INC,
            E::MissingLeakagePolicy => E_ADMISSION_MISSING_LEAKAGE_POLICY,
            E::LeakageObserverMismatch
            | E::LeakagePolicyWeakened
            | E::LeakageDeclassificationEscalation => E_ADMISSION_LEAKAGE_POLICY_MISMATCH,
        },
        format!("admission ({err:?}) on `{}`/`{}`", p.as_str(), m.label()),
    )
}
fn hash_prop(h: &mut H, l: &[u8], s: &PS<Tr>) {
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
    fn derived_blake3(&self, dom: &str) -> B3 {
        let mut h = H::dom(dom);
        h.u(&self.capability_blake3);
        self.hash_fields(&mut h);
        h.fin()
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
        achk!(nz32(rd) && nz32(&tr.statement_blake3()), E_UNV, "zero");
        achk!(
            crate::pqc_lms::ct_root_eq(
                &tr.statement_blake3(),
                &e.identities().statement_authority.statement_blake3()
            ),
            E_UNV,
            "stmt"
        );
        p.authorize(e, rp)
    }
}
macro_rules! cap_wrapper {
    ($name:ident, $field:ident) => {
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
    };
}
cap_wrapper!(AdmissionSlotBinding, slot_binding_blake3);
impl AdmissionSlotBinding {
    pub fn from_capability(cap: &Ac) -> R<Self> {
        Ok(Self {
            slot_binding_blake3: cap.derived_blake3(ADMISSION_SLOT_BINDING_DIGEST_DOMAIN),
            cap: cap.clone(),
        })
    }
}
cap_wrapper!(CallableCalleeWitness, callee_witness_blake3);
impl CallableCalleeWitness {
    pub fn from_capability(cap: &Ac) -> R<Self> {
        achk!(
            matches!(
                cap.profile(),
                Rp::CallableCallee | Rp::SecretHandlingExecution
            ),
            E_ADMISSION_PROFILE_TOO_WEAK_FOR_CALLEE,
            "weak"
        );
        cap.properties()
            .final_memory
            .check_complete_for_callable_callee()?;
        Ok(Self {
            callee_witness_blake3: cap.derived_blake3(CALLABLE_CALLEE_WITNESS_DIGEST_DOMAIN),
            cap: cap.clone(),
        })
    }
}
