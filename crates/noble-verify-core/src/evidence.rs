#![forbid(unsafe_code)]
use crate::{recipe::*, resource_bound::*};
use alloc::{collections::BTreeSet, format, string::String};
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
use AdmissionPolicyError as APE;
macro_rules! achk {
    ($cond:expr, $c:expr, $m:expr) => {
        ensure!($cond, aerr($c, $m))
    };
}
sealed_record! {
    #[derive(PartialOrd, Ord, Hash)]
    pub struct TheoremRef {
        ref module: String => str,
        ref theorem_name: String => str,
        copy statement_blake3: [u8; 32],
    }
}
impl TheoremRef {
    pub fn new(
        module: impl Into<String>,
        theorem_name: impl Into<String>,
        statement_blake3: [u8; 32],
    ) -> Result<Self, APE> {
        let (module, theorem_name) = (module.into(), theorem_name.into());
        achk!(
            nz32(&statement_blake3)
                && is_ascii_graphic_ident(&module)
                && is_ascii_graphic_ident(&theorem_name),
            E_THEOREM_REF_INVALID,
            "bad TheoremRef"
        );
        Ok(Self {
            module,
            theorem_name,
            statement_blake3,
        })
    }
    pub fn from_checked_export(
        r: &crate::ports::CheckedExportReceipt,
        m: &str,
    ) -> Result<Self, APE> {
        Ok(VerifiedTheoremRef::from_checked_export(r, m)?.theorem_ref)
    }
    pub fn from_binary_delta_report(
        r: &crate::lean_kernel_nostd::BinaryDeltaKernelReport,
        m: &str,
        s: [u8; 32],
    ) -> Result<Self, APE> {
        Ok(VerifiedTheoremRef::from_binary_delta_report(r, m, s)?.theorem_ref)
    }
    pub(crate) fn hash_into(&self, h: &mut H) {
        let Self {
            module,
            theorem_name,
            statement_blake3,
        } = self;
        h.ls(module).ls(theorem_name).u(statement_blake3);
    }
    pub(crate) fn hash_labeled(&self, h: &mut H, label: &str) {
        h.ls(label);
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
impl VerifiedTheoremRef {
    pub fn from_checked_export(
        r: &crate::ports::CheckedExportReceipt,
        m: &str,
    ) -> Result<Self, APE> {
        achk!(
            r.checked_decls() != 0
                && r.checked_theorems() != 0
                && nz32(&r.export_blake3())
                && nz32(&r.theorem_type_blake3()),
            E_UNV,
            "unverified export"
        );
        let theorem_ref = TheoremRef::new(m, r.theorem_name(), r.theorem_type_blake3())?;
        let mut h = H::dom(VERIFIED_THEOREM_REF_EXPORT_DOMAIN);
        h.bs(&[&r.export_blake3(), &r.theorem_type_blake3()])
            .u64s(&[r.checked_decls() as u64, r.checked_theorems() as u64]);
        theorem_ref.hash_into(&mut h);
        Ok(VerifiedTheoremRef {
            theorem_ref,
            replay_digest_blake3: h.fin(),
        })
    }
    pub fn from_binary_delta_report(
        r: &crate::lean_kernel_nostd::BinaryDeltaKernelReport,
        m: &str,
        s: [u8; 32],
    ) -> Result<Self, APE> {
        achk!(
            r.delta_checked_decls() != 0
                && r.delta_checked_theorems() != 0
                && nz32(&r.base_closure_blake3())
                && nz32(&r.delta_payload_blake3()),
            E_UNV,
            "unverified delta"
        );
        let root = r.target_root().ok_or_else(|| aerr(E_UNV, "target_root"))?;
        let mc = r
            .meaning_closure_blake3()
            .ok_or_else(|| aerr(E_UNV, "meaning"))?;
        let theorem_ref = TheoremRef::new(m, root, s)?;
        let mut h = H::dom(VERIFIED_THEOREM_REF_DELTA_DOMAIN);
        h.bs(&[&r.base_closure_blake3(), &r.delta_payload_blake3(), &mc, &s]);
        theorem_ref.hash_into(&mut h);
        Ok(VerifiedTheoremRef {
            theorem_ref,
            replay_digest_blake3: h.fin(),
        })
    }
    pub const fn as_theorem_ref(&self) -> &TheoremRef {
        &self.theorem_ref
    }
    pub const fn replay_digest_blake3(&self) -> [u8; 32] {
        self.replay_digest_blake3
    }
}
delegate_getters!(VerifiedTheoremRef => theorem_ref {
    fn module: &str,
    fn theorem_name: &str,
    const statement_blake3: [u8; 32],
});
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PropertyStatus<T> {
    Established(T),
    NotEstablished,
}
use PropertyStatus as PS;
impl<T> PropertyStatus<T> {
    pub const fn is_established(&self) -> bool {
        matches!(self, Self::Established(_))
    }
    pub fn as_established(&self) -> Option<&T> {
        match self {
            Self::Established(v) => Some(v),
            Self::NotEstablished => None,
        }
    }
    fn project(&self, c: ProjectionChoice) -> Self
    where
        T: Clone,
    {
        match c {
            ProjectionChoice::Keep => self.clone(),
            ProjectionChoice::Drop => Self::NotEstablished,
        }
    }
}
macro_rules! def_mem_obligations {
    ($($f:ident : $i:literal),+ $(,)?) => {
        #[derive(Clone, Debug, PartialEq, Eq)]
        pub struct CallerVisibleMemoryObligations {
            $(pub $f: PS<TheoremRef>,)+
            pub stack_bound: PS<ProvenBound>,
        }
        impl CallerVisibleMemoryObligations {
            pub const fn none_established() -> Self {
                Self { $($f: PS::NotEstablished,)+ stack_bound: PS::NotEstablished }
            }
            fn theorem_fields(&self) -> [(&'static str, &PS<TheoremRef>); 6] {
                let Self { $($f,)+ stack_bound: _ } = self;
                [$((stringify!($f), $f),)+]
            }
            fn project(&self, cs: [ProjectionChoice; 7]) -> Self {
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
        pub struct PropertyProjection { $(pub $f: ProjectionChoice,)+ }
        impl PropertyProjection {
            pub const fn keep_all() -> Self { Self { $($f: ProjectionChoice::Keep,)+ } }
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
    pub struct SpecAgreementEvidence {
        spec_id: [u8; 32],
        behavioral_spec_ref: TheoremRef,
    }
    pub struct LeakagePolicyEvidence {
        policy: LeakagePolicyKind,
        theorem_ref: TheoremRef,
    }
    pub struct AdapterSoundnessMeta {
        stack_mem_initial: StackInitialStateAssumption,
        entry_precondition: EntryPreconditionWitness,
        resource_observer: ResourceObserverKind,
    }
    pub struct EstablishedProperties {
        return_value: PS<TheoremRef>,
        final_memory: CallerVisibleMemoryObligations,
        spec_agreement: PS<SpecAgreementEvidence>,
        termination: PS<TheoremRef>,
        execution_bound: ResourceEvidence,
        access_safety: PS<TheoremRef>,
        abi_restoration: PS<TheoremRef>,
        leakage: Option<LeakagePolicyEvidence>,
    }
    pub struct EvidenceIdentities {
        kernel_name: String,
        artifact_blake3: [u8; 32],
        source_ssa_blake3: [u8; 32],
        spec_id: Option<[u8; 32]>,
        checker_digest: [u8; 32],
        statement_authority: ConsumerAuthorityToken,
    }
    pub struct ConsumerAdmissionPolicy {
        admitted_models: BTreeSet<AdmittedTargetModel>,
        trusted_bridges: BTreeSet<TrustedBridgeRule>,
        required_pinned_spec_id: Option<[u8; 32]>,
        required_leakage_policy: Option<LeakagePolicyKind>,
        required_checker_digest: [u8; 32],
        allow_bounded_domain: bool,
        allowed_bounded_domain: Option<u64>,
    }
}
impl CallerVisibleMemoryObligations {
    pub fn validate_units(&self) -> Result<(), APE> {
        if let PS::Established(ref b) = self.stack_bound {
            achk!(
                b.unit() == ResourceUnit::StackBytes,
                E_EVIDENCE_STACK_BOUND_WRONG_UNIT,
                "unit"
            );
        }
        Ok(())
    }
    pub fn check_complete_for_callable_callee(&self) -> Result<(), APE> {
        self.validate_units()?;
        for (f, p) in self.theorem_fields() {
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
        for (lbl, p) in self.theorem_fields() {
            hash_prop(h, lbl.as_bytes(), p);
        }
        h.u(b"stack_bound").opt32(
            self.stack_bound
                .as_established()
                .map(ProvenBound::digest_blake3)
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
impl LeakagePolicyKind {
    pub(crate) const fn observer_and_rank(self) -> (u8, u8) {
        match self {
            Self::ConstantTimeControlAndAddress => (1, 1),
            Self::ConstantTimeFullMicroarchFence => (2, 2),
        }
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StackInitialStateAssumption {
    ArbitraryStackMem0,
    Zeroed,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EntryPreconditionWitness {
    Inhabited(TheoremRef),
    UnverifiedOrVacuous,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResourceObserverKind {
    ConcreteComputable,
    ExistentialPeakOrSteps,
}
impl AdapterSoundnessMeta {
    pub fn validate(&self) -> Result<(), APE> {
        let Self {
            stack_mem_initial: sm,
            entry_precondition: ep,
            resource_observer: ro,
        } = self;
        achk!(
            !matches!(sm, StackInitialStateAssumption::Zeroed),
            E_ADAPTER_ZEROED_STACK_ASSUMPTION,
            "zeroed"
        );
        achk!(
            !matches!(ep, EntryPreconditionWitness::UnverifiedOrVacuous),
            E_ADAPTER_VACUOUS_ENTRY_PRECONDITION,
            "vacuous"
        );
        achk!(
            !matches!(ro, ResourceObserverKind::ExistentialPeakOrSteps),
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
        h.b(u8::from(matches!(
            sm,
            StackInitialStateAssumption::ArbitraryStackMem0
        )))
        .opt(
            match ep {
                EntryPreconditionWitness::Inhabited(tr) => Some(tr),
                EntryPreconditionWitness::UnverifiedOrVacuous => None,
            },
            |h, tr| tr.hash_into(h),
        )
        .b(u8::from(matches!(
            ro,
            ResourceObserverKind::ConcreteComputable
        )));
    }
}
impl EstablishedProperties {
    fn hash_into(&self, h: &mut H) {
        let Self {
            return_value,
            final_memory,
            spec_agreement,
            termination,
            execution_bound,
            access_safety,
            abi_restoration,
            leakage,
        } = self;
        hash_prop(h, b"return_value", return_value);
        final_memory.hash_into(h);
        h.u(b"spec_agreement").opt(
            spec_agreement.as_established(),
            |h,
             SpecAgreementEvidence {
                 spec_id,
                 behavioral_spec_ref,
             }| {
                h.u(spec_id);
                behavioral_spec_ref.hash_into(h);
            },
        );
        hash_prop(h, b"termination", termination);
        h.u(b"execution_bound").opt32(
            execution_bound
                .as_proven()
                .map(ProvenBound::digest_blake3)
                .as_ref(),
        );
        hash_prop(h, b"access_safety", access_safety);
        hash_prop(h, b"abi_restoration", abi_restoration);
        h.u(b"leakage").opt(
            leakage.as_ref(),
            |h,
             LeakagePolicyEvidence {
                 policy,
                 theorem_ref,
             }| {
                theorem_ref.hash_labeled(h, policy.as_str());
            },
        );
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProjectionChoice {
    Keep,
    Drop,
}
str_enum! {
    pub enum BridgedSourceModel {
        NobleRegionMachine => "noble_region_machine",
    }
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
impl BridgeTransferredProperty {
    const fn bit(self) -> u32 {
        const B: [u32; 8] = [
            PROP_RETURN_VALUE,
            PROP_ACCESS_SAFETY,
            PROP_ABI_RESTORATION,
            PROP_TERMINATION,
            PROP_SPEC_AGREEMENT,
            PROP_FINAL_MEMORY,
            PROP_RESOURCE_ACCOUNTING,
            PROP_LEAKAGE,
        ];
        B[self as usize]
    }
    pub const fn required_for_profile(profile: ReleaseProfile) -> &'static [Self] {
        use BridgeTransferredProperty as B;
        const ALL: [B; 8] = [
            B::ReturnValue,
            B::AccessSafety,
            B::AbiRestoration,
            B::Termination,
            B::ResourceAccounting,
            B::SpecAgreement,
            B::FinalMemory,
            B::Leakage,
        ];
        match profile {
            ReleaseProfile::CompilationVerified => ALL.split_at(5).0,
            ReleaseProfile::SpecVerified => ALL.split_at(6).0,
            ReleaseProfile::CallableCallee => ALL.split_at(7).0,
            ReleaseProfile::SecretHandlingExecution => &ALL,
        }
    }
}
sealed_record! {
    #[derive(PartialOrd, Ord, Hash)]
    pub struct TrustedBridgeRule {
        copy source_model: BridgedSourceModel,
        copy target_model: AdmittedTargetModel,
        copy bridge_theorem_digest: [u8; 32],
        ref transferred_properties: BTreeSet<BridgeTransferredProperty>,
    }
}
impl TrustedBridgeRule {
    pub fn new(
        source_model: BridgedSourceModel,
        target_model: AdmittedTargetModel,
        bridge_theorem_digest: [u8; 32],
        transferred_properties: BTreeSet<BridgeTransferredProperty>,
    ) -> Result<Self, APE> {
        achk!(
            nz32(&bridge_theorem_digest),
            E_THEOREM_REF_INVALID,
            "zero bridge"
        );
        achk!(
            !transferred_properties.is_empty(),
            E_ADMISSION_BRIDGE_PROPERTY_NOT_TRANSFERRED,
            "empty"
        );
        Ok(Self {
            source_model,
            target_model,
            bridge_theorem_digest,
            transferred_properties,
        })
    }
    pub fn full_transfer(
        s: BridgedSourceModel,
        t: AdmittedTargetModel,
        d: [u8; 32],
    ) -> Result<Self, APE> {
        Self::new(
            s,
            t,
            d,
            BridgeTransferredProperty::required_for_profile(
                ReleaseProfile::SecretHandlingExecution,
            )
            .iter()
            .copied()
            .collect(),
        )
    }
    pub fn transfers(&self, prop: BridgeTransferredProperty) -> bool {
        self.transferred_properties.contains(&prop)
    }
    pub fn matches_bridge(
        &self,
        s: BridgedSourceModel,
        t: AdmittedTargetModel,
        thm: &TheoremRef,
    ) -> bool {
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
        source_model: BridgedSourceModel,
        target_model: AdmittedTargetModel,
        bridge_theorem: TheoremRef,
    },
}
macro_rules! model_match_fns {
    ($($m:ident : $stack:expr),+ $(,)?) => {
        $(pub fn $m(&self, other: &Self, tb: Option<&TrustedBridgeRule>) -> bool {
            self.matches_model(other, tb, $stack)
        })+
    };
}
impl ExecutionModel {
    pub const fn label(&self) -> &'static str {
        match self.effective_admitted_model() {
            Some(t) => t.as_str(),
            None => "noble_region_machine",
        }
    }
    pub const fn is_model_only(&self) -> bool {
        matches!(self, Self::NobleRegionMachine)
    }
    pub const fn as_direct_bridged_source(&self) -> Option<BridgedSourceModel> {
        match self {
            Self::NobleRegionMachine => Some(BridgedSourceModel::NobleRegionMachine),
            _ => None,
        }
    }
    pub const fn as_direct_admitted_target(&self) -> Option<AdmittedTargetModel> {
        use AdmittedTargetModel as A;
        match self {
            Self::X86_64StoreWorld => Some(A::X86_64StoreWorld),
            Self::X86_64RegAllocLinked => Some(A::X86_64RegAllocLinked),
            Self::X86_64NativeAdmitted => Some(A::X86_64NativeAdmitted),
            Self::NobleRegionMachine
            | Self::BridgedToAdmitted {
                source_model: _,
                target_model: _,
                bridge_theorem: _,
            } => None,
        }
    }
    pub const fn effective_admitted_model(&self) -> Option<AdmittedTargetModel> {
        match self {
            Self::BridgedToAdmitted {
                source_model: _,
                target_model,
                bridge_theorem: _,
            } => Some(*target_model),
            other => other.as_direct_admitted_target(),
        }
    }
    fn matches_structural(&self, other: &Self, allow_src: bool) -> bool {
        match self {
            Self::BridgedToAdmitted {
                source_model: s,
                target_model: t,
                bridge_theorem: _,
            } => {
                (allow_src || !other.is_model_only())
                    && (other == self
                        || other.as_direct_admitted_target() == Some(*t)
                        || (allow_src && other.as_direct_bridged_source() == Some(*s)))
            }
            _ => self == other,
        }
    }
    fn matches_model(&self, m: &Self, tb: Option<&TrustedBridgeRule>, stack: bool) -> bool {
        let ok = match self {
            Self::BridgedToAdmitted {
                source_model: s,
                target_model: t,
                bridge_theorem: b,
            } => tb.is_some_and(|r| {
                r.matches_bridge(*s, *t, b)
                    && r.transfers(BridgeTransferredProperty::ResourceAccounting)
                    && (!stack || r.transfers(BridgeTransferredProperty::FinalMemory))
            }),
            _ => true,
        };
        ok && self.matches_structural(m, !stack)
    }
    model_match_fns!(matches_bound_model: false, matches_stack_bound_model: true);
    pub fn digest_blake3(&self) -> [u8; 32] {
        let mut h = H::dom(EXECUTION_MODEL_DIGEST_DOMAIN);
        match self {
            Self::NobleRegionMachine => {
                h.b(0);
            }
            Self::X86_64StoreWorld => {
                h.b(1);
            }
            Self::X86_64RegAllocLinked => {
                h.b(2);
            }
            Self::X86_64NativeAdmitted => {
                h.b(3);
            }
            Self::BridgedToAdmitted {
                source_model: s,
                target_model: t,
                bridge_theorem: b,
            } => {
                h.b(4).cs(s.as_str()).cs(t.as_str());
                b.hash_into(&mut h);
            }
        }
        h.fin()
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ProofScope {
    UnboundedSymbolic,
    BoundedDomain { max_input_measure: u64 },
}
impl ProofScope {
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
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum AuthorityKind {
    ConsumerOwned,
    UntrustedExternal,
}
#[doc = "```compile_fail,E0451\nuse noble_verify_core::evidence::ConsumerAuthorityToken; fn forge() { let _ = ConsumerAuthorityToken { kind: todo!(), statement_blake3: [7u8; 32] }; }\n```"]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConsumerAuthorityToken {
    kind: AuthorityKind,
    statement_blake3: [u8; 32],
}
impl ConsumerAuthorityToken {
    pub const fn untrusted_external() -> Self {
        Self {
            kind: AuthorityKind::UntrustedExternal,
            statement_blake3: [0u8; 32],
        }
    }
    pub const fn is_consumer_owned(&self) -> bool {
        matches!(self.kind, AuthorityKind::ConsumerOwned)
    }
    pub const fn statement_blake3(&self) -> [u8; 32] {
        self.statement_blake3
    }
    pub(crate) fn mint_consumer_owned(statement_blake3: [u8; 32]) -> Result<Self, APE> {
        achk!(
            nz32(&statement_blake3),
            E_ADMISSION_STATEMENT_NOT_CONSUMER_OWNED,
            "zero stmt"
        );
        Ok(Self {
            kind: AuthorityKind::ConsumerOwned,
            statement_blake3,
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
impl EvidenceIdentities {
    fn validate(&self) -> Result<(), APE> {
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
        ref identities: EvidenceIdentities,
        ref execution_model: ExecutionModel,
        copy proof_scope: ProofScope,
        ref adapter_meta: AdapterSoundnessMeta,
        ref properties: EstablishedProperties,
    }
}
impl ResearchEvidence {
    pub fn new(
        identities: EvidenceIdentities,
        execution_model: ExecutionModel,
        proof_scope: ProofScope,
        adapter_meta: AdapterSoundnessMeta,
        properties: EstablishedProperties,
    ) -> Result<Self, APE> {
        identities.validate()?;
        adapter_meta.validate()?;
        properties.final_memory.validate_units()?;
        if let ResourceEvidence::Proven(ref b) = properties.execution_bound {
            achk!(
                execution_model.matches_structural(b.execution_model(), true),
                E_EVIDENCE_BOUND_MODEL_MISMATCH,
                "bound model"
            );
        }
        if let PS::Established(ref sb) = properties.final_memory.stack_bound {
            achk!(
                execution_model.matches_structural(sb.execution_model(), false),
                E_ADMISSION_STACK_BOUND_MODEL_MISMATCH,
                "stack model"
            );
        }
        Ok(Self {
            identities,
            execution_model,
            proof_scope,
            adapter_meta,
            properties,
        })
    }
}
pub fn repackage_evidence(
    src: &ResearchEvidence,
    p: &PropertyProjection,
    meta: &AdapterSoundnessMeta,
) -> Result<ResearchEvidence, APE> {
    meta.validate()?;
    src.adapter_meta.validate()?;
    let PropertyProjection {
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
    let EstablishedProperties {
        return_value,
        final_memory,
        spec_agreement,
        termination,
        execution_bound,
        access_safety,
        abi_restoration,
        leakage,
    } = &src.properties;
    let projected = EstablishedProperties {
        return_value: return_value.project(pr),
        final_memory: final_memory.project([f0, f1, f2, f3, f4, f5, f6]),
        spec_agreement: spec_agreement.project(ps),
        termination: termination.project(pt),
        execution_bound: match pb {
            ProjectionChoice::Keep => execution_bound.clone(),
            ProjectionChoice::Drop => ResourceEvidence::NotEstablished,
        },
        access_safety: access_safety.project(pa),
        abi_restoration: abi_restoration.project(pabi),
        leakage: match pl {
            ProjectionChoice::Keep => leakage.clone(),
            ProjectionChoice::Drop => None,
        },
    };
    verify_repackage_monotone(&src.properties, &projected)?;
    ResearchEvidence::new(
        src.identities.clone(),
        src.execution_model.clone(),
        src.proof_scope,
        meta.clone(),
        projected,
    )
}
pub fn verify_repackage_monotone(
    src: &EstablishedProperties,
    tgt: &EstablishedProperties,
) -> Result<(), APE> {
    let (
        EstablishedProperties {
            return_value: sr,
            final_memory: sfm,
            spec_agreement: ss,
            termination: st,
            execution_bound: sb,
            access_safety: sa,
            abi_restoration: sabi,
            leakage: sl,
        },
        EstablishedProperties {
            return_value: tr,
            final_memory: tfm,
            spec_agreement: ts,
            termination: tt,
            execution_bound: tb,
            access_safety: ta,
            abi_restoration: tabi,
            leakage: tl,
        },
    ) = (src, tgt);
    for (n, s, t) in [
        ("return_value", sr, tr),
        ("termination", st, tt),
        ("access_safety", sa, ta),
        ("abi_restoration", sabi, tabi),
    ] {
        chk_mono(n, s, t)?;
    }
    for ((n, s), (_, t)) in sfm.theorem_fields().into_iter().zip(tfm.theorem_fields()) {
        chk_mono(n, s, t)?;
    }
    chk_mono(
        "final_memory.stack_bound",
        &sfm.stack_bound,
        &tfm.stack_bound,
    )?;
    chk_mono("spec_agreement", ss, ts)?;
    achk!(
        matches!(tb, ResourceEvidence::NotEstablished) || sb == tb,
        E_WID,
        "bound"
    );
    achk!(tl.is_none() || sl == tl, E_WID, "leakage");
    Ok(())
}
fn chk_mono<T: PartialEq>(field: &str, src: &PS<T>, tgt: &PS<T>) -> Result<(), APE> {
    match (src, tgt) {
        (_, PS::NotEstablished) => Ok(()),
        (PS::Established(s), PS::Established(t)) if s == t => Ok(()),
        _ => Err(aerr(E_WID, format!("widened `{field}`"))),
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
impl ReleaseProfile {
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
impl ConsumerAdmissionPolicy {
    pub fn strict(checker_digest: [u8; 32]) -> Result<Self, APE> {
        use AdmittedTargetModel as A;
        achk!(nz32(&checker_digest), E_CHK, "zero");
        Ok(Self {
            admitted_models: [
                A::X86_64NativeAdmitted,
                A::X86_64StoreWorld,
                A::X86_64RegAllocLinked,
            ]
            .into_iter()
            .collect(),
            trusted_bridges: BTreeSet::new(),
            required_pinned_spec_id: None,
            required_leakage_policy: None,
            required_checker_digest: checker_digest,
            allow_bounded_domain: false,
            allowed_bounded_domain: None,
        })
    }
    pub fn with_trusted_bridge(mut self, rule: TrustedBridgeRule) -> Self {
        self.trusted_bridges.insert(rule);
        self
    }
    pub fn mint_verified_authority(
        &self,
        stmt_b3: [u8; 32],
    ) -> Result<ConsumerAuthorityToken, APE> {
        achk!(nz32(&self.required_checker_digest), E_CHK, "zero");
        ConsumerAuthorityToken::mint_consumer_owned(stmt_b3)
    }
    pub fn authorize(
        &self,
        ev: &ResearchEvidence,
        profile: ReleaseProfile,
    ) -> Result<AdmissionCapability, APE> {
        use CoreExecutionModelKind as CK;
        use ExecutionModel as EM;
        let (
            Self {
                admitted_models: models,
                trusted_bridges: bridges,
                required_pinned_spec_id: pin_spec,
                required_leakage_policy: req_lp,
                required_checker_digest: req_chk,
                allow_bounded_domain: allow_bnd,
                allowed_bounded_domain: allowed_bnd,
            },
            ResearchEvidence {
                identities: ids,
                execution_model: model,
                proof_scope: scope,
                adapter_meta: meta,
                properties: props,
            },
        ) = (self, ev);
        achk!(nz32(req_chk), E_CHK, "zero");
        ids.validate()?;
        meta.validate()?;
        props.final_memory.validate_units()?;
        let (model_kind, target_model_admitted, bridge) = match model {
            EM::NobleRegionMachine => (CK::ModelOnly, false, None),
            EM::X86_64StoreWorld | EM::X86_64RegAllocLinked | EM::X86_64NativeAdmitted => (
                CK::DirectAdmitted,
                model
                    .as_direct_admitted_target()
                    .is_some_and(|t| models.contains(&t)),
                None,
            ),
            EM::BridgedToAdmitted {
                source_model: s,
                target_model: t,
                bridge_theorem: b,
            } => (
                CK::BridgedToAdmitted,
                models.contains(t),
                bridges.iter().find(|r| r.matches_bridge(*s, *t, b)),
            ),
        };
        let EstablishedProperties {
            return_value,
            final_memory: fm,
            spec_agreement,
            termination,
            execution_bound,
            access_safety,
            abi_restoration,
            leakage,
        } = props;
        let (has_proven_bound, bound_sample_value, bound_model_matches) = match execution_bound {
            ResourceEvidence::NotEstablished => (false, 0, false),
            ResourceEvidence::Proven(b) => (
                true,
                if b.expr().validate_no_placeholder().is_err() {
                    u64::MAX
                } else if let BoundExpr::Const(v) = b.expr() {
                    *v
                } else {
                    0
                },
                model.matches_bound_model(b.execution_model(), bridge),
            ),
        };
        let (has_spec_agreement, spec_id_matches) =
            spec_agreement
                .as_established()
                .map_or((false, false), |sa| {
                    (
                        true,
                        ids.spec_id == Some(sa.spec_id) && pin_spec.is_none_or(|p| sa.spec_id == p),
                    )
                });
        let (has_leakage_policy, ev_obs, ev_rank) = leakage.as_ref().map_or((false, 0, 0), |le| {
            let (o, r) = le.policy.observer_and_rank();
            (true, o, r)
        });
        let (req_obs, req_rank) = req_lp.map_or((ev_obs, 1), LeakagePolicyKind::observer_and_rank);
        admit_policy_decision(&AdmissionPolicyInput {
            profile: profile.to_core(),
            checker_digest_nonzero: true,
            checker_digest_matches: ids.checker_digest == *req_chk,
            consumer_owned_statement: ids.statement_authority.is_consumer_owned()
                && nz32(&ids.statement_authority.statement_blake3()),
            proof_scope: match *scope {
                ProofScope::UnboundedSymbolic => CoreProofScope::UnboundedSymbolic,
                ProofScope::BoundedDomain { max_input_measure } => {
                    CoreProofScope::BoundedDomain { max_input_measure }
                }
            },
            allow_bounded_domain: *allow_bnd,
            allowed_bounded_domain: allowed_bnd.unwrap_or(0),
            model_kind,
            target_model_admitted,
            bridge_registered: bridge.is_some(),
            bridge_transferred_mask: bridge.map_or(0, TrustedBridgeRule::mask),
            has_proven_bound,
            bound_sample_value,
            bound_model_matches,
            stack_bound_model_matches: fm
                .stack_bound
                .as_established()
                .is_none_or(|sb| model.matches_stack_bound_model(sb.execution_model(), bridge)),
            has_return_value: return_value.is_established(),
            has_access_safety: access_safety.is_established(),
            has_abi_restoration: abi_restoration.is_established(),
            has_termination: termination.is_established(),
            has_spec_agreement,
            spec_id_matches,
            has_complete_final_memory: fm.check_complete_for_callable_callee().is_ok(),
            has_leakage_policy,
            required_leakage_observer: req_obs,
            evidence_leakage_observer: ev_obs,
            required_leakage_rank: req_rank,
            evidence_leakage_rank: ev_rank,
        })
        .map_err(|e| map_core_err(e, profile, model, fm))?;
        let proven_bound = execution_bound
            .as_proven()
            .cloned()
            .ok_or_else(|| aerr(E_ADMISSION_BOUND_REQUIRED, "bound"))?;
        let mut cap = AdmissionCapability {
            profile,
            identities: ids.clone(),
            execution_model: model.clone(),
            proof_scope: *scope,
            adapter_meta: meta.clone(),
            properties: props.clone(),
            proven_bound,
            capability_blake3: [0u8; 32],
        };
        let mut h = H::dom(ADMISSION_CAPABILITY_DIGEST_DOMAIN);
        cap.hash_fields(&mut h);
        cap.capability_blake3 = h.fin();
        Ok(cap)
    }
}
fn map_core_err(
    err: AdmissionCoreError,
    profile: ReleaseProfile,
    model: &ExecutionModel,
    fm: &CallerVisibleMemoryObligations,
) -> APE {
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
        format!(
            "admission ({err:?}) on `{}`/`{}`",
            profile.as_str(),
            model.label()
        ),
    )
}
fn hash_prop(h: &mut H, label: &[u8], status: &PS<TheoremRef>) {
    h.u(label)
        .opt(status.as_established(), |h, tr| tr.hash_into(h));
}
#[doc = "```compile_fail,E0451\nuse noble_verify_core::evidence::AdmissionCapability; fn forge() { let _ = AdmissionCapability { profile: todo!(), identities: todo!(), execution_model: todo!(), proof_scope: todo!(), adapter_meta: todo!(), properties: todo!(), proven_bound: todo!(), capability_blake3: [9u8; 32] }; }\n```"]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdmissionCapability {
    profile: ReleaseProfile,
    identities: EvidenceIdentities,
    execution_model: ExecutionModel,
    proof_scope: ProofScope,
    adapter_meta: AdapterSoundnessMeta,
    properties: EstablishedProperties,
    proven_bound: ProvenBound,
    capability_blake3: [u8; 32],
}
impl_getters!(AdmissionCapability {
    copy profile: ReleaseProfile,
    ref identities: EvidenceIdentities,
    ref execution_model: ExecutionModel,
    copy proof_scope: ProofScope,
    ref adapter_meta: AdapterSoundnessMeta,
    ref properties: EstablishedProperties,
    ref proven_bound: ProvenBound,
    copy capability_blake3: [u8; 32],
});
impl AdmissionCapability {
    fn hash_fields(&self, h: &mut H) {
        let Self {
            profile,
            identities,
            execution_model,
            proof_scope,
            adapter_meta,
            properties,
            proven_bound,
            capability_blake3: _,
        } = self;
        h.ls(profile.as_str());
        identities.hash_into(h);
        h.u(&execution_model.digest_blake3());
        proof_scope.hash_into(h);
        adapter_meta.hash_into(h);
        properties.hash_into(h);
        h.u(&proven_bound.digest_blake3());
    }
    fn derived_blake3(&self, domain: &str) -> [u8; 32] {
        let mut h = H::dom(domain);
        h.u(&self.capability_blake3);
        self.hash_fields(&mut h);
        h.fin()
    }
    #[doc = "```compile_fail,E0308\nuse noble_verify_core::evidence::{AdmissionCapability, ConsumerAdmissionPolicy, ReleaseProfile, ResearchEvidence, TheoremRef}; fn reject_raw(p: &ConsumerAdmissionPolicy, e: &ResearchEvidence, raw: &TheoremRef) { let _ = AdmissionCapability::from_verified_replay(p, e, ReleaseProfile::CompilationVerified, raw); }\n```"]
    pub fn from_verified_replay(
        policy: &ConsumerAdmissionPolicy,
        evidence: &ResearchEvidence,
        required_profile: ReleaseProfile,
        verified_theorem: &VerifiedTheoremRef,
    ) -> Result<Self, APE> {
        let VerifiedTheoremRef {
            theorem_ref,
            replay_digest_blake3,
        } = verified_theorem;
        achk!(
            nz32(replay_digest_blake3) && nz32(&theorem_ref.statement_blake3()),
            E_UNV,
            "zero"
        );
        achk!(
            crate::pqc_lms::ct_root_eq(
                &theorem_ref.statement_blake3(),
                &evidence.identities().statement_authority.statement_blake3()
            ),
            E_UNV,
            "stmt"
        );
        policy.authorize(evidence, required_profile)
    }
}
macro_rules! cap_wrapper {
    ($name:ident, $field:ident) => {
        sealed_record! {
            pub struct $name {
                raw cap: AdmissionCapability,
                copy $field: [u8; 32],
            }
        }
        delegate_getters!($name => cap {
            const profile: ReleaseProfile,
            fn identities: &EvidenceIdentities,
            fn execution_model: &ExecutionModel,
            const proof_scope: ProofScope,
            fn adapter_meta: &AdapterSoundnessMeta,
            fn properties: &EstablishedProperties,
            fn proven_bound: &ProvenBound,
            const capability_blake3: [u8; 32],
        });
    };
}
cap_wrapper!(AdmissionSlotBinding, slot_binding_blake3);
impl AdmissionSlotBinding {
    pub fn from_capability(cap: &AdmissionCapability) -> Result<Self, APE> {
        Ok(Self {
            slot_binding_blake3: cap.derived_blake3(ADMISSION_SLOT_BINDING_DIGEST_DOMAIN),
            cap: cap.clone(),
        })
    }
}
cap_wrapper!(CallableCalleeWitness, callee_witness_blake3);
impl CallableCalleeWitness {
    pub fn from_capability(cap: &AdmissionCapability) -> Result<Self, APE> {
        achk!(
            matches!(
                cap.profile(),
                ReleaseProfile::CallableCallee | ReleaseProfile::SecretHandlingExecution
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
