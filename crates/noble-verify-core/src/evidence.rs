#![forbid(unsafe_code)]
//! Common Evidence Interface, Research vs Admission Capability Separation, and Adapter Laws (`noble-verify-core::evidence`).

use alloc::{collections::BTreeSet, format, string::String};
use noble_pcc_elf_core::admission_core::{
    admit_policy_decision, AdmissionCoreError, AdmissionPolicyInput, CoreExecutionModelKind, CoreProofScope,
    CoreReleaseProfile, PROP_ABI_RESTORATION, PROP_ACCESS_SAFETY, PROP_FINAL_MEMORY, PROP_LEAKAGE,
    PROP_RESOURCE_ACCOUNTING, PROP_RETURN_VALUE, PROP_SPEC_AGREEMENT, PROP_TERMINATION,
};
use crate::recipe::{
    define_coded_error, delegate_getters, ensure, hash_cstr, hash_domain, hash_len_str, hash_opt_32, hash_u64,
    impl_getters, is_ascii_graphic_ident, pub_err_codes,
};
use crate::resource_bound::{BoundExpr, ProvenBound, ResourceEvidence, ResourceUnit};

pub const EXECUTION_MODEL_DIGEST_DOMAIN: &str = "noble-execution-model-digest/v1"; pub const ADMISSION_CAPABILITY_DIGEST_DOMAIN: &str = "noble-admission-capability-digest/v1";
pub const ADMISSION_SLOT_BINDING_DIGEST_DOMAIN: &str = "noble-admission-slot-binding-digest/v1"; pub const CALLABLE_CALLEE_WITNESS_DIGEST_DOMAIN: &str = "noble-callable-callee-witness-digest/v1";
pub const VERIFIED_THEOREM_REF_EXPORT_DOMAIN: &str = "noble-verified-theorem-ref-export/v1"; pub const VERIFIED_THEOREM_REF_DELTA_DOMAIN: &str = "noble-verified-theorem-ref-delta/v1";

pub_err_codes!(
    E_ADAPTER_ZEROED_STACK_ASSUMPTION, E_ADAPTER_VACUOUS_ENTRY_PRECONDITION, E_ADAPTER_UNCONSTRAINED_RESOURCE_OBSERVER,
    E_ADAPTER_WIDENED_GUARANTEE, E_ADMISSION_BOUND_REQUIRED, E_ADMISSION_MODEL_ONLY_NOT_ADMITTED,
    E_ADMISSION_STATEMENT_NOT_CONSUMER_OWNED, E_ADMISSION_CHECKER_DIGEST_MISMATCH, E_ADMISSION_MISSING_RETURN_VALUE,
    E_ADMISSION_MISSING_ACCESS_SAFETY, E_ADMISSION_MISSING_ABI_RESTORATION, E_ADMISSION_MISSING_TERMINATION,
    E_ADMISSION_MISSING_SPEC_AGREEMENT, E_ADMISSION_SPEC_ID_MISMATCH, E_ADMISSION_INCOMPLETE_FINAL_MEMORY,
    E_ADMISSION_MISSING_LEAKAGE_POLICY, E_ADMISSION_LEAKAGE_POLICY_MISMATCH, E_ADMISSION_PROFILE_TOO_WEAK_FOR_CALLEE,
    E_EVIDENCE_BOUND_MODEL_MISMATCH, E_EVIDENCE_STACK_BOUND_WRONG_UNIT, E_EVIDENCE_INVALID_IDENTIFIER,
    E_THEOREM_REF_INVALID, E_THEOREM_REF_UNVERIFIED_REPLAY, E_ADMISSION_UNTRUSTED_BRIDGE,
    E_ADMISSION_BRIDGE_PROPERTY_NOT_TRANSFERRED, E_ADMISSION_BOUNDED_DOMAIN_REJECTED, E_POLICY_CHECKER_DIGEST_REQUIRED,
    E_ADMISSION_STACK_BOUND_MODEL_MISMATCH,
);

define_coded_error!(AdmissionPolicyError);

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TheoremRef { module: String, theorem_name: String, statement_blake3: [u8; 32] }
impl_getters!(TheoremRef { ref module: str, ref theorem_name: str, copy statement_blake3: [u8; 32] });

impl TheoremRef {
    pub fn new(module: impl Into<String>, theorem_name: impl Into<String>, statement_blake3: [u8; 32]) -> Result<Self, AdmissionPolicyError> {
        let (module, theorem_name) = (module.into(), theorem_name.into());
        ensure!(statement_blake3 != [0u8; 32], AdmissionPolicyError::new(E_THEOREM_REF_INVALID, "TheoremRef rejects all-zero statement_blake3"));
        ensure!(is_ascii_graphic_ident(&module) && is_ascii_graphic_ident(&theorem_name), AdmissionPolicyError::new(E_THEOREM_REF_INVALID, "TheoremRef requires printable ASCII module and theorem_name"));
        Ok(Self { module, theorem_name, statement_blake3 })
    }
    pub fn from_checked_export(receipt: &crate::ports::CheckedExportReceipt, module: &str) -> Result<Self, AdmissionPolicyError> {
        Ok(VerifiedTheoremRef::from_checked_export(receipt, module)?.theorem_ref)
    }
    pub fn from_binary_delta_report(report: &crate::lean_kernel_nostd::BinaryDeltaKernelReport, module: &str, statement_blake3: [u8; 32]) -> Result<Self, AdmissionPolicyError> {
        Ok(VerifiedTheoremRef::from_binary_delta_report(report, module, statement_blake3)?.theorem_ref)
    }
    pub(crate) fn hash_into(&self, h: &mut blake3::Hasher) {
        let Self { module, theorem_name, statement_blake3 } = self;
        hash_len_str(h, module); hash_len_str(h, theorem_name); h.update(statement_blake3);
    }
}

/// Replay-minted, unforgeable reference to an independently CIC-checked Lean theorem.
/// ```compile_fail,E0451
/// use noble_verify_core::evidence::{TheoremRef, VerifiedTheoremRef};
/// fn forge(tr: TheoremRef) -> VerifiedTheoremRef { VerifiedTheoremRef { theorem_ref: tr, replay_digest_blake3: [0x11u8; 32] } }
/// ```
/// ```compile_fail,E0308
/// use noble_verify_core::evidence::{TheoremRef, VerifiedTheoremRef};
/// fn needs_verified(_: &VerifiedTheoremRef) {}
/// fn unverified(t: &TheoremRef) { needs_verified(t); }
/// ```
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct VerifiedTheoremRef {
    theorem_ref: TheoremRef,
    replay_digest_blake3: [u8; 32],
}
impl VerifiedTheoremRef {
    pub fn from_checked_export(receipt: &crate::ports::CheckedExportReceipt, module: &str) -> Result<Self, AdmissionPolicyError> {
        ensure!(receipt.checked_decls() != 0 && receipt.checked_theorems() != 0, AdmissionPolicyError::new(E_THEOREM_REF_UNVERIFIED_REPLAY, "CheckedExportReceipt proved zero decls/theorems"));
        ensure!(receipt.export_blake3() != [0u8; 32] && receipt.theorem_type_blake3() != [0u8; 32], AdmissionPolicyError::new(E_THEOREM_REF_UNVERIFIED_REPLAY, "CheckedExportReceipt has all-zero digest"));
        let theorem_ref = TheoremRef::new(module, receipt.theorem_name(), receipt.theorem_type_blake3())?;
        let mut h = hash_domain(VERIFIED_THEOREM_REF_EXPORT_DOMAIN);
        h.update(&receipt.export_blake3()); h.update(&receipt.theorem_type_blake3());
        hash_u64(&mut h, receipt.checked_decls() as u64); hash_u64(&mut h, receipt.checked_theorems() as u64);
        theorem_ref.hash_into(&mut h);
        Ok(VerifiedTheoremRef { theorem_ref, replay_digest_blake3: *h.finalize().as_bytes() })
    }
    pub fn from_binary_delta_report(report: &crate::lean_kernel_nostd::BinaryDeltaKernelReport, module: &str, statement_blake3: [u8; 32]) -> Result<Self, AdmissionPolicyError> {
        ensure!(report.delta_checked_decls() != 0 && report.delta_checked_theorems() != 0, AdmissionPolicyError::new(E_THEOREM_REF_UNVERIFIED_REPLAY, "BinaryDeltaKernelReport proved zero decls/theorems"));
        ensure!(report.base_closure_blake3() != [0u8; 32] && report.delta_payload_blake3() != [0u8; 32], AdmissionPolicyError::new(E_THEOREM_REF_UNVERIFIED_REPLAY, "BinaryDeltaKernelReport has all-zero digest"));
        let target_root = report.target_root().ok_or_else(|| AdmissionPolicyError::new(E_THEOREM_REF_UNVERIFIED_REPLAY, "missing target_root"))?;
        let meaning_closure = report.meaning_closure_blake3().ok_or_else(|| AdmissionPolicyError::new(E_THEOREM_REF_UNVERIFIED_REPLAY, "missing meaning_closure_blake3"))?;
        let theorem_ref = TheoremRef::new(module, target_root, statement_blake3)?;
        let mut h = hash_domain(VERIFIED_THEOREM_REF_DELTA_DOMAIN);
        h.update(&report.base_closure_blake3()); h.update(&report.delta_payload_blake3());
        h.update(&meaning_closure); h.update(&statement_blake3);
        theorem_ref.hash_into(&mut h);
        Ok(VerifiedTheoremRef { theorem_ref, replay_digest_blake3: *h.finalize().as_bytes() })
    }
    pub const fn as_theorem_ref(&self) -> &TheoremRef { &self.theorem_ref }
    pub const fn replay_digest_blake3(&self) -> [u8; 32] { self.replay_digest_blake3 }
}
delegate_getters!(VerifiedTheoremRef => theorem_ref { fn module: &str, fn theorem_name: &str, const statement_blake3: [u8; 32] });

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PropertyStatus<T> { Established(T), NotEstablished }
impl<T> PropertyStatus<T> {
    pub const fn is_established(&self) -> bool { matches!(self, Self::Established(_)) }
    pub fn as_established(&self) -> Option<&T> { match self { Self::Established(v) => Some(v), Self::NotEstablished => None } }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CallerVisibleMemoryObligations {
    pub output_bytes_match_source: PropertyStatus<TheoremRef>, pub preservation_outside_write_footprint: PropertyStatus<TheoremRef>,
    pub private_frame_extent: PropertyStatus<TheoremRef>, pub stack_safety: PropertyStatus<TheoremRef>,
    pub return_slot_integrity: PropertyStatus<TheoremRef>, pub region_frame_disjointness: PropertyStatus<TheoremRef>,
    pub stack_bound: PropertyStatus<ProvenBound>,
}
impl CallerVisibleMemoryObligations {
    pub const fn none_established() -> Self {
        Self {
            output_bytes_match_source: PropertyStatus::NotEstablished, preservation_outside_write_footprint: PropertyStatus::NotEstablished,
            private_frame_extent: PropertyStatus::NotEstablished, stack_safety: PropertyStatus::NotEstablished,
            return_slot_integrity: PropertyStatus::NotEstablished, region_frame_disjointness: PropertyStatus::NotEstablished,
            stack_bound: PropertyStatus::NotEstablished,
        }
    }
    pub fn validate_units(&self) -> Result<(), AdmissionPolicyError> {
        let Self { output_bytes_match_source: _, preservation_outside_write_footprint: _, private_frame_extent: _, stack_safety: _, return_slot_integrity: _, region_frame_disjointness: _, stack_bound } = self;
        if let PropertyStatus::Established(b) = stack_bound {
            ensure!(b.unit() == ResourceUnit::StackBytes, AdmissionPolicyError::new(E_EVIDENCE_STACK_BOUND_WRONG_UNIT, format!("stack_bound must use `stack_bytes`, got `{}`", b.unit().as_str())));
        }
        Ok(())
    }
    pub fn check_complete_for_callable_callee(&self) -> Result<(), AdmissionPolicyError> {
        let Self { output_bytes_match_source, preservation_outside_write_footprint, private_frame_extent, stack_safety, return_slot_integrity, region_frame_disjointness, stack_bound } = self;
        self.validate_units()?;
        for (ok, f) in [
            (output_bytes_match_source.is_established(), "output_bytes_match_source"), (preservation_outside_write_footprint.is_established(), "preservation_outside_write_footprint"),
            (private_frame_extent.is_established(), "private_frame_extent"), (stack_safety.is_established(), "stack_safety"),
            (return_slot_integrity.is_established(), "return_slot_integrity"), (region_frame_disjointness.is_established(), "region_frame_disjointness"),
            (stack_bound.is_established(), "stack_bound"),
        ] { ensure!(ok, AdmissionPolicyError::new(E_ADMISSION_INCOMPLETE_FINAL_MEMORY, format!("missing final_memory.{f}"))); }
        Ok(())
    }
    fn hash_into(&self, h: &mut blake3::Hasher) {
        let Self { output_bytes_match_source, preservation_outside_write_footprint, private_frame_extent, stack_safety, return_slot_integrity, region_frame_disjointness, stack_bound } = self;
        for (lbl, p) in [
            (&b"output_bytes_match_source"[..], output_bytes_match_source), (&b"preservation_outside_write_footprint"[..], preservation_outside_write_footprint),
            (&b"private_frame_extent"[..], private_frame_extent), (&b"stack_safety"[..], stack_safety),
            (&b"return_slot_integrity"[..], return_slot_integrity), (&b"region_frame_disjointness"[..], region_frame_disjointness),
        ] { hash_prop_theorem(h, lbl, p); }
        h.update(b"stack_bound"); hash_opt_32(h, stack_bound.as_established().map(ProvenBound::digest_blake3).as_ref());
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpecAgreementEvidence { pub spec_id: [u8; 32], pub behavioral_spec_ref: TheoremRef }
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum LeakagePolicyKind { ConstantTimeControlAndAddress, ConstantTimeFullMicroarchFence }
impl LeakagePolicyKind {
    pub const fn as_str(self) -> &'static str { match self { Self::ConstantTimeControlAndAddress => "ct_control_and_address", Self::ConstantTimeFullMicroarchFence => "ct_full_microarch_fence" } }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LeakagePolicyEvidence { pub policy: LeakagePolicyKind, pub theorem_ref: TheoremRef }
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StackInitialStateAssumption { ArbitraryStackMem0, Zeroed }
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EntryPreconditionWitness { Inhabited(TheoremRef), UnverifiedOrVacuous }
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResourceObserverKind { ConcreteComputable, ExistentialPeakOrSteps }

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdapterSoundnessMeta { pub stack_mem_initial: StackInitialStateAssumption, pub entry_precondition: EntryPreconditionWitness, pub resource_observer: ResourceObserverKind }
impl AdapterSoundnessMeta {
    pub fn validate(&self) -> Result<(), AdmissionPolicyError> {
        let Self { stack_mem_initial, entry_precondition, resource_observer } = self;
        ensure!(!matches!(stack_mem_initial, StackInitialStateAssumption::Zeroed), AdmissionPolicyError::new(E_ADAPTER_ZEROED_STACK_ASSUMPTION, "initial stack memory must be ArbitraryStackMem0"));
        ensure!(!matches!(entry_precondition, EntryPreconditionWitness::UnverifiedOrVacuous), AdmissionPolicyError::new(E_ADAPTER_VACUOUS_ENTRY_PRECONDITION, "entry precondition must be witnessed as Inhabited"));
        ensure!(!matches!(resource_observer, ResourceObserverKind::ExistentialPeakOrSteps), AdmissionPolicyError::new(E_ADAPTER_UNCONSTRAINED_RESOURCE_OBSERVER, "resource observer must be ConcreteComputable"));
        Ok(())
    }
    fn hash_into(&self, h: &mut blake3::Hasher) {
        let Self { stack_mem_initial, entry_precondition, resource_observer } = self;
        h.update(&[u8::from(matches!(stack_mem_initial, StackInitialStateAssumption::ArbitraryStackMem0))]);
        match entry_precondition { EntryPreconditionWitness::Inhabited(tr) => { h.update(&[1u8]); tr.hash_into(h); } EntryPreconditionWitness::UnverifiedOrVacuous => { h.update(&[0u8]); } }
        h.update(&[u8::from(matches!(resource_observer, ResourceObserverKind::ConcreteComputable))]);
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EstablishedProperties {
    pub return_value: PropertyStatus<TheoremRef>, pub final_memory: CallerVisibleMemoryObligations,
    pub spec_agreement: PropertyStatus<SpecAgreementEvidence>, pub termination: PropertyStatus<TheoremRef>,
    pub execution_bound: ResourceEvidence, pub access_safety: PropertyStatus<TheoremRef>,
    pub abi_restoration: PropertyStatus<TheoremRef>, pub leakage: Option<LeakagePolicyEvidence>,
}
impl EstablishedProperties {
    fn hash_into(&self, h: &mut blake3::Hasher) {
        let Self { return_value, final_memory, spec_agreement, termination, execution_bound, access_safety, abi_restoration, leakage } = self;
        hash_prop_theorem(h, b"return_value", return_value); final_memory.hash_into(h);
        h.update(b"spec_agreement");
        match spec_agreement { PropertyStatus::NotEstablished => { h.update(&[0u8]); } PropertyStatus::Established(SpecAgreementEvidence { spec_id, behavioral_spec_ref }) => { h.update(&[1u8]); h.update(spec_id); behavioral_spec_ref.hash_into(h); } }
        hash_prop_theorem(h, b"termination", termination);
        h.update(b"execution_bound"); hash_opt_32(h, execution_bound.as_proven().map(ProvenBound::digest_blake3).as_ref());
        hash_prop_theorem(h, b"access_safety", access_safety); hash_prop_theorem(h, b"abi_restoration", abi_restoration);
        h.update(b"leakage");
        match leakage { None => { h.update(&[0u8]); } Some(LeakagePolicyEvidence { policy, theorem_ref }) => { h.update(&[1u8]); hash_len_str(h, policy.as_str()); theorem_ref.hash_into(h); } }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProjectionChoice { Keep, Drop }
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PropertyProjection {
    pub return_value: ProjectionChoice, pub final_memory_output_bytes: ProjectionChoice, pub final_memory_preservation: ProjectionChoice,
    pub final_memory_private_frame: ProjectionChoice, pub final_memory_stack_safety: ProjectionChoice, pub final_memory_return_slot: ProjectionChoice,
    pub final_memory_region_disjointness: ProjectionChoice, pub final_memory_stack_bound: ProjectionChoice, pub spec_agreement: ProjectionChoice,
    pub termination: ProjectionChoice, pub execution_bound: ProjectionChoice, pub access_safety: ProjectionChoice,
    pub abi_restoration: ProjectionChoice, pub leakage: ProjectionChoice,
}
impl PropertyProjection {
    pub const fn keep_all() -> Self {
        let k = ProjectionChoice::Keep;
        Self {
            return_value: k, final_memory_output_bytes: k, final_memory_preservation: k, final_memory_private_frame: k,
            final_memory_stack_safety: k, final_memory_return_slot: k, final_memory_region_disjointness: k, final_memory_stack_bound: k,
            spec_agreement: k, termination: k, execution_bound: k, access_safety: k, abi_restoration: k, leakage: k,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BridgedSourceModel { NobleRegionMachine }
impl BridgedSourceModel { pub const fn as_str(self) -> &'static str { match self { Self::NobleRegionMachine => "noble_region_machine" } } }

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum AdmittedTargetModel { X86_64StoreWorld, X86_64RegAllocLinked, X86_64NativeAdmitted }
impl AdmittedTargetModel {
    pub const fn as_str(self) -> &'static str {
        match self { Self::X86_64StoreWorld => "x86_64_store_world", Self::X86_64RegAllocLinked => "x86_64_regalloc_linked", Self::X86_64NativeAdmitted => "x86_64_native_admitted" }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BridgeTransferredProperty { ReturnValue, AccessSafety, AbiRestoration, Termination, SpecAgreement, FinalMemory, ResourceAccounting, Leakage }
impl BridgeTransferredProperty {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::ReturnValue => "return_value", Self::AccessSafety => "access_safety", Self::AbiRestoration => "abi_restoration",
            Self::Termination => "termination", Self::SpecAgreement => "spec_agreement", Self::FinalMemory => "final_memory",
            Self::ResourceAccounting => "resource_accounting", Self::Leakage => "leakage",
        }
    }
    pub const fn required_for_profile(profile: ReleaseProfile) -> &'static [Self] {
        const ALL: [BridgeTransferredProperty; 8] = [
            BridgeTransferredProperty::ReturnValue, BridgeTransferredProperty::AccessSafety, BridgeTransferredProperty::AbiRestoration,
            BridgeTransferredProperty::Termination, BridgeTransferredProperty::ResourceAccounting, BridgeTransferredProperty::SpecAgreement,
            BridgeTransferredProperty::FinalMemory, BridgeTransferredProperty::Leakage,
        ];
        match profile { ReleaseProfile::CompilationVerified => ALL.split_at(5).0, ReleaseProfile::SpecVerified => ALL.split_at(6).0, ReleaseProfile::CallableCallee => ALL.split_at(7).0, ReleaseProfile::SecretHandlingExecution => &ALL }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TrustedBridgeRule {
    source_model: BridgedSourceModel, target_model: AdmittedTargetModel,
    bridge_theorem_digest: [u8; 32], transferred_properties: BTreeSet<BridgeTransferredProperty>,
}
impl_getters!(TrustedBridgeRule { copy source_model: BridgedSourceModel, copy target_model: AdmittedTargetModel, copy bridge_theorem_digest: [u8; 32], ref transferred_properties: BTreeSet<BridgeTransferredProperty> });
impl TrustedBridgeRule {
    pub fn new(source_model: BridgedSourceModel, target_model: AdmittedTargetModel, bridge_theorem_digest: [u8; 32], transferred_properties: BTreeSet<BridgeTransferredProperty>) -> Result<Self, AdmissionPolicyError> {
        ensure!(bridge_theorem_digest != [0u8; 32], AdmissionPolicyError::new(E_THEOREM_REF_INVALID, "TrustedBridgeRule rejects all-zero digest"));
        ensure!(!transferred_properties.is_empty(), AdmissionPolicyError::new(E_ADMISSION_BRIDGE_PROPERTY_NOT_TRANSFERRED, "TrustedBridgeRule requires >= 1 transferred property"));
        Ok(Self { source_model, target_model, bridge_theorem_digest, transferred_properties })
    }
    pub fn full_transfer(s: BridgedSourceModel, t: AdmittedTargetModel, d: [u8; 32]) -> Result<Self, AdmissionPolicyError> {
        Self::new(s, t, d, BridgeTransferredProperty::required_for_profile(ReleaseProfile::SecretHandlingExecution).iter().copied().collect())
    }
    pub fn transfers(&self, prop: BridgeTransferredProperty) -> bool { self.transferred_properties.contains(&prop) }
    pub fn matches_bridge(&self, source_model: BridgedSourceModel, target_model: AdmittedTargetModel, bridge_theorem: &TheoremRef) -> bool {
        let Self { source_model: s, target_model: t, bridge_theorem_digest: d, transferred_properties: _ } = self;
        *s == source_model && *t == target_model && *d != [0u8; 32] && *d == bridge_theorem.statement_blake3()
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExecutionModel {
    NobleRegionMachine, X86_64StoreWorld, X86_64RegAllocLinked, X86_64NativeAdmitted,
    BridgedToAdmitted { source_model: BridgedSourceModel, target_model: AdmittedTargetModel, bridge_theorem: TheoremRef },
}
impl ExecutionModel {
    pub const fn label(&self) -> &'static str {
        match self {
            Self::NobleRegionMachine => "noble_region_machine", Self::X86_64StoreWorld => "x86_64_store_world",
            Self::X86_64RegAllocLinked => "x86_64_regalloc_linked", Self::X86_64NativeAdmitted => "x86_64_native_admitted",
            Self::BridgedToAdmitted { source_model: _, target_model, bridge_theorem: _ } => target_model.as_str(),
        }
    }
    pub const fn is_model_only(&self) -> bool { matches!(self, Self::NobleRegionMachine) }
    pub const fn as_direct_admitted_target(&self) -> Option<AdmittedTargetModel> {
        match self { Self::X86_64StoreWorld => Some(AdmittedTargetModel::X86_64StoreWorld), Self::X86_64RegAllocLinked => Some(AdmittedTargetModel::X86_64RegAllocLinked), Self::X86_64NativeAdmitted => Some(AdmittedTargetModel::X86_64NativeAdmitted), Self::NobleRegionMachine | Self::BridgedToAdmitted { source_model: _, target_model: _, bridge_theorem: _ } => None }
    }
    pub const fn as_direct_bridged_source(&self) -> Option<BridgedSourceModel> { match self { Self::NobleRegionMachine => Some(BridgedSourceModel::NobleRegionMachine), _ => None } }
    pub const fn effective_admitted_model(&self) -> Option<AdmittedTargetModel> { match self { Self::BridgedToAdmitted { source_model: _, target_model, bridge_theorem: _ } => Some(*target_model), other => other.as_direct_admitted_target() } }
    fn bridge_allows(&self, trusted_bridge: Option<&TrustedBridgeRule>, req: &[BridgeTransferredProperty]) -> bool {
        let Self::BridgedToAdmitted { source_model, target_model, bridge_theorem } = self else { return true };
        trusted_bridge.is_some_and(|r| r.matches_bridge(*source_model, *target_model, bridge_theorem) && req.iter().all(|&p| r.transfers(p)))
    }
    pub fn matches_bound_model(&self, bound_model: &Self, trusted_bridge: Option<&TrustedBridgeRule>) -> bool { self.bridge_allows(trusted_bridge, &[BridgeTransferredProperty::ResourceAccounting]) && self.matches_bound_model_structural(bound_model) }
    pub fn matches_stack_bound_model(&self, stack_bound_model: &Self, trusted_bridge: Option<&TrustedBridgeRule>) -> bool { self.bridge_allows(trusted_bridge, &[BridgeTransferredProperty::ResourceAccounting, BridgeTransferredProperty::FinalMemory]) && self.matches_stack_bound_model_structural(stack_bound_model) }
    fn matches_bound_model_structural(&self, bound_model: &Self) -> bool {
        match self { Self::BridgedToAdmitted { source_model, target_model, bridge_theorem: _ } => bound_model == self || bound_model.as_direct_admitted_target() == Some(*target_model) || bound_model.as_direct_bridged_source() == Some(*source_model), Self::NobleRegionMachine | Self::X86_64StoreWorld | Self::X86_64RegAllocLinked | Self::X86_64NativeAdmitted => self == bound_model }
    }
    fn matches_stack_bound_model_structural(&self, stack_bound_model: &Self) -> bool {
        match self { Self::BridgedToAdmitted { source_model: _, target_model, bridge_theorem: _ } => !stack_bound_model.is_model_only() && (stack_bound_model == self || stack_bound_model.as_direct_admitted_target() == Some(*target_model)), Self::NobleRegionMachine | Self::X86_64StoreWorld | Self::X86_64RegAllocLinked | Self::X86_64NativeAdmitted => self == stack_bound_model }
    }
    pub fn digest_blake3(&self) -> [u8; 32] {
        let mut h = hash_domain(EXECUTION_MODEL_DIGEST_DOMAIN);
        match self {
            Self::NobleRegionMachine => { h.update(&[0u8]); } Self::X86_64StoreWorld => { h.update(&[1u8]); } Self::X86_64RegAllocLinked => { h.update(&[2u8]); } Self::X86_64NativeAdmitted => { h.update(&[3u8]); }
            Self::BridgedToAdmitted { source_model, target_model, bridge_theorem } => { h.update(&[4u8]); hash_cstr(&mut h, source_model.as_str()); hash_cstr(&mut h, target_model.as_str()); bridge_theorem.hash_into(&mut h); }
        }
        *h.finalize().as_bytes()
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ProofScope { UnboundedSymbolic, BoundedDomain { max_input_measure: u64 } }
impl ProofScope {
    fn hash_into(self, h: &mut blake3::Hasher) {
        match self { Self::UnboundedSymbolic => { h.update(&[0u8]); } Self::BoundedDomain { max_input_measure } => { h.update(&[1u8]); hash_u64(h, max_input_measure); } }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum AuthorityKind { ConsumerOwned, UntrustedExternal }

/// Opaque, unforgeable token recording consumer-owned statement authority.
/// ```compile_fail,E0451
/// use noble_verify_core::evidence::ConsumerAuthorityToken;
/// fn forge() { let _ = ConsumerAuthorityToken { statement_blake3: [7u8; 32] }; }
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConsumerAuthorityToken {
    kind: AuthorityKind,
    statement_blake3: [u8; 32],
}
impl ConsumerAuthorityToken {
    pub const fn untrusted_external() -> Self { Self { kind: AuthorityKind::UntrustedExternal, statement_blake3: [0u8; 32] } }
    pub(crate) fn mint_consumer_owned(statement_blake3: [u8; 32]) -> Result<Self, AdmissionPolicyError> {
        ensure!(statement_blake3 != [0u8; 32], AdmissionPolicyError::new(E_ADMISSION_STATEMENT_NOT_CONSUMER_OWNED, "requires non-zero statement_blake3"));
        Ok(Self { kind: AuthorityKind::ConsumerOwned, statement_blake3 })
    }
    pub const fn is_consumer_owned(&self) -> bool { matches!(self.kind, AuthorityKind::ConsumerOwned) }
    pub const fn statement_blake3(&self) -> [u8; 32] { self.statement_blake3 }
    fn hash_into(&self, h: &mut blake3::Hasher) {
        let Self { kind, statement_blake3 } = self;
        h.update(&[u8::from(matches!(kind, AuthorityKind::ConsumerOwned))]); h.update(statement_blake3);
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EvidenceIdentities {
    pub kernel_name: String, pub artifact_blake3: [u8; 32], pub source_ssa_blake3: [u8; 32],
    pub spec_id: Option<[u8; 32]>, pub checker_digest: [u8; 32], pub statement_authority: ConsumerAuthorityToken,
}
impl EvidenceIdentities {
    fn validate(&self) -> Result<(), AdmissionPolicyError> {
        let Self { kernel_name, artifact_blake3: _, source_ssa_blake3: _, spec_id: _, checker_digest: _, statement_authority: _ } = self;
        ensure!(!kernel_name.is_empty(), AdmissionPolicyError::new(E_EVIDENCE_INVALID_IDENTIFIER, "kernel_name must be non-empty")); Ok(())
    }
    fn hash_into(&self, h: &mut blake3::Hasher) {
        let Self { kernel_name, artifact_blake3, source_ssa_blake3, spec_id, checker_digest, statement_authority } = self;
        hash_len_str(h, kernel_name); h.update(artifact_blake3); h.update(source_ssa_blake3);
        hash_opt_32(h, spec_id.as_ref()); h.update(checker_digest); statement_authority.hash_into(h);
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResearchEvidence {
    identities: EvidenceIdentities, execution_model: ExecutionModel, proof_scope: ProofScope,
    adapter_meta: AdapterSoundnessMeta, properties: EstablishedProperties,
}
impl_getters!(ResearchEvidence { ref identities: EvidenceIdentities, ref execution_model: ExecutionModel, copy proof_scope: ProofScope, ref adapter_meta: AdapterSoundnessMeta, ref properties: EstablishedProperties });
impl ResearchEvidence {
    pub fn new(identities: EvidenceIdentities, execution_model: ExecutionModel, proof_scope: ProofScope, adapter_meta: AdapterSoundnessMeta, properties: EstablishedProperties) -> Result<Self, AdmissionPolicyError> {
        identities.validate()?; adapter_meta.validate()?; properties.final_memory.validate_units()?;
        if let ResourceEvidence::Proven(ref b) = properties.execution_bound {
            ensure!(execution_model.matches_bound_model_structural(b.execution_model()), AdmissionPolicyError::new(E_EVIDENCE_BOUND_MODEL_MISMATCH, "ProvenBound execution model mismatch"));
        }
        if let PropertyStatus::Established(ref sb) = properties.final_memory.stack_bound {
            ensure!(execution_model.matches_stack_bound_model_structural(sb.execution_model()), AdmissionPolicyError::new(E_ADMISSION_STACK_BOUND_MODEL_MISMATCH, "stack_bound execution model mismatch"));
        }
        Ok(Self { identities, execution_model, proof_scope, adapter_meta, properties })
    }
}

pub fn repackage_evidence(source: &ResearchEvidence, projection: &PropertyProjection, adapter_meta: &AdapterSoundnessMeta) -> Result<ResearchEvidence, AdmissionPolicyError> {
    adapter_meta.validate()?; source.adapter_meta.validate()?;
    let PropertyProjection { return_value, final_memory_output_bytes, final_memory_preservation, final_memory_private_frame, final_memory_stack_safety, final_memory_return_slot, final_memory_region_disjointness, final_memory_stack_bound, spec_agreement, termination, execution_bound, access_safety, abi_restoration, leakage } = *projection;
    let EstablishedProperties {
        return_value: s_ret,
        final_memory: CallerVisibleMemoryObligations { output_bytes_match_source: s_out, preservation_outside_write_footprint: s_pres, private_frame_extent: s_frame, stack_safety: s_ss, return_slot_integrity: s_rs, region_frame_disjointness: s_disj, stack_bound: s_sb },
        spec_agreement: s_spec, termination: s_term, execution_bound: s_bound, access_safety: s_acc, abi_restoration: s_abi, leakage: s_leak,
    } = &source.properties;
    let projected = EstablishedProperties {
        return_value: project_status(s_ret, return_value),
        final_memory: CallerVisibleMemoryObligations {
            output_bytes_match_source: project_status(s_out, final_memory_output_bytes), preservation_outside_write_footprint: project_status(s_pres, final_memory_preservation),
            private_frame_extent: project_status(s_frame, final_memory_private_frame), stack_safety: project_status(s_ss, final_memory_stack_safety),
            return_slot_integrity: project_status(s_rs, final_memory_return_slot), region_frame_disjointness: project_status(s_disj, final_memory_region_disjointness),
            stack_bound: project_status(s_sb, final_memory_stack_bound),
        },
        spec_agreement: project_status(s_spec, spec_agreement), termination: project_status(s_term, termination),
        execution_bound: match execution_bound { ProjectionChoice::Keep => s_bound.clone(), ProjectionChoice::Drop => ResourceEvidence::NotEstablished },
        access_safety: project_status(s_acc, access_safety), abi_restoration: project_status(s_abi, abi_restoration),
        leakage: match leakage { ProjectionChoice::Keep => s_leak.clone(), ProjectionChoice::Drop => None },
    };
    verify_repackage_monotone(&source.properties, &projected)?;
    ResearchEvidence::new(source.identities.clone(), source.execution_model.clone(), source.proof_scope, adapter_meta.clone(), projected)
}

pub fn verify_repackage_monotone(source: &EstablishedProperties, target: &EstablishedProperties) -> Result<(), AdmissionPolicyError> {
    let EstablishedProperties {
        return_value: s_ret,
        final_memory: CallerVisibleMemoryObligations { output_bytes_match_source: s_out, preservation_outside_write_footprint: s_pres, private_frame_extent: s_frame, stack_safety: s_ss, return_slot_integrity: s_rs, region_frame_disjointness: s_disj, stack_bound: s_sb },
        spec_agreement: s_spec, termination: s_term, execution_bound: s_bound, access_safety: s_acc, abi_restoration: s_abi, leakage: s_leak,
    } = source;
    let EstablishedProperties {
        return_value: t_ret,
        final_memory: CallerVisibleMemoryObligations { output_bytes_match_source: t_out, preservation_outside_write_footprint: t_pres, private_frame_extent: t_frame, stack_safety: t_ss, return_slot_integrity: t_rs, region_frame_disjointness: t_disj, stack_bound: t_sb },
        spec_agreement: t_spec, termination: t_term, execution_bound: t_bound, access_safety: t_acc, abi_restoration: t_abi, leakage: t_leak,
    } = target;
    for (n, s, t) in [
        ("return_value", s_ret, t_ret), ("final_memory.output_bytes_match_source", s_out, t_out),
        ("final_memory.preservation_outside_write_footprint", s_pres, t_pres), ("final_memory.private_frame_extent", s_frame, t_frame),
        ("final_memory.stack_safety", s_ss, t_ss), ("final_memory.return_slot_integrity", s_rs, t_rs),
        ("final_memory.region_frame_disjointness", s_disj, t_disj), ("termination", s_term, t_term),
        ("access_safety", s_acc, t_acc), ("abi_restoration", s_abi, t_abi),
    ] { check_status_monotone(n, s, t)?; }
    check_status_monotone("final_memory.stack_bound", s_sb, t_sb)?;
    check_status_monotone("spec_agreement", s_spec, t_spec)?;
    ensure!(matches!(t_bound, ResourceEvidence::NotEstablished) || s_bound == t_bound, AdmissionPolicyError::new(E_ADAPTER_WIDENED_GUARANTEE, "adapter attempted to widen or alter `execution_bound`"));
    ensure!(t_leak.is_none() || s_leak == t_leak, AdmissionPolicyError::new(E_ADAPTER_WIDENED_GUARANTEE, "adapter attempted to widen or alter `leakage`"));
    Ok(())
}

fn project_status<T: Clone>(src: &PropertyStatus<T>, choice: ProjectionChoice) -> PropertyStatus<T> {
    match choice { ProjectionChoice::Keep => src.clone(), ProjectionChoice::Drop => PropertyStatus::NotEstablished }
}
fn check_status_monotone<T: PartialEq>(field: &str, src: &PropertyStatus<T>, tgt: &PropertyStatus<T>) -> Result<(), AdmissionPolicyError> {
    match (src, tgt) {
        (_, PropertyStatus::NotEstablished) => Ok(()),
        (PropertyStatus::Established(s), PropertyStatus::Established(t)) if s == t => Ok(()),
        _ => Err(AdmissionPolicyError::new(E_ADAPTER_WIDENED_GUARANTEE, format!("adapter attempted to widen or alter `{field}`"))),
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ReleaseProfile { CompilationVerified, SpecVerified, CallableCallee, SecretHandlingExecution }
impl ReleaseProfile {
    pub const fn as_str(self) -> &'static str { match self { Self::CompilationVerified => "compilation_verified", Self::SpecVerified => "spec_verified", Self::CallableCallee => "callable_callee", Self::SecretHandlingExecution => "secret_handling_execution" } }
    pub fn parse_strict(raw: &str) -> Result<Self, AdmissionPolicyError> {
        match raw { "compilation_verified" => Ok(Self::CompilationVerified), "spec_verified" => Ok(Self::SpecVerified), "callable_callee" => Ok(Self::CallableCallee), "secret_handling_execution" => Ok(Self::SecretHandlingExecution), other => Err(AdmissionPolicyError::new(E_EVIDENCE_INVALID_IDENTIFIER, format!("unknown release profile `{other}`"))) }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConsumerAdmissionPolicy {
    pub admitted_models: BTreeSet<AdmittedTargetModel>, pub trusted_bridges: BTreeSet<TrustedBridgeRule>,
    pub required_pinned_spec_id: Option<[u8; 32]>, pub required_leakage_policy: Option<LeakagePolicyKind>,
    pub required_checker_digest: [u8; 32], pub allow_bounded_domain: bool, pub allowed_bounded_domain: Option<u64>,
}
impl ConsumerAdmissionPolicy {
    pub fn strict(checker_digest: [u8; 32]) -> Result<Self, AdmissionPolicyError> {
        ensure!(checker_digest != [0u8; 32], AdmissionPolicyError::new(E_POLICY_CHECKER_DIGEST_REQUIRED, "requires non-zero required_checker_digest"));
        Ok(Self {
            admitted_models: [AdmittedTargetModel::X86_64NativeAdmitted, AdmittedTargetModel::X86_64StoreWorld, AdmittedTargetModel::X86_64RegAllocLinked].into_iter().collect(),
            trusted_bridges: BTreeSet::new(), required_pinned_spec_id: None, required_leakage_policy: None,
            required_checker_digest: checker_digest, allow_bounded_domain: false, allowed_bounded_domain: None,
        })
    }
    pub fn with_trusted_bridge(mut self, rule: TrustedBridgeRule) -> Self { self.trusted_bridges.insert(rule); self }
    pub fn mint_verified_authority(&self, statement_blake3: [u8; 32]) -> Result<ConsumerAuthorityToken, AdmissionPolicyError> {
        ensure!(self.required_checker_digest != [0u8; 32], AdmissionPolicyError::new(E_POLICY_CHECKER_DIGEST_REQUIRED, "cannot mint verified authority with all-zero required_checker_digest"));
        ConsumerAuthorityToken::mint_consumer_owned(statement_blake3)
    }
    pub fn authorize(&self, evidence: &ResearchEvidence, required_profile: ReleaseProfile) -> Result<AdmissionCapability, AdmissionPolicyError> {
        let Self { admitted_models, trusted_bridges, required_pinned_spec_id, required_leakage_policy, required_checker_digest, allow_bounded_domain, allowed_bounded_domain } = self;
        ensure!(*required_checker_digest != [0u8; 32], AdmissionPolicyError::new(E_POLICY_CHECKER_DIGEST_REQUIRED, "requires non-zero required_checker_digest"));
        let ResearchEvidence { identities, execution_model, proof_scope, adapter_meta, properties } = evidence;
        identities.validate()?; adapter_meta.validate()?; properties.final_memory.validate_units()?;
        let (model_kind, target_model_admitted, matched_bridge, bridge_transferred_mask) = match execution_model {
            ExecutionModel::NobleRegionMachine => (CoreExecutionModelKind::ModelOnly, false, None, 0u32),
            ExecutionModel::X86_64StoreWorld | ExecutionModel::X86_64RegAllocLinked | ExecutionModel::X86_64NativeAdmitted =>
                (CoreExecutionModelKind::DirectAdmitted, execution_model.as_direct_admitted_target().is_some_and(|t| admitted_models.contains(&t)), None, 0u32),
            ExecutionModel::BridgedToAdmitted { source_model, target_model, bridge_theorem } => {
                let r = trusted_bridges.iter().find(|r| r.matches_bridge(*source_model, *target_model, bridge_theorem));
                (CoreExecutionModelKind::BridgedToAdmitted, admitted_models.contains(target_model), r, r.map_or(0, bridge_rule_transferred_mask))
            }
        };
        let EstablishedProperties { return_value, final_memory, spec_agreement, termination, execution_bound, access_safety, abi_restoration, leakage } = properties;
        let (has_proven_bound, bound_sample_value, bound_model_matches) = match execution_bound {
            ResourceEvidence::NotEstablished => (false, 0u64, false),
            ResourceEvidence::Proven(b) => (true, bound_expr_placeholder_probe(b.expr()), execution_model.matches_bound_model(b.execution_model(), matched_bridge)),
        };
        let stack_bound_model_matches = final_memory.stack_bound.as_established().is_none_or(|sb| execution_model.matches_stack_bound_model(sb.execution_model(), matched_bridge));
        let (has_spec_agreement, spec_id_matches) = spec_agreement.as_established().map_or((false, false), |sa| (true, identities.spec_id == Some(sa.spec_id) && required_pinned_spec_id.is_none_or(|p| sa.spec_id == p)));
        let (has_leakage_policy, evidence_leakage_observer, evidence_leakage_rank) = leakage.as_ref().map_or((false, 0, 0), |le| { let (o, r) = leakage_policy_observer_and_rank(le.policy); (true, o, r) });
        let (required_leakage_observer, required_leakage_rank) = required_leakage_policy.map_or((evidence_leakage_observer, 1), leakage_policy_observer_and_rank);
        let decision_input = AdmissionPolicyInput {
            profile: match required_profile { ReleaseProfile::CompilationVerified => CoreReleaseProfile::CompilationVerified, ReleaseProfile::SpecVerified => CoreReleaseProfile::SpecVerified, ReleaseProfile::CallableCallee => CoreReleaseProfile::CallableCallee, ReleaseProfile::SecretHandlingExecution => CoreReleaseProfile::SecretHandlingExecution },
            checker_digest_nonzero: *required_checker_digest != [0u8; 32], checker_digest_matches: identities.checker_digest == *required_checker_digest,
            consumer_owned_statement: identities.statement_authority.is_consumer_owned() && identities.statement_authority.statement_blake3() != [0u8; 32],
            proof_scope: match *proof_scope { ProofScope::UnboundedSymbolic => CoreProofScope::UnboundedSymbolic, ProofScope::BoundedDomain { max_input_measure } => CoreProofScope::BoundedDomain { max_input_measure } },
            allow_bounded_domain: *allow_bounded_domain, allowed_bounded_domain: allowed_bounded_domain.unwrap_or(0),
            model_kind, target_model_admitted, bridge_registered: matched_bridge.is_some(), bridge_transferred_mask,
            has_proven_bound, bound_sample_value, bound_model_matches, stack_bound_model_matches,
            has_return_value: return_value.is_established(), has_access_safety: access_safety.is_established(),
            has_abi_restoration: abi_restoration.is_established(), has_termination: termination.is_established(),
            has_spec_agreement, spec_id_matches, has_complete_final_memory: final_memory.check_complete_for_callable_callee().is_ok(),
            has_leakage_policy, required_leakage_observer, evidence_leakage_observer, required_leakage_rank, evidence_leakage_rank,
        };
        if let Err(e) = admit_policy_decision(&decision_input) { return Err(map_admission_core_error(e, required_profile, execution_model, final_memory)); }
        let proven_bound = execution_bound.as_proven().cloned().ok_or_else(|| AdmissionPolicyError::new(E_ADMISSION_BOUND_REQUIRED, "requires ProvenBound"))?;
        let mut h = hash_domain(ADMISSION_CAPABILITY_DIGEST_DOMAIN);
        hash_capability_fields(&mut h, required_profile, identities, execution_model, *proof_scope, adapter_meta, properties, &proven_bound);
        Ok(AdmissionCapability { profile: required_profile, identities: identities.clone(), execution_model: execution_model.clone(), proof_scope: *proof_scope, adapter_meta: adapter_meta.clone(), properties: properties.clone(), proven_bound, capability_blake3: *h.finalize().as_bytes() })
    }
}

fn bridge_rule_transferred_mask(rule: &TrustedBridgeRule) -> u32 {
    rule.transferred_properties().iter().fold(0u32, |m, p| m | match p {
        BridgeTransferredProperty::ReturnValue => PROP_RETURN_VALUE, BridgeTransferredProperty::AccessSafety => PROP_ACCESS_SAFETY,
        BridgeTransferredProperty::AbiRestoration => PROP_ABI_RESTORATION, BridgeTransferredProperty::Termination => PROP_TERMINATION,
        BridgeTransferredProperty::ResourceAccounting => PROP_RESOURCE_ACCOUNTING, BridgeTransferredProperty::SpecAgreement => PROP_SPEC_AGREEMENT,
        BridgeTransferredProperty::FinalMemory => PROP_FINAL_MEMORY, BridgeTransferredProperty::Leakage => PROP_LEAKAGE,
    })
}
const fn leakage_policy_observer_and_rank(p: LeakagePolicyKind) -> (u8, u8) {
    match p { LeakagePolicyKind::ConstantTimeControlAndAddress => (1, 1), LeakagePolicyKind::ConstantTimeFullMicroarchFence => (2, 2) }
}
fn bound_expr_placeholder_probe(expr: &BoundExpr) -> u64 {
    if expr.validate_no_placeholder().is_err() { return u64::MAX; }
    match expr { BoundExpr::Const(v) => *v, _ => 0 }
}

fn map_admission_core_error(err: AdmissionCoreError, profile: ReleaseProfile, model: &ExecutionModel, final_memory: &CallerVisibleMemoryObligations) -> AdmissionPolicyError {
    use AdmissionCoreError as E;
    if matches!(err, E::IncompleteFinalMemory) {
        return final_memory.check_complete_for_callable_callee().err().unwrap_or_else(|| AdmissionPolicyError::new(E_ADMISSION_INCOMPLETE_FINAL_MEMORY, "incomplete final_memory"));
    }
    let code = match err {
        E::CheckerDigestRequired => E_POLICY_CHECKER_DIGEST_REQUIRED, E::StatementNotConsumerOwned => E_ADMISSION_STATEMENT_NOT_CONSUMER_OWNED,
        E::CheckerDigestMismatch => E_ADMISSION_CHECKER_DIGEST_MISMATCH, E::BoundedDomainRejected => E_ADMISSION_BOUNDED_DOMAIN_REJECTED,
        E::ModelNotAdmitted => E_ADMISSION_MODEL_ONLY_NOT_ADMITTED, E::UntrustedBridge => E_ADMISSION_UNTRUSTED_BRIDGE,
        E::BridgePropertyNotTransferred => E_ADMISSION_BRIDGE_PROPERTY_NOT_TRANSFERRED, E::BoundModelMismatch => E_EVIDENCE_BOUND_MODEL_MISMATCH,
        E::BoundRequired | E::BoundPlaceholderForbidden | E::BoundOverflow | E::PlaceholderSentinel => E_ADMISSION_BOUND_REQUIRED,
        E::StackBoundModelMismatch => E_ADMISSION_STACK_BOUND_MODEL_MISMATCH, E::MissingReturnValue => E_ADMISSION_MISSING_RETURN_VALUE,
        E::MissingAccessSafety => E_ADMISSION_MISSING_ACCESS_SAFETY, E::MissingAbiRestoration => E_ADMISSION_MISSING_ABI_RESTORATION,
        E::MissingTermination => E_ADMISSION_MISSING_TERMINATION, E::MissingSpecAgreement => E_ADMISSION_MISSING_SPEC_AGREEMENT,
        E::SpecIdMismatch => E_ADMISSION_SPEC_ID_MISMATCH, E::IncompleteFinalMemory => E_ADMISSION_INCOMPLETE_FINAL_MEMORY,
        E::MissingLeakagePolicy => E_ADMISSION_MISSING_LEAKAGE_POLICY,
        E::LeakageObserverMismatch | E::LeakagePolicyWeakened | E::LeakageDeclassificationEscalation => E_ADMISSION_LEAKAGE_POLICY_MISMATCH,
    };
    AdmissionPolicyError::new(code, format!("admission rejected ({err:?}) on profile `{}` model `{}`", profile.as_str(), model.label()))
}

fn hash_capability_fields(h: &mut blake3::Hasher, profile: ReleaseProfile, identities: &EvidenceIdentities, execution_model: &ExecutionModel, proof_scope: ProofScope, adapter_meta: &AdapterSoundnessMeta, properties: &EstablishedProperties, proven_bound: &ProvenBound) {
    hash_len_str(h, profile.as_str()); identities.hash_into(h); h.update(&execution_model.digest_blake3());
    proof_scope.hash_into(h); adapter_meta.hash_into(h); properties.hash_into(h); h.update(&proven_bound.digest_blake3());
}
fn compute_cap_derived_blake3(domain: &str, cap: &AdmissionCapability) -> [u8; 32] {
    let AdmissionCapability { profile, identities, execution_model, proof_scope, adapter_meta, properties, proven_bound, capability_blake3 } = cap;
    let mut h = hash_domain(domain); h.update(capability_blake3);
    hash_capability_fields(&mut h, *profile, identities, execution_model, *proof_scope, adapter_meta, properties, proven_bound);
    *h.finalize().as_bytes()
}

/// Sealed private-constructor admission capability (ZERO `Deserialize`, ZERO `Default`).
/// ```compile_fail,E0451
/// use noble_verify_core::evidence::AdmissionCapability;
/// fn forge() { let _ = AdmissionCapability { capability_blake3: [9u8; 32] }; }
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdmissionCapability {
    profile: ReleaseProfile, identities: EvidenceIdentities, execution_model: ExecutionModel, proof_scope: ProofScope,
    adapter_meta: AdapterSoundnessMeta, properties: EstablishedProperties, proven_bound: ProvenBound,
    capability_blake3: [u8; 32],
}
impl_getters!(AdmissionCapability {
    copy profile: ReleaseProfile, ref identities: EvidenceIdentities, ref execution_model: ExecutionModel,
    copy proof_scope: ProofScope, ref adapter_meta: AdapterSoundnessMeta, ref properties: EstablishedProperties,
    ref proven_bound: ProvenBound, copy capability_blake3: [u8; 32],
});
impl AdmissionCapability {
    /// Authorizes [`ResearchEvidence`] strictly paired with a kernel-replay-minted [`VerifiedTheoremRef`].
    /// ```compile_fail,E0308
    /// use noble_verify_core::evidence::{AdmissionCapability, ConsumerAdmissionPolicy, ReleaseProfile, ResearchEvidence, TheoremRef};
    /// fn reject_raw(p: &ConsumerAdmissionPolicy, e: &ResearchEvidence, raw: &TheoremRef) {
    ///     let _ = AdmissionCapability::from_verified_replay(p, e, ReleaseProfile::CompilationVerified, raw);
    /// }
    /// ```
    pub fn from_verified_replay(policy: &ConsumerAdmissionPolicy, evidence: &ResearchEvidence, required_profile: ReleaseProfile, verified_theorem: &VerifiedTheoremRef) -> Result<Self, AdmissionPolicyError> {
        let VerifiedTheoremRef { theorem_ref, replay_digest_blake3 } = verified_theorem;
        ensure!(*replay_digest_blake3 != [0u8; 32] && theorem_ref.statement_blake3() != [0u8; 32], AdmissionPolicyError::new(E_THEOREM_REF_UNVERIFIED_REPLAY, "VerifiedTheoremRef has all-zero digest"));
        let expected_stmt = evidence.identities().statement_authority.statement_blake3();
        ensure!(crate::pqc_lms::ct_root_eq(&theorem_ref.statement_blake3(), &expected_stmt), AdmissionPolicyError::new(E_THEOREM_REF_UNVERIFIED_REPLAY, "VerifiedTheoremRef statement_blake3 mismatch"));
        policy.authorize(evidence, required_profile)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdmissionSlotBinding { cap: AdmissionCapability, slot_binding_blake3: [u8; 32] }
impl AdmissionSlotBinding {
    pub fn from_capability(cap: &AdmissionCapability) -> Result<Self, AdmissionPolicyError> {
        Ok(Self { slot_binding_blake3: compute_cap_derived_blake3(ADMISSION_SLOT_BINDING_DIGEST_DOMAIN, cap), cap: cap.clone() })
    }
    pub const fn slot_binding_blake3(&self) -> [u8; 32] { self.slot_binding_blake3 }
}
delegate_getters!(AdmissionSlotBinding => cap {
    const profile: ReleaseProfile, fn identities: &EvidenceIdentities, fn execution_model: &ExecutionModel, const proof_scope: ProofScope,
    fn adapter_meta: &AdapterSoundnessMeta, fn properties: &EstablishedProperties, fn proven_bound: &ProvenBound, const capability_blake3: [u8; 32],
});

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CallableCalleeWitness { cap: AdmissionCapability, callee_witness_blake3: [u8; 32] }
impl CallableCalleeWitness {
    pub fn from_capability(cap: &AdmissionCapability) -> Result<Self, AdmissionPolicyError> {
        ensure!(matches!(cap.profile(), ReleaseProfile::CallableCallee | ReleaseProfile::SecretHandlingExecution), AdmissionPolicyError::new(E_ADMISSION_PROFILE_TOO_WEAK_FOR_CALLEE, format!("profile `{}` too weak for callee", cap.profile().as_str())));
        cap.properties().final_memory.check_complete_for_callable_callee()?;
        if let PropertyStatus::Established(ref sb) = cap.properties().final_memory.stack_bound {
            ensure!(!sb.execution_model().is_model_only() && cap.execution_model().matches_stack_bound_model_structural(sb.execution_model()), AdmissionPolicyError::new(E_ADMISSION_STACK_BOUND_MODEL_MISMATCH, "CallableCalleeWitness rejects model-only or mismatched stack_bound"));
        }
        Ok(Self { callee_witness_blake3: compute_cap_derived_blake3(CALLABLE_CALLEE_WITNESS_DIGEST_DOMAIN, cap), cap: cap.clone() })
    }
    pub const fn callee_witness_blake3(&self) -> [u8; 32] { self.callee_witness_blake3 }
}
delegate_getters!(CallableCalleeWitness => cap {
    const profile: ReleaseProfile, fn identities: &EvidenceIdentities, fn execution_model: &ExecutionModel, const proof_scope: ProofScope,
    fn adapter_meta: &AdapterSoundnessMeta, fn properties: &EstablishedProperties, fn proven_bound: &ProvenBound, const capability_blake3: [u8; 32],
});

fn hash_prop_theorem(h: &mut blake3::Hasher, label: &[u8], status: &PropertyStatus<TheoremRef>) {
    h.update(label);
    match status { PropertyStatus::NotEstablished => { h.update(&[0u8]); } PropertyStatus::Established(tr) => { h.update(&[1u8]); tr.hash_into(h); } }
}
