#![forbid(unsafe_code)]
use crate::{recipe::*, resource_bound::*};
use alloc::{collections::BTreeSet, format, string::String};
use noble_pcc_elf_core::admission_core::*;
pub const EXECUTION_MODEL_DIGEST_DOMAIN: &str = "noble-execution-model-digest/v1";
pub const ADMISSION_CAPABILITY_DIGEST_DOMAIN: &str = "noble-admission-capability-digest/v1";
pub const ADMISSION_SLOT_BINDING_DIGEST_DOMAIN: &str = "noble-admission-slot-binding-digest/v1";
pub const CALLABLE_CALLEE_WITNESS_DIGEST_DOMAIN: &str = "noble-callable-callee-witness-digest/v1";
pub const VERIFIED_THEOREM_REF_EXPORT_DOMAIN: &str = "noble-verified-theorem-ref-export/v1";
pub const VERIFIED_THEOREM_REF_DELTA_DOMAIN: &str = "noble-verified-theorem-ref-delta/v1";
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
define_coded_error!(AdmissionPolicyError);
#[inline]
fn aerr(code: &'static str, msg: impl Into<String>) -> AdmissionPolicyError {
    AdmissionPolicyError::new(code, msg)
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TheoremRef {
    module: String,
    theorem_name: String,
    statement_blake3: [u8; 32],
}
impl_getters!(TheoremRef {
    ref module: str,
    ref theorem_name: str,
    copy statement_blake3: [u8; 32],
});
impl TheoremRef {
    pub fn new(
        module: impl Into<String>,
        theorem_name: impl Into<String>,
        statement_blake3: [u8; 32],
    ) -> Result<Self, AdmissionPolicyError> {
        let (module, theorem_name) = (module.into(), theorem_name.into());
        ensure!(
            statement_blake3 != [0u8; 32]
                && is_ascii_graphic_ident(&module)
                && is_ascii_graphic_ident(&theorem_name),
            aerr(E_THEOREM_REF_INVALID, "bad TheoremRef")
        );
        Ok(Self {
            module,
            theorem_name,
            statement_blake3,
        })
    }
    pub fn from_checked_export(
        receipt: &crate::ports::CheckedExportReceipt,
        module: &str,
    ) -> Result<Self, AdmissionPolicyError> {
        Ok(VerifiedTheoremRef::from_checked_export(receipt, module)?.theorem_ref)
    }
    pub fn from_binary_delta_report(
        report: &crate::lean_kernel_nostd::BinaryDeltaKernelReport,
        module: &str,
        statement_blake3: [u8; 32],
    ) -> Result<Self, AdmissionPolicyError> {
        Ok(
            VerifiedTheoremRef::from_binary_delta_report(report, module, statement_blake3)?
                .theorem_ref,
        )
    }
    pub(crate) fn hash_into(&self, h: &mut blake3::Hasher) {
        let Self {
            module,
            theorem_name,
            statement_blake3,
        } = self;
        hash_len_str(h, module);
        hash_len_str(h, theorem_name);
        h.update(statement_blake3);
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
        receipt: &crate::ports::CheckedExportReceipt,
        module: &str,
    ) -> Result<Self, AdmissionPolicyError> {
        ensure!(
            receipt.checked_decls() != 0
                && receipt.checked_theorems() != 0
                && receipt.export_blake3() != [0u8; 32]
                && receipt.theorem_type_blake3() != [0u8; 32],
            aerr(E_THEOREM_REF_UNVERIFIED_REPLAY, "unverified export")
        );
        let theorem_ref = TheoremRef::new(
            module,
            receipt.theorem_name(),
            receipt.theorem_type_blake3(),
        )?;
        let mut h = hash_domain(VERIFIED_THEOREM_REF_EXPORT_DOMAIN);
        hash_slices(
            &mut h,
            &[&receipt.export_blake3(), &receipt.theorem_type_blake3()],
        );
        hash_u64(&mut h, receipt.checked_decls() as u64);
        hash_u64(&mut h, receipt.checked_theorems() as u64);
        theorem_ref.hash_into(&mut h);
        Ok(VerifiedTheoremRef {
            theorem_ref,
            replay_digest_blake3: *h.finalize().as_bytes(),
        })
    }
    pub fn from_binary_delta_report(
        report: &crate::lean_kernel_nostd::BinaryDeltaKernelReport,
        module: &str,
        statement_blake3: [u8; 32],
    ) -> Result<Self, AdmissionPolicyError> {
        ensure!(
            report.delta_checked_decls() != 0
                && report.delta_checked_theorems() != 0
                && report.base_closure_blake3() != [0u8; 32]
                && report.delta_payload_blake3() != [0u8; 32],
            aerr(E_THEOREM_REF_UNVERIFIED_REPLAY, "unverified delta")
        );
        let (target_root, mc) = (
            report
                .target_root()
                .ok_or_else(|| aerr(E_THEOREM_REF_UNVERIFIED_REPLAY, "no target_root"))?,
            report
                .meaning_closure_blake3()
                .ok_or_else(|| aerr(E_THEOREM_REF_UNVERIFIED_REPLAY, "no meaning_closure"))?,
        );
        let theorem_ref = TheoremRef::new(module, target_root, statement_blake3)?;
        let mut h = hash_domain(VERIFIED_THEOREM_REF_DELTA_DOMAIN);
        hash_slices(
            &mut h,
            &[
                &report.base_closure_blake3(),
                &report.delta_payload_blake3(),
                &mc,
                &statement_blake3,
            ],
        );
        theorem_ref.hash_into(&mut h);
        Ok(VerifiedTheoremRef {
            theorem_ref,
            replay_digest_blake3: *h.finalize().as_bytes(),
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
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CallerVisibleMemoryObligations {
    pub output_bytes_match_source: PropertyStatus<TheoremRef>,
    pub preservation_outside_write_footprint: PropertyStatus<TheoremRef>,
    pub private_frame_extent: PropertyStatus<TheoremRef>,
    pub stack_safety: PropertyStatus<TheoremRef>,
    pub return_slot_integrity: PropertyStatus<TheoremRef>,
    pub region_frame_disjointness: PropertyStatus<TheoremRef>,
    pub stack_bound: PropertyStatus<ProvenBound>,
}
impl CallerVisibleMemoryObligations {
    pub const fn none_established() -> Self {
        const N: PropertyStatus<TheoremRef> = PropertyStatus::NotEstablished;
        Self {
            output_bytes_match_source: N,
            preservation_outside_write_footprint: N,
            private_frame_extent: N,
            stack_safety: N,
            return_slot_integrity: N,
            region_frame_disjointness: N,
            stack_bound: PropertyStatus::NotEstablished,
        }
    }
    fn theorem_fields(&self) -> [(&'static str, &PropertyStatus<TheoremRef>); 6] {
        let Self {
            output_bytes_match_source,
            preservation_outside_write_footprint,
            private_frame_extent,
            stack_safety,
            return_slot_integrity,
            region_frame_disjointness,
            stack_bound: _,
        } = self;
        [
            ("output_bytes_match_source", output_bytes_match_source),
            (
                "preservation_outside_write_footprint",
                preservation_outside_write_footprint,
            ),
            ("private_frame_extent", private_frame_extent),
            ("stack_safety", stack_safety),
            ("return_slot_integrity", return_slot_integrity),
            ("region_frame_disjointness", region_frame_disjointness),
        ]
    }
    pub fn validate_units(&self) -> Result<(), AdmissionPolicyError> {
        if let PropertyStatus::Established(ref b) = self.stack_bound {
            ensure!(
                b.unit() == ResourceUnit::StackBytes,
                aerr(
                    E_EVIDENCE_STACK_BOUND_WRONG_UNIT,
                    "stack_bound unit != stack_bytes"
                )
            );
        }
        Ok(())
    }
    pub fn check_complete_for_callable_callee(&self) -> Result<(), AdmissionPolicyError> {
        self.validate_units()?;
        for (f, p) in self.theorem_fields() {
            ensure!(
                p.is_established(),
                aerr(
                    E_ADMISSION_INCOMPLETE_FINAL_MEMORY,
                    format!("missing final_memory.{f}")
                )
            );
        }
        ensure!(
            self.stack_bound.is_established(),
            aerr(E_ADMISSION_INCOMPLETE_FINAL_MEMORY, "missing stack_bound")
        );
        Ok(())
    }
    fn hash_into(&self, h: &mut blake3::Hasher) {
        for (lbl, p) in self.theorem_fields() {
            hash_prop_theorem(h, lbl.as_bytes(), p);
        }
        h.update(b"stack_bound");
        hash_opt_32(
            h,
            self.stack_bound
                .as_established()
                .map(ProvenBound::digest_blake3)
                .as_ref(),
        );
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpecAgreementEvidence {
    pub spec_id: [u8; 32],
    pub behavioral_spec_ref: TheoremRef,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LeakagePolicyEvidence {
    pub policy: LeakagePolicyKind,
    pub theorem_ref: TheoremRef,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum LeakagePolicyKind {
    ConstantTimeControlAndAddress,
    ConstantTimeFullMicroarchFence,
}
impl_str_enum!(LeakagePolicyKind, as_str {
    ConstantTimeControlAndAddress => "ct_control_and_address",
    ConstantTimeFullMicroarchFence => "ct_full_microarch_fence",
});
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
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdapterSoundnessMeta {
    pub stack_mem_initial: StackInitialStateAssumption,
    pub entry_precondition: EntryPreconditionWitness,
    pub resource_observer: ResourceObserverKind,
}
impl AdapterSoundnessMeta {
    pub fn validate(&self) -> Result<(), AdmissionPolicyError> {
        let Self {
            stack_mem_initial,
            entry_precondition,
            resource_observer,
        } = self;
        ensure!(
            !matches!(stack_mem_initial, StackInitialStateAssumption::Zeroed),
            aerr(E_ADAPTER_ZEROED_STACK_ASSUMPTION, "zeroed stack")
        );
        ensure!(
            !matches!(
                entry_precondition,
                EntryPreconditionWitness::UnverifiedOrVacuous
            ),
            aerr(E_ADAPTER_VACUOUS_ENTRY_PRECONDITION, "vacuous pre")
        );
        ensure!(
            !matches!(
                resource_observer,
                ResourceObserverKind::ExistentialPeakOrSteps
            ),
            aerr(
                E_ADAPTER_UNCONSTRAINED_RESOURCE_OBSERVER,
                "existential observer"
            )
        );
        Ok(())
    }
    fn hash_into(&self, h: &mut blake3::Hasher) {
        let Self {
            stack_mem_initial,
            entry_precondition,
            resource_observer,
        } = self;
        h.update(&[u8::from(matches!(
            stack_mem_initial,
            StackInitialStateAssumption::ArbitraryStackMem0
        ))]);
        hash_opt(
            h,
            match entry_precondition {
                EntryPreconditionWitness::Inhabited(tr) => Some(tr),
                EntryPreconditionWitness::UnverifiedOrVacuous => None,
            },
            |h, tr| tr.hash_into(h),
        );
        h.update(&[u8::from(matches!(
            resource_observer,
            ResourceObserverKind::ConcreteComputable
        ))]);
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EstablishedProperties {
    pub return_value: PropertyStatus<TheoremRef>,
    pub final_memory: CallerVisibleMemoryObligations,
    pub spec_agreement: PropertyStatus<SpecAgreementEvidence>,
    pub termination: PropertyStatus<TheoremRef>,
    pub execution_bound: ResourceEvidence,
    pub access_safety: PropertyStatus<TheoremRef>,
    pub abi_restoration: PropertyStatus<TheoremRef>,
    pub leakage: Option<LeakagePolicyEvidence>,
}
impl EstablishedProperties {
    fn hash_into(&self, h: &mut blake3::Hasher) {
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
        hash_prop_theorem(h, b"return_value", return_value);
        final_memory.hash_into(h);
        h.update(b"spec_agreement");
        hash_opt(
            h,
            spec_agreement.as_established(),
            |h,
             SpecAgreementEvidence {
                 spec_id,
                 behavioral_spec_ref,
             }| {
                h.update(spec_id);
                behavioral_spec_ref.hash_into(h);
            },
        );
        hash_prop_theorem(h, b"termination", termination);
        h.update(b"execution_bound");
        hash_opt_32(
            h,
            execution_bound
                .as_proven()
                .map(ProvenBound::digest_blake3)
                .as_ref(),
        );
        hash_prop_theorem(h, b"access_safety", access_safety);
        hash_prop_theorem(h, b"abi_restoration", abi_restoration);
        h.update(b"leakage");
        hash_opt(
            h,
            leakage.as_ref(),
            |h,
             LeakagePolicyEvidence {
                 policy,
                 theorem_ref,
             }| {
                hash_len_str(h, policy.as_str());
                theorem_ref.hash_into(h);
            },
        );
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProjectionChoice {
    Keep,
    Drop,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PropertyProjection {
    pub return_value: ProjectionChoice,
    pub final_memory_output_bytes: ProjectionChoice,
    pub final_memory_preservation: ProjectionChoice,
    pub final_memory_private_frame: ProjectionChoice,
    pub final_memory_stack_safety: ProjectionChoice,
    pub final_memory_return_slot: ProjectionChoice,
    pub final_memory_region_disjointness: ProjectionChoice,
    pub final_memory_stack_bound: ProjectionChoice,
    pub spec_agreement: ProjectionChoice,
    pub termination: ProjectionChoice,
    pub execution_bound: ProjectionChoice,
    pub access_safety: ProjectionChoice,
    pub abi_restoration: ProjectionChoice,
    pub leakage: ProjectionChoice,
}
impl PropertyProjection {
    pub const fn keep_all() -> Self {
        let k = ProjectionChoice::Keep;
        Self {
            return_value: k,
            final_memory_output_bytes: k,
            final_memory_preservation: k,
            final_memory_private_frame: k,
            final_memory_stack_safety: k,
            final_memory_return_slot: k,
            final_memory_region_disjointness: k,
            final_memory_stack_bound: k,
            spec_agreement: k,
            termination: k,
            execution_bound: k,
            access_safety: k,
            abi_restoration: k,
            leakage: k,
        }
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BridgedSourceModel {
    NobleRegionMachine,
}
impl_str_enum!(BridgedSourceModel, as_str { NobleRegionMachine => "noble_region_machine" });
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum AdmittedTargetModel {
    X86_64StoreWorld,
    X86_64RegAllocLinked,
    X86_64NativeAdmitted,
}
impl_str_enum!(AdmittedTargetModel, as_str {
    X86_64StoreWorld => "x86_64_store_world",
    X86_64RegAllocLinked => "x86_64_regalloc_linked",
    X86_64NativeAdmitted => "x86_64_native_admitted",
});
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BridgeTransferredProperty {
    ReturnValue,
    AccessSafety,
    AbiRestoration,
    Termination,
    SpecAgreement,
    FinalMemory,
    ResourceAccounting,
    Leakage,
}
impl_str_enum!(BridgeTransferredProperty, as_str {
    ReturnValue => "return_value",
    AccessSafety => "access_safety",
    AbiRestoration => "abi_restoration",
    Termination => "termination",
    SpecAgreement => "spec_agreement",
    FinalMemory => "final_memory",
    ResourceAccounting => "resource_accounting",
    Leakage => "leakage",
});
impl BridgeTransferredProperty {
    pub const fn required_for_profile(profile: ReleaseProfile) -> &'static [Self] {
        const ALL: [BridgeTransferredProperty; 8] = [
            BridgeTransferredProperty::ReturnValue,
            BridgeTransferredProperty::AccessSafety,
            BridgeTransferredProperty::AbiRestoration,
            BridgeTransferredProperty::Termination,
            BridgeTransferredProperty::ResourceAccounting,
            BridgeTransferredProperty::SpecAgreement,
            BridgeTransferredProperty::FinalMemory,
            BridgeTransferredProperty::Leakage,
        ];
        match profile {
            ReleaseProfile::CompilationVerified => ALL.split_at(5).0,
            ReleaseProfile::SpecVerified => ALL.split_at(6).0,
            ReleaseProfile::CallableCallee => ALL.split_at(7).0,
            ReleaseProfile::SecretHandlingExecution => &ALL,
        }
    }
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TrustedBridgeRule {
    source_model: BridgedSourceModel,
    target_model: AdmittedTargetModel,
    bridge_theorem_digest: [u8; 32],
    transferred_properties: BTreeSet<BridgeTransferredProperty>,
}
impl_getters!(TrustedBridgeRule {
    copy source_model: BridgedSourceModel,
    copy target_model: AdmittedTargetModel,
    copy bridge_theorem_digest: [u8; 32],
    ref transferred_properties: BTreeSet<BridgeTransferredProperty>,
});
impl TrustedBridgeRule {
    pub fn new(
        source_model: BridgedSourceModel,
        target_model: AdmittedTargetModel,
        bridge_theorem_digest: [u8; 32],
        transferred_properties: BTreeSet<BridgeTransferredProperty>,
    ) -> Result<Self, AdmissionPolicyError> {
        ensure!(
            bridge_theorem_digest != [0u8; 32],
            aerr(E_THEOREM_REF_INVALID, "zero bridge digest")
        );
        ensure!(
            !transferred_properties.is_empty(),
            aerr(
                E_ADMISSION_BRIDGE_PROPERTY_NOT_TRANSFERRED,
                "empty bridge props"
            )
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
    ) -> Result<Self, AdmissionPolicyError> {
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
            bridge_theorem_digest,
            transferred_properties: _,
        } = self;
        *source_model == s
            && *target_model == t
            && *bridge_theorem_digest != [0u8; 32]
            && *bridge_theorem_digest == thm.statement_blake3()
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
impl ExecutionModel {
    pub const fn label(&self) -> &'static str {
        match self {
            Self::NobleRegionMachine => "noble_region_machine",
            Self::X86_64StoreWorld => "x86_64_store_world",
            Self::X86_64RegAllocLinked => "x86_64_regalloc_linked",
            Self::X86_64NativeAdmitted => "x86_64_native_admitted",
            Self::BridgedToAdmitted {
                source_model: _,
                target_model,
                bridge_theorem: _,
            } => target_model.as_str(),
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
        match self {
            Self::X86_64StoreWorld => Some(AdmittedTargetModel::X86_64StoreWorld),
            Self::X86_64RegAllocLinked => Some(AdmittedTargetModel::X86_64RegAllocLinked),
            Self::X86_64NativeAdmitted => Some(AdmittedTargetModel::X86_64NativeAdmitted),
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
    fn bridge_allows(
        &self,
        tb: Option<&TrustedBridgeRule>,
        req: &[BridgeTransferredProperty],
    ) -> bool {
        let Self::BridgedToAdmitted {
            source_model,
            target_model,
            bridge_theorem,
        } = self
        else {
            return true;
        };
        tb.is_some_and(|r| {
            r.matches_bridge(*source_model, *target_model, bridge_theorem)
                && req.iter().all(|&p| r.transfers(p))
        })
    }
    fn matches_structural(&self, other: &Self, allow_src: bool) -> bool {
        match self {
            Self::BridgedToAdmitted {
                source_model,
                target_model,
                bridge_theorem: _,
            } => {
                (allow_src || !other.is_model_only())
                    && (other == self
                        || other.as_direct_admitted_target() == Some(*target_model)
                        || (allow_src && other.as_direct_bridged_source() == Some(*source_model)))
            }
            _ => self == other,
        }
    }
    pub fn matches_bound_model(&self, bm: &Self, tb: Option<&TrustedBridgeRule>) -> bool {
        self.bridge_allows(tb, &[BridgeTransferredProperty::ResourceAccounting])
            && self.matches_structural(bm, true)
    }
    pub fn matches_stack_bound_model(&self, sbm: &Self, tb: Option<&TrustedBridgeRule>) -> bool {
        self.bridge_allows(
            tb,
            &[
                BridgeTransferredProperty::ResourceAccounting,
                BridgeTransferredProperty::FinalMemory,
            ],
        ) && self.matches_structural(sbm, false)
    }
    pub fn digest_blake3(&self) -> [u8; 32] {
        let mut h = hash_domain(EXECUTION_MODEL_DIGEST_DOMAIN);
        match self {
            Self::NobleRegionMachine => {
                h.update(&[0]);
            }
            Self::X86_64StoreWorld => {
                h.update(&[1]);
            }
            Self::X86_64RegAllocLinked => {
                h.update(&[2]);
            }
            Self::X86_64NativeAdmitted => {
                h.update(&[3]);
            }
            Self::BridgedToAdmitted {
                source_model,
                target_model,
                bridge_theorem,
            } => {
                h.update(&[4]);
                hash_cstr(&mut h, source_model.as_str());
                hash_cstr(&mut h, target_model.as_str());
                bridge_theorem.hash_into(&mut h);
            }
        }
        *h.finalize().as_bytes()
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ProofScope {
    UnboundedSymbolic,
    BoundedDomain { max_input_measure: u64 },
}
impl ProofScope {
    fn hash_into(self, h: &mut blake3::Hasher) {
        match self {
            Self::UnboundedSymbolic => {
                h.update(&[0]);
            }
            Self::BoundedDomain { max_input_measure } => {
                h.update(&[1]);
                hash_u64(h, max_input_measure);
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
    pub(crate) fn mint_consumer_owned(
        statement_blake3: [u8; 32],
    ) -> Result<Self, AdmissionPolicyError> {
        ensure!(
            statement_blake3 != [0u8; 32],
            aerr(E_ADMISSION_STATEMENT_NOT_CONSUMER_OWNED, "zero stmt")
        );
        Ok(Self {
            kind: AuthorityKind::ConsumerOwned,
            statement_blake3,
        })
    }
    fn hash_into(&self, h: &mut blake3::Hasher) {
        let Self {
            kind,
            statement_blake3,
        } = self;
        h.update(&[u8::from(matches!(kind, AuthorityKind::ConsumerOwned))]);
        h.update(statement_blake3);
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EvidenceIdentities {
    pub kernel_name: String,
    pub artifact_blake3: [u8; 32],
    pub source_ssa_blake3: [u8; 32],
    pub spec_id: Option<[u8; 32]>,
    pub checker_digest: [u8; 32],
    pub statement_authority: ConsumerAuthorityToken,
}
impl EvidenceIdentities {
    fn validate(&self) -> Result<(), AdmissionPolicyError> {
        ensure!(
            !self.kernel_name.is_empty(),
            aerr(E_EVIDENCE_INVALID_IDENTIFIER, "empty kernel_name")
        );
        Ok(())
    }
    fn hash_into(&self, h: &mut blake3::Hasher) {
        let Self {
            kernel_name,
            artifact_blake3,
            source_ssa_blake3,
            spec_id,
            checker_digest,
            statement_authority,
        } = self;
        hash_len_str(h, kernel_name);
        hash_slices(h, &[artifact_blake3, source_ssa_blake3]);
        hash_opt_32(h, spec_id.as_ref());
        h.update(checker_digest);
        statement_authority.hash_into(h);
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResearchEvidence {
    identities: EvidenceIdentities,
    execution_model: ExecutionModel,
    proof_scope: ProofScope,
    adapter_meta: AdapterSoundnessMeta,
    properties: EstablishedProperties,
}
impl_getters!(ResearchEvidence {
    ref identities: EvidenceIdentities,
    ref execution_model: ExecutionModel,
    copy proof_scope: ProofScope,
    ref adapter_meta: AdapterSoundnessMeta,
    ref properties: EstablishedProperties,
});
impl ResearchEvidence {
    pub fn new(
        identities: EvidenceIdentities,
        execution_model: ExecutionModel,
        proof_scope: ProofScope,
        adapter_meta: AdapterSoundnessMeta,
        properties: EstablishedProperties,
    ) -> Result<Self, AdmissionPolicyError> {
        identities.validate()?;
        adapter_meta.validate()?;
        properties.final_memory.validate_units()?;
        if let ResourceEvidence::Proven(ref b) = properties.execution_bound {
            ensure!(
                execution_model.matches_structural(b.execution_model(), true),
                aerr(E_EVIDENCE_BOUND_MODEL_MISMATCH, "bound model mismatch")
            );
        }
        if let PropertyStatus::Established(ref sb) = properties.final_memory.stack_bound {
            ensure!(
                execution_model.matches_structural(sb.execution_model(), false),
                aerr(
                    E_ADMISSION_STACK_BOUND_MODEL_MISMATCH,
                    "stack_bound model mismatch"
                )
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
    source: &ResearchEvidence,
    p: &PropertyProjection,
    adapter_meta: &AdapterSoundnessMeta,
) -> Result<ResearchEvidence, AdmissionPolicyError> {
    adapter_meta.validate()?;
    source.adapter_meta.validate()?;
    let (
        PropertyProjection {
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
        },
        EstablishedProperties {
            return_value: s_ret,
            final_memory:
                CallerVisibleMemoryObligations {
                    output_bytes_match_source: s_out,
                    preservation_outside_write_footprint: s_pres,
                    private_frame_extent: s_frame,
                    stack_safety: s_ss,
                    return_slot_integrity: s_rs,
                    region_frame_disjointness: s_disj,
                    stack_bound: s_sb,
                },
            spec_agreement: s_spec,
            termination: s_term,
            execution_bound: s_bound,
            access_safety: s_acc,
            abi_restoration: s_abi,
            leakage: s_leak,
        },
    ) = (*p, &source.properties);
    let projected = EstablishedProperties {
        return_value: project_status(s_ret, return_value),
        final_memory: CallerVisibleMemoryObligations {
            output_bytes_match_source: project_status(s_out, final_memory_output_bytes),
            preservation_outside_write_footprint: project_status(s_pres, final_memory_preservation),
            private_frame_extent: project_status(s_frame, final_memory_private_frame),
            stack_safety: project_status(s_ss, final_memory_stack_safety),
            return_slot_integrity: project_status(s_rs, final_memory_return_slot),
            region_frame_disjointness: project_status(s_disj, final_memory_region_disjointness),
            stack_bound: project_status(s_sb, final_memory_stack_bound),
        },
        spec_agreement: project_status(s_spec, spec_agreement),
        termination: project_status(s_term, termination),
        execution_bound: match execution_bound {
            ProjectionChoice::Keep => s_bound.clone(),
            ProjectionChoice::Drop => ResourceEvidence::NotEstablished,
        },
        access_safety: project_status(s_acc, access_safety),
        abi_restoration: project_status(s_abi, abi_restoration),
        leakage: match leakage {
            ProjectionChoice::Keep => s_leak.clone(),
            ProjectionChoice::Drop => None,
        },
    };
    verify_repackage_monotone(&source.properties, &projected)?;
    ResearchEvidence::new(
        source.identities.clone(),
        source.execution_model.clone(),
        source.proof_scope,
        adapter_meta.clone(),
        projected,
    )
}
pub fn verify_repackage_monotone(
    source: &EstablishedProperties,
    target: &EstablishedProperties,
) -> Result<(), AdmissionPolicyError> {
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
    ) = (source, target);
    for (n, s, t) in [
        ("return_value", sr, tr),
        ("termination", st, tt),
        ("access_safety", sa, ta),
        ("abi_restoration", sabi, tabi),
    ] {
        check_status_monotone(n, s, t)?;
    }
    for ((n, s), (_, t)) in sfm.theorem_fields().into_iter().zip(tfm.theorem_fields()) {
        check_status_monotone(n, s, t)?;
    }
    check_status_monotone(
        "final_memory.stack_bound",
        &sfm.stack_bound,
        &tfm.stack_bound,
    )?;
    check_status_monotone("spec_agreement", ss, ts)?;
    ensure!(
        matches!(tb, ResourceEvidence::NotEstablished) || sb == tb,
        aerr(E_ADAPTER_WIDENED_GUARANTEE, "widened execution_bound")
    );
    ensure!(
        tl.is_none() || sl == tl,
        aerr(E_ADAPTER_WIDENED_GUARANTEE, "widened leakage")
    );
    Ok(())
}
fn project_status<T: Clone>(src: &PropertyStatus<T>, c: ProjectionChoice) -> PropertyStatus<T> {
    match c {
        ProjectionChoice::Keep => src.clone(),
        ProjectionChoice::Drop => PropertyStatus::NotEstablished,
    }
}
fn check_status_monotone<T: PartialEq>(
    field: &str,
    src: &PropertyStatus<T>,
    tgt: &PropertyStatus<T>,
) -> Result<(), AdmissionPolicyError> {
    match (src, tgt) {
        (_, PropertyStatus::NotEstablished) => Ok(()),
        (PropertyStatus::Established(s), PropertyStatus::Established(t)) if s == t => Ok(()),
        _ => Err(aerr(
            E_ADAPTER_WIDENED_GUARANTEE,
            format!("widened `{field}`"),
        )),
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ReleaseProfile {
    CompilationVerified,
    SpecVerified,
    CallableCallee,
    SecretHandlingExecution,
}
impl_str_enum!(
    ReleaseProfile,
    as_str,
    parse_err parse_strict : AdmissionPolicyError,
    E_EVIDENCE_INVALID_IDENTIFIER,
    "release profile" {
        CompilationVerified => "compilation_verified",
        SpecVerified => "spec_verified",
        CallableCallee => "callable_callee",
        SecretHandlingExecution => "secret_handling_execution",
    }
);
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConsumerAdmissionPolicy {
    pub admitted_models: BTreeSet<AdmittedTargetModel>,
    pub trusted_bridges: BTreeSet<TrustedBridgeRule>,
    pub required_pinned_spec_id: Option<[u8; 32]>,
    pub required_leakage_policy: Option<LeakagePolicyKind>,
    pub required_checker_digest: [u8; 32],
    pub allow_bounded_domain: bool,
    pub allowed_bounded_domain: Option<u64>,
}
impl ConsumerAdmissionPolicy {
    pub fn strict(checker_digest: [u8; 32]) -> Result<Self, AdmissionPolicyError> {
        ensure!(
            checker_digest != [0u8; 32],
            aerr(E_POLICY_CHECKER_DIGEST_REQUIRED, "zero checker_digest")
        );
        Ok(Self {
            admitted_models: [
                AdmittedTargetModel::X86_64NativeAdmitted,
                AdmittedTargetModel::X86_64StoreWorld,
                AdmittedTargetModel::X86_64RegAllocLinked,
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
        statement_blake3: [u8; 32],
    ) -> Result<ConsumerAuthorityToken, AdmissionPolicyError> {
        ensure!(
            self.required_checker_digest != [0u8; 32],
            aerr(E_POLICY_CHECKER_DIGEST_REQUIRED, "zero checker_digest")
        );
        ConsumerAuthorityToken::mint_consumer_owned(statement_blake3)
    }
    pub fn authorize(
        &self,
        evidence: &ResearchEvidence,
        required_profile: ReleaseProfile,
    ) -> Result<AdmissionCapability, AdmissionPolicyError> {
        let (
            Self {
                admitted_models,
                trusted_bridges,
                required_pinned_spec_id,
                required_leakage_policy,
                required_checker_digest,
                allow_bounded_domain,
                allowed_bounded_domain,
            },
            ResearchEvidence {
                identities,
                execution_model,
                proof_scope,
                adapter_meta,
                properties,
            },
        ) = (self, evidence);
        ensure!(
            *required_checker_digest != [0u8; 32],
            aerr(E_POLICY_CHECKER_DIGEST_REQUIRED, "zero checker_digest")
        );
        identities.validate()?;
        adapter_meta.validate()?;
        properties.final_memory.validate_units()?;
        let (model_kind, target_model_admitted, matched_bridge, bridge_transferred_mask) =
            match execution_model {
                ExecutionModel::NobleRegionMachine => {
                    (CoreExecutionModelKind::ModelOnly, false, None, 0u32)
                }
                ExecutionModel::X86_64StoreWorld
                | ExecutionModel::X86_64RegAllocLinked
                | ExecutionModel::X86_64NativeAdmitted => (
                    CoreExecutionModelKind::DirectAdmitted,
                    execution_model
                        .as_direct_admitted_target()
                        .is_some_and(|t| admitted_models.contains(&t)),
                    None,
                    0u32,
                ),
                ExecutionModel::BridgedToAdmitted {
                    source_model,
                    target_model,
                    bridge_theorem,
                } => {
                    let r = trusted_bridges
                        .iter()
                        .find(|r| r.matches_bridge(*source_model, *target_model, bridge_theorem));
                    (
                        CoreExecutionModelKind::BridgedToAdmitted,
                        admitted_models.contains(target_model),
                        r,
                        r.map_or(0, bridge_rule_transferred_mask),
                    )
                }
            };
        let EstablishedProperties {
            return_value,
            final_memory,
            spec_agreement,
            termination,
            execution_bound,
            access_safety,
            abi_restoration,
            leakage,
        } = properties;
        let (
            (has_proven_bound, bound_sample_value, bound_model_matches),
            stack_bound_model_matches,
            (has_spec_agreement, spec_id_matches),
        ) = (
            match execution_bound {
                ResourceEvidence::NotEstablished => (false, 0u64, false),
                ResourceEvidence::Proven(b) => (
                    true,
                    if b.expr().validate_no_placeholder().is_err() {
                        u64::MAX
                    } else if let BoundExpr::Const(v) = b.expr() {
                        *v
                    } else {
                        0
                    },
                    execution_model.matches_bound_model(b.execution_model(), matched_bridge),
                ),
            },
            final_memory.stack_bound.as_established().is_none_or(|sb| {
                execution_model.matches_stack_bound_model(sb.execution_model(), matched_bridge)
            }),
            spec_agreement
                .as_established()
                .map_or((false, false), |sa| {
                    (
                        true,
                        identities.spec_id == Some(sa.spec_id)
                            && required_pinned_spec_id.is_none_or(|p| sa.spec_id == p),
                    )
                }),
        );
        let (
            (has_leakage_policy, evidence_leakage_observer, evidence_leakage_rank),
            (required_leakage_observer, required_leakage_rank),
        ) = (
            leakage.as_ref().map_or((false, 0, 0), |le| {
                let (o, r) = leakage_policy_observer_and_rank(le.policy);
                (true, o, r)
            }),
            required_leakage_policy.map_or_else(
                || {
                    (
                        leakage
                            .as_ref()
                            .map_or(0, |le| leakage_policy_observer_and_rank(le.policy).0),
                        1,
                    )
                },
                leakage_policy_observer_and_rank,
            ),
        );
        admit_policy_decision(&AdmissionPolicyInput {
            profile: match required_profile {
                ReleaseProfile::CompilationVerified => CoreReleaseProfile::CompilationVerified,
                ReleaseProfile::SpecVerified => CoreReleaseProfile::SpecVerified,
                ReleaseProfile::CallableCallee => CoreReleaseProfile::CallableCallee,
                ReleaseProfile::SecretHandlingExecution => {
                    CoreReleaseProfile::SecretHandlingExecution
                }
            },
            checker_digest_nonzero: true,
            checker_digest_matches: identities.checker_digest == *required_checker_digest,
            consumer_owned_statement: identities.statement_authority.is_consumer_owned()
                && identities.statement_authority.statement_blake3() != [0u8; 32],
            proof_scope: match *proof_scope {
                ProofScope::UnboundedSymbolic => CoreProofScope::UnboundedSymbolic,
                ProofScope::BoundedDomain { max_input_measure } => {
                    CoreProofScope::BoundedDomain { max_input_measure }
                }
            },
            allow_bounded_domain: *allow_bounded_domain,
            allowed_bounded_domain: allowed_bounded_domain.unwrap_or(0),
            model_kind,
            target_model_admitted,
            bridge_registered: matched_bridge.is_some(),
            bridge_transferred_mask,
            has_proven_bound,
            bound_sample_value,
            bound_model_matches,
            stack_bound_model_matches,
            has_return_value: return_value.is_established(),
            has_access_safety: access_safety.is_established(),
            has_abi_restoration: abi_restoration.is_established(),
            has_termination: termination.is_established(),
            has_spec_agreement,
            spec_id_matches,
            has_complete_final_memory: final_memory.check_complete_for_callable_callee().is_ok(),
            has_leakage_policy,
            required_leakage_observer,
            evidence_leakage_observer,
            required_leakage_rank,
            evidence_leakage_rank,
        })
        .map_err(|e| {
            map_admission_core_error(e, required_profile, execution_model, final_memory)
        })?;
        let proven_bound = execution_bound
            .as_proven()
            .cloned()
            .ok_or_else(|| aerr(E_ADMISSION_BOUND_REQUIRED, "requires ProvenBound"))?;
        let mut h = hash_domain(ADMISSION_CAPABILITY_DIGEST_DOMAIN);
        hash_capability_fields(
            &mut h,
            required_profile,
            identities,
            execution_model,
            *proof_scope,
            adapter_meta,
            properties,
            &proven_bound,
        );
        Ok(AdmissionCapability {
            profile: required_profile,
            identities: identities.clone(),
            execution_model: execution_model.clone(),
            proof_scope: *proof_scope,
            adapter_meta: adapter_meta.clone(),
            properties: properties.clone(),
            proven_bound,
            capability_blake3: *h.finalize().as_bytes(),
        })
    }
}
fn bridge_rule_transferred_mask(rule: &TrustedBridgeRule) -> u32 {
    rule.transferred_properties().iter().fold(0u32, |m, p| {
        m | match p {
            BridgeTransferredProperty::ReturnValue => PROP_RETURN_VALUE,
            BridgeTransferredProperty::AccessSafety => PROP_ACCESS_SAFETY,
            BridgeTransferredProperty::AbiRestoration => PROP_ABI_RESTORATION,
            BridgeTransferredProperty::Termination => PROP_TERMINATION,
            BridgeTransferredProperty::ResourceAccounting => PROP_RESOURCE_ACCOUNTING,
            BridgeTransferredProperty::SpecAgreement => PROP_SPEC_AGREEMENT,
            BridgeTransferredProperty::FinalMemory => PROP_FINAL_MEMORY,
            BridgeTransferredProperty::Leakage => PROP_LEAKAGE,
        }
    })
}
const fn leakage_policy_observer_and_rank(p: LeakagePolicyKind) -> (u8, u8) {
    match p {
        LeakagePolicyKind::ConstantTimeControlAndAddress => (1, 1),
        LeakagePolicyKind::ConstantTimeFullMicroarchFence => (2, 2),
    }
}
fn map_admission_core_error(
    err: AdmissionCoreError,
    profile: ReleaseProfile,
    model: &ExecutionModel,
    final_memory: &CallerVisibleMemoryObligations,
) -> AdmissionPolicyError {
    use AdmissionCoreError as E;
    if matches!(err, E::IncompleteFinalMemory) {
        return final_memory
            .check_complete_for_callable_callee()
            .err()
            .unwrap_or_else(|| {
                aerr(
                    E_ADMISSION_INCOMPLETE_FINAL_MEMORY,
                    "incomplete final_memory",
                )
            });
    }
    aerr(
        match err {
            E::CheckerDigestRequired => E_POLICY_CHECKER_DIGEST_REQUIRED,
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
            E::IncompleteFinalMemory => E_ADMISSION_INCOMPLETE_FINAL_MEMORY,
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
fn hash_capability_fields(
    h: &mut blake3::Hasher,
    profile: ReleaseProfile,
    ids: &EvidenceIdentities,
    model: &ExecutionModel,
    scope: ProofScope,
    meta: &AdapterSoundnessMeta,
    props: &EstablishedProperties,
    bound: &ProvenBound,
) {
    hash_len_str(h, profile.as_str());
    ids.hash_into(h);
    h.update(&model.digest_blake3());
    scope.hash_into(h);
    meta.hash_into(h);
    props.hash_into(h);
    h.update(&bound.digest_blake3());
}
fn compute_cap_derived_blake3(domain: &str, cap: &AdmissionCapability) -> [u8; 32] {
    let AdmissionCapability {
        profile,
        identities,
        execution_model,
        proof_scope,
        adapter_meta,
        properties,
        proven_bound,
        capability_blake3,
    } = cap;
    let mut h = hash_domain(domain);
    h.update(capability_blake3);
    hash_capability_fields(
        &mut h,
        *profile,
        identities,
        execution_model,
        *proof_scope,
        adapter_meta,
        properties,
        proven_bound,
    );
    *h.finalize().as_bytes()
}
fn hash_prop_theorem(h: &mut blake3::Hasher, label: &[u8], status: &PropertyStatus<TheoremRef>) {
    h.update(label);
    hash_opt(h, status.as_established(), |h, tr| tr.hash_into(h));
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
    #[doc = "```compile_fail,E0308\nuse noble_verify_core::evidence::{AdmissionCapability, ConsumerAdmissionPolicy, ReleaseProfile, ResearchEvidence, TheoremRef}; fn reject_raw(p: &ConsumerAdmissionPolicy, e: &ResearchEvidence, raw: &TheoremRef) { let _ = AdmissionCapability::from_verified_replay(p, e, ReleaseProfile::CompilationVerified, raw); }\n```"]
    pub fn from_verified_replay(
        policy: &ConsumerAdmissionPolicy,
        evidence: &ResearchEvidence,
        required_profile: ReleaseProfile,
        verified_theorem: &VerifiedTheoremRef,
    ) -> Result<Self, AdmissionPolicyError> {
        let VerifiedTheoremRef {
            theorem_ref,
            replay_digest_blake3,
        } = verified_theorem;
        ensure!(
            *replay_digest_blake3 != [0u8; 32] && theorem_ref.statement_blake3() != [0u8; 32],
            aerr(E_THEOREM_REF_UNVERIFIED_REPLAY, "zero VerifiedTheoremRef")
        );
        ensure!(
            crate::pqc_lms::ct_root_eq(
                &theorem_ref.statement_blake3(),
                &evidence.identities().statement_authority.statement_blake3()
            ),
            aerr(E_THEOREM_REF_UNVERIFIED_REPLAY, "stmt mismatch")
        );
        policy.authorize(evidence, required_profile)
    }
}
macro_rules! cap_wrapper {
    ($name:ident, $field:ident) => {
        #[derive(Clone, Debug, PartialEq, Eq)]
        pub struct $name {
            cap: AdmissionCapability,
            $field: [u8; 32],
        }
        impl_getters!($name {
            copy $field: [u8; 32],
        });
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
    pub fn from_capability(cap: &AdmissionCapability) -> Result<Self, AdmissionPolicyError> {
        Ok(Self {
            slot_binding_blake3: compute_cap_derived_blake3(
                ADMISSION_SLOT_BINDING_DIGEST_DOMAIN,
                cap,
            ),
            cap: cap.clone(),
        })
    }
}
cap_wrapper!(CallableCalleeWitness, callee_witness_blake3);
impl CallableCalleeWitness {
    pub fn from_capability(cap: &AdmissionCapability) -> Result<Self, AdmissionPolicyError> {
        ensure!(
            matches!(
                cap.profile(),
                ReleaseProfile::CallableCallee | ReleaseProfile::SecretHandlingExecution
            ),
            aerr(E_ADMISSION_PROFILE_TOO_WEAK_FOR_CALLEE, "profile too weak")
        );
        cap.properties()
            .final_memory
            .check_complete_for_callable_callee()?;
        Ok(Self {
            callee_witness_blake3: compute_cap_derived_blake3(
                CALLABLE_CALLEE_WITNESS_DIGEST_DOMAIN,
                cap,
            ),
            cap: cap.clone(),
        })
    }
}
