#![forbid(unsafe_code)]
//! Common Evidence Interface, Research vs Admission Capability Separation, and Adapter Laws
//! (`noble-verify-core::evidence`).
//!
//! Structural TCB guarantees:
//! - Every proven property is carried as an explicit typed field on [`EstablishedProperties`]
//!   (never a flattened boolean bag that hides weaker theorems).
//! - [`ResearchEvidence`] (model-only, bound-free, or partial evidence) is strictly separate
//!   from [`AdmissionCapability`] (private fields, private constructor, ZERO `Deserialize`,
//!   minted SOLELY by [`ConsumerAdmissionPolicy::authorize`]).
//! - Every admitted [`ReleaseProfile`] requires BOTH an admitted execution model (or verified
//!   semantic bridge to one) AND a [`ProvenBound`].
//! - Slot installation ([`AdmissionSlotBinding::from_capability`]) and callable-callee witness
//!   construction ([`CallableCalleeWitness::from_capability`]) accept `&AdmissionCapability` ONLY.
//! - Unsafe adapter assumptions (zeroed initial stack memory, vacuous entry precondition,
//!   unconstrained existential resource observer, or guarantee widening) fail closed.

use alloc::{collections::BTreeSet, format, string::String};
use core::fmt;

use crate::resource_bound::{ProvenBound, ResourceEvidence, ResourceUnit};

/// Domain tag for canonical BLAKE3 digest of [`ExecutionModel`].
pub const EXECUTION_MODEL_DIGEST_DOMAIN: &str = "noble-execution-model-digest/v1";
/// Domain tag for canonical BLAKE3 digest of [`AdmissionCapability`].
pub const ADMISSION_CAPABILITY_DIGEST_DOMAIN: &str = "noble-admission-capability-digest/v1";
/// Domain tag for canonical BLAKE3 digest of [`AdmissionSlotBinding`].
pub const ADMISSION_SLOT_BINDING_DIGEST_DOMAIN: &str = "noble-admission-slot-binding-digest/v1";
/// Domain tag for canonical BLAKE3 digest of [`CallableCalleeWitness`].
pub const CALLABLE_CALLEE_WITNESS_DIGEST_DOMAIN: &str = "noble-callable-callee-witness-digest/v1";

/// Denial code: adapter assumed zeroed initial stack memory instead of arbitrary `stackMem0`.
pub const E_ADAPTER_ZEROED_STACK_ASSUMPTION: &str = "E_ADAPTER_ZEROED_STACK_ASSUMPTION";
/// Denial code: adapter lacked an inhabited (non-vacuous) entry precondition witness.
pub const E_ADAPTER_VACUOUS_ENTRY_PRECONDITION: &str = "E_ADAPTER_VACUOUS_ENTRY_PRECONDITION";
/// Denial code: adapter relied on an unconstrained/existential resource observer (`∃ peakFn/N`).
pub const E_ADAPTER_UNCONSTRAINED_RESOURCE_OBSERVER: &str =
    "E_ADAPTER_UNCONSTRAINED_RESOURCE_OBSERVER";
/// Denial code: adapter attempted to add or strengthen a guarantee absent from source evidence.
pub const E_ADAPTER_WIDENED_GUARANTEE: &str = "E_ADAPTER_WIDENED_GUARANTEE";
/// Denial code: evidence lacks a [`ProvenBound`] required by every admitted profile.
pub const E_ADMISSION_BOUND_REQUIRED: &str = "E_ADMISSION_BOUND_REQUIRED";
/// Denial code: model-only or unadmitted execution model cannot be admitted.
pub const E_ADMISSION_MODEL_ONLY_NOT_ADMITTED: &str = "E_ADMISSION_MODEL_ONLY_NOT_ADMITTED";
/// Denial code: statement was not built under consumer-owned authority.
pub const E_ADMISSION_STATEMENT_NOT_CONSUMER_OWNED: &str =
    "E_ADMISSION_STATEMENT_NOT_CONSUMER_OWNED";
/// Denial code: checker digest does not match consumer policy pin.
pub const E_ADMISSION_CHECKER_DIGEST_MISMATCH: &str = "E_ADMISSION_CHECKER_DIGEST_MISMATCH";
/// Denial code: missing return-value refinement property.
pub const E_ADMISSION_MISSING_RETURN_VALUE: &str = "E_ADMISSION_MISSING_RETURN_VALUE";
/// Denial code: missing memory/register access-safety property.
pub const E_ADMISSION_MISSING_ACCESS_SAFETY: &str = "E_ADMISSION_MISSING_ACCESS_SAFETY";
/// Denial code: missing ABI restoration property.
pub const E_ADMISSION_MISSING_ABI_RESTORATION: &str = "E_ADMISSION_MISSING_ABI_RESTORATION";
/// Denial code: missing termination property.
pub const E_ADMISSION_MISSING_TERMINATION: &str = "E_ADMISSION_MISSING_TERMINATION";
/// Denial code: missing behavioral spec agreement property.
pub const E_ADMISSION_MISSING_SPEC_AGREEMENT: &str = "E_ADMISSION_MISSING_SPEC_AGREEMENT";
/// Denial code: spec_id mismatch between evidence identities, spec agreement, and consumer pin.
pub const E_ADMISSION_SPEC_ID_MISMATCH: &str = "E_ADMISSION_SPEC_ID_MISMATCH";
/// Denial code: incomplete caller-visible final-memory obligations for `CallableCallee`.
pub const E_ADMISSION_INCOMPLETE_FINAL_MEMORY: &str = "E_ADMISSION_INCOMPLETE_FINAL_MEMORY";
/// Denial code: missing leakage policy evidence for `SecretHandlingExecution`.
pub const E_ADMISSION_MISSING_LEAKAGE_POLICY: &str = "E_ADMISSION_MISSING_LEAKAGE_POLICY";
/// Denial code: leakage policy does not match consumer requirement.
pub const E_ADMISSION_LEAKAGE_POLICY_MISMATCH: &str = "E_ADMISSION_LEAKAGE_POLICY_MISMATCH";
/// Denial code: capability profile is weaker than `CallableCallee`.
pub const E_ADMISSION_PROFILE_TOO_WEAK_FOR_CALLEE: &str = "E_ADMISSION_PROFILE_TOO_WEAK_FOR_CALLEE";
/// Denial code: proven bound execution model disagrees with evidence execution model.
pub const E_EVIDENCE_BOUND_MODEL_MISMATCH: &str = "E_EVIDENCE_BOUND_MODEL_MISMATCH";
/// Denial code: stack bound in `CallerVisibleMemoryObligations` is not in `StackBytes` unit.
pub const E_EVIDENCE_STACK_BOUND_WRONG_UNIT: &str = "E_EVIDENCE_STACK_BOUND_WRONG_UNIT";
/// Denial code: invalid empty identifier or theorem reference.
pub const E_EVIDENCE_INVALID_IDENTIFIER: &str = "E_EVIDENCE_INVALID_IDENTIFIER";

/// Fail-closed error returned by evidence construction, adapter repackaging, or admission policy.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdmissionPolicyError {
    pub code: &'static str,
    pub message: String,
}

impl AdmissionPolicyError {
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

impl fmt::Display for AdmissionPolicyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

/// Content-addressed reference to a specific independently checked Lean theorem.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TheoremRef {
    module: String,
    theorem_name: String,
    statement_blake3: [u8; 32],
}

impl TheoremRef {
    pub fn new(
        module: impl Into<String>,
        theorem_name: impl Into<String>,
        statement_blake3: [u8; 32],
    ) -> Result<Self, AdmissionPolicyError> {
        let module = module.into();
        let theorem_name = theorem_name.into();
        if module.is_empty() || theorem_name.is_empty() {
            return Err(AdmissionPolicyError::new(
                E_EVIDENCE_INVALID_IDENTIFIER,
                "TheoremRef requires non-empty module and theorem_name",
            ));
        }
        Ok(Self {
            module,
            theorem_name,
            statement_blake3,
        })
    }

    pub fn module(&self) -> &str {
        &self.module
    }

    pub fn theorem_name(&self) -> &str {
        &self.theorem_name
    }

    pub const fn statement_blake3(&self) -> [u8; 32] {
        self.statement_blake3
    }

    fn hash_into(&self, h: &mut blake3::Hasher) {
        let Self {
            module,
            theorem_name,
            statement_blake3,
        } = self;
        h.update(&(module.len() as u64).to_le_bytes());
        h.update(module.as_bytes());
        h.update(&(theorem_name.len() as u64).to_le_bytes());
        h.update(theorem_name.as_bytes());
        h.update(statement_blake3);
    }
}

/// Explicit per-property status separating proven theorems from unestablished properties.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PropertyStatus<T> {
    Established(T),
    NotEstablished,
}

impl<T> PropertyStatus<T> {
    pub const fn is_established(&self) -> bool {
        match self {
            Self::Established(_) => true,
            Self::NotEstablished => false,
        }
    }

    pub fn as_established(&self) -> Option<&T> {
        match self {
            Self::Established(v) => Some(v),
            Self::NotEstablished => None,
        }
    }
}

/// Separate caller-visible final-memory obligations required before a verified kernel can be
/// installed as a [`ReleaseProfile::CallableCallee`].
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
    /// Returns an empty set with all seven obligations `NotEstablished`.
    pub const fn none_established() -> Self {
        Self {
            output_bytes_match_source: PropertyStatus::NotEstablished,
            preservation_outside_write_footprint: PropertyStatus::NotEstablished,
            private_frame_extent: PropertyStatus::NotEstablished,
            stack_safety: PropertyStatus::NotEstablished,
            return_slot_integrity: PropertyStatus::NotEstablished,
            region_frame_disjointness: PropertyStatus::NotEstablished,
            stack_bound: PropertyStatus::NotEstablished,
        }
    }

    /// Validates that if `stack_bound` is established, it uses [`ResourceUnit::StackBytes`].
    pub fn validate_units(&self) -> Result<(), AdmissionPolicyError> {
        let Self {
            output_bytes_match_source: _,
            preservation_outside_write_footprint: _,
            private_frame_extent: _,
            stack_safety: _,
            return_slot_integrity: _,
            region_frame_disjointness: _,
            stack_bound,
        } = self;
        if let PropertyStatus::Established(bound) = stack_bound {
            if bound.unit() != ResourceUnit::StackBytes {
                return Err(AdmissionPolicyError::new(
                    E_EVIDENCE_STACK_BOUND_WRONG_UNIT,
                    format!(
                        "final_memory.stack_bound must use `stack_bytes`, got `{}`",
                        bound.unit().as_str()
                    ),
                ));
            }
        }
        Ok(())
    }

    /// Checks that EVERY ONE of the 7 caller-visible final-memory obligations is established
    /// (exhaustive destructuring, ZERO `..` wildcards).
    pub fn check_complete_for_callable_callee(&self) -> Result<(), AdmissionPolicyError> {
        let Self {
            output_bytes_match_source,
            preservation_outside_write_footprint,
            private_frame_extent,
            stack_safety,
            return_slot_integrity,
            region_frame_disjointness,
            stack_bound,
        } = self;
        self.validate_units()?;
        if !output_bytes_match_source.is_established() {
            return Err(AdmissionPolicyError::new(
                E_ADMISSION_INCOMPLETE_FINAL_MEMORY,
                "missing final_memory.output_bytes_match_source",
            ));
        }
        if !preservation_outside_write_footprint.is_established() {
            return Err(AdmissionPolicyError::new(
                E_ADMISSION_INCOMPLETE_FINAL_MEMORY,
                "missing final_memory.preservation_outside_write_footprint",
            ));
        }
        if !private_frame_extent.is_established() {
            return Err(AdmissionPolicyError::new(
                E_ADMISSION_INCOMPLETE_FINAL_MEMORY,
                "missing final_memory.private_frame_extent",
            ));
        }
        if !stack_safety.is_established() {
            return Err(AdmissionPolicyError::new(
                E_ADMISSION_INCOMPLETE_FINAL_MEMORY,
                "missing final_memory.stack_safety",
            ));
        }
        if !return_slot_integrity.is_established() {
            return Err(AdmissionPolicyError::new(
                E_ADMISSION_INCOMPLETE_FINAL_MEMORY,
                "missing final_memory.return_slot_integrity",
            ));
        }
        if !region_frame_disjointness.is_established() {
            return Err(AdmissionPolicyError::new(
                E_ADMISSION_INCOMPLETE_FINAL_MEMORY,
                "missing final_memory.region_frame_disjointness",
            ));
        }
        if !stack_bound.is_established() {
            return Err(AdmissionPolicyError::new(
                E_ADMISSION_INCOMPLETE_FINAL_MEMORY,
                "missing final_memory.stack_bound",
            ));
        }
        Ok(())
    }

    fn hash_into(&self, h: &mut blake3::Hasher) {
        let Self {
            output_bytes_match_source,
            preservation_outside_write_footprint,
            private_frame_extent,
            stack_safety,
            return_slot_integrity,
            region_frame_disjointness,
            stack_bound,
        } = self;
        hash_prop_theorem(h, b"output_bytes_match_source", output_bytes_match_source);
        hash_prop_theorem(
            h,
            b"preservation_outside_write_footprint",
            preservation_outside_write_footprint,
        );
        hash_prop_theorem(h, b"private_frame_extent", private_frame_extent);
        hash_prop_theorem(h, b"stack_safety", stack_safety);
        hash_prop_theorem(h, b"return_slot_integrity", return_slot_integrity);
        hash_prop_theorem(h, b"region_frame_disjointness", region_frame_disjointness);
        h.update(b"stack_bound");
        match stack_bound {
            PropertyStatus::NotEstablished => {
                h.update(&[0u8]);
            }
            PropertyStatus::Established(b) => {
                h.update(&[1u8]);
                h.update(&b.digest_blake3());
            }
        }
    }
}

/// Behavioral specification agreement evidence bound to an independently pinned `spec_id`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpecAgreementEvidence {
    pub spec_id: [u8; 32],
    pub behavioral_spec_ref: TheoremRef,
}

/// Closed enum of constant-time / leakage policies for [`ReleaseProfile::SecretHandlingExecution`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum LeakagePolicyKind {
    ConstantTimeControlAndAddress,
    ConstantTimeFullMicroarchFence,
}

impl LeakagePolicyKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::ConstantTimeControlAndAddress => "ct_control_and_address",
            Self::ConstantTimeFullMicroarchFence => "ct_full_microarch_fence",
        }
    }
}

/// Evidence establishing a constant-time / non-leakage policy.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LeakagePolicyEvidence {
    pub policy: LeakagePolicyKind,
    pub theorem_ref: TheoremRef,
}

/// Initial stack memory assumption carried by an adapter or proof.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StackInitialStateAssumption {
    /// Sound: theorem quantifies universally over arbitrary initial stack memory `stackMem0`.
    ArbitraryStackMem0,
    /// Unsound: assumes zeroed initial stack memory (`emptyMem`) — ALWAYS rejected fail-closed!
    Zeroed,
}

/// Entry precondition non-vacuity witness carried by an adapter or proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EntryPreconditionWitness {
    /// Sound: independently verified non-vacuity witness proving the entry precondition is inhabited.
    Inhabited(TheoremRef),
    /// Unsound: vacuous or unwitnessed entry precondition — ALWAYS rejected fail-closed!
    UnverifiedOrVacuous,
}

/// Resource observer shape carried by an adapter or proof.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResourceObserverKind {
    /// Sound: concrete computable bound expression (e.g. concrete `peakStackFn` / `A*S+B`).
    ConcreteComputable,
    /// Unsound: unconstrained existential observer (`∃ peakFn` / `∃ N`) — ALWAYS rejected fail-closed!
    ExistentialPeakOrSteps,
}

/// Explicit soundness metadata verified on every evidence object and every adapter repackaging.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdapterSoundnessMeta {
    pub stack_mem_initial: StackInitialStateAssumption,
    pub entry_precondition: EntryPreconditionWitness,
    pub resource_observer: ResourceObserverKind,
}

impl AdapterSoundnessMeta {
    /// Fails closed on any unsafe adapter assumption (zeroed stack, vacuous entry pre,
    /// or unconstrained existential resource observer).
    pub fn validate(&self) -> Result<(), AdmissionPolicyError> {
        let Self {
            stack_mem_initial,
            entry_precondition,
            resource_observer,
        } = self;
        match stack_mem_initial {
            StackInitialStateAssumption::ArbitraryStackMem0 => {}
            StackInitialStateAssumption::Zeroed => {
                return Err(AdmissionPolicyError::new(
                    E_ADAPTER_ZEROED_STACK_ASSUMPTION,
                    "unsafe adapter assumption: initial stack memory must be ArbitraryStackMem0, never Zeroed",
                ));
            }
        }
        match entry_precondition {
            EntryPreconditionWitness::Inhabited(_) => {}
            EntryPreconditionWitness::UnverifiedOrVacuous => {
                return Err(AdmissionPolicyError::new(
                    E_ADAPTER_VACUOUS_ENTRY_PRECONDITION,
                    "unsafe adapter assumption: entry precondition must be witnessed as Inhabited",
                ));
            }
        }
        match resource_observer {
            ResourceObserverKind::ConcreteComputable => {}
            ResourceObserverKind::ExistentialPeakOrSteps => {
                return Err(AdmissionPolicyError::new(
                    E_ADAPTER_UNCONSTRAINED_RESOURCE_OBSERVER,
                    "unsafe adapter assumption: resource observer must be ConcreteComputable, never existential",
                ));
            }
        }
        Ok(())
    }

    fn hash_into(&self, h: &mut blake3::Hasher) {
        let Self {
            stack_mem_initial,
            entry_precondition,
            resource_observer,
        } = self;
        match stack_mem_initial {
            StackInitialStateAssumption::ArbitraryStackMem0 => h.update(&[1u8]),
            StackInitialStateAssumption::Zeroed => h.update(&[0u8]),
        };
        match entry_precondition {
            EntryPreconditionWitness::Inhabited(tr) => {
                h.update(&[1u8]);
                tr.hash_into(h);
            }
            EntryPreconditionWitness::UnverifiedOrVacuous => {
                h.update(&[0u8]);
            }
        }
        match resource_observer {
            ResourceObserverKind::ConcreteComputable => h.update(&[1u8]),
            ResourceObserverKind::ExistentialPeakOrSteps => h.update(&[0u8]),
        };
    }
}

/// Separate typed properties established for a verified artifact (NEVER a flattened boolean bag).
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
        match spec_agreement {
            PropertyStatus::NotEstablished => {
                h.update(&[0u8]);
            }
            PropertyStatus::Established(SpecAgreementEvidence {
                spec_id,
                behavioral_spec_ref,
            }) => {
                h.update(&[1u8]);
                h.update(spec_id);
                behavioral_spec_ref.hash_into(h);
            }
        }
        hash_prop_theorem(h, b"termination", termination);
        h.update(b"execution_bound");
        match execution_bound {
            ResourceEvidence::NotEstablished => {
                h.update(&[0u8]);
            }
            ResourceEvidence::Proven(b) => {
                h.update(&[1u8]);
                h.update(&b.digest_blake3());
            }
        }
        hash_prop_theorem(h, b"access_safety", access_safety);
        hash_prop_theorem(h, b"abi_restoration", abi_restoration);
        h.update(b"leakage");
        match leakage {
            None => {
                h.update(&[0u8]);
            }
            Some(LeakagePolicyEvidence {
                policy,
                theorem_ref,
            }) => {
                h.update(&[1u8]);
                let p = policy.as_str();
                h.update(&(p.len() as u64).to_le_bytes());
                h.update(p.as_bytes());
                theorem_ref.hash_into(h);
            }
        }
    }
}

/// Closed choice for monotone property projection inside [`repackage_evidence`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProjectionChoice {
    Keep,
    Drop,
}

/// Monotone projection mask specifying which properties [`repackage_evidence`] preserves or drops.
///
/// By construction, [`PropertyProjection`] can ONLY drop properties — it has no way to fabricate
/// or widen any guarantee absent from the source evidence.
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
    /// Identity projection keeping all source properties unchanged.
    pub const fn keep_all() -> Self {
        Self {
            return_value: ProjectionChoice::Keep,
            final_memory_output_bytes: ProjectionChoice::Keep,
            final_memory_preservation: ProjectionChoice::Keep,
            final_memory_private_frame: ProjectionChoice::Keep,
            final_memory_stack_safety: ProjectionChoice::Keep,
            final_memory_return_slot: ProjectionChoice::Keep,
            final_memory_region_disjointness: ProjectionChoice::Keep,
            final_memory_stack_bound: ProjectionChoice::Keep,
            spec_agreement: ProjectionChoice::Keep,
            termination: ProjectionChoice::Keep,
            execution_bound: ProjectionChoice::Keep,
            access_safety: ProjectionChoice::Keep,
            abi_restoration: ProjectionChoice::Keep,
            leakage: ProjectionChoice::Keep,
        }
    }
}

/// Closed enum of source models that require a verified semantic bridge to reach admission.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BridgedSourceModel {
    NobleRegionMachine,
}

impl BridgedSourceModel {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::NobleRegionMachine => "noble_region_machine",
        }
    }
}

/// Closed enum of execution models eligible for consumer admission.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum AdmittedTargetModel {
    X86_64StoreWorld,
    X86_64RegAllocLinked,
    X86_64NativeAdmitted,
}

impl AdmittedTargetModel {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::X86_64StoreWorld => "x86_64_store_world",
            Self::X86_64RegAllocLinked => "x86_64_regalloc_linked",
            Self::X86_64NativeAdmitted => "x86_64_native_admitted",
        }
    }
}

/// Closed enum of formal execution models in Noble.
///
/// [`ExecutionModel::NobleRegionMachine`] is strictly model-only and CANNOT be admitted
/// directly; it must be bridged via [`ExecutionModel::BridgedToAdmitted`] with a checked
/// semantic bridge theorem.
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
        match self {
            Self::NobleRegionMachine => true,
            Self::X86_64StoreWorld
            | Self::X86_64RegAllocLinked
            | Self::X86_64NativeAdmitted
            | Self::BridgedToAdmitted {
                source_model: _,
                target_model: _,
                bridge_theorem: _,
            } => false,
        }
    }

    pub const fn effective_admitted_model(&self) -> Option<AdmittedTargetModel> {
        match self {
            Self::NobleRegionMachine => None,
            Self::X86_64StoreWorld => Some(AdmittedTargetModel::X86_64StoreWorld),
            Self::X86_64RegAllocLinked => Some(AdmittedTargetModel::X86_64RegAllocLinked),
            Self::X86_64NativeAdmitted => Some(AdmittedTargetModel::X86_64NativeAdmitted),
            Self::BridgedToAdmitted {
                source_model: _,
                target_model,
                bridge_theorem: _,
            } => Some(*target_model),
        }
    }

    pub fn matches_bound_model(&self, bound_model: &ExecutionModel) -> bool {
        if self == bound_model {
            return true;
        }
        match (self, bound_model) {
            (
                Self::BridgedToAdmitted {
                    source_model: BridgedSourceModel::NobleRegionMachine,
                    target_model,
                    bridge_theorem: _,
                },
                Self::NobleRegionMachine,
            ) => {
                let _ = target_model;
                false
            }
            (
                Self::BridgedToAdmitted {
                    source_model: _,
                    target_model,
                    bridge_theorem: _,
                },
                other,
            ) => other.effective_admitted_model() == Some(*target_model),
            _ => false,
        }
    }

    pub fn digest_blake3(&self) -> [u8; 32] {
        let mut h = blake3::Hasher::new();
        h.update(EXECUTION_MODEL_DIGEST_DOMAIN.as_bytes());
        h.update(&[0u8]);
        match self {
            Self::NobleRegionMachine => {
                h.update(&[0u8]);
            }
            Self::X86_64StoreWorld => {
                h.update(&[1u8]);
            }
            Self::X86_64RegAllocLinked => {
                h.update(&[2u8]);
            }
            Self::X86_64NativeAdmitted => {
                h.update(&[3u8]);
            }
            Self::BridgedToAdmitted {
                source_model,
                target_model,
                bridge_theorem,
            } => {
                h.update(&[4u8]);
                h.update(source_model.as_str().as_bytes());
                h.update(&[0u8]);
                h.update(target_model.as_str().as_bytes());
                h.update(&[0u8]);
                bridge_theorem.hash_into(&mut h);
            }
        }
        *h.finalize().as_bytes()
    }
}

/// Proof scope of an evidence record.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ProofScope {
    UnboundedSymbolic,
    BoundedDomain { max_input_measure: u64 },
}

impl ProofScope {
    fn hash_into(self, h: &mut blake3::Hasher) {
        match self {
            Self::UnboundedSymbolic => {
                h.update(&[0u8]);
            }
            Self::BoundedDomain { max_input_measure } => {
                h.update(&[1u8]);
                h.update(&max_input_measure.to_le_bytes());
            }
        }
    }
}

/// Closed enum tracking whether the theorem statement was built strictly by the consumer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ConsumerAuthorityToken {
    ConsumerOwned,
    UntrustedExternal,
}

/// Content-addressed identities bound to an evidence record.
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
        let Self {
            kernel_name,
            artifact_blake3: _,
            source_ssa_blake3: _,
            spec_id: _,
            checker_digest: _,
            statement_authority: _,
        } = self;
        if kernel_name.is_empty() {
            return Err(AdmissionPolicyError::new(
                E_EVIDENCE_INVALID_IDENTIFIER,
                "EvidenceIdentities.kernel_name must be non-empty",
            ));
        }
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
        h.update(&(kernel_name.len() as u64).to_le_bytes());
        h.update(kernel_name.as_bytes());
        h.update(artifact_blake3);
        h.update(source_ssa_blake3);
        match spec_id {
            None => {
                h.update(&[0u8]);
            }
            Some(id) => {
                h.update(&[1u8]);
                h.update(id);
            }
        }
        h.update(checker_digest);
        match statement_authority {
            ConsumerAuthorityToken::ConsumerOwned => h.update(&[1u8]),
            ConsumerAuthorityToken::UntrustedExternal => h.update(&[0u8]),
        };
    }
}

/// Verified or partial research evidence (ZERO `Deserialize`, ZERO `Default`).
///
/// May carry model-only (`NobleRegionMachine`) or bound-free (`NotEstablished`) results,
/// and therefore CANNOT be passed directly to slot installation or callable-callee admission.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResearchEvidence {
    identities: EvidenceIdentities,
    execution_model: ExecutionModel,
    proof_scope: ProofScope,
    adapter_meta: AdapterSoundnessMeta,
    properties: EstablishedProperties,
}

impl ResearchEvidence {
    /// Constructs [`ResearchEvidence`] after rejecting unsafe adapter assumptions, invalid
    /// stack-bound units, and cross-model bound mismatches.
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
        if let ResourceEvidence::Proven(ref bound) = properties.execution_bound {
            if !execution_model.matches_bound_model(bound.execution_model()) {
                return Err(AdmissionPolicyError::new(
                    E_EVIDENCE_BOUND_MODEL_MISMATCH,
                    format!(
                        "ProvenBound execution model `{}` disagrees with evidence execution model `{}`",
                        bound.execution_model().label(),
                        execution_model.label()
                    ),
                ));
            }
        }
        Ok(Self {
            identities,
            execution_model,
            proof_scope,
            adapter_meta,
            properties,
        })
    }

    pub fn identities(&self) -> &EvidenceIdentities {
        &self.identities
    }

    pub fn execution_model(&self) -> &ExecutionModel {
        &self.execution_model
    }

    pub const fn proof_scope(&self) -> ProofScope {
        self.proof_scope
    }

    pub fn adapter_meta(&self) -> &AdapterSoundnessMeta {
        &self.adapter_meta
    }

    pub fn properties(&self) -> &EstablishedProperties {
        &self.properties
    }
}

/// Monotone adapter repackaging: narrows or projects [`ResearchEvidence`] properties,
/// NEVER adding a guarantee the source lacks, and rejecting unsafe adapter assumptions fail-closed.
pub fn repackage_evidence(
    source: &ResearchEvidence,
    projection: &PropertyProjection,
    adapter_meta: &AdapterSoundnessMeta,
) -> Result<ResearchEvidence, AdmissionPolicyError> {
    adapter_meta.validate()?;
    source.adapter_meta.validate()?;

    let PropertyProjection {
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
    } = *projection;

    let EstablishedProperties {
        return_value: src_ret,
        final_memory:
            CallerVisibleMemoryObligations {
                output_bytes_match_source: src_out,
                preservation_outside_write_footprint: src_pres,
                private_frame_extent: src_frame,
                stack_safety: src_stack_safe,
                return_slot_integrity: src_ret_slot,
                region_frame_disjointness: src_disj,
                stack_bound: src_stack_bound,
            },
        spec_agreement: src_spec,
        termination: src_term,
        execution_bound: src_bound,
        access_safety: src_acc,
        abi_restoration: src_abi,
        leakage: src_leak,
    } = &source.properties;

    let projected = EstablishedProperties {
        return_value: project_status(src_ret, return_value),
        final_memory: CallerVisibleMemoryObligations {
            output_bytes_match_source: project_status(src_out, final_memory_output_bytes),
            preservation_outside_write_footprint: project_status(
                src_pres,
                final_memory_preservation,
            ),
            private_frame_extent: project_status(src_frame, final_memory_private_frame),
            stack_safety: project_status(src_stack_safe, final_memory_stack_safety),
            return_slot_integrity: project_status(src_ret_slot, final_memory_return_slot),
            region_frame_disjointness: project_status(src_disj, final_memory_region_disjointness),
            stack_bound: project_status(src_stack_bound, final_memory_stack_bound),
        },
        spec_agreement: project_status(src_spec, spec_agreement),
        termination: project_status(src_term, termination),
        execution_bound: match execution_bound {
            ProjectionChoice::Keep => src_bound.clone(),
            ProjectionChoice::Drop => ResourceEvidence::NotEstablished,
        },
        access_safety: project_status(src_acc, access_safety),
        abi_restoration: project_status(src_abi, abi_restoration),
        leakage: match leakage {
            ProjectionChoice::Keep => src_leak.clone(),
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

/// Enforces the adapter monotonicity law field-by-field (exhaustive destructuring, ZERO `..`):
/// `target` may NEVER contain any established guarantee that `source` does not identically contain.
pub fn verify_repackage_monotone(
    source: &EstablishedProperties,
    target: &EstablishedProperties,
) -> Result<(), AdmissionPolicyError> {
    let EstablishedProperties {
        return_value: s_ret,
        final_memory:
            CallerVisibleMemoryObligations {
                output_bytes_match_source: s_out,
                preservation_outside_write_footprint: s_pres,
                private_frame_extent: s_frame,
                stack_safety: s_stack_safe,
                return_slot_integrity: s_ret_slot,
                region_frame_disjointness: s_disj,
                stack_bound: s_stack_bound,
            },
        spec_agreement: s_spec,
        termination: s_term,
        execution_bound: s_bound,
        access_safety: s_acc,
        abi_restoration: s_abi,
        leakage: s_leak,
    } = source;

    let EstablishedProperties {
        return_value: t_ret,
        final_memory:
            CallerVisibleMemoryObligations {
                output_bytes_match_source: t_out,
                preservation_outside_write_footprint: t_pres,
                private_frame_extent: t_frame,
                stack_safety: t_stack_safe,
                return_slot_integrity: t_ret_slot,
                region_frame_disjointness: t_disj,
                stack_bound: t_stack_bound,
            },
        spec_agreement: t_spec,
        termination: t_term,
        execution_bound: t_bound,
        access_safety: t_acc,
        abi_restoration: t_abi,
        leakage: t_leak,
    } = target;

    check_status_monotone("return_value", s_ret, t_ret)?;
    check_status_monotone("final_memory.output_bytes_match_source", s_out, t_out)?;
    check_status_monotone(
        "final_memory.preservation_outside_write_footprint",
        s_pres,
        t_pres,
    )?;
    check_status_monotone("final_memory.private_frame_extent", s_frame, t_frame)?;
    check_status_monotone("final_memory.stack_safety", s_stack_safe, t_stack_safe)?;
    check_status_monotone("final_memory.return_slot_integrity", s_ret_slot, t_ret_slot)?;
    check_status_monotone("final_memory.region_frame_disjointness", s_disj, t_disj)?;
    check_status_monotone("final_memory.stack_bound", s_stack_bound, t_stack_bound)?;
    check_status_monotone("spec_agreement", s_spec, t_spec)?;
    check_status_monotone("termination", s_term, t_term)?;
    match (s_bound, t_bound) {
        (_, ResourceEvidence::NotEstablished) => {}
        (ResourceEvidence::Proven(sb), ResourceEvidence::Proven(tb)) if sb == tb => {}
        _ => {
            return Err(AdmissionPolicyError::new(
                E_ADAPTER_WIDENED_GUARANTEE,
                "adapter attempted to widen or alter `execution_bound`",
            ));
        }
    }
    check_status_monotone("access_safety", s_acc, t_acc)?;
    check_status_monotone("abi_restoration", s_abi, t_abi)?;
    match (s_leak, t_leak) {
        (_, None) => {}
        (Some(sl), Some(tl)) if sl == tl => {}
        _ => {
            return Err(AdmissionPolicyError::new(
                E_ADAPTER_WIDENED_GUARANTEE,
                "adapter attempted to widen or alter `leakage`",
            ));
        }
    }
    Ok(())
}

fn project_status<T: Clone>(
    src: &PropertyStatus<T>,
    choice: ProjectionChoice,
) -> PropertyStatus<T> {
    match choice {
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
        _ => Err(AdmissionPolicyError::new(
            E_ADAPTER_WIDENED_GUARANTEE,
            format!("adapter attempted to widen or alter `{field}`"),
        )),
    }
}

/// Closed enum of release admission profiles enforced by [`ConsumerAdmissionPolicy::authorize`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ReleaseProfile {
    CompilationVerified,
    SpecVerified,
    CallableCallee,
    SecretHandlingExecution,
}

impl ReleaseProfile {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::CompilationVerified => "compilation_verified",
            Self::SpecVerified => "spec_verified",
            Self::CallableCallee => "callable_callee",
            Self::SecretHandlingExecution => "secret_handling_execution",
        }
    }

    pub fn parse_strict(raw: &str) -> Result<Self, AdmissionPolicyError> {
        match raw {
            "compilation_verified" => Ok(Self::CompilationVerified),
            "spec_verified" => Ok(Self::SpecVerified),
            "callable_callee" => Ok(Self::CallableCallee),
            "secret_handling_execution" => Ok(Self::SecretHandlingExecution),
            other => Err(AdmissionPolicyError::new(
                E_EVIDENCE_INVALID_IDENTIFIER,
                format!("unknown release profile `{other}`"),
            )),
        }
    }
}

/// Consumer-side policy gating conversion from [`ResearchEvidence`] into [`AdmissionCapability`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConsumerAdmissionPolicy {
    pub admitted_models: BTreeSet<AdmittedTargetModel>,
    pub required_pinned_spec_id: Option<[u8; 32]>,
    pub required_leakage_policy: Option<LeakagePolicyKind>,
    pub required_checker_digest: Option<[u8; 32]>,
}

impl ConsumerAdmissionPolicy {
    /// Strict default consumer policy admitting `X86_64NativeAdmitted`, `X86_64StoreWorld`,
    /// and `X86_64RegAllocLinked` (NEVER model-only `NobleRegionMachine`).
    pub fn strict_default() -> Self {
        let mut admitted_models = BTreeSet::new();
        admitted_models.insert(AdmittedTargetModel::X86_64NativeAdmitted);
        admitted_models.insert(AdmittedTargetModel::X86_64StoreWorld);
        admitted_models.insert(AdmittedTargetModel::X86_64RegAllocLinked);
        Self {
            admitted_models,
            required_pinned_spec_id: None,
            required_leakage_policy: None,
            required_checker_digest: None,
        }
    }

    /// Authorizes [`ResearchEvidence`] for `required_profile`, returning a sealed
    /// [`AdmissionCapability`] ONLY when every requirement holds.
    ///
    /// Hard rules:
    /// - Model-only or unadmitted execution models fail closed with
    ///   [`E_ADMISSION_MODEL_ONLY_NOT_ADMITTED`].
    /// - Missing [`ProvenBound`] fails closed on ALL four profiles with
    ///   [`E_ADMISSION_BOUND_REQUIRED`].
    /// - Missing required properties NEVER weaken the requested profile.
    pub fn authorize(
        &self,
        evidence: &ResearchEvidence,
        required_profile: ReleaseProfile,
    ) -> Result<AdmissionCapability, AdmissionPolicyError> {
        let Self {
            admitted_models,
            required_pinned_spec_id,
            required_leakage_policy,
            required_checker_digest,
        } = self;

        let ResearchEvidence {
            identities,
            execution_model,
            proof_scope,
            adapter_meta,
            properties,
        } = evidence;

        identities.validate()?;
        adapter_meta.validate()?;
        properties.final_memory.validate_units()?;

        if identities.statement_authority != ConsumerAuthorityToken::ConsumerOwned {
            return Err(AdmissionPolicyError::new(
                E_ADMISSION_STATEMENT_NOT_CONSUMER_OWNED,
                "admission requires ConsumerOwned theorem statement authority",
            ));
        }

        if let Some(expected_checker) = required_checker_digest {
            if identities.checker_digest != *expected_checker {
                return Err(AdmissionPolicyError::new(
                    E_ADMISSION_CHECKER_DIGEST_MISMATCH,
                    "evidence checker_digest disagrees with consumer admission policy pin",
                ));
            }
        }

        let Some(target_model) = execution_model.effective_admitted_model() else {
            return Err(AdmissionPolicyError::new(
                E_ADMISSION_MODEL_ONLY_NOT_ADMITTED,
                format!(
                    "model-only execution model `{}` cannot be admitted without a verified bridge",
                    execution_model.label()
                ),
            ));
        };
        if !admitted_models.contains(&target_model) {
            return Err(AdmissionPolicyError::new(
                E_ADMISSION_MODEL_ONLY_NOT_ADMITTED,
                format!(
                    "execution model `{}` is not in consumer policy's admitted_models set",
                    target_model.as_str()
                ),
            ));
        }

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

        let proven_bound = match execution_bound {
            ResourceEvidence::NotEstablished => {
                return Err(AdmissionPolicyError::new(
                    E_ADMISSION_BOUND_REQUIRED,
                    format!(
                        "release profile `{}` requires a ProvenBound; NotEstablished stays ResearchEvidence",
                        required_profile.as_str()
                    ),
                ));
            }
            ResourceEvidence::Proven(b) => {
                if !execution_model.matches_bound_model(b.execution_model()) {
                    return Err(AdmissionPolicyError::new(
                        E_EVIDENCE_BOUND_MODEL_MISMATCH,
                        "ProvenBound execution model disagrees with evidence execution model",
                    ));
                }
                b.as_ref().clone()
            }
        };

        // Base obligations required by CompilationVerified and every stronger profile.
        if !return_value.is_established() {
            return Err(AdmissionPolicyError::new(
                E_ADMISSION_MISSING_RETURN_VALUE,
                "missing return_value refinement property",
            ));
        }
        if !access_safety.is_established() {
            return Err(AdmissionPolicyError::new(
                E_ADMISSION_MISSING_ACCESS_SAFETY,
                "missing access_safety property",
            ));
        }
        if !abi_restoration.is_established() {
            return Err(AdmissionPolicyError::new(
                E_ADMISSION_MISSING_ABI_RESTORATION,
                "missing abi_restoration property",
            ));
        }
        if !termination.is_established() {
            return Err(AdmissionPolicyError::new(
                E_ADMISSION_MISSING_TERMINATION,
                "missing termination property",
            ));
        }

        // SpecVerified and stronger require spec_agreement bound to pinned spec_id.
        if matches!(
            required_profile,
            ReleaseProfile::SpecVerified
                | ReleaseProfile::CallableCallee
                | ReleaseProfile::SecretHandlingExecution
        ) {
            let Some(sa) = spec_agreement.as_established() else {
                return Err(AdmissionPolicyError::new(
                    E_ADMISSION_MISSING_SPEC_AGREEMENT,
                    format!(
                        "release profile `{}` requires spec_agreement",
                        required_profile.as_str()
                    ),
                ));
            };
            if identities.spec_id != Some(sa.spec_id) {
                return Err(AdmissionPolicyError::new(
                    E_ADMISSION_SPEC_ID_MISMATCH,
                    "identities.spec_id does not match spec_agreement.spec_id",
                ));
            }
            if let Some(pinned_spec) = required_pinned_spec_id {
                if sa.spec_id != *pinned_spec {
                    return Err(AdmissionPolicyError::new(
                        E_ADMISSION_SPEC_ID_MISMATCH,
                        "spec_agreement.spec_id disagrees with consumer policy required_pinned_spec_id",
                    ));
                }
            }
        }

        // CallableCallee and SecretHandlingExecution require complete caller-visible final memory.
        if matches!(
            required_profile,
            ReleaseProfile::CallableCallee | ReleaseProfile::SecretHandlingExecution
        ) {
            final_memory.check_complete_for_callable_callee()?;
        }

        // SecretHandlingExecution additionally requires matching leakage policy evidence.
        if matches!(required_profile, ReleaseProfile::SecretHandlingExecution) {
            let Some(le) = leakage else {
                return Err(AdmissionPolicyError::new(
                    E_ADMISSION_MISSING_LEAKAGE_POLICY,
                    "SecretHandlingExecution requires leakage policy evidence",
                ));
            };
            if let Some(req_pol) = required_leakage_policy {
                if le.policy != *req_pol {
                    return Err(AdmissionPolicyError::new(
                        E_ADMISSION_LEAKAGE_POLICY_MISMATCH,
                        format!(
                            "leakage policy `{}` disagrees with required `{}`",
                            le.policy.as_str(),
                            req_pol.as_str()
                        ),
                    ));
                }
            }
        }

        let capability_blake3 = compute_capability_blake3(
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
            capability_blake3,
        })
    }
}

fn compute_capability_blake3(
    profile: ReleaseProfile,
    identities: &EvidenceIdentities,
    execution_model: &ExecutionModel,
    proof_scope: ProofScope,
    adapter_meta: &AdapterSoundnessMeta,
    properties: &EstablishedProperties,
    proven_bound: &ProvenBound,
) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(ADMISSION_CAPABILITY_DIGEST_DOMAIN.as_bytes());
    h.update(&[0u8]);
    let ps = profile.as_str();
    h.update(&(ps.len() as u64).to_le_bytes());
    h.update(ps.as_bytes());
    identities.hash_into(&mut h);
    h.update(&execution_model.digest_blake3());
    proof_scope.hash_into(&mut h);
    adapter_meta.hash_into(&mut h);
    properties.hash_into(&mut h);
    h.update(&proven_bound.digest_blake3());
    *h.finalize().as_bytes()
}

/// Sealed private-constructor admission capability (ZERO `Deserialize`, ZERO `Default`).
///
/// Can ONLY be minted by [`ConsumerAdmissionPolicy::authorize`].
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

impl AdmissionCapability {
    pub const fn profile(&self) -> ReleaseProfile {
        self.profile
    }

    pub fn identities(&self) -> &EvidenceIdentities {
        &self.identities
    }

    pub fn execution_model(&self) -> &ExecutionModel {
        &self.execution_model
    }

    pub const fn proof_scope(&self) -> ProofScope {
        self.proof_scope
    }

    pub fn adapter_meta(&self) -> &AdapterSoundnessMeta {
        &self.adapter_meta
    }

    pub fn properties(&self) -> &EstablishedProperties {
        &self.properties
    }

    pub fn proven_bound(&self) -> &ProvenBound {
        &self.proven_bound
    }

    pub const fn capability_blake3(&self) -> [u8; 32] {
        self.capability_blake3
    }
}

/// Store slot installation record derived strictly from `&AdmissionCapability` (ZERO `Deserialize`).
///
/// Preserves EVERY bound field of the originating capability with ZERO `..` wildcards.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdmissionSlotBinding {
    profile: ReleaseProfile,
    identities: EvidenceIdentities,
    execution_model: ExecutionModel,
    proof_scope: ProofScope,
    adapter_meta: AdapterSoundnessMeta,
    properties: EstablishedProperties,
    proven_bound: ProvenBound,
    capability_blake3: [u8; 32],
    slot_binding_blake3: [u8; 32],
}

impl AdmissionSlotBinding {
    /// Constructs a slot installation binding from an authorized [`AdmissionCapability`] ONLY.
    pub fn from_capability(cap: &AdmissionCapability) -> Result<Self, AdmissionPolicyError> {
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

        let mut h = blake3::Hasher::new();
        h.update(ADMISSION_SLOT_BINDING_DIGEST_DOMAIN.as_bytes());
        h.update(&[0u8]);
        h.update(capability_blake3);
        let ps = profile.as_str();
        h.update(&(ps.len() as u64).to_le_bytes());
        h.update(ps.as_bytes());
        identities.hash_into(&mut h);
        h.update(&execution_model.digest_blake3());
        proof_scope.hash_into(&mut h);
        adapter_meta.hash_into(&mut h);
        properties.hash_into(&mut h);
        h.update(&proven_bound.digest_blake3());
        let slot_binding_blake3 = *h.finalize().as_bytes();

        Ok(Self {
            profile: *profile,
            identities: identities.clone(),
            execution_model: execution_model.clone(),
            proof_scope: *proof_scope,
            adapter_meta: adapter_meta.clone(),
            properties: properties.clone(),
            proven_bound: proven_bound.clone(),
            capability_blake3: *capability_blake3,
            slot_binding_blake3,
        })
    }

    pub const fn profile(&self) -> ReleaseProfile {
        self.profile
    }

    pub fn identities(&self) -> &EvidenceIdentities {
        &self.identities
    }

    pub fn execution_model(&self) -> &ExecutionModel {
        &self.execution_model
    }

    pub const fn proof_scope(&self) -> ProofScope {
        self.proof_scope
    }

    pub fn adapter_meta(&self) -> &AdapterSoundnessMeta {
        &self.adapter_meta
    }

    pub fn properties(&self) -> &EstablishedProperties {
        &self.properties
    }

    pub fn proven_bound(&self) -> &ProvenBound {
        &self.proven_bound
    }

    pub const fn capability_blake3(&self) -> [u8; 32] {
        self.capability_blake3
    }

    pub const fn slot_binding_blake3(&self) -> [u8; 32] {
        self.slot_binding_blake3
    }
}

/// Callable-callee witness derived strictly from `&AdmissionCapability` (ZERO `Deserialize`).
///
/// Requires `CallableCallee` or `SecretHandlingExecution` profile and complete
/// [`CallerVisibleMemoryObligations`], preserving EVERY bound field with ZERO `..` wildcards.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CallableCalleeWitness {
    profile: ReleaseProfile,
    identities: EvidenceIdentities,
    execution_model: ExecutionModel,
    proof_scope: ProofScope,
    adapter_meta: AdapterSoundnessMeta,
    properties: EstablishedProperties,
    proven_bound: ProvenBound,
    capability_blake3: [u8; 32],
    callee_witness_blake3: [u8; 32],
}

impl CallableCalleeWitness {
    /// Constructs a [`CallableCalleeWitness`] strictly from an authorized [`AdmissionCapability`].
    pub fn from_capability(cap: &AdmissionCapability) -> Result<Self, AdmissionPolicyError> {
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

        if !matches!(
            profile,
            ReleaseProfile::CallableCallee | ReleaseProfile::SecretHandlingExecution
        ) {
            return Err(AdmissionPolicyError::new(
                E_ADMISSION_PROFILE_TOO_WEAK_FOR_CALLEE,
                format!(
                    "CallableCalleeWitness requires CallableCallee or SecretHandlingExecution, got `{}`",
                    profile.as_str()
                ),
            ));
        }
        properties
            .final_memory
            .check_complete_for_callable_callee()?;

        let mut h = blake3::Hasher::new();
        h.update(CALLABLE_CALLEE_WITNESS_DIGEST_DOMAIN.as_bytes());
        h.update(&[0u8]);
        h.update(capability_blake3);
        let ps = profile.as_str();
        h.update(&(ps.len() as u64).to_le_bytes());
        h.update(ps.as_bytes());
        identities.hash_into(&mut h);
        h.update(&execution_model.digest_blake3());
        proof_scope.hash_into(&mut h);
        adapter_meta.hash_into(&mut h);
        properties.hash_into(&mut h);
        h.update(&proven_bound.digest_blake3());
        let callee_witness_blake3 = *h.finalize().as_bytes();

        Ok(Self {
            profile: *profile,
            identities: identities.clone(),
            execution_model: execution_model.clone(),
            proof_scope: *proof_scope,
            adapter_meta: adapter_meta.clone(),
            properties: properties.clone(),
            proven_bound: proven_bound.clone(),
            capability_blake3: *capability_blake3,
            callee_witness_blake3,
        })
    }

    pub const fn profile(&self) -> ReleaseProfile {
        self.profile
    }

    pub fn identities(&self) -> &EvidenceIdentities {
        &self.identities
    }

    pub fn execution_model(&self) -> &ExecutionModel {
        &self.execution_model
    }

    pub const fn proof_scope(&self) -> ProofScope {
        self.proof_scope
    }

    pub fn adapter_meta(&self) -> &AdapterSoundnessMeta {
        &self.adapter_meta
    }

    pub fn properties(&self) -> &EstablishedProperties {
        &self.properties
    }

    pub fn proven_bound(&self) -> &ProvenBound {
        &self.proven_bound
    }

    pub const fn capability_blake3(&self) -> [u8; 32] {
        self.capability_blake3
    }

    pub const fn callee_witness_blake3(&self) -> [u8; 32] {
        self.callee_witness_blake3
    }
}

fn hash_prop_theorem(h: &mut blake3::Hasher, label: &[u8], status: &PropertyStatus<TheoremRef>) {
    h.update(label);
    match status {
        PropertyStatus::NotEstablished => {
            h.update(&[0u8]);
        }
        PropertyStatus::Established(tr) => {
            h.update(&[1u8]);
            tr.hash_into(h);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::resource_bound::{AccountingRule, BoundExpr, InputDomain, InputParamRange};
    use alloc::{collections::BTreeMap, string::ToString};

    fn thm(name: &str) -> TheoremRef {
        TheoremRef::new("NobleTest", name, [0x11u8; 32]).expect("valid thm")
    }

    fn sound_meta() -> AdapterSoundnessMeta {
        AdapterSoundnessMeta {
            stack_mem_initial: StackInitialStateAssumption::ArbitraryStackMem0,
            entry_precondition: EntryPreconditionWitness::Inhabited(thm("entry_inhabited")),
            resource_observer: ResourceObserverKind::ConcreteComputable,
        }
    }

    fn sample_bound(model: ExecutionModel) -> ProvenBound {
        let mut params = BTreeMap::new();
        params.insert(
            "n".to_string(),
            InputParamRange {
                min: 0,
                max: Some(1024),
            },
        );
        let dom = InputDomain::new("len_n", params).expect("domain");
        ProvenBound::new(
            ResourceUnit::InclusiveNativeInstructions,
            dom,
            BoundExpr::Linear {
                coeff: 12,
                var: "n".to_string(),
                offset: 64,
            },
            model,
            AccountingRule::InclusiveNativeInsnCount,
            "NobleTest.insn_bound",
        )
        .expect("bound")
    }

    fn sample_stack_bound(model: ExecutionModel) -> ProvenBound {
        let dom = InputDomain::new("const_stack", BTreeMap::new()).expect("domain");
        ProvenBound::new(
            ResourceUnit::StackBytes,
            dom,
            BoundExpr::Const(176),
            model,
            AccountingRule::StaticPeakStackBytes,
            "NobleTest.stack_bound",
        )
        .expect("stack bound")
    }

    fn full_props(model: ExecutionModel, spec_id: [u8; 32]) -> EstablishedProperties {
        EstablishedProperties {
            return_value: PropertyStatus::Established(thm("ret_ok")),
            final_memory: CallerVisibleMemoryObligations {
                output_bytes_match_source: PropertyStatus::Established(thm("out_match")),
                preservation_outside_write_footprint: PropertyStatus::Established(thm("preserve")),
                private_frame_extent: PropertyStatus::Established(thm("frame_ext")),
                stack_safety: PropertyStatus::Established(thm("stack_safe")),
                return_slot_integrity: PropertyStatus::Established(thm("ret_slot")),
                region_frame_disjointness: PropertyStatus::Established(thm("disjoint")),
                stack_bound: PropertyStatus::Established(sample_stack_bound(model.clone())),
            },
            spec_agreement: PropertyStatus::Established(SpecAgreementEvidence {
                spec_id,
                behavioral_spec_ref: thm("spec_eq"),
            }),
            termination: PropertyStatus::Established(thm("term")),
            execution_bound: ResourceEvidence::proven(sample_bound(model)),
            access_safety: PropertyStatus::Established(thm("access")),
            abi_restoration: PropertyStatus::Established(thm("abi")),
            leakage: Some(LeakagePolicyEvidence {
                policy: LeakagePolicyKind::ConstantTimeControlAndAddress,
                theorem_ref: thm("ct_ok"),
            }),
        }
    }

    #[test]
    fn model_only_rejected_while_admitted_and_bridged_pass() {
        let spec_id = [0x22u8; 32];
        let ids = EvidenceIdentities {
            kernel_name: "noble_levenshtein".to_string(),
            artifact_blake3: [0x33u8; 32],
            source_ssa_blake3: [0x44u8; 32],
            spec_id: Some(spec_id),
            checker_digest: [0x55u8; 32],
            statement_authority: ConsumerAuthorityToken::ConsumerOwned,
        };
        let policy = ConsumerAdmissionPolicy::strict_default();

        let model_only = ResearchEvidence::new(
            ids.clone(),
            ExecutionModel::NobleRegionMachine,
            ProofScope::UnboundedSymbolic,
            sound_meta(),
            full_props(ExecutionModel::NobleRegionMachine, spec_id),
        )
        .expect("research evidence valid");
        let err = policy
            .authorize(&model_only, ReleaseProfile::CompilationVerified)
            .expect_err("model-only must fail admission");
        assert_eq!(err.code, E_ADMISSION_MODEL_ONLY_NOT_ADMITTED);

        let bridged_model = ExecutionModel::BridgedToAdmitted {
            source_model: BridgedSourceModel::NobleRegionMachine,
            target_model: AdmittedTargetModel::X86_64NativeAdmitted,
            bridge_theorem: thm("region_to_native_bridge"),
        };
        let bridged = ResearchEvidence::new(
            ids,
            bridged_model.clone(),
            ProofScope::UnboundedSymbolic,
            sound_meta(),
            full_props(bridged_model, spec_id),
        )
        .expect("bridged research evidence valid");
        let cap = policy
            .authorize(&bridged, ReleaseProfile::CallableCallee)
            .expect("bridged model admitted");
        let slot = AdmissionSlotBinding::from_capability(&cap).expect("slot binding");
        let callee = CallableCalleeWitness::from_capability(&cap).expect("callee witness");
        assert_eq!(slot.capability_blake3(), cap.capability_blake3());
        assert_eq!(callee.capability_blake3(), cap.capability_blake3());
    }

    #[test]
    fn unsafe_adapters_and_widening_rejected_fail_closed() {
        let spec_id = [0x22u8; 32];
        let ids = EvidenceIdentities {
            kernel_name: "k".to_string(),
            artifact_blake3: [0x33u8; 32],
            source_ssa_blake3: [0x44u8; 32],
            spec_id: Some(spec_id),
            checker_digest: [0x55u8; 32],
            statement_authority: ConsumerAuthorityToken::ConsumerOwned,
        };

        let mut bad_zero = sound_meta();
        bad_zero.stack_mem_initial = StackInitialStateAssumption::Zeroed;
        let err = ResearchEvidence::new(
            ids.clone(),
            ExecutionModel::X86_64NativeAdmitted,
            ProofScope::UnboundedSymbolic,
            bad_zero,
            full_props(ExecutionModel::X86_64NativeAdmitted, spec_id),
        )
        .expect_err("must reject zeroed stack");
        assert_eq!(err.code, E_ADAPTER_ZEROED_STACK_ASSUMPTION);

        let mut bad_vac = sound_meta();
        bad_vac.entry_precondition = EntryPreconditionWitness::UnverifiedOrVacuous;
        let err = ResearchEvidence::new(
            ids.clone(),
            ExecutionModel::X86_64NativeAdmitted,
            ProofScope::UnboundedSymbolic,
            bad_vac,
            full_props(ExecutionModel::X86_64NativeAdmitted, spec_id),
        )
        .expect_err("must reject vacuous entry pre");
        assert_eq!(err.code, E_ADAPTER_VACUOUS_ENTRY_PRECONDITION);

        let mut bad_obs = sound_meta();
        bad_obs.resource_observer = ResourceObserverKind::ExistentialPeakOrSteps;
        let err = ResearchEvidence::new(
            ids.clone(),
            ExecutionModel::X86_64NativeAdmitted,
            ProofScope::UnboundedSymbolic,
            bad_obs,
            full_props(ExecutionModel::X86_64NativeAdmitted, spec_id),
        )
        .expect_err("must reject existential observer");
        assert_eq!(err.code, E_ADAPTER_UNCONSTRAINED_RESOURCE_OBSERVER);

        let full = full_props(ExecutionModel::X86_64NativeAdmitted, spec_id);
        let ev = ResearchEvidence::new(
            ids,
            ExecutionModel::X86_64NativeAdmitted,
            ProofScope::UnboundedSymbolic,
            sound_meta(),
            full.clone(),
        )
        .expect("valid evidence");
        let mut proj = PropertyProjection::keep_all();
        proj.leakage = ProjectionChoice::Drop;
        let narrowed = repackage_evidence(&ev, &proj, &sound_meta()).expect("narrowing ok");
        assert!(narrowed.properties().leakage.is_none());

        let widen_err = verify_repackage_monotone(narrowed.properties(), &full)
            .expect_err("widening must fail");
        assert_eq!(widen_err.code, E_ADAPTER_WIDENED_GUARANTEE);
    }
}
