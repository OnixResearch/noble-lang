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

use noble_pcc_elf_core::admission_core::{
    admit_policy_decision, AdmissionCoreError, AdmissionPolicyInput, CoreExecutionModelKind,
    CoreProofScope, CoreReleaseProfile, PROP_ABI_RESTORATION, PROP_ACCESS_SAFETY,
    PROP_FINAL_MEMORY, PROP_LEAKAGE, PROP_RESOURCE_ACCOUNTING, PROP_RETURN_VALUE,
    PROP_SPEC_AGREEMENT, PROP_TERMINATION,
};

use crate::resource_bound::{BoundExpr, ProvenBound, ResourceEvidence, ResourceUnit};

/// Domain tag for canonical BLAKE3 digest of [`ExecutionModel`].
pub const EXECUTION_MODEL_DIGEST_DOMAIN: &str = "noble-execution-model-digest/v1";
/// Domain tag for canonical BLAKE3 digest of [`AdmissionCapability`].
pub const ADMISSION_CAPABILITY_DIGEST_DOMAIN: &str = "noble-admission-capability-digest/v1";
/// Domain tag for canonical BLAKE3 digest of [`AdmissionSlotBinding`].
pub const ADMISSION_SLOT_BINDING_DIGEST_DOMAIN: &str = "noble-admission-slot-binding-digest/v1";
/// Domain tag for canonical BLAKE3 digest of [`CallableCalleeWitness`].
pub const CALLABLE_CALLEE_WITNESS_DIGEST_DOMAIN: &str = "noble-callable-callee-witness-digest/v1";
/// Domain tag for canonical BLAKE3 digest of [`KernelProofAuthority`].
pub const KERNEL_PROOF_AUTHORITY_DIGEST_DOMAIN: &str = "noble-kernel-proof-authority-digest/v1";
/// Domain tag for canonical BLAKE3 digest of [`KernelAuthorityBinding`].
pub const KERNEL_AUTHORITY_BINDING_DIGEST_DOMAIN: &str = "noble-kernel-authority-binding-digest/v1";
/// Domain tag for replay-minted [`VerifiedTheoremRef`] derived from [`crate::ports::CheckedExportReceipt`].
pub const VERIFIED_THEOREM_REF_EXPORT_DOMAIN: &str = "noble-verified-theorem-ref-export/v1";
/// Domain tag for replay-minted [`VerifiedTheoremRef`] derived from [`crate::lean_kernel_nostd::BinaryDeltaKernelReport`].
pub const VERIFIED_THEOREM_REF_DELTA_DOMAIN: &str = "noble-verified-theorem-ref-delta/v1";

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
/// Denial code: invalid `TheoremRef` (zero digest, empty/whitespace, control, or non-ASCII name).
pub const E_THEOREM_REF_INVALID: &str = "E_THEOREM_REF_INVALID";
/// Denial code: `VerifiedTheoremRef` replay witness is missing required kernel replay evidence or
/// disagrees with the evidence's consumer-owned statement digest.
pub const E_THEOREM_REF_UNVERIFIED_REPLAY: &str = "E_THEOREM_REF_UNVERIFIED_REPLAY";
/// Denial code: `BridgedToAdmitted` bridge theorem is not registered in consumer `trusted_bridges`.
pub const E_ADMISSION_UNTRUSTED_BRIDGE: &str = "E_ADMISSION_UNTRUSTED_BRIDGE";
/// Denial code: registered bridge rule does not transfer every property required by the profile.
pub const E_ADMISSION_BRIDGE_PROPERTY_NOT_TRANSFERRED: &str =
    "E_ADMISSION_BRIDGE_PROPERTY_NOT_TRANSFERRED";
/// Denial code: `ProofScope::BoundedDomain` is rejected without explicit matching consumer opt-in.
pub const E_ADMISSION_BOUNDED_DOMAIN_REJECTED: &str = "E_ADMISSION_BOUNDED_DOMAIN_REJECTED";
/// Denial code: consumer admission policy requires a non-zero pinned `required_checker_digest`.
pub const E_POLICY_CHECKER_DIGEST_REQUIRED: &str = "E_POLICY_CHECKER_DIGEST_REQUIRED";
/// Denial code: `final_memory.stack_bound` execution model does not match the admitted native model.
pub const E_ADMISSION_STACK_BOUND_MODEL_MISMATCH: &str = "E_ADMISSION_STACK_BOUND_MODEL_MISMATCH";
/// Denial code: proof authority attempted to downgrade below consumer-required kernel authority.
pub const E_ADMISSION_KERNEL_AUTHORITY_DOWNGRADE: &str = "E_ADMISSION_KERNEL_AUTHORITY_DOWNGRADE";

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
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TheoremRef {
    module: String,
    theorem_name: String,
    statement_blake3: [u8; 32],
}

fn is_valid_theorem_ident(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(|b| b.is_ascii_graphic())
}

impl TheoremRef {
    pub fn new(
        module: impl Into<String>,
        theorem_name: impl Into<String>,
        statement_blake3: [u8; 32],
    ) -> Result<Self, AdmissionPolicyError> {
        let module = module.into();
        let theorem_name = theorem_name.into();
        if statement_blake3 == [0u8; 32] {
            return Err(AdmissionPolicyError::new(
                E_THEOREM_REF_INVALID,
                "TheoremRef rejects all-zero statement_blake3 digest",
            ));
        }
        if !is_valid_theorem_ident(&module) || !is_valid_theorem_ident(&theorem_name) {
            return Err(AdmissionPolicyError::new(
                E_THEOREM_REF_INVALID,
                "TheoremRef requires non-empty printable ASCII module and theorem_name without whitespace or control characters",
            ));
        }
        Ok(Self {
            module,
            theorem_name,
            statement_blake3,
        })
    }

    /// Replay-minted [`TheoremRef`] derived strictly from a `#![no_std]` CIC
    /// [`crate::ports::CheckedExportReceipt`].
    pub fn from_checked_export(
        receipt: &crate::ports::CheckedExportReceipt,
        module: &str,
    ) -> Result<Self, AdmissionPolicyError> {
        Ok(VerifiedTheoremRef::from_checked_export(receipt, module)?.theorem_ref)
    }

    /// Replay-minted [`TheoremRef`] derived strictly from a code-bound `#![no_std]` CIC
    /// [`crate::lean_kernel_nostd::BinaryDeltaKernelReport`].
    pub fn from_binary_delta_report(
        report: &crate::lean_kernel_nostd::BinaryDeltaKernelReport,
        module: &str,
        statement_blake3: [u8; 32],
    ) -> Result<Self, AdmissionPolicyError> {
        Ok(VerifiedTheoremRef::from_binary_delta_report(report, module, statement_blake3)?.theorem_ref)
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

/// Replay-minted, unforgeable reference to an independently CIC-checked Lean theorem
/// (private fields, ZERO `Deserialize`, ZERO `Default`, ZERO public raw constructor).
///
/// Can ONLY be minted from an actual `#![no_std]` CIC kernel replay witness via
/// [`VerifiedTheoremRef::from_checked_export`] or
/// [`VerifiedTheoremRef::from_binary_delta_report`].
///
/// Cannot be forged via struct literal (`E0451`):
/// ```compile_fail,E0451
/// use noble_verify_core::evidence::{TheoremRef, VerifiedTheoremRef};
/// fn forge(tr: TheoremRef) -> VerifiedTheoremRef {
///     VerifiedTheoremRef {
///         theorem_ref: tr,
///         replay_digest_blake3: [0x11u8; 32],
///     }
/// }
/// ```
///
/// An unverified [`TheoremRef`] cannot be passed where [`VerifiedTheoremRef`] is required (`E0308`):
/// ```compile_fail,E0308
/// use noble_verify_core::evidence::{TheoremRef, VerifiedTheoremRef};
/// fn needs_verified(_: &VerifiedTheoremRef) {}
/// fn unverified(t: &TheoremRef) {
///     needs_verified(t);
/// }
/// ```
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct VerifiedTheoremRef {
    theorem_ref: TheoremRef,
    replay_digest_blake3: [u8; 32],
}

impl VerifiedTheoremRef {
    /// Mint a [`VerifiedTheoremRef`] strictly from a sealed `#![no_std]` CIC
    /// [`crate::ports::CheckedExportReceipt`].
    pub fn from_checked_export(
        receipt: &crate::ports::CheckedExportReceipt,
        module: &str,
    ) -> Result<Self, AdmissionPolicyError> {
        if receipt.checked_decls() == 0 || receipt.checked_theorems() == 0 {
            return Err(AdmissionPolicyError::new(
                E_THEOREM_REF_UNVERIFIED_REPLAY,
                "CheckedExportReceipt proved zero declarations/theorems",
            ));
        }
        if receipt.export_blake3() == [0u8; 32] || receipt.theorem_type_blake3() == [0u8; 32] {
            return Err(AdmissionPolicyError::new(
                E_THEOREM_REF_UNVERIFIED_REPLAY,
                "CheckedExportReceipt carries an all-zero export or theorem-type digest",
            ));
        }
        let theorem_ref =
            TheoremRef::new(module, receipt.theorem_name(), receipt.theorem_type_blake3())?;
        let mut h = blake3::Hasher::new();
        h.update(VERIFIED_THEOREM_REF_EXPORT_DOMAIN.as_bytes());
        h.update(&[0u8]);
        h.update(&receipt.export_blake3());
        h.update(&receipt.theorem_type_blake3());
        h.update(&(receipt.checked_decls() as u64).to_le_bytes());
        h.update(&(receipt.checked_theorems() as u64).to_le_bytes());
        theorem_ref.hash_into(&mut h);
        let replay_digest_blake3 = *h.finalize().as_bytes();
        Ok(VerifiedTheoremRef {
            theorem_ref,
            replay_digest_blake3,
        })
    }

    /// Mint a [`VerifiedTheoremRef`] strictly from a sealed code-bound `#![no_std]` CIC
    /// [`crate::lean_kernel_nostd::BinaryDeltaKernelReport`].
    pub fn from_binary_delta_report(
        report: &crate::lean_kernel_nostd::BinaryDeltaKernelReport,
        module: &str,
        statement_blake3: [u8; 32],
    ) -> Result<Self, AdmissionPolicyError> {
        if report.delta_checked_decls() == 0 || report.delta_checked_theorems() == 0 {
            return Err(AdmissionPolicyError::new(
                E_THEOREM_REF_UNVERIFIED_REPLAY,
                "BinaryDeltaKernelReport proved zero delta declarations/theorems",
            ));
        }
        if report.base_closure_blake3() == [0u8; 32] || report.delta_payload_blake3() == [0u8; 32]
        {
            return Err(AdmissionPolicyError::new(
                E_THEOREM_REF_UNVERIFIED_REPLAY,
                "BinaryDeltaKernelReport carries an all-zero base or delta digest",
            ));
        }
        let Some(target_root) = report.target_root() else {
            return Err(AdmissionPolicyError::new(
                E_THEOREM_REF_UNVERIFIED_REPLAY,
                "BinaryDeltaKernelReport is missing target_root",
            ));
        };
        let Some(meaning_closure) = report.meaning_closure_blake3() else {
            return Err(AdmissionPolicyError::new(
                E_THEOREM_REF_UNVERIFIED_REPLAY,
                "BinaryDeltaKernelReport is not code-bound (missing meaning_closure_blake3)",
            ));
        };
        let theorem_ref = TheoremRef::new(module, target_root, statement_blake3)?;
        let mut h = blake3::Hasher::new();
        h.update(VERIFIED_THEOREM_REF_DELTA_DOMAIN.as_bytes());
        h.update(&[0u8]);
        h.update(&report.base_closure_blake3());
        h.update(&report.delta_payload_blake3());
        h.update(&meaning_closure);
        h.update(&statement_blake3);
        theorem_ref.hash_into(&mut h);
        let replay_digest_blake3 = *h.finalize().as_bytes();
        Ok(VerifiedTheoremRef {
            theorem_ref,
            replay_digest_blake3,
        })
    }

    pub const fn as_theorem_ref(&self) -> &TheoremRef {
        &self.theorem_ref
    }

    pub fn module(&self) -> &str {
        self.theorem_ref.module()
    }

    pub fn theorem_name(&self) -> &str {
        self.theorem_ref.theorem_name()
    }

    pub const fn statement_blake3(&self) -> [u8; 32] {
        self.theorem_ref.statement_blake3()
    }

    pub const fn replay_digest_blake3(&self) -> [u8; 32] {
        self.replay_digest_blake3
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

/// Closed enum of properties that a registered semantic bridge theorem may transfer from a
/// [`BridgedSourceModel`] to an [`AdmittedTargetModel`].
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

impl BridgeTransferredProperty {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::ReturnValue => "return_value",
            Self::AccessSafety => "access_safety",
            Self::AbiRestoration => "abi_restoration",
            Self::Termination => "termination",
            Self::SpecAgreement => "spec_agreement",
            Self::FinalMemory => "final_memory",
            Self::ResourceAccounting => "resource_accounting",
            Self::Leakage => "leakage",
        }
    }

    pub const fn required_for_profile(profile: ReleaseProfile) -> &'static [Self] {
        match profile {
            ReleaseProfile::CompilationVerified => &[
                Self::ReturnValue,
                Self::AccessSafety,
                Self::AbiRestoration,
                Self::Termination,
                Self::ResourceAccounting,
            ],
            ReleaseProfile::SpecVerified => &[
                Self::ReturnValue,
                Self::AccessSafety,
                Self::AbiRestoration,
                Self::Termination,
                Self::ResourceAccounting,
                Self::SpecAgreement,
            ],
            ReleaseProfile::CallableCallee => &[
                Self::ReturnValue,
                Self::AccessSafety,
                Self::AbiRestoration,
                Self::Termination,
                Self::ResourceAccounting,
                Self::SpecAgreement,
                Self::FinalMemory,
            ],
            ReleaseProfile::SecretHandlingExecution => &[
                Self::ReturnValue,
                Self::AccessSafety,
                Self::AbiRestoration,
                Self::Termination,
                Self::ResourceAccounting,
                Self::SpecAgreement,
                Self::FinalMemory,
                Self::Leakage,
            ],
        }
    }
}

/// Consumer-pinned trusted semantic bridge rule registered on [`ConsumerAdmissionPolicy`].
///
/// Pins `(source_model, target_model, bridge_theorem_digest, transferred_properties)` with a
/// validated constructor rejecting all-zero theorem digests and empty property transfer sets.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TrustedBridgeRule {
    source_model: BridgedSourceModel,
    target_model: AdmittedTargetModel,
    bridge_theorem_digest: [u8; 32],
    transferred_properties: BTreeSet<BridgeTransferredProperty>,
}

impl TrustedBridgeRule {
    pub fn new(
        source_model: BridgedSourceModel,
        target_model: AdmittedTargetModel,
        bridge_theorem_digest: [u8; 32],
        transferred_properties: BTreeSet<BridgeTransferredProperty>,
    ) -> Result<Self, AdmissionPolicyError> {
        if bridge_theorem_digest == [0u8; 32] {
            return Err(AdmissionPolicyError::new(
                E_THEOREM_REF_INVALID,
                "TrustedBridgeRule rejects all-zero bridge_theorem_digest",
            ));
        }
        if transferred_properties.is_empty() {
            return Err(AdmissionPolicyError::new(
                E_ADMISSION_BRIDGE_PROPERTY_NOT_TRANSFERRED,
                "TrustedBridgeRule requires at least one transferred property",
            ));
        }
        Ok(Self {
            source_model,
            target_model,
            bridge_theorem_digest,
            transferred_properties,
        })
    }

    /// Convenience constructor for a verified bridge theorem transferring every property.
    pub fn full_transfer(
        source_model: BridgedSourceModel,
        target_model: AdmittedTargetModel,
        bridge_theorem_digest: [u8; 32],
    ) -> Result<Self, AdmissionPolicyError> {
        let mut props = BTreeSet::new();
        for p in BridgeTransferredProperty::required_for_profile(
            ReleaseProfile::SecretHandlingExecution,
        ) {
            props.insert(*p);
        }
        Self::new(source_model, target_model, bridge_theorem_digest, props)
    }

    pub const fn source_model(&self) -> BridgedSourceModel {
        self.source_model
    }

    pub const fn target_model(&self) -> AdmittedTargetModel {
        self.target_model
    }

    pub const fn bridge_theorem_digest(&self) -> [u8; 32] {
        self.bridge_theorem_digest
    }

    pub fn transferred_properties(&self) -> &BTreeSet<BridgeTransferredProperty> {
        &self.transferred_properties
    }

    pub fn transfers(&self, prop: BridgeTransferredProperty) -> bool {
        self.transferred_properties.contains(&prop)
    }

    pub fn matches_bridge(
        &self,
        source_model: BridgedSourceModel,
        target_model: AdmittedTargetModel,
        bridge_theorem: &TheoremRef,
    ) -> bool {
        let Self {
            source_model: rule_src,
            target_model: rule_tgt,
            bridge_theorem_digest,
            transferred_properties: _,
        } = self;
        *rule_src == source_model
            && *rule_tgt == target_model
            && *bridge_theorem_digest != [0u8; 32]
            && *bridge_theorem_digest == bridge_theorem.statement_blake3()
    }
}

/// Closed enum of formal execution models in Noble.
///
/// [`ExecutionModel::NobleRegionMachine`] is strictly model-only and CANNOT be admitted
/// directly; it must be bridged via [`ExecutionModel::BridgedToAdmitted`] matching a
/// consumer-registered [`TrustedBridgeRule`].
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

    pub const fn as_direct_bridged_source(&self) -> Option<BridgedSourceModel> {
        match self {
            Self::NobleRegionMachine => Some(BridgedSourceModel::NobleRegionMachine),
            Self::X86_64StoreWorld
            | Self::X86_64RegAllocLinked
            | Self::X86_64NativeAdmitted
            | Self::BridgedToAdmitted {
                source_model: _,
                target_model: _,
                bridge_theorem: _,
            } => None,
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

    /// Verifies exact correspondence between this evidence execution model and `bound_model`
    /// under an optional consumer-registered [`TrustedBridgeRule`].
    ///
    /// - For non-bridged models: requires exact equality (`self == bound_model`).
    /// - For [`ExecutionModel::BridgedToAdmitted`]: NEVER blindly matches an unverified
    ///   `bridge_theorem`; requires a matching `trusted_bridge` rule that explicitly transfers
    ///   [`BridgeTransferredProperty::ResourceAccounting`], after which bounds on the bridged
    ///   model itself, its exact `target_model`, or its `source_model` are accepted.
    pub fn matches_bound_model(
        &self,
        bound_model: &ExecutionModel,
        trusted_bridge: Option<&TrustedBridgeRule>,
    ) -> bool {
        match self {
            Self::NobleRegionMachine
            | Self::X86_64StoreWorld
            | Self::X86_64RegAllocLinked
            | Self::X86_64NativeAdmitted => self == bound_model,
            Self::BridgedToAdmitted {
                source_model,
                target_model,
                bridge_theorem,
            } => {
                let Some(rule) = trusted_bridge else {
                    return false;
                };
                if !rule.matches_bridge(*source_model, *target_model, bridge_theorem)
                    || !rule.transfers(BridgeTransferredProperty::ResourceAccounting)
                {
                    return false;
                }
                bound_model == self
                    || bound_model.as_direct_admitted_target() == Some(*target_model)
                    || bound_model.as_direct_bridged_source() == Some(*source_model)
            }
        }
    }

    /// Strict stack-bound model correspondence check.
    ///
    /// Native stack bounds MUST NEVER come from model-only [`ExecutionModel::NobleRegionMachine`]
    /// on any admitted or bridged execution model; bridged models additionally require a matching
    /// [`TrustedBridgeRule`] transferring BOTH `ResourceAccounting` and `FinalMemory`.
    pub fn matches_stack_bound_model(
        &self,
        stack_bound_model: &ExecutionModel,
        trusted_bridge: Option<&TrustedBridgeRule>,
    ) -> bool {
        match self {
            Self::NobleRegionMachine => stack_bound_model == &Self::NobleRegionMachine,
            Self::X86_64StoreWorld | Self::X86_64RegAllocLinked | Self::X86_64NativeAdmitted => {
                self == stack_bound_model
            }
            Self::BridgedToAdmitted {
                source_model,
                target_model,
                bridge_theorem,
            } => {
                if stack_bound_model.is_model_only() {
                    return false;
                }
                let Some(rule) = trusted_bridge else {
                    return false;
                };
                if !rule.matches_bridge(*source_model, *target_model, bridge_theorem)
                    || !rule.transfers(BridgeTransferredProperty::ResourceAccounting)
                    || !rule.transfers(BridgeTransferredProperty::FinalMemory)
                {
                    return false;
                }
                stack_bound_model == self
                    || stack_bound_model.as_direct_admitted_target() == Some(*target_model)
            }
        }
    }

    fn matches_bound_model_structural(&self, bound_model: &ExecutionModel) -> bool {
        match self {
            Self::NobleRegionMachine
            | Self::X86_64StoreWorld
            | Self::X86_64RegAllocLinked
            | Self::X86_64NativeAdmitted => self == bound_model,
            Self::BridgedToAdmitted {
                source_model,
                target_model,
                bridge_theorem: _,
            } => {
                bound_model == self
                    || bound_model.as_direct_admitted_target() == Some(*target_model)
                    || bound_model.as_direct_bridged_source() == Some(*source_model)
            }
        }
    }

    fn matches_stack_bound_model_structural(&self, stack_bound_model: &ExecutionModel) -> bool {
        match self {
            Self::NobleRegionMachine => stack_bound_model == &Self::NobleRegionMachine,
            Self::X86_64StoreWorld | Self::X86_64RegAllocLinked | Self::X86_64NativeAdmitted => {
                self == stack_bound_model
            }
            Self::BridgedToAdmitted {
                source_model: _,
                target_model,
                bridge_theorem: _,
            } => {
                !stack_bound_model.is_model_only()
                    && (stack_bound_model == self
                        || stack_bound_model.as_direct_admitted_target() == Some(*target_model))
            }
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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum AuthorityKind {
    ConsumerOwned,
    UntrustedExternal,
}

/// Opaque, unforgeable token recording whether a theorem statement was built strictly by the
/// trusted consumer (private fields, ZERO `Deserialize`, ZERO public `ConsumerOwned` variant).
///
/// Consumer-owned tokens can ONLY be minted by:
/// - [`crate::pilot_binding::ConsumerPilotStatement::authority_token`], or
/// - [`ConsumerAdmissionPolicy::mint_verified_authority`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConsumerAuthorityToken {
    kind: AuthorityKind,
    statement_blake3: [u8; 32],
}

impl ConsumerAuthorityToken {
    /// Marks a statement as externally supplied / untrusted (always rejected on admission).
    pub const fn untrusted_external() -> Self {
        Self {
            kind: AuthorityKind::UntrustedExternal,
            statement_blake3: [0u8; 32],
        }
    }

    pub(crate) fn mint_consumer_owned(
        statement_blake3: [u8; 32],
    ) -> Result<Self, AdmissionPolicyError> {
        if statement_blake3 == [0u8; 32] {
            return Err(AdmissionPolicyError::new(
                E_ADMISSION_STATEMENT_NOT_CONSUMER_OWNED,
                "consumer-owned authority token requires a non-zero statement_blake3",
            ));
        }
        Ok(Self {
            kind: AuthorityKind::ConsumerOwned,
            statement_blake3,
        })
    }

    pub const fn is_consumer_owned(&self) -> bool {
        match self.kind {
            AuthorityKind::ConsumerOwned => true,
            AuthorityKind::UntrustedExternal => false,
        }
    }

    pub const fn statement_blake3(&self) -> [u8; 32] {
        self.statement_blake3
    }

    fn hash_into(&self, h: &mut blake3::Hasher) {
        let Self {
            kind,
            statement_blake3,
        } = self;
        match kind {
            AuthorityKind::ConsumerOwned => h.update(&[1u8]),
            AuthorityKind::UntrustedExternal => h.update(&[0u8]),
        };
        h.update(statement_blake3);
    }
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
        statement_authority.hash_into(h);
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
            if !execution_model.matches_bound_model_structural(bound.execution_model()) {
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
        if let PropertyStatus::Established(ref sb) = properties.final_memory.stack_bound {
            if !execution_model.matches_stack_bound_model_structural(sb.execution_model()) {
                return Err(AdmissionPolicyError::new(
                    E_ADMISSION_STACK_BOUND_MODEL_MISMATCH,
                    format!(
                        "final_memory.stack_bound execution model `{}` disagrees with evidence execution model `{}`",
                        sb.execution_model().label(),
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
    pub trusted_bridges: BTreeSet<TrustedBridgeRule>,
    pub required_pinned_spec_id: Option<[u8; 32]>,
    pub required_leakage_policy: Option<LeakagePolicyKind>,
    pub required_checker_digest: [u8; 32],
    pub allow_bounded_domain: bool,
    pub allowed_bounded_domain: Option<u64>,
}

impl ConsumerAdmissionPolicy {
    /// Strict consumer policy admitting `X86_64NativeAdmitted`, `X86_64StoreWorld`,
    /// and `X86_64RegAllocLinked` (NEVER model-only `NobleRegionMachine`), with ZERO trusted
    /// bridges by default, `allow_bounded_domain: false`, and a mandatory non-zero
    /// `required_checker_digest`.
    pub fn strict(checker_digest: [u8; 32]) -> Result<Self, AdmissionPolicyError> {
        if checker_digest == [0u8; 32] {
            return Err(AdmissionPolicyError::new(
                E_POLICY_CHECKER_DIGEST_REQUIRED,
                "ConsumerAdmissionPolicy::strict requires a non-zero required_checker_digest",
            ));
        }
        let mut admitted_models = BTreeSet::new();
        admitted_models.insert(AdmittedTargetModel::X86_64NativeAdmitted);
        admitted_models.insert(AdmittedTargetModel::X86_64StoreWorld);
        admitted_models.insert(AdmittedTargetModel::X86_64RegAllocLinked);
        Ok(Self {
            admitted_models,
            trusted_bridges: BTreeSet::new(),
            required_pinned_spec_id: None,
            required_leakage_policy: None,
            required_checker_digest: checker_digest,
            allow_bounded_domain: false,
            allowed_bounded_domain: None,
        })
    }

    /// Registers a consumer-pinned [`TrustedBridgeRule`] on this policy.
    pub fn with_trusted_bridge(mut self, rule: TrustedBridgeRule) -> Self {
        self.trusted_bridges.insert(rule);
        self
    }

    /// Mints a consumer-owned [`ConsumerAuthorityToken`] bound to a non-zero `statement_blake3`
    /// after verifying this policy carries a non-zero `required_checker_digest`.
    pub fn mint_verified_authority(
        &self,
        statement_blake3: [u8; 32],
    ) -> Result<ConsumerAuthorityToken, AdmissionPolicyError> {
        if self.required_checker_digest == [0u8; 32] {
            return Err(AdmissionPolicyError::new(
                E_POLICY_CHECKER_DIGEST_REQUIRED,
                "cannot mint verified authority with an all-zero required_checker_digest",
            ));
        }
        ConsumerAuthorityToken::mint_consumer_owned(statement_blake3)
    }

    /// Authorizes [`ResearchEvidence`] for `required_profile`, returning a sealed
    /// [`AdmissionCapability`] ONLY when every requirement holds.
    ///
    /// Hard rules:
    /// - All-zero `required_checker_digest` fails closed with [`E_POLICY_CHECKER_DIGEST_REQUIRED`].
    /// - `ProofScope::BoundedDomain` fails closed with [`E_ADMISSION_BOUNDED_DOMAIN_REJECTED`]
    ///   unless `allow_bounded_domain == true` AND `allowed_bounded_domain == Some(max_input_measure)`.
    /// - Model-only or unadmitted execution models fail closed with
    ///   [`E_ADMISSION_MODEL_ONLY_NOT_ADMITTED`].
    /// - `ExecutionModel::BridgedToAdmitted` requires a matching registered [`TrustedBridgeRule`]
    ///   (`E_ADMISSION_UNTRUSTED_BRIDGE`) transferring EVERY property required by `required_profile`
    ///   (`E_ADMISSION_BRIDGE_PROPERTY_NOT_TRANSFERRED`).
    /// - Missing [`ProvenBound`] fails closed on ALL four profiles with
    ///   [`E_ADMISSION_BOUND_REQUIRED`].
    /// - `final_memory.stack_bound` model mismatches (including `NobleRegionMachine`) fail closed
    ///   with [`E_ADMISSION_STACK_BOUND_MODEL_MISMATCH`].
    /// - Missing required properties NEVER weaken the requested profile.
    pub fn authorize(
        &self,
        evidence: &ResearchEvidence,
        required_profile: ReleaseProfile,
    ) -> Result<AdmissionCapability, AdmissionPolicyError> {
        let Self {
            admitted_models,
            trusted_bridges,
            required_pinned_spec_id,
            required_leakage_policy,
            required_checker_digest,
            allow_bounded_domain,
            allowed_bounded_domain,
        } = self;

        if *required_checker_digest == [0u8; 32] {
            return Err(AdmissionPolicyError::new(
                E_POLICY_CHECKER_DIGEST_REQUIRED,
                "ConsumerAdmissionPolicy requires a non-zero required_checker_digest",
            ));
        }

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

        let core_profile = to_core_release_profile(required_profile);
        let core_proof_scope = match *proof_scope {
            ProofScope::UnboundedSymbolic => CoreProofScope::UnboundedSymbolic,
            ProofScope::BoundedDomain { max_input_measure } => {
                CoreProofScope::BoundedDomain { max_input_measure }
            }
        };
        let allowed_bounded_domain_u64 = match *allowed_bounded_domain {
            Some(expected) => expected,
            None => 0u64,
        };

        let (model_kind, target_model_admitted, matched_bridge, bridge_transferred_mask) =
            match execution_model {
                ExecutionModel::NobleRegionMachine => {
                    (CoreExecutionModelKind::ModelOnly, false, None, 0u32)
                }
                ExecutionModel::X86_64StoreWorld
                | ExecutionModel::X86_64RegAllocLinked
                | ExecutionModel::X86_64NativeAdmitted => {
                    let admitted = match execution_model.as_direct_admitted_target() {
                        Some(target_model) => admitted_models.contains(&target_model),
                        None => false,
                    };
                    (CoreExecutionModelKind::DirectAdmitted, admitted, None, 0u32)
                }
                ExecutionModel::BridgedToAdmitted {
                    source_model,
                    target_model,
                    bridge_theorem,
                } => {
                    let target_ok = admitted_models.contains(target_model);
                    let rule_opt = trusted_bridges
                        .iter()
                        .find(|r| r.matches_bridge(*source_model, *target_model, bridge_theorem));
                    let mask = match rule_opt {
                        Some(rule) => bridge_rule_transferred_mask(rule),
                        None => 0u32,
                    };
                    (
                        CoreExecutionModelKind::BridgedToAdmitted,
                        target_ok,
                        rule_opt,
                        mask,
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

        let (has_proven_bound, bound_sample_value, bound_model_matches) = match execution_bound {
            ResourceEvidence::NotEstablished => (false, 0u64, false),
            ResourceEvidence::Proven(b) => (
                true,
                bound_expr_placeholder_probe(b.expr()),
                execution_model.matches_bound_model(b.execution_model(), matched_bridge),
            ),
        };

        let stack_bound_model_matches = match &final_memory.stack_bound {
            PropertyStatus::NotEstablished => true,
            PropertyStatus::Established(sb) => {
                execution_model.matches_stack_bound_model(sb.execution_model(), matched_bridge)
            }
        };

        let (has_spec_agreement, spec_id_matches) = match spec_agreement.as_established() {
            Some(sa) => {
                let id_ok = identities.spec_id == Some(sa.spec_id)
                    && match required_pinned_spec_id {
                        Some(pinned_spec) => sa.spec_id == *pinned_spec,
                        None => true,
                    };
                (true, id_ok)
            }
            None => (false, false),
        };

        let has_complete_final_memory = final_memory.check_complete_for_callable_callee().is_ok();

        let (has_leakage_policy, evidence_leakage_observer, evidence_leakage_rank) = match leakage {
            Some(le) => {
                let (obs, rank) = leakage_policy_observer_and_rank(le.policy);
                (true, obs, rank)
            }
            None => (false, 0u8, 0u8),
        };
        let (required_leakage_observer, required_leakage_rank) = match required_leakage_policy {
            Some(req_pol) => leakage_policy_observer_and_rank(*req_pol),
            None => (evidence_leakage_observer, 1u8),
        };

        let decision_input = AdmissionPolicyInput {
            profile: core_profile,
            checker_digest_nonzero: *required_checker_digest != [0u8; 32],
            checker_digest_matches: identities.checker_digest == *required_checker_digest,
            consumer_owned_statement: identities.statement_authority.is_consumer_owned()
                && identities.statement_authority.statement_blake3() != [0u8; 32],
            proof_scope: core_proof_scope,
            allow_bounded_domain: *allow_bounded_domain,
            allowed_bounded_domain: allowed_bounded_domain_u64,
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
            has_complete_final_memory,
            has_leakage_policy,
            required_leakage_observer,
            evidence_leakage_observer,
            required_leakage_rank,
            evidence_leakage_rank,
        };

        if let Err(core_err) = admit_policy_decision(&decision_input) {
            return Err(map_admission_core_error(
                core_err,
                required_profile,
                execution_model,
                final_memory,
            ));
        }

        let proven_bound = match execution_bound {
            ResourceEvidence::Proven(b) => b.as_ref().clone(),
            ResourceEvidence::NotEstablished => {
                return Err(AdmissionPolicyError::new(
                    E_ADMISSION_BOUND_REQUIRED,
                    format!(
                        "release profile `{}` requires a ProvenBound; NotEstablished stays ResearchEvidence",
                        required_profile.as_str()
                    ),
                ));
            }
        };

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

const fn to_core_release_profile(profile: ReleaseProfile) -> CoreReleaseProfile {
    match profile {
        ReleaseProfile::CompilationVerified => CoreReleaseProfile::CompilationVerified,
        ReleaseProfile::SpecVerified => CoreReleaseProfile::SpecVerified,
        ReleaseProfile::CallableCallee => CoreReleaseProfile::CallableCallee,
        ReleaseProfile::SecretHandlingExecution => CoreReleaseProfile::SecretHandlingExecution,
    }
}

fn bridge_rule_transferred_mask(rule: &TrustedBridgeRule) -> u32 {
    let mut mask = 0u32;
    for prop in rule.transferred_properties() {
        let bit = match prop {
            BridgeTransferredProperty::ReturnValue => PROP_RETURN_VALUE,
            BridgeTransferredProperty::AccessSafety => PROP_ACCESS_SAFETY,
            BridgeTransferredProperty::AbiRestoration => PROP_ABI_RESTORATION,
            BridgeTransferredProperty::Termination => PROP_TERMINATION,
            BridgeTransferredProperty::ResourceAccounting => PROP_RESOURCE_ACCOUNTING,
            BridgeTransferredProperty::SpecAgreement => PROP_SPEC_AGREEMENT,
            BridgeTransferredProperty::FinalMemory => PROP_FINAL_MEMORY,
            BridgeTransferredProperty::Leakage => PROP_LEAKAGE,
        };
        mask |= bit;
    }
    mask
}

const fn leakage_policy_observer_and_rank(policy: LeakagePolicyKind) -> (u8, u8) {
    match policy {
        LeakagePolicyKind::ConstantTimeControlAndAddress => (1u8, 1u8),
        LeakagePolicyKind::ConstantTimeFullMicroarchFence => (2u8, 2u8),
    }
}

fn bound_expr_placeholder_probe(expr: &BoundExpr) -> u64 {
    if expr.validate_no_placeholder().is_err() {
        return u64::MAX;
    }
    match expr {
        BoundExpr::Const(v) => *v,
        BoundExpr::Var(_)
        | BoundExpr::Linear {
            coeff: _,
            var: _,
            offset: _,
        }
        | BoundExpr::Affine2 {
            coeff_a: _,
            var_a: _,
            coeff_b: _,
            var_b: _,
            offset: _,
        }
        | BoundExpr::Add(_, _)
        | BoundExpr::Sum(_)
        | BoundExpr::Mul(_, _)
        | BoundExpr::Max(_, _) => 0u64,
    }
}

fn map_admission_core_error(
    err: AdmissionCoreError,
    required_profile: ReleaseProfile,
    execution_model: &ExecutionModel,
    final_memory: &CallerVisibleMemoryObligations,
) -> AdmissionPolicyError {
    match err {
        AdmissionCoreError::CheckerDigestRequired => AdmissionPolicyError::new(
            E_POLICY_CHECKER_DIGEST_REQUIRED,
            "ConsumerAdmissionPolicy requires a non-zero required_checker_digest",
        ),
        AdmissionCoreError::StatementNotConsumerOwned => AdmissionPolicyError::new(
            E_ADMISSION_STATEMENT_NOT_CONSUMER_OWNED,
            "admission requires a consumer-minted ConsumerAuthorityToken",
        ),
        AdmissionCoreError::CheckerDigestMismatch => AdmissionPolicyError::new(
            E_ADMISSION_CHECKER_DIGEST_MISMATCH,
            "evidence checker_digest disagrees with consumer admission policy pin",
        ),
        AdmissionCoreError::BoundedDomainRejected => AdmissionPolicyError::new(
            E_ADMISSION_BOUNDED_DOMAIN_REJECTED,
            format!(
                "ProofScope::BoundedDomain is rejected on release profile `{}` without matching consumer opt-in",
                required_profile.as_str()
            ),
        ),
        AdmissionCoreError::ModelNotAdmitted => AdmissionPolicyError::new(
            E_ADMISSION_MODEL_ONLY_NOT_ADMITTED,
            format!(
                "execution model `{}` is not admitted by consumer policy",
                execution_model.label()
            ),
        ),
        AdmissionCoreError::UntrustedBridge => AdmissionPolicyError::new(
            E_ADMISSION_UNTRUSTED_BRIDGE,
            "semantic bridge is not registered in policy.trusted_bridges",
        ),
        AdmissionCoreError::BridgePropertyNotTransferred => AdmissionPolicyError::new(
            E_ADMISSION_BRIDGE_PROPERTY_NOT_TRANSFERRED,
            format!(
                "registered semantic bridge does not transfer every property required by `{}`",
                required_profile.as_str()
            ),
        ),
        AdmissionCoreError::BoundRequired
        | AdmissionCoreError::BoundPlaceholderForbidden
        | AdmissionCoreError::BoundOverflow
        | AdmissionCoreError::PlaceholderSentinel => AdmissionPolicyError::new(
            E_ADMISSION_BOUND_REQUIRED,
            format!(
                "release profile `{}` requires a valid non-placeholder ProvenBound",
                required_profile.as_str()
            ),
        ),
        AdmissionCoreError::BoundModelMismatch => AdmissionPolicyError::new(
            E_EVIDENCE_BOUND_MODEL_MISMATCH,
            "ProvenBound execution model disagrees with evidence execution model or bridge accounting",
        ),
        AdmissionCoreError::StackBoundModelMismatch => AdmissionPolicyError::new(
            E_ADMISSION_STACK_BOUND_MODEL_MISMATCH,
            format!(
                "final_memory.stack_bound execution model is not valid for admitted execution model `{}`",
                execution_model.label()
            ),
        ),
        AdmissionCoreError::MissingReturnValue => AdmissionPolicyError::new(
            E_ADMISSION_MISSING_RETURN_VALUE,
            "missing return_value refinement property",
        ),
        AdmissionCoreError::MissingAccessSafety => AdmissionPolicyError::new(
            E_ADMISSION_MISSING_ACCESS_SAFETY,
            "missing access_safety property",
        ),
        AdmissionCoreError::MissingAbiRestoration => AdmissionPolicyError::new(
            E_ADMISSION_MISSING_ABI_RESTORATION,
            "missing abi_restoration property",
        ),
        AdmissionCoreError::MissingTermination => AdmissionPolicyError::new(
            E_ADMISSION_MISSING_TERMINATION,
            "missing termination property",
        ),
        AdmissionCoreError::MissingSpecAgreement => AdmissionPolicyError::new(
            E_ADMISSION_MISSING_SPEC_AGREEMENT,
            format!(
                "release profile `{}` requires spec_agreement",
                required_profile.as_str()
            ),
        ),
        AdmissionCoreError::SpecIdMismatch => AdmissionPolicyError::new(
            E_ADMISSION_SPEC_ID_MISMATCH,
            "spec_agreement.spec_id disagrees with evidence or consumer policy pin",
        ),
        AdmissionCoreError::IncompleteFinalMemory => match final_memory.check_complete_for_callable_callee() {
            Err(detail) => detail,
            Ok(()) => AdmissionPolicyError::new(
                E_ADMISSION_INCOMPLETE_FINAL_MEMORY,
                "incomplete caller-visible final_memory obligations",
            ),
        },
        AdmissionCoreError::MissingLeakagePolicy => AdmissionPolicyError::new(
            E_ADMISSION_MISSING_LEAKAGE_POLICY,
            "SecretHandlingExecution requires leakage policy evidence",
        ),
        AdmissionCoreError::LeakageObserverMismatch
        | AdmissionCoreError::LeakagePolicyWeakened
        | AdmissionCoreError::LeakageDeclassificationEscalation => AdmissionPolicyError::new(
            E_ADMISSION_LEAKAGE_POLICY_MISMATCH,
            "leakage policy disagrees with consumer admission requirement",
        ),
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
    /// Authorizes [`ResearchEvidence`] strictly paired with a kernel-replay-minted
    /// [`VerifiedTheoremRef`], verifying that the replayed theorem's statement digest matches
    /// the evidence's consumer-owned `statement_authority.statement_blake3()` BEFORE delegating
    /// to [`ConsumerAdmissionPolicy::authorize`].
    ///
    /// An unverified [`TheoremRef`] cannot be passed here (`E0308`):
    /// ```compile_fail,E0308
    /// use noble_verify_core::evidence::{
    ///     AdmissionCapability, ConsumerAdmissionPolicy, ReleaseProfile, ResearchEvidence, TheoremRef,
    /// };
    /// fn reject_raw(
    ///     policy: &ConsumerAdmissionPolicy,
    ///     evidence: &ResearchEvidence,
    ///     raw: &TheoremRef,
    /// ) {
    ///     let _ = AdmissionCapability::from_verified_replay(
    ///         policy,
    ///         evidence,
    ///         ReleaseProfile::CompilationVerified,
    ///         raw,
    ///     );
    /// }
    /// ```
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
        if *replay_digest_blake3 == [0u8; 32] || theorem_ref.statement_blake3() == [0u8; 32] {
            return Err(AdmissionPolicyError::new(
                E_THEOREM_REF_UNVERIFIED_REPLAY,
                "VerifiedTheoremRef carries an all-zero replay or statement digest",
            ));
        }
        let expected_stmt = evidence.identities().statement_authority.statement_blake3();
        if !crate::pqc_lms::ct_root_eq(&theorem_ref.statement_blake3(), &expected_stmt) {
            return Err(AdmissionPolicyError::new(
                E_THEOREM_REF_UNVERIFIED_REPLAY,
                "VerifiedTheoremRef statement_blake3 disagrees with evidence consumer statement_authority",
            ));
        }
        policy.authorize(evidence, required_profile)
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
        if let PropertyStatus::Established(ref sb) = properties.final_memory.stack_bound {
            if sb.execution_model().is_model_only()
                || !execution_model.matches_stack_bound_model_structural(sb.execution_model())
            {
                return Err(AdmissionPolicyError::new(
                    E_ADMISSION_STACK_BOUND_MODEL_MISMATCH,
                    "CallableCalleeWitness rejects model-only or mismatched final_memory.stack_bound",
                ));
            }
        }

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

/// Closed enum distinguishing standalone mechanized `#![no_std]` kernel proof authority from
/// hosted multi-kernel defense-in-depth replay (`r[NKERN-DEFENSE-01]`).
///
/// ZERO `Deserialize`, ZERO `Default`: consumers MUST explicitly declare the required authority
/// tier, and downgrading `HostedMultiKernelWithNoStd` to `StandaloneNoStdMechanizedKernel` ALWAYS
/// fails closed with [`E_ADMISSION_KERNEL_AUTHORITY_DOWNGRADE`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum KernelProofAuthority {
    /// Standalone bare-metal / enclave `#![no_std]` acceptance backed by the Verus-verified
    /// `NoStdLeanKernel` (`LeanExportCicSpec` + `lean_kernel_level_core`).
    StandaloneNoStdMechanizedKernel,
    /// Hosted release defense-in-depth replay: Verus-verified `NoStdLeanKernel` PLUS external
    /// triple-kernel verification (`nanoda_bin` 8 MiB + `con-ron --verified --jobs=1` +
    /// `leanchecker-paranoid --fresh`).
    HostedMultiKernelWithNoStd,
}

impl KernelProofAuthority {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::StandaloneNoStdMechanizedKernel => "standalone_nostd_mechanized_kernel",
            Self::HostedMultiKernelWithNoStd => "hosted_multi_kernel_with_nostd",
        }
    }

    pub fn parse_strict(raw: &str) -> Result<Self, AdmissionPolicyError> {
        match raw {
            "standalone_nostd_mechanized_kernel" => Ok(Self::StandaloneNoStdMechanizedKernel),
            "hosted_multi_kernel_with_nostd" => Ok(Self::HostedMultiKernelWithNoStd),
            other => Err(AdmissionPolicyError::new(
                E_EVIDENCE_INVALID_IDENTIFIER,
                format!("unknown or unverified kernel proof authority `{other}`"),
            )),
        }
    }

    pub const fn is_hosted_multi_kernel(self) -> bool {
        match self {
            Self::StandaloneNoStdMechanizedKernel => false,
            Self::HostedMultiKernelWithNoStd => true,
        }
    }

    /// Returns `true` iff `self` meets or exceeds `required` (monotone non-downgrade lattice).
    pub const fn satisfies(self, required: Self) -> bool {
        match (self, required) {
            (Self::HostedMultiKernelWithNoStd, Self::HostedMultiKernelWithNoStd) => true,
            (Self::HostedMultiKernelWithNoStd, Self::StandaloneNoStdMechanizedKernel) => true,
            (Self::StandaloneNoStdMechanizedKernel, Self::StandaloneNoStdMechanizedKernel) => true,
            (Self::StandaloneNoStdMechanizedKernel, Self::HostedMultiKernelWithNoStd) => false,
        }
    }

    /// Fails closed with [`E_ADMISSION_KERNEL_AUTHORITY_DOWNGRADE`] whenever `self` is weaker
    /// than `required`.
    pub fn require_at_least(self, required: Self) -> Result<Self, AdmissionPolicyError> {
        if !self.satisfies(required) {
            return Err(AdmissionPolicyError::new(
                E_ADMISSION_KERNEL_AUTHORITY_DOWNGRADE,
                format!(
                    "kernel proof authority `{}` cannot satisfy required `{}` (downgrade forbidden)",
                    self.as_str(),
                    required.as_str()
                ),
            ));
        }
        Ok(self)
    }

    pub fn digest_blake3(self) -> [u8; 32] {
        let mut h = blake3::Hasher::new();
        h.update(KERNEL_PROOF_AUTHORITY_DIGEST_DOMAIN.as_bytes());
        h.update(&[0u8]);
        let label = self.as_str();
        h.update(&(label.len() as u64).to_le_bytes());
        h.update(label.as_bytes());
        *h.finalize().as_bytes()
    }
}

/// Sealed binding coupling an authorized [`AdmissionCapability`] with an explicit
/// [`KernelProofAuthority`] that satisfies consumer policy (`ZERO Deserialize`, `ZERO Default`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KernelAuthorityBinding {
    capability_blake3: [u8; 32],
    authority: KernelProofAuthority,
    required_authority: KernelProofAuthority,
    binding_blake3: [u8; 32],
}

impl KernelAuthorityBinding {
    /// Binds `capability` to `authority` only after proving `authority` does NOT downgrade
    /// below `required_authority`.
    pub fn bind(
        capability: &AdmissionCapability,
        authority: KernelProofAuthority,
        required_authority: KernelProofAuthority,
    ) -> Result<Self, AdmissionPolicyError> {
        let verified_authority = authority.require_at_least(required_authority)?;
        let cap_hash = capability.capability_blake3();
        let mut h = blake3::Hasher::new();
        h.update(KERNEL_AUTHORITY_BINDING_DIGEST_DOMAIN.as_bytes());
        h.update(&[0u8]);
        h.update(&cap_hash);
        h.update(&verified_authority.digest_blake3());
        h.update(&required_authority.digest_blake3());
        let binding_blake3 = *h.finalize().as_bytes();
        Ok(Self {
            capability_blake3: cap_hash,
            authority: verified_authority,
            required_authority,
            binding_blake3,
        })
    }

    pub const fn capability_blake3(&self) -> [u8; 32] {
        self.capability_blake3
    }

    pub const fn authority(&self) -> KernelProofAuthority {
        self.authority
    }

    pub const fn required_authority(&self) -> KernelProofAuthority {
        self.required_authority
    }

    pub const fn binding_blake3(&self) -> [u8; 32] {
        self.binding_blake3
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
        let checker = [0x55u8; 32];
        let bridge_thm = thm("region_to_native_bridge");
        let bridge_rule = TrustedBridgeRule::full_transfer(
            BridgedSourceModel::NobleRegionMachine,
            AdmittedTargetModel::X86_64NativeAdmitted,
            bridge_thm.statement_blake3(),
        )
        .expect("trusted bridge rule");
        let policy = ConsumerAdmissionPolicy::strict(checker)
            .expect("strict policy")
            .with_trusted_bridge(bridge_rule);
        let auth = policy
            .mint_verified_authority([0x77u8; 32])
            .expect("minted consumer authority");
        let ids = EvidenceIdentities {
            kernel_name: "noble_levenshtein".to_string(),
            artifact_blake3: [0x33u8; 32],
            source_ssa_blake3: [0x44u8; 32],
            spec_id: Some(spec_id),
            checker_digest: checker,
            statement_authority: auth,
        };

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
            bridge_theorem: bridge_thm,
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
        let checker = [0x55u8; 32];
        let policy = ConsumerAdmissionPolicy::strict(checker).expect("strict policy");
        let auth = policy
            .mint_verified_authority([0x77u8; 32])
            .expect("minted consumer authority");
        let ids = EvidenceIdentities {
            kernel_name: "k".to_string(),
            artifact_blake3: [0x33u8; 32],
            source_ssa_blake3: [0x44u8; 32],
            spec_id: Some(spec_id),
            checker_digest: checker,
            statement_authority: auth,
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

    #[test]
    fn p0_theorem_ref_untrusted_bridge_bounded_domain_and_stack_model_rejected() {
        // 1. TheoremRef rejects zero digest, empty, whitespace, control, non-ASCII.
        assert_eq!(
            TheoremRef::new("NobleTest", "thm", [0u8; 32])
                .expect_err("zero digest")
                .code,
            E_THEOREM_REF_INVALID
        );
        assert_eq!(
            TheoremRef::new("Noble Test", "thm", [0x11u8; 32])
                .expect_err("whitespace module")
                .code,
            E_THEOREM_REF_INVALID
        );
        assert_eq!(
            TheoremRef::new("NobleTest", "thm\n", [0x11u8; 32])
                .expect_err("control char")
                .code,
            E_THEOREM_REF_INVALID
        );
        assert_eq!(
            TheoremRef::new("NobleTest", "théorem", [0x11u8; 32])
                .expect_err("non-ascii")
                .code,
            E_THEOREM_REF_INVALID
        );

        // 2. Policy rejects all-zero checker digest.
        assert_eq!(
            ConsumerAdmissionPolicy::strict([0u8; 32])
                .expect_err("zero checker digest")
                .code,
            E_POLICY_CHECKER_DIGEST_REQUIRED
        );

        // 3. Untrusted BridgedToAdmitted rejected, and partial bridge missing properties rejected.
        let checker = [0x99u8; 32];
        let spec_id = [0x22u8; 32];
        let strict_pol = ConsumerAdmissionPolicy::strict(checker).expect("strict");
        let auth = strict_pol
            .mint_verified_authority([0xAAu8; 32])
            .expect("auth");
        let ids = EvidenceIdentities {
            kernel_name: "k".to_string(),
            artifact_blake3: [0x33u8; 32],
            source_ssa_blake3: [0x44u8; 32],
            spec_id: Some(spec_id),
            checker_digest: checker,
            statement_authority: auth,
        };
        let bridge_thm = thm("forged_bridge");
        let bridged_model = ExecutionModel::BridgedToAdmitted {
            source_model: BridgedSourceModel::NobleRegionMachine,
            target_model: AdmittedTargetModel::X86_64NativeAdmitted,
            bridge_theorem: bridge_thm.clone(),
        };
        assert!(!bridged_model.matches_bound_model(&ExecutionModel::X86_64NativeAdmitted, None));

        let bridged_ev = ResearchEvidence::new(
            ids.clone(),
            bridged_model.clone(),
            ProofScope::UnboundedSymbolic,
            sound_meta(),
            full_props(bridged_model.clone(), spec_id),
        )
        .expect("structural research evidence");
        assert_eq!(
            strict_pol
                .authorize(&bridged_ev, ReleaseProfile::CompilationVerified)
                .expect_err("untrusted bridge must fail")
                .code,
            E_ADMISSION_UNTRUSTED_BRIDGE
        );

        // Bridge registered with only ReturnValue fails missing required properties.
        let mut partial_props = BTreeSet::new();
        partial_props.insert(BridgeTransferredProperty::ReturnValue);
        let partial_rule = TrustedBridgeRule::new(
            BridgedSourceModel::NobleRegionMachine,
            AdmittedTargetModel::X86_64NativeAdmitted,
            bridge_thm.statement_blake3(),
            partial_props,
        )
        .expect("partial rule");
        let partial_pol = strict_pol.clone().with_trusted_bridge(partial_rule);
        assert_eq!(
            partial_pol
                .authorize(&bridged_ev, ReleaseProfile::CompilationVerified)
                .expect_err("bridge missing required properties")
                .code,
            E_ADMISSION_BRIDGE_PROPERTY_NOT_TRANSFERRED
        );

        // 4. ProofScope::BoundedDomain rejected on all release profiles by default.
        let bounded_ev = ResearchEvidence::new(
            ids.clone(),
            ExecutionModel::X86_64NativeAdmitted,
            ProofScope::BoundedDomain {
                max_input_measure: 64,
            },
            sound_meta(),
            full_props(ExecutionModel::X86_64NativeAdmitted, spec_id),
        )
        .expect("bounded research evidence");
        assert_eq!(
            strict_pol
                .authorize(&bounded_ev, ReleaseProfile::CompilationVerified)
                .expect_err("bounded domain rejected by default")
                .code,
            E_ADMISSION_BOUNDED_DOMAIN_REJECTED
        );
        let mut opt_in = strict_pol.clone();
        opt_in.allow_bounded_domain = true;
        opt_in.allowed_bounded_domain = Some(64);
        assert!(opt_in
            .authorize(&bounded_ev, ReleaseProfile::CompilationVerified)
            .is_ok());

        // 5. NobleRegionMachine stack_bound rejected from admitted/bridged models.
        let mut bad_stack = full_props(ExecutionModel::X86_64NativeAdmitted, spec_id);
        bad_stack.final_memory.stack_bound =
            PropertyStatus::Established(sample_stack_bound(ExecutionModel::NobleRegionMachine));
        assert_eq!(
            ResearchEvidence::new(
                ids,
                ExecutionModel::X86_64NativeAdmitted,
                ProofScope::UnboundedSymbolic,
                sound_meta(),
                bad_stack,
            )
            .expect_err("NobleRegionMachine stack_bound rejected")
            .code,
            E_ADMISSION_STACK_BOUND_MODEL_MISMATCH
        );
    }

    #[test]
    fn verus_admission_core_gates_all_profiles_and_secret_leakage_policy() {
        let checker = [0x66u8; 32];
        let spec_id = [0x77u8; 32];
        let mut policy = ConsumerAdmissionPolicy::strict(checker).expect("strict policy");
        policy.required_pinned_spec_id = Some(spec_id);
        policy.required_leakage_policy = Some(LeakagePolicyKind::ConstantTimeFullMicroarchFence);

        let ids = EvidenceIdentities {
            kernel_name: "ct_chacha".to_string(),
            artifact_blake3: [0x11u8; 32],
            source_ssa_blake3: [0x22u8; 32],
            spec_id: Some(spec_id),
            checker_digest: checker,
            statement_authority: policy
                .mint_verified_authority([0x33u8; 32])
                .expect("consumer authority"),
        };

        let mut props = full_props(ExecutionModel::X86_64NativeAdmitted, spec_id);
        props.leakage = Some(LeakagePolicyEvidence {
            policy: LeakagePolicyKind::ConstantTimeFullMicroarchFence,
            theorem_ref: TheoremRef::new("NobleTest", "Noble.ct_fence", [0x91u8; 32])
                .expect("valid ct_fence theorem ref"),
        });
        let full_ev = ResearchEvidence::new(
            ids.clone(),
            ExecutionModel::X86_64NativeAdmitted,
            ProofScope::UnboundedSymbolic,
            sound_meta(),
            props.clone(),
        )
        .expect("full secret-handling evidence");

        for prof in [
            ReleaseProfile::CompilationVerified,
            ReleaseProfile::SpecVerified,
            ReleaseProfile::CallableCallee,
            ReleaseProfile::SecretHandlingExecution,
        ] {
            assert!(policy.authorize(&full_ev, prof).is_ok());
        }

        // Weaker leakage policy rejected on SecretHandlingExecution via Verus admission_core.
        let mut weak_props = props;
        weak_props.leakage = Some(LeakagePolicyEvidence {
            policy: LeakagePolicyKind::ConstantTimeControlAndAddress,
            theorem_ref: TheoremRef::new("NobleTest", "Noble.ct_weak", [0x92u8; 32])
                .expect("valid ct_weak theorem ref"),
        });
        let weak_ev = ResearchEvidence::new(
            ids,
            ExecutionModel::X86_64NativeAdmitted,
            ProofScope::UnboundedSymbolic,
            sound_meta(),
            weak_props,
        )
        .expect("weak leakage research evidence");
        assert_eq!(
            policy
                .authorize(&weak_ev, ReleaseProfile::SecretHandlingExecution)
                .expect_err("weaker leakage policy must fail closed")
                .code,
            E_ADMISSION_LEAKAGE_POLICY_MISMATCH
        );
    }

    #[test]
    fn kernel_proof_authority_non_downgrade_fail_closed() {
        let standalone = KernelProofAuthority::StandaloneNoStdMechanizedKernel;
        let hosted = KernelProofAuthority::HostedMultiKernelWithNoStd;

        // Strict round-trip parsing and unknown/prototype rejection.
        assert_eq!(
            KernelProofAuthority::parse_strict(standalone.as_str()),
            Ok(standalone)
        );
        assert_eq!(
            KernelProofAuthority::parse_strict(hosted.as_str()),
            Ok(hosted)
        );
        assert_eq!(
            KernelProofAuthority::parse_strict("unverified_prototype_replay")
                .expect_err("unverified prototype authority must be rejected")
                .code,
            E_EVIDENCE_INVALID_IDENTIFIER
        );
        assert!(!standalone.is_hosted_multi_kernel());
        assert!(hosted.is_hosted_multi_kernel());
        assert_ne!(standalone.digest_blake3(), hosted.digest_blake3());

        // Monotone lattice: hosted satisfies both; standalone NEVER satisfies hosted.
        assert!(hosted.satisfies(hosted));
        assert!(hosted.satisfies(standalone));
        assert!(standalone.satisfies(standalone));
        assert!(!standalone.satisfies(hosted));
        assert_eq!(hosted.require_at_least(hosted), Ok(hosted));
        assert_eq!(hosted.require_at_least(standalone), Ok(hosted));
        assert_eq!(standalone.require_at_least(standalone), Ok(standalone));
        assert_eq!(
            standalone
                .require_at_least(hosted)
                .expect_err("downgrading hosted requirement to standalone must fail closed")
                .code,
            E_ADMISSION_KERNEL_AUTHORITY_DOWNGRADE
        );

        // KernelAuthorityBinding enforces non-downgrade on an authorized AdmissionCapability.
        let checker = [0x88u8; 32];
        let spec_id = [0x77u8; 32];
        let policy = ConsumerAdmissionPolicy::strict(checker).expect("strict policy");
        let ids = EvidenceIdentities {
            kernel_name: "nostd_verified_kernel".to_string(),
            artifact_blake3: [0x11u8; 32],
            source_ssa_blake3: [0x22u8; 32],
            spec_id: Some(spec_id),
            checker_digest: checker,
            statement_authority: policy
                .mint_verified_authority([0x33u8; 32])
                .expect("consumer authority"),
        };
        let ev = ResearchEvidence::new(
            ids,
            ExecutionModel::X86_64NativeAdmitted,
            ProofScope::UnboundedSymbolic,
            sound_meta(),
            full_props(ExecutionModel::X86_64NativeAdmitted, spec_id),
        )
        .expect("evidence");
        let cap = policy
            .authorize(&ev, ReleaseProfile::CompilationVerified)
            .expect("authorized");

        let b_hosted = KernelAuthorityBinding::bind(&cap, hosted, hosted).expect("hosted ok");
        let b_standalone =
            KernelAuthorityBinding::bind(&cap, standalone, standalone).expect("standalone ok");
        assert_eq!(b_hosted.capability_blake3(), cap.capability_blake3());
        assert_eq!(b_hosted.authority(), hosted);
        assert_eq!(b_standalone.authority(), standalone);
        assert_ne!(b_hosted.binding_blake3(), b_standalone.binding_blake3());

        let downgrade_err = KernelAuthorityBinding::bind(&cap, standalone, hosted)
            .expect_err("KernelAuthorityBinding must fail closed on authority downgrade");
        assert_eq!(downgrade_err.code, E_ADMISSION_KERNEL_AUTHORITY_DOWNGRADE);
    }

    #[test]
    fn verified_theorem_ref_from_live_nostd_kernel_replay_binds_admission_capability() {
        use crate::lean_kernel_nostd::KernelCheckLimits;
        use crate::option_b_dag::{NoStdOptionBBinding, OptionBNoStdExprAst};
        use crate::ports::NoStdLeanKernel;
        use alloc::{boxed::Box, collections::BTreeMap};

        let ndjson = concat!(
            "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"NobleEvidenceThm\"}}\n",
            "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"P\"}}\n",
            "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"h\"}}\n",
            "{\"ie\":0,\"sort\":0}\n",
            "{\"ie\":1,\"bvar\":0}\n",
            "{\"ie\":2,\"bvar\":1}\n",
            "{\"ie\":3,\"forallE\":{\"binderInfo\":\"default\",\"body\":2,\"name\":3,\"type\":1}}\n",
            "{\"ie\":4,\"forallE\":{\"binderInfo\":\"default\",\"body\":3,\"name\":2,\"type\":0}}\n",
            "{\"ie\":5,\"lam\":{\"binderInfo\":\"default\",\"body\":1,\"name\":3,\"type\":1}}\n",
            "{\"ie\":6,\"lam\":{\"binderInfo\":\"default\",\"body\":5,\"name\":2,\"type\":0}}\n",
            "{\"thm\":{\"levelParams\":[],\"name\":1,\"type\":4,\"value\":6}}\n"
        );
        let expected_stmt = OptionBNoStdExprAst::ForallE {
            ty: Box::new(OptionBNoStdExprAst::Sort(0)),
            body: Box::new(OptionBNoStdExprAst::ForallE {
                ty: Box::new(OptionBNoStdExprAst::BVar(0)),
                body: Box::new(OptionBNoStdExprAst::BVar(1)),
            }),
        };
        let binding = NoStdOptionBBinding {
            theorem_name: "NobleEvidenceThm".to_string(),
            expected_statement: expected_stmt,
            expected_defs: alloc::vec::Vec::new(),
            pinned_base_decls: BTreeMap::new(),
            protected_namespaces: alloc::vec::Vec::new(),
            max_export_bytes: 1024 * 1024,
        };
        let receipt = NoStdLeanKernel::new()
            .verify_option_b_export(ndjson.as_bytes(), &binding, &KernelCheckLimits::default_nostd())
            .expect("live CIC replay succeeds");

        let vref = VerifiedTheoremRef::from_checked_export(&receipt, "NobleProof")
            .expect("mint VerifiedTheoremRef from CheckedExportReceipt");
        assert_eq!(vref.module(), "NobleProof");
        assert_eq!(vref.theorem_name(), "NobleEvidenceThm");
        assert_eq!(vref.statement_blake3(), receipt.theorem_type_blake3());
        assert_ne!(vref.replay_digest_blake3(), [0u8; 32]);

        let tr = TheoremRef::from_checked_export(&receipt, "NobleProof")
            .expect("TheoremRef::from_checked_export");
        assert_eq!(&tr, vref.as_theorem_ref());

        let checker = [0x88u8; 32];
        let spec_id = [0x77u8; 32];
        let policy = ConsumerAdmissionPolicy::strict(checker).expect("strict policy");

        let ids_matching = EvidenceIdentities {
            kernel_name: "replay_bound_kernel".to_string(),
            artifact_blake3: [0x11u8; 32],
            source_ssa_blake3: [0x22u8; 32],
            spec_id: Some(spec_id),
            checker_digest: checker,
            statement_authority: policy
                .mint_verified_authority(vref.statement_blake3())
                .expect("consumer authority"),
        };
        let ev_matching = ResearchEvidence::new(
            ids_matching,
            ExecutionModel::X86_64NativeAdmitted,
            ProofScope::UnboundedSymbolic,
            sound_meta(),
            full_props(ExecutionModel::X86_64NativeAdmitted, spec_id),
        )
        .expect("evidence");
        let cap = AdmissionCapability::from_verified_replay(
            &policy,
            &ev_matching,
            ReleaseProfile::CompilationVerified,
            &vref,
        )
        .expect("matching VerifiedTheoremRef authorizes AdmissionCapability");
        assert_eq!(cap.profile(), ReleaseProfile::CompilationVerified);

        // Mismatched statement_authority MUST fail closed with E_THEOREM_REF_UNVERIFIED_REPLAY.
        let ids_wrong = EvidenceIdentities {
            kernel_name: "replay_bound_kernel".to_string(),
            artifact_blake3: [0x11u8; 32],
            source_ssa_blake3: [0x22u8; 32],
            spec_id: Some(spec_id),
            checker_digest: checker,
            statement_authority: policy
                .mint_verified_authority([0xEEu8; 32])
                .expect("different consumer authority"),
        };
        let ev_wrong = ResearchEvidence::new(
            ids_wrong,
            ExecutionModel::X86_64NativeAdmitted,
            ProofScope::UnboundedSymbolic,
            sound_meta(),
            full_props(ExecutionModel::X86_64NativeAdmitted, spec_id),
        )
        .expect("evidence");
        let err = AdmissionCapability::from_verified_replay(
            &policy,
            &ev_wrong,
            ReleaseProfile::CompilationVerified,
            &vref,
        )
        .expect_err("mismatched statement_blake3 must fail closed");
        assert_eq!(err.code, E_THEOREM_REF_UNVERIFIED_REPLAY);
    }
}
