//! Verus-verified Pure `#![no_std]` Zero-Dependency Evidence Custody,
//! Verified Theorem Replay Binding, and Linked-Callee DAG Composition Core.
//!
//! Shifts Noble's `noble-verify-core::{evidence, linked_admission}` TCB invariants
//! left into Verus SMT proofs (`--no-cheating`):
//! - Evidence custody & triple-kernel quorum validation
//!   ([`verify_evidence_custody_policy`] -> [`VerifiedEvidenceCustodyWitness`]):
//!   strict triple-kernel quorum (`independent_kernels >= 3`), exact 8 MiB
//!   `nanoda_bin` stack (`8_388_608`), zero unpermitted axioms, non-zero 32-byte
//!   spec/contract/abi/ssa/artifact/export/manifest digests, verification-depth
//!   monotonicity (`1 <= required_depth_rank <= observed_depth_rank <= 3`),
//!   consumer-owned statement authority, and sound adapter assumptions.
//! - Replay-backed theorem & authority binding
//!   ([`verify_theorem_replay_binding`] -> [`VerifiedTheoremBindingWitness`]):
//!   non-zero checked declaration & theorem counts, non-zero primary/secondary/
//!   statement digests, valid ASCII-graphic module & theorem identifiers, and
//!   constant-time statement-digest authority binding via `ct_eq_32`.
//! - Linked-callee DAG composition & resource-bound validation
//!   ([`verify_linked_dag_composition`] -> [`VerifiedLinkedDagCompositionWitness`]):
//!   bounded call depth (`1..=64`), zero disk-smuggled `Builtin` origins,
//!   overflow-safe callee window containment `[global_target, global_target + len) ⊆
//!   [caller_end, window_end) ⊆ [0, linked_image_len)`, overflow-safe composed stack
//!   budget, transitive ISA eligibility, transitive memory-effect composition,
//!   x86_64 `call rel32` encode/decode, call-site leakage compatibility, peak-stack
//!   binding validation, and overflow-safe `u128` polynomial dominance & evaluation.
//!
//! Single-source design: every executable function has one body annotated with
//! `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` — zero `assume`/`admit`/
//! `external_body`, zero `unsafe`, zero `#[allow]`, zero `..` struct wildcards,
//! and zero external dependencies.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::admission_core::{
    admit_policy_decision, check_nested_leakage_monotonicity, check_witness_leakage_coherence,
    AdmissionCoreError, AdmissionPolicyInput, CoreExecutionModelKind, CoreProofScope,
    CoreReleaseProfile, PROP_ABI_RESTORATION, PROP_ACCESS_SAFETY, PROP_FINAL_MEMORY, PROP_LEAKAGE,
    PROP_RESOURCE_ACCOUNTING, PROP_RETURN_VALUE, PROP_SPEC_AGREEMENT, PROP_TERMINATION,
};
#[cfg(verus_keep_ghost)]
use crate::admission_core::{
    spec_admit_policy_ok, spec_nested_leakage_monotone, spec_witness_leakage_coherent,
};
use crate::blake3_core::Blake3CoreHasher;
use crate::bound_dominance_core::{
    prove_affine_dominates_domain, prove_affine_no_u64_overflow, BoundDominanceError,
};
use crate::linked_window_core::{
    check_composed_stack_budget, check_inclusive_step_sum, validate_callee_placement_window,
    LinkedWindowError,
};
use crate::pqc_lms_core::ct_eq_32;
use crate::tcb_parsers::linked_admission_core::verify_linked_callee_window_policy;

/// Minimum required independent proof kernels for strict evidence custody (`3`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const EVIDENCE_REQUIRED_KERNELS: u8 = 3u8;

/// Mandatory strict 8 MiB `nanoda_bin` stack size (`8_388_608` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const EVIDENCE_REQUIRED_NANODA_STACK_BYTES: u64 = 8_388_608u64;

/// Minimum valid verification-depth rank (`1`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const EVIDENCE_MIN_DEPTH_RANK: u8 = 1u8;

/// Maximum valid verification-depth rank (`3`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const EVIDENCE_MAX_DEPTH_RANK: u8 = 3u8;

/// Maximum permitted linked-callee DAG nesting depth (`64`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_LINKED_GRAPH_DEPTH: usize = 64usize;

/// Canonical ISA capability bitmasks & profile masks.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ISA_MASK_BASELINE_X86_64: u32 = 1u32;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ISA_MASK_POPCNT: u32 = 2u32;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ISA_MASK_AVX2: u32 = 4u32;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ISA_MASK_BMI1: u32 = 8u32;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ISA_MASK_BMI2: u32 = 16u32;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ISA_MASK_AVX512F: u32 = 32u32;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ISA_MASK_AVX512BW: u32 = 64u32;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ISA_PROFILE_BASELINE_X86_64: u32 = 1u32;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ISA_PROFILE_AVX2: u32 = 7u32;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ISA_PROFILE_AVX512: u32 = 127u32;

/// Canonical BLAKE3 domain separators for evidence & linked admission.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const EXECUTION_MODEL_DIGEST_DOMAIN: &'static str = "noble-execution-model-digest/v1";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ADMISSION_CAPABILITY_DIGEST_DOMAIN: &'static str = "noble-admission-capability-digest/v1";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ADMISSION_SLOT_BINDING_DIGEST_DOMAIN: &'static str =
    "noble-admission-slot-binding-digest/v1";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CALLABLE_CALLEE_WITNESS_DIGEST_DOMAIN: &'static str =
    "noble-callable-callee-witness-digest/v1";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const VERIFIED_THEOREM_REF_EXPORT_DOMAIN: &'static str = "noble-verified-theorem-ref-export/v1";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const VERIFIED_THEOREM_REF_DELTA_DOMAIN: &'static str = "noble-verified-theorem-ref-delta/v1";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const LINKED_CALLEE_BINDING_DIGEST_DOMAIN: &'static str = "noble-linked-callee-binding/v1";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const LINKED_ADMISSION_DIGEST_DOMAIN: &'static str = "noble-linked-admission-graph/v1";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const LINKED_ADMISSION_BUNDLE_DIGEST_DOMAIN: &'static str = "noble-linked-admission-bundle/v1";

/// Canonical fail-closed error code constants for evidence admission (`evidence.rs`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_ADAPTER_ZEROED_STACK_ASSUMPTION: &'static str = "E_ADAPTER_ZEROED_STACK_ASSUMPTION";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_ADAPTER_VACUOUS_ENTRY_PRECONDITION: &'static str =
    "E_ADAPTER_VACUOUS_ENTRY_PRECONDITION";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_ADAPTER_UNCONSTRAINED_RESOURCE_OBSERVER: &'static str =
    "E_ADAPTER_UNCONSTRAINED_RESOURCE_OBSERVER";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_ADAPTER_WIDENED_GUARANTEE: &'static str = "E_ADAPTER_WIDENED_GUARANTEE";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_ADMISSION_BOUND_REQUIRED: &'static str = "E_ADMISSION_BOUND_REQUIRED";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_ADMISSION_MODEL_ONLY_NOT_ADMITTED: &'static str = "E_ADMISSION_MODEL_ONLY_NOT_ADMITTED";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_ADMISSION_STATEMENT_NOT_CONSUMER_OWNED: &'static str =
    "E_ADMISSION_STATEMENT_NOT_CONSUMER_OWNED";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_ADMISSION_CHECKER_DIGEST_MISMATCH: &'static str = "E_ADMISSION_CHECKER_DIGEST_MISMATCH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_ADMISSION_MISSING_RETURN_VALUE: &'static str = "E_ADMISSION_MISSING_RETURN_VALUE";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_ADMISSION_MISSING_ACCESS_SAFETY: &'static str = "E_ADMISSION_MISSING_ACCESS_SAFETY";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_ADMISSION_MISSING_ABI_RESTORATION: &'static str = "E_ADMISSION_MISSING_ABI_RESTORATION";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_ADMISSION_MISSING_TERMINATION: &'static str = "E_ADMISSION_MISSING_TERMINATION";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_ADMISSION_MISSING_SPEC_AGREEMENT: &'static str = "E_ADMISSION_MISSING_SPEC_AGREEMENT";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_ADMISSION_SPEC_ID_MISMATCH: &'static str = "E_ADMISSION_SPEC_ID_MISMATCH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_ADMISSION_INCOMPLETE_FINAL_MEMORY: &'static str = "E_ADMISSION_INCOMPLETE_FINAL_MEMORY";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_ADMISSION_MISSING_LEAKAGE_POLICY: &'static str = "E_ADMISSION_MISSING_LEAKAGE_POLICY";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_ADMISSION_LEAKAGE_POLICY_MISMATCH: &'static str = "E_ADMISSION_LEAKAGE_POLICY_MISMATCH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_ADMISSION_PROFILE_TOO_WEAK_FOR_CALLEE: &'static str =
    "E_ADMISSION_PROFILE_TOO_WEAK_FOR_CALLEE";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_EVIDENCE_BOUND_MODEL_MISMATCH: &'static str = "E_EVIDENCE_BOUND_MODEL_MISMATCH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_EVIDENCE_STACK_BOUND_WRONG_UNIT: &'static str = "E_EVIDENCE_STACK_BOUND_WRONG_UNIT";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_EVIDENCE_INVALID_IDENTIFIER: &'static str = "E_EVIDENCE_INVALID_IDENTIFIER";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_THEOREM_REF_INVALID: &'static str = "E_THEOREM_REF_INVALID";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_THEOREM_REF_UNVERIFIED_REPLAY: &'static str = "E_THEOREM_REF_UNVERIFIED_REPLAY";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_ADMISSION_UNTRUSTED_BRIDGE: &'static str = "E_ADMISSION_UNTRUSTED_BRIDGE";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_ADMISSION_BRIDGE_PROPERTY_NOT_TRANSFERRED: &'static str =
    "E_ADMISSION_BRIDGE_PROPERTY_NOT_TRANSFERRED";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_ADMISSION_BOUNDED_DOMAIN_REJECTED: &'static str = "E_ADMISSION_BOUNDED_DOMAIN_REJECTED";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_POLICY_CHECKER_DIGEST_REQUIRED: &'static str = "E_POLICY_CHECKER_DIGEST_REQUIRED";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_ADMISSION_STACK_BOUND_MODEL_MISMATCH: &'static str =
    "E_ADMISSION_STACK_BOUND_MODEL_MISMATCH";

/// Canonical fail-closed error code constants for linked admission (`linked_admission.rs`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_LINKED_LEAKAGE_SECRET_TO_PUBLIC: &'static str = "E_LINKED_LEAKAGE_SECRET_TO_PUBLIC";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_LINKED_LEAKAGE_OBSERVER_MISMATCH: &'static str = "E_LINKED_LEAKAGE_OBSERVER_MISMATCH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_LINKED_LEAKAGE_POLICY_WEAKENED: &'static str = "E_LINKED_LEAKAGE_POLICY_WEAKENED";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_LINKED_LEAKAGE_MISSING_CALLER_ARG_LABELS: &'static str =
    "E_LINKED_LEAKAGE_MISSING_CALLER_ARG_LABELS";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_LINKED_LEAKAGE_MISSING_CALLEE_CONTRACT: &'static str =
    "E_LINKED_LEAKAGE_MISSING_CALLEE_CONTRACT";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_LINKED_LEAKAGE_UNPROVEN: &'static str = "E_LINKED_LEAKAGE_UNPROVEN";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_LINKED_NESTED_PLACEMENT_OUT_OF_WINDOW: &'static str =
    "E_LINKED_NESTED_PLACEMENT_OUT_OF_WINDOW";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_LINKED_ZERO_PEAK_STACK: &'static str = "E_LINKED_ZERO_PEAK_STACK";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_LINKED_DEPENDENCY_CYCLE: &'static str = "E_LINKED_DEPENDENCY_CYCLE";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_LINKED_MISSING_CALLEE: &'static str = "E_LINKED_MISSING_CALLEE";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_LINKED_PLACEMENT_MISMATCH: &'static str = "E_LINKED_PLACEMENT_MISMATCH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_LINKED_CALLEE_SUBSTITUTION: &'static str = "E_LINKED_CALLEE_SUBSTITUTION";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_LINKED_CONTRACT_MISMATCH: &'static str = "E_LINKED_CONTRACT_MISMATCH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_LINKED_MODEL_MISMATCH: &'static str = "E_LINKED_MODEL_MISMATCH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_LINKED_CHECKER_MISMATCH: &'static str = "E_LINKED_CHECKER_MISMATCH";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_LINKED_ISA_INELIGIBLE: &'static str = "E_LINKED_ISA_INELIGIBLE";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_LINKED_STACK_BUDGET_EXCEEDED: &'static str = "E_LINKED_STACK_BUDGET_EXCEEDED";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_LINKED_TRANSITIVE_INCOMPATIBLE: &'static str = "E_LINKED_TRANSITIVE_INCOMPATIBLE";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_LINKED_INVALID_IDENTIFIER: &'static str = "E_LINKED_INVALID_IDENTIFIER";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_LINKED_BOUND_WRONG_UNIT: &'static str = "E_LINKED_BOUND_WRONG_UNIT";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_EVIDENCE_BOUND_OVERFLOW: &'static str = "E_BOUND_OVERFLOW";

/// Canonical ordered field labels for `CallerVisibleMemoryObligations`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CALLER_VISIBLE_MEM_FIELD_LABELS: [&'static str; 6] = [
    "output_bytes_match_source",
    "preservation_outside_write_footprint",
    "private_frame_extent",
    "stack_safety",
    "return_slot_integrity",
    "region_frame_disjointness",
];

/// Forbidden fake-zero `peakStackFn` stub names (ASCII bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const FORBIDDEN_PEAK_STACK_ZERO: [u8; 4] = [0x7au8, 0x65u8, 0x72u8, 0x6fu8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const FORBIDDEN_PEAK_STACK_CONST_ZERO: [u8; 10] = [
    0x63u8, 0x6fu8, 0x6eu8, 0x73u8, 0x74u8, 0x5fu8, 0x7au8, 0x65u8, 0x72u8, 0x6fu8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const FORBIDDEN_PEAK_STACK_FAKE_ZERO: [u8; 9] = [
    0x66u8, 0x61u8, 0x6bu8, 0x65u8, 0x5fu8, 0x7au8, 0x65u8, 0x72u8, 0x6fu8,
];

/// Closed leakage policy kind enum shared between evidence and linked admission.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum LeakagePolicyKind {
    ConstantTimeControlAndAddress,
    ConstantTimeFullMicroarchFence,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl LeakagePolicyKind {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn as_str(self) -> &'static str {
        match self {
            LeakagePolicyKind::ConstantTimeControlAndAddress => "ct_control_and_address",
            LeakagePolicyKind::ConstantTimeFullMicroarchFence => "ct_full_microarch_fence",
        }
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res.0 == spec_leakage_policy_rank(self) && res.1 == spec_leakage_policy_rank(self) && res.1 >= 1u8 && res.1 <= 2u8)
    )]
    pub const fn observer_and_rank(self) -> (u8, u8) {
        match self {
            LeakagePolicyKind::ConstantTimeControlAndAddress => (1u8, 1u8),
            LeakagePolicyKind::ConstantTimeFullMicroarchFence => (2u8, 2u8),
        }
    }
}

/// Closed initial stack memory assumption enum (`ArbitraryStackMem0` required).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StackInitialStateAssumption {
    ArbitraryStackMem0,
    Zeroed,
}

/// Closed resource observer kind enum (`ConcreteComputable` required).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResourceObserverKind {
    ConcreteComputable,
    ExistentialPeakOrSteps,
}

/// Closed monotone repackaging projection choice (`Keep` | `Drop`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProjectionChoice {
    Keep,
    Drop,
}

/// Monotone property projection specification across all 14 established property slots.
#[cfg_attr(verus_keep_ghost, verus_verify)]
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

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl PropertyProjection {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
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

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn as_choices(self) -> [ProjectionChoice; 14] {
        let Self {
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
        } = self;
        [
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
        ]
    }
}

/// Closed bridged source model enum.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BridgedSourceModel {
    NobleRegionMachine,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl BridgedSourceModel {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn as_str(self) -> &'static str {
        match self {
            BridgedSourceModel::NobleRegionMachine => "noble_region_machine",
        }
    }
}

/// Closed admitted native execution target model enum.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum AdmittedTargetModel {
    X86_64StoreWorld,
    X86_64RegAllocLinked,
    X86_64NativeAdmitted,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl AdmittedTargetModel {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn as_str(self) -> &'static str {
        match self {
            AdmittedTargetModel::X86_64StoreWorld => "x86_64_store_world",
            AdmittedTargetModel::X86_64RegAllocLinked => "x86_64_regalloc_linked",
            AdmittedTargetModel::X86_64NativeAdmitted => "x86_64_native_admitted",
        }
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res >= 1u8 && res <= 3u8)
    )]
    pub const fn digest_tag(self) -> u8 {
        match self {
            AdmittedTargetModel::X86_64StoreWorld => 1u8,
            AdmittedTargetModel::X86_64RegAllocLinked => 2u8,
            AdmittedTargetModel::X86_64NativeAdmitted => 3u8,
        }
    }
}

/// Closed release profile enum (`CompilationVerified < SpecVerified < CallableCallee < SecretHandlingExecution`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ReleaseProfile {
    CompilationVerified,
    SpecVerified,
    CallableCallee,
    SecretHandlingExecution,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl ReleaseProfile {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn as_str(self) -> &'static str {
        match self {
            ReleaseProfile::CompilationVerified => "compilation_verified",
            ReleaseProfile::SpecVerified => "spec_verified",
            ReleaseProfile::CallableCallee => "callable_callee",
            ReleaseProfile::SecretHandlingExecution => "secret_handling_execution",
        }
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_release_profile_to_core(self))
    )]
    pub const fn to_core(self) -> CoreReleaseProfile {
        match self {
            ReleaseProfile::CompilationVerified => CoreReleaseProfile::CompilationVerified,
            ReleaseProfile::SpecVerified => CoreReleaseProfile::SpecVerified,
            ReleaseProfile::CallableCallee => CoreReleaseProfile::CallableCallee,
            ReleaseProfile::SecretHandlingExecution => CoreReleaseProfile::SecretHandlingExecution,
        }
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res >= 1u8 && res <= 4u8)
    )]
    pub const fn rank(self) -> u8 {
        match self {
            ReleaseProfile::CompilationVerified => 1u8,
            ReleaseProfile::SpecVerified => 2u8,
            ReleaseProfile::CallableCallee => 3u8,
            ReleaseProfile::SecretHandlingExecution => 4u8,
        }
    }
}

/// Closed enum of properties transferable across a registered semantic bridge.
#[cfg_attr(verus_keep_ghost, verus_verify)]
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

/// Canonical ordered table of all 8 bridge-transferred properties (monotone prefix per profile).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ALL_BRIDGE_TRANSFERRED_PROPERTIES: [BridgeTransferredProperty; 8] = [
    BridgeTransferredProperty::ReturnValue,
    BridgeTransferredProperty::AccessSafety,
    BridgeTransferredProperty::AbiRestoration,
    BridgeTransferredProperty::Termination,
    BridgeTransferredProperty::ResourceAccounting,
    BridgeTransferredProperty::SpecAgreement,
    BridgeTransferredProperty::FinalMemory,
    BridgeTransferredProperty::Leakage,
];

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl BridgeTransferredProperty {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn as_str(self) -> &'static str {
        match self {
            BridgeTransferredProperty::ReturnValue => "return_value",
            BridgeTransferredProperty::AccessSafety => "access_safety",
            BridgeTransferredProperty::AbiRestoration => "abi_restoration",
            BridgeTransferredProperty::Termination => "termination",
            BridgeTransferredProperty::SpecAgreement => "spec_agreement",
            BridgeTransferredProperty::FinalMemory => "final_memory",
            BridgeTransferredProperty::ResourceAccounting => "resource_accounting",
            BridgeTransferredProperty::Leakage => "leakage",
        }
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_bridge_prop_bit(self) && res != 0u32)
    )]
    pub const fn bit(self) -> u32 {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((1u32 << 0u32) != 0u32) by (bit_vector);
            assert((1u32 << 1u32) != 0u32) by (bit_vector);
            assert((1u32 << 2u32) != 0u32) by (bit_vector);
            assert((1u32 << 3u32) != 0u32) by (bit_vector);
            assert((1u32 << 4u32) != 0u32) by (bit_vector);
            assert((1u32 << 5u32) != 0u32) by (bit_vector);
            assert((1u32 << 6u32) != 0u32) by (bit_vector);
            assert((1u32 << 7u32) != 0u32) by (bit_vector);
        }
        match self {
            BridgeTransferredProperty::ReturnValue => PROP_RETURN_VALUE,
            BridgeTransferredProperty::AccessSafety => PROP_ACCESS_SAFETY,
            BridgeTransferredProperty::AbiRestoration => PROP_ABI_RESTORATION,
            BridgeTransferredProperty::Termination => PROP_TERMINATION,
            BridgeTransferredProperty::SpecAgreement => PROP_SPEC_AGREEMENT,
            BridgeTransferredProperty::FinalMemory => PROP_FINAL_MEMORY,
            BridgeTransferredProperty::ResourceAccounting => PROP_RESOURCE_ACCOUNTING,
            BridgeTransferredProperty::Leakage => PROP_LEAKAGE,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn required_for_profile(p: ReleaseProfile) -> &'static [Self] {
        let len: usize = match p {
            ReleaseProfile::CompilationVerified => 5usize,
            ReleaseProfile::SpecVerified => 6usize,
            ReleaseProfile::CallableCallee => 7usize,
            ReleaseProfile::SecretHandlingExecution => 8usize,
        };
        ALL_BRIDGE_TRANSFERRED_PROPERTIES.split_at(len).0
    }
}

/// Closed proof-scope enum (`UnboundedSymbolic` vs `BoundedDomain`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CoreEvidenceProofScope {
    UnboundedSymbolic,
    BoundedDomain { max_input_measure: u64 },
}

/// Generic property establishment status (`Established(T)` | `NotEstablished`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PropertyStatus<T> {
    Established(T),
    NotEstablished,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<T> PropertyStatus<T> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn is_established(&self) -> bool {
        match self {
            PropertyStatus::Established(_) => true,
            PropertyStatus::NotEstablished => false,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn as_established(&self) -> Option<&T> {
        match self {
            PropertyStatus::Established(v) => Some(v),
            PropertyStatus::NotEstablished => None,
        }
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures
            (c == ProjectionChoice::Keep ==> res == self)
            && (c == ProjectionChoice::Drop ==> res == PropertyStatus::NotEstablished)
        )
    )]
    pub fn project_choice(self, c: ProjectionChoice) -> Self {
        match c {
            ProjectionChoice::Keep => self,
            ProjectionChoice::Drop => PropertyStatus::NotEstablished,
        }
    }
}

/// Closed builtin callee kind enum for linked admission (`1..=7`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BuiltinCalleeKind {
    Fnv1aHashU8 = 1,
    Rfc1071CksumU8 = 2,
    BytesEqAvx512 = 3,
    MemEqU8 = 4,
    RespIndexLfAvx512 = 5,
    RespCtrlScanAvx2 = 6,
    StoreWorldCallee = 7,
}

/// Complete array of all 7 canonical `BuiltinCalleeKind` variants.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ALL_BUILTIN_CALLEE_KINDS: [BuiltinCalleeKind; 7] = [
    BuiltinCalleeKind::Fnv1aHashU8,
    BuiltinCalleeKind::Rfc1071CksumU8,
    BuiltinCalleeKind::BytesEqAvx512,
    BuiltinCalleeKind::MemEqU8,
    BuiltinCalleeKind::RespIndexLfAvx512,
    BuiltinCalleeKind::RespCtrlScanAvx2,
    BuiltinCalleeKind::StoreWorldCallee,
];

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl BuiltinCalleeKind {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res >= 1u8 && res <= 7u8)
    )]
    pub const fn canonical_tag(self) -> u8 {
        match self {
            BuiltinCalleeKind::Fnv1aHashU8 => 1u8,
            BuiltinCalleeKind::Rfc1071CksumU8 => 2u8,
            BuiltinCalleeKind::BytesEqAvx512 => 3u8,
            BuiltinCalleeKind::MemEqU8 => 4u8,
            BuiltinCalleeKind::RespIndexLfAvx512 => 5u8,
            BuiltinCalleeKind::RespCtrlScanAvx2 => 6u8,
            BuiltinCalleeKind::StoreWorldCallee => 7u8,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn canonical_name(self) -> &'static str {
        match self {
            BuiltinCalleeKind::Fnv1aHashU8 => "fnv1a_hash_u8",
            BuiltinCalleeKind::Rfc1071CksumU8 => "rfc1071_cksum_u8",
            BuiltinCalleeKind::BytesEqAvx512 => "bytes_eq_avx512",
            BuiltinCalleeKind::MemEqU8 => "mem_eq_u8",
            BuiltinCalleeKind::RespIndexLfAvx512 => "resp_index_lf_avx512",
            BuiltinCalleeKind::RespCtrlScanAvx2 => "resp_ctrl_scan_avx2",
            BuiltinCalleeKind::StoreWorldCallee => "store_world_callee",
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn lean_contract_ident(self) -> &'static str {
        match self {
            BuiltinCalleeKind::Fnv1aHashU8 => "X86_64CallLinkSem.fnv1aHashU8Contract",
            BuiltinCalleeKind::Rfc1071CksumU8 => "X86_64CallLinkSem.rfc1071CksumU8Contract",
            BuiltinCalleeKind::BytesEqAvx512 => "X86_64CallLinkSem.bytesEqAvx512Contract",
            BuiltinCalleeKind::MemEqU8 => "X86_64MemEqSem.memEqU8Contract",
            BuiltinCalleeKind::RespIndexLfAvx512 => "X86_64CallLinkSem.respIndexLfAvx512Contract",
            BuiltinCalleeKind::RespCtrlScanAvx2 => "X86_64ContractSwapSem.byteClassScannerContract",
            BuiltinCalleeKind::StoreWorldCallee => "X86_64StoreWorldSem.storeWorldToCalleeContract",
        }
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures
            res == spec_default_required_isa_mask(self)
            && (res & ISA_MASK_BASELINE_X86_64) == ISA_MASK_BASELINE_X86_64
        )
    )]
    pub const fn default_required_isa_mask(self) -> u32 {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((1u32 & 1u32) == 1u32) by (bit_vector);
            assert((7u32 & 1u32) == 1u32) by (bit_vector);
            assert((97u32 & 1u32) == 1u32) by (bit_vector);
            assert((127u32 & 1u32) == 1u32) by (bit_vector);
        }
        match self {
            BuiltinCalleeKind::Fnv1aHashU8 => ISA_MASK_BASELINE_X86_64,
            BuiltinCalleeKind::Rfc1071CksumU8 => ISA_MASK_BASELINE_X86_64,
            BuiltinCalleeKind::BytesEqAvx512 => 97u32,
            BuiltinCalleeKind::MemEqU8 => ISA_MASK_BASELINE_X86_64,
            BuiltinCalleeKind::RespIndexLfAvx512 => ISA_PROFILE_AVX512,
            BuiltinCalleeKind::RespCtrlScanAvx2 => ISA_PROFILE_AVX2,
            BuiltinCalleeKind::StoreWorldCallee => ISA_MASK_BASELINE_X86_64,
        }
    }
}

/// Closed memory-effect enum for linked callers and callees (`1..=4`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum LinkedMemoryEffect {
    ReadOnly = 1,
    WritesOutOffsetsU64 = 2,
    WritesOutStatsU64 = 3,
    WritesStoreWorldMemory = 4,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl LinkedMemoryEffect {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res >= 1u8 && res <= 4u8)
    )]
    pub const fn canonical_tag(self) -> u8 {
        match self {
            LinkedMemoryEffect::ReadOnly => 1u8,
            LinkedMemoryEffect::WritesOutOffsetsU64 => 2u8,
            LinkedMemoryEffect::WritesOutStatsU64 => 3u8,
            LinkedMemoryEffect::WritesStoreWorldMemory => 4u8,
        }
    }
}

/// Closed secrecy label enum (`Public = 0` | `Secret = 1`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SecrecyLabel {
    Public = 0,
    Secret = 1,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl SecrecyLabel {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res <= 1u8)
    )]
    pub const fn canonical_tag(self) -> u8 {
        match self {
            SecrecyLabel::Public => 0u8,
            SecrecyLabel::Secret => 1u8,
        }
    }
}

/// Closed side-channel observer model enum (`0..=2`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ObserverModel {
    PublicOnly = 0,
    ControlFlowAndAddress = 1,
    FullMicroarchFence = 2,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl ObserverModel {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_observer_tag(self) && res <= 2u8)
    )]
    pub const fn canonical_tag(self) -> u8 {
        match self {
            ObserverModel::PublicOnly => 0u8,
            ObserverModel::ControlFlowAndAddress => 1u8,
            ObserverModel::FullMicroarchFence => 2u8,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn as_str(self) -> &'static str {
        match self {
            ObserverModel::PublicOnly => "public_only",
            ObserverModel::ControlFlowAndAddress => "control_flow_and_address",
            ObserverModel::FullMicroarchFence => "full_microarch_fence",
        }
    }
}

/// Borrowed zero-allocation POD view of a `TheoremRef` for Verus BLAKE3 hashing.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BorrowedTheoremRef<'a> {
    pub module: &'a str,
    pub theorem_name: &'a str,
    pub statement_blake3: [u8; 32],
}

/// Caller leakage context POD carried across linked call-graph edges.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CallerLeakageContext {
    pub observer_model: ObserverModel,
    pub required_policy: LeakagePolicyKind,
    pub allow_callee_declassification: bool,
}

/// Verified call edge POD recorded during linked-callee DAG admission.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VerifiedCallEdge {
    pub depth: usize,
    pub call_insn_offset: u64,
    pub resolved_global_target: u64,
    pub callee_import_id: [u8; 32],
    pub callee_contract_id: [u8; 32],
    pub callee_binding_blake3: [u8; 32],
    pub callee_kind: BuiltinCalleeKind,
}

/// Closed fail-closed error enum for evidence custody, theorem replay binding,
/// and linked-callee DAG composition verification.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EvidenceAdmitCoreError {
    InsufficientKernelQuorum,
    NanodaStackSizeMismatch,
    UnpermittedAxiomsPresent,
    ZeroCustodyDigest,
    InvalidDepthRank,
    DepthRankRegression,
    StatementNotConsumerOwned,
    ZeroStatementDigest,
    UnsoundAdapterMeta,
    ZeroCheckedDecls,
    ZeroCheckedTheorems,
    ZeroReplayDigest,
    InvalidTheoremIdentifier,
    InvalidGraphDepth,
    DiskSmuggledBuiltinOrigin,
    EmptyCalleeBytes,
    ZeroCalleeDigest,
    PlacementWindowInvalid,
    ComposedStackBudgetExceeded,
    IsaIneligible,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl EvidenceAdmitCoreError {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn code(self) -> &'static str {
        match self {
            EvidenceAdmitCoreError::InsufficientKernelQuorum => E_THEOREM_REF_UNVERIFIED_REPLAY,
            EvidenceAdmitCoreError::NanodaStackSizeMismatch => E_THEOREM_REF_UNVERIFIED_REPLAY,
            EvidenceAdmitCoreError::UnpermittedAxiomsPresent => E_THEOREM_REF_UNVERIFIED_REPLAY,
            EvidenceAdmitCoreError::ZeroCustodyDigest => E_POLICY_CHECKER_DIGEST_REQUIRED,
            EvidenceAdmitCoreError::InvalidDepthRank => E_ADMISSION_PROFILE_TOO_WEAK_FOR_CALLEE,
            EvidenceAdmitCoreError::DepthRankRegression => E_ADMISSION_PROFILE_TOO_WEAK_FOR_CALLEE,
            EvidenceAdmitCoreError::StatementNotConsumerOwned => {
                E_ADMISSION_STATEMENT_NOT_CONSUMER_OWNED
            }
            EvidenceAdmitCoreError::ZeroStatementDigest => E_THEOREM_REF_INVALID,
            EvidenceAdmitCoreError::UnsoundAdapterMeta => E_ADAPTER_ZEROED_STACK_ASSUMPTION,
            EvidenceAdmitCoreError::ZeroCheckedDecls => E_THEOREM_REF_UNVERIFIED_REPLAY,
            EvidenceAdmitCoreError::ZeroCheckedTheorems => E_THEOREM_REF_UNVERIFIED_REPLAY,
            EvidenceAdmitCoreError::ZeroReplayDigest => E_THEOREM_REF_UNVERIFIED_REPLAY,
            EvidenceAdmitCoreError::InvalidTheoremIdentifier => E_THEOREM_REF_INVALID,
            EvidenceAdmitCoreError::InvalidGraphDepth => E_LINKED_DEPENDENCY_CYCLE,
            EvidenceAdmitCoreError::DiskSmuggledBuiltinOrigin => E_LINKED_CALLEE_SUBSTITUTION,
            EvidenceAdmitCoreError::EmptyCalleeBytes => E_LINKED_PLACEMENT_MISMATCH,
            EvidenceAdmitCoreError::ZeroCalleeDigest => E_LINKED_CONTRACT_MISMATCH,
            EvidenceAdmitCoreError::PlacementWindowInvalid => E_LINKED_PLACEMENT_MISMATCH,
            EvidenceAdmitCoreError::ComposedStackBudgetExceeded => E_LINKED_STACK_BUDGET_EXCEEDED,
            EvidenceAdmitCoreError::IsaIneligible => E_LINKED_ISA_INELIGIBLE,
        }
    }
}

/// Complete POD input for [`verify_evidence_custody_policy`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EvidenceCustodyPolicyInput {
    pub independent_kernels: u8,
    pub nanoda_stack_size_bytes: u64,
    pub unpermitted_axiom_count: u32,
    pub spec_id: [u8; 32],
    pub contract_id: [u8; 32],
    pub abi_id: [u8; 32],
    pub ssa_blake3: [u8; 32],
    pub artifact_blake3: [u8; 32],
    pub export_blake3: [u8; 32],
    pub manifest_blake3: [u8; 32],
    pub observed_depth_rank: u8,
    pub required_depth_rank: u8,
    pub consumer_owned_statement: bool,
    pub statement_blake3: [u8; 32],
    pub stack_mem_initial: StackInitialStateAssumption,
    pub entry_precondition_inhabited: bool,
    pub resource_observer: ResourceObserverKind,
}

/// Complete POD input for [`verify_linked_dag_composition`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LinkedDagCompositionInput {
    pub depth: usize,
    pub disk_smuggled_builtin: bool,
    pub caller_end: u64,
    pub linked_image_len: u64,
    pub window_end: u64,
    pub global_target: u64,
    pub callee_len: u64,
    pub callee_bytes_blake3: [u8; 32],
    pub contract_id: [u8; 32],
    pub sw_import_id: [u8; 32],
    pub abi_id: [u8; 32],
    pub caller_frame_bytes: u64,
    pub max_callee_stack_bytes: u64,
    pub max_stack_bytes: u64,
    pub caller_isa_mask: u32,
    pub callee_isa_mask: u32,
    pub target_isa_mask: u32,
    pub caller_effect: LinkedMemoryEffect,
    pub callee_effect: LinkedMemoryEffect,
}

/// Non-forgeable private-field witness minted ONLY by [`verify_evidence_custody_policy`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::evidence_admit_core::VerifiedEvidenceCustodyWitness;
/// let _forged = VerifiedEvidenceCustodyWitness {
///     independent_kernels: 3,
///     nanoda_stack_size_bytes: 8_388_608,
///     observed_depth_rank: 3,
///     required_depth_rank: 2,
///     consumer_owned_statement: true,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::evidence_admit_core::VerifiedEvidenceCustodyWitness;
/// let _forged_weak = VerifiedEvidenceCustodyWitness {
///     independent_kernels: 1,
///     nanoda_stack_size_bytes: 0,
///     observed_depth_rank: 0,
///     required_depth_rank: 3,
///     consumer_owned_statement: false,
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedEvidenceCustodyWitness {
    independent_kernels: u8,
    nanoda_stack_size_bytes: u64,
    observed_depth_rank: u8,
    required_depth_rank: u8,
    consumer_owned_statement: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedEvidenceCustodyWitness {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_custody_witness_kernels(*self))
    )]
    pub const fn independent_kernels(&self) -> u8 {
        self.independent_kernels
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_custody_witness_nanoda_stack(*self))
    )]
    pub const fn nanoda_stack_size_bytes(&self) -> u64 {
        self.nanoda_stack_size_bytes
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_custody_witness_observed_depth(*self))
    )]
    pub const fn observed_depth_rank(&self) -> u8 {
        self.observed_depth_rank
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_custody_witness_required_depth(*self))
    )]
    pub const fn required_depth_rank(&self) -> u8 {
        self.required_depth_rank
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_custody_witness_consumer_owned(*self))
    )]
    pub const fn consumer_owned_statement(&self) -> bool {
        self.consumer_owned_statement
    }
}

/// Non-forgeable private-field witness minted ONLY by [`verify_theorem_replay_binding`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::evidence_admit_core::VerifiedTheoremBindingWitness;
/// let _forged = VerifiedTheoremBindingWitness {
///     checked_decls: 12,
///     checked_theorems: 1,
///     statement_blake3: [7u8; 32],
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::evidence_admit_core::VerifiedTheoremBindingWitness;
/// let _forged_zero = VerifiedTheoremBindingWitness {
///     checked_decls: 0,
///     checked_theorems: 0,
///     statement_blake3: [0u8; 32],
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedTheoremBindingWitness {
    checked_decls: usize,
    checked_theorems: usize,
    statement_blake3: [u8; 32],
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedTheoremBindingWitness {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_theorem_witness_decls(*self))
    )]
    pub const fn checked_decls(&self) -> usize {
        self.checked_decls
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_theorem_witness_theorems(*self))
    )]
    pub const fn checked_theorems(&self) -> usize {
        self.checked_theorems
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_theorem_witness_statement(*self))
    )]
    pub const fn statement_blake3(&self) -> [u8; 32] {
        self.statement_blake3
    }
}

/// Non-forgeable private-field witness minted ONLY by [`verify_linked_dag_composition`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::evidence_admit_core::{
///     LinkedMemoryEffect, VerifiedLinkedDagCompositionWitness,
/// };
/// let _forged = VerifiedLinkedDagCompositionWitness {
///     depth: 1,
///     composed_stack_bytes: 256,
///     effective_isa_mask: 1,
///     composed_memory_effect: LinkedMemoryEffect::ReadOnly,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::evidence_admit_core::{
///     LinkedMemoryEffect, VerifiedLinkedDagCompositionWitness,
/// };
/// let _forged_overflow = VerifiedLinkedDagCompositionWitness {
///     depth: 99,
///     composed_stack_bytes: u64::MAX,
///     effective_isa_mask: 0,
///     composed_memory_effect: LinkedMemoryEffect::WritesStoreWorldMemory,
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedLinkedDagCompositionWitness {
    depth: usize,
    composed_stack_bytes: u64,
    effective_isa_mask: u32,
    composed_memory_effect: LinkedMemoryEffect,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedLinkedDagCompositionWitness {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_dag_witness_depth(*self))
    )]
    pub const fn depth(&self) -> usize {
        self.depth
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_dag_witness_stack(*self))
    )]
    pub const fn composed_stack_bytes(&self) -> u64 {
        self.composed_stack_bytes
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_dag_witness_isa(*self))
    )]
    pub const fn effective_isa_mask(&self) -> u32 {
        self.effective_isa_mask
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_dag_witness_effect(*self))
    )]
    pub const fn composed_memory_effect(&self) -> LinkedMemoryEffect {
        self.composed_memory_effect
    }
}

#[cfg(verus_keep_ghost)]
verus! {

pub closed spec fn spec_custody_witness_kernels(w: VerifiedEvidenceCustodyWitness) -> u8 {
    w.independent_kernels
}

pub closed spec fn spec_custody_witness_nanoda_stack(w: VerifiedEvidenceCustodyWitness) -> u64 {
    w.nanoda_stack_size_bytes
}

pub closed spec fn spec_custody_witness_observed_depth(w: VerifiedEvidenceCustodyWitness) -> u8 {
    w.observed_depth_rank
}

pub closed spec fn spec_custody_witness_required_depth(w: VerifiedEvidenceCustodyWitness) -> u8 {
    w.required_depth_rank
}

pub closed spec fn spec_custody_witness_consumer_owned(w: VerifiedEvidenceCustodyWitness) -> bool {
    w.consumer_owned_statement
}

pub closed spec fn spec_theorem_witness_decls(w: VerifiedTheoremBindingWitness) -> usize {
    w.checked_decls
}

pub closed spec fn spec_theorem_witness_theorems(w: VerifiedTheoremBindingWitness) -> usize {
    w.checked_theorems
}

pub closed spec fn spec_theorem_witness_statement(w: VerifiedTheoremBindingWitness) -> [u8; 32] {
    w.statement_blake3
}

pub closed spec fn spec_dag_witness_depth(w: VerifiedLinkedDagCompositionWitness) -> usize {
    w.depth
}

pub closed spec fn spec_dag_witness_stack(w: VerifiedLinkedDagCompositionWitness) -> u64 {
    w.composed_stack_bytes
}

pub closed spec fn spec_dag_witness_isa(w: VerifiedLinkedDagCompositionWitness) -> u32 {
    w.effective_isa_mask
}

pub closed spec fn spec_dag_witness_effect(
    w: VerifiedLinkedDagCompositionWitness,
) -> LinkedMemoryEffect {
    w.composed_memory_effect
}

pub open spec fn spec_leakage_policy_rank(p: LeakagePolicyKind) -> u8 {
    match p {
        LeakagePolicyKind::ConstantTimeControlAndAddress => 1u8,
        LeakagePolicyKind::ConstantTimeFullMicroarchFence => 2u8,
    }
}

pub open spec fn spec_release_profile_to_core(p: ReleaseProfile) -> CoreReleaseProfile {
    match p {
        ReleaseProfile::CompilationVerified => CoreReleaseProfile::CompilationVerified,
        ReleaseProfile::SpecVerified => CoreReleaseProfile::SpecVerified,
        ReleaseProfile::CallableCallee => CoreReleaseProfile::CallableCallee,
        ReleaseProfile::SecretHandlingExecution => CoreReleaseProfile::SecretHandlingExecution,
    }
}

pub open spec fn spec_observer_tag(o: ObserverModel) -> u8 {
    match o {
        ObserverModel::PublicOnly => 0u8,
        ObserverModel::ControlFlowAndAddress => 1u8,
        ObserverModel::FullMicroarchFence => 2u8,
    }
}

pub open spec fn spec_bridge_prop_bit(p: BridgeTransferredProperty) -> u32 {
    match p {
        BridgeTransferredProperty::ReturnValue => PROP_RETURN_VALUE,
        BridgeTransferredProperty::AccessSafety => PROP_ACCESS_SAFETY,
        BridgeTransferredProperty::AbiRestoration => PROP_ABI_RESTORATION,
        BridgeTransferredProperty::Termination => PROP_TERMINATION,
        BridgeTransferredProperty::SpecAgreement => PROP_SPEC_AGREEMENT,
        BridgeTransferredProperty::FinalMemory => PROP_FINAL_MEMORY,
        BridgeTransferredProperty::ResourceAccounting => PROP_RESOURCE_ACCOUNTING,
        BridgeTransferredProperty::Leakage => PROP_LEAKAGE,
    }
}

pub open spec fn spec_default_required_isa_mask(kind: BuiltinCalleeKind) -> u32 {
    match kind {
        BuiltinCalleeKind::Fnv1aHashU8 => ISA_MASK_BASELINE_X86_64,
        BuiltinCalleeKind::Rfc1071CksumU8 => ISA_MASK_BASELINE_X86_64,
        BuiltinCalleeKind::BytesEqAvx512 => 97u32,
        BuiltinCalleeKind::MemEqU8 => ISA_MASK_BASELINE_X86_64,
        BuiltinCalleeKind::RespIndexLfAvx512 => ISA_PROFILE_AVX512,
        BuiltinCalleeKind::RespCtrlScanAvx2 => ISA_PROFILE_AVX2,
        BuiltinCalleeKind::StoreWorldCallee => ISA_MASK_BASELINE_X86_64,
    }
}

pub open spec fn spec_digest32_nonzero(d: Seq<u8>) -> bool {
    d.len() == 32 && exists|i: int| 0 <= i < 32 && d[i] != 0u8
}

pub open spec fn spec_ascii_graphic_bytes(s: Seq<u8>) -> bool {
    s.len() > 0 && forall|i: int| 0 <= i < s.len() ==> (0x21u8 <= s[i] && s[i] <= 0x7eu8)
}

pub open spec fn spec_ascii_lower(b: u8) -> u8 {
    if b >= 0x41u8 && b <= 0x5au8 {
        (b + 32u8) as u8
    } else {
        b
    }
}

pub open spec fn spec_eq_ignore_ascii_case(a: Seq<u8>, b: Seq<u8>) -> bool {
    a.len() == b.len()
        && forall|i: int| #![auto] 0 <= i < a.len() ==> spec_ascii_lower(a[i]) == spec_ascii_lower(b[i])
}

pub open spec fn spec_adapter_sound(
    stack_init: StackInitialStateAssumption,
    entry_pre_inhabited: bool,
    observer: ResourceObserverKind,
) -> bool {
    stack_init == StackInitialStateAssumption::ArbitraryStackMem0
        && entry_pre_inhabited
        && observer == ResourceObserverKind::ConcreteComputable
}

pub open spec fn spec_compose_memory_effect(
    caller: LinkedMemoryEffect,
    callee: LinkedMemoryEffect,
) -> LinkedMemoryEffect {
    match (caller, callee) {
        (LinkedMemoryEffect::ReadOnly, c) => c,
        (c, LinkedMemoryEffect::ReadOnly) => c,
        (LinkedMemoryEffect::WritesStoreWorldMemory, _) => {
            LinkedMemoryEffect::WritesStoreWorldMemory
        }
        (_, LinkedMemoryEffect::WritesStoreWorldMemory) => {
            LinkedMemoryEffect::WritesStoreWorldMemory
        }
        (LinkedMemoryEffect::WritesOutStatsU64, _) => LinkedMemoryEffect::WritesOutStatsU64,
        (_, LinkedMemoryEffect::WritesOutStatsU64) => LinkedMemoryEffect::WritesOutStatsU64,
        (LinkedMemoryEffect::WritesOutOffsetsU64, LinkedMemoryEffect::WritesOutOffsetsU64) => {
            LinkedMemoryEffect::WritesOutOffsetsU64
        }
    }
}

/// Complete evidence custody & triple-kernel quorum validity predicate.
pub open spec fn spec_evidence_custody_valid(input: EvidenceCustodyPolicyInput) -> bool {
    input.independent_kernels >= EVIDENCE_REQUIRED_KERNELS
        && input.nanoda_stack_size_bytes == EVIDENCE_REQUIRED_NANODA_STACK_BYTES
        && input.unpermitted_axiom_count == 0u32
        && spec_digest32_nonzero(input.spec_id@)
        && spec_digest32_nonzero(input.contract_id@)
        && spec_digest32_nonzero(input.abi_id@)
        && spec_digest32_nonzero(input.ssa_blake3@)
        && spec_digest32_nonzero(input.artifact_blake3@)
        && spec_digest32_nonzero(input.export_blake3@)
        && spec_digest32_nonzero(input.manifest_blake3@)
        && input.required_depth_rank >= EVIDENCE_MIN_DEPTH_RANK
        && input.required_depth_rank <= EVIDENCE_MAX_DEPTH_RANK
        && input.observed_depth_rank >= EVIDENCE_MIN_DEPTH_RANK
        && input.observed_depth_rank <= EVIDENCE_MAX_DEPTH_RANK
        && input.observed_depth_rank >= input.required_depth_rank
        && input.consumer_owned_statement
        && spec_digest32_nonzero(input.statement_blake3@)
        && spec_adapter_sound(
            input.stack_mem_initial,
            input.entry_precondition_inhabited,
            input.resource_observer,
        )
}

/// Complete replay-backed theorem binding validity predicate.
pub open spec fn spec_theorem_replay_binding_valid(
    checked_decls: usize,
    checked_theorems: usize,
    primary_digest: Seq<u8>,
    secondary_digest: Seq<u8>,
    statement_blake3: Seq<u8>,
    module_bytes: Seq<u8>,
    theorem_name_bytes: Seq<u8>,
) -> bool {
    checked_decls > 0usize
        && checked_theorems > 0usize
        && spec_digest32_nonzero(primary_digest)
        && spec_digest32_nonzero(secondary_digest)
        && spec_digest32_nonzero(statement_blake3)
        && spec_ascii_graphic_bytes(module_bytes)
        && spec_ascii_graphic_bytes(theorem_name_bytes)
}

/// Complete linked-callee DAG composition validity predicate.
pub open spec fn spec_linked_dag_composition_valid(input: LinkedDagCompositionInput) -> bool {
    input.depth >= 1usize
        && input.depth <= MAX_LINKED_GRAPH_DEPTH
        && !input.disk_smuggled_builtin
        && input.callee_len > 0u64
        && spec_digest32_nonzero(input.callee_bytes_blake3@)
        && spec_digest32_nonzero(input.contract_id@)
        && spec_digest32_nonzero(input.sw_import_id@)
        && spec_digest32_nonzero(input.abi_id@)
        && input.caller_end <= input.window_end
        && input.window_end <= input.linked_image_len
        && input.caller_end <= input.global_target
        && (input.global_target as int) + (input.callee_len as int) <= (input.window_end as int)
        && (input.caller_frame_bytes as int) + (input.max_callee_stack_bytes as int)
            <= (input.max_stack_bytes as int)
        && (input.target_isa_mask & (input.caller_isa_mask | input.callee_isa_mask))
            == (input.caller_isa_mask | input.callee_isa_mask)
}

/// Universal refutation: insufficient kernel quorum or wrong `nanoda_bin` stack or
/// unpermitted axioms NEVER satisfy [`spec_evidence_custody_valid`].
pub proof fn lemma_custody_quorum_stack_or_axiom_violation_rejected(
    input: EvidenceCustodyPolicyInput,
)
    requires
        input.independent_kernels < EVIDENCE_REQUIRED_KERNELS
            || input.nanoda_stack_size_bytes != EVIDENCE_REQUIRED_NANODA_STACK_BYTES
            || input.unpermitted_axiom_count != 0u32,
    ensures
        !spec_evidence_custody_valid(input),
{
}

/// Universal refutation: depth regression, non-consumer statement authority, or unsound
/// adapter assumptions NEVER satisfy [`spec_evidence_custody_valid`].
pub proof fn lemma_custody_depth_authority_or_adapter_violation_rejected(
    input: EvidenceCustodyPolicyInput,
)
    requires
        input.observed_depth_rank < input.required_depth_rank
            || !input.consumer_owned_statement
            || !spec_adapter_sound(
                input.stack_mem_initial,
                input.entry_precondition_inhabited,
                input.resource_observer,
            ),
    ensures
        !spec_evidence_custody_valid(input),
{
}

/// Universal refutation: zero checked decls/theorems or zero statement digest NEVER
/// satisfy [`spec_theorem_replay_binding_valid`].
pub proof fn lemma_theorem_replay_zero_or_invalid_rejected(
    checked_decls: usize,
    checked_theorems: usize,
    primary_digest: Seq<u8>,
    secondary_digest: Seq<u8>,
    statement_blake3: Seq<u8>,
    module_bytes: Seq<u8>,
    theorem_name_bytes: Seq<u8>,
)
    requires
        checked_decls == 0usize
            || checked_theorems == 0usize
            || !spec_digest32_nonzero(statement_blake3),
    ensures
        !spec_theorem_replay_binding_valid(
            checked_decls,
            checked_theorems,
            primary_digest,
            secondary_digest,
            statement_blake3,
            module_bytes,
            theorem_name_bytes,
        ),
{
}

/// Universal refutation: disk-smuggled `Builtin` origin, excessive depth, stack overflow,
/// or ISA ineligibility NEVER satisfy [`spec_linked_dag_composition_valid`].
pub proof fn lemma_linked_dag_smuggled_builtin_depth_stack_or_isa_rejected(
    input: LinkedDagCompositionInput,
)
    requires
        input.disk_smuggled_builtin
            || input.depth == 0usize
            || input.depth > MAX_LINKED_GRAPH_DEPTH
            || (input.caller_frame_bytes as int) + (input.max_callee_stack_bytes as int)
                > (input.max_stack_bytes as int)
            || (input.target_isa_mask & (input.caller_isa_mask | input.callee_isa_mask))
                != (input.caller_isa_mask | input.callee_isa_mask),
    ensures
        !spec_linked_dag_composition_valid(input),
{
}

/// Monotonicity of memory-effect composition: `ReadOnly` is the identity and writing
/// effects are never downgraded back to `ReadOnly`.
pub proof fn lemma_compose_memory_effect_monotone(
    caller: LinkedMemoryEffect,
    callee: LinkedMemoryEffect,
)
    ensures
        caller == LinkedMemoryEffect::ReadOnly
            ==> spec_compose_memory_effect(caller, callee) == callee,
        callee == LinkedMemoryEffect::ReadOnly
            ==> spec_compose_memory_effect(caller, callee) == caller,
        (caller != LinkedMemoryEffect::ReadOnly || callee != LinkedMemoryEffect::ReadOnly)
            ==> spec_compose_memory_effect(caller, callee) != LinkedMemoryEffect::ReadOnly,
{
}

/// Exact parameter domain subsumption predicate (`caller_dom ⊆ callee_dom`).
pub open spec fn spec_param_domain_subsumes(
    caller_min: u64,
    caller_max: u64,
    caller_has_max: bool,
    callee_min: u64,
    callee_max: u64,
    callee_has_max: bool,
) -> bool {
    caller_min >= callee_min
        && (!callee_has_max || (caller_has_max && caller_max <= callee_max))
}

/// Exact call-site secrecy-label non-downgrade predicate (no `Secret -> Public` arg).
pub open spec fn spec_no_secret_to_public_arg(
    caller_args: Seq<SecrecyLabel>,
    callee_args: Seq<SecrecyLabel>,
) -> bool {
    caller_args.len() == callee_args.len()
        && forall|i: int|
            0 <= i < caller_args.len() ==> !(caller_args[i] == SecrecyLabel::Secret
                && callee_args[i] == SecrecyLabel::Public)
}

pub open spec fn spec_has_secret_label(labels: Seq<SecrecyLabel>) -> bool {
    exists|i: int| 0 <= i < labels.len() && labels[i] == SecrecyLabel::Secret
}

} // verus!

/// Verus-verified non-zero check for 32-byte BLAKE3 digests.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res <==> spec_digest32_nonzero(d@))
)]
pub fn is_digest32_nonzero(d: &[u8; 32]) -> bool {
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= 32usize,
            forall|k: int| 0 <= k < i ==> d@[k] == 0u8,
        decreases 32usize - i,
    ))]
    while i < 32usize {
        if d[i] != 0u8 {
            return true;
        }
        i = i + 1usize;
    }
    false
}

/// Verus-verified non-empty ASCII graphic identifier check (`0x21..=0x7e`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res <==> spec_ascii_graphic_bytes(s@))
)]
pub fn is_ascii_graphic_bytes(s: &[u8]) -> bool {
    let n = s.len();
    if n == 0usize {
        return false;
    }
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == s@.len(),
            0 <= i <= n,
            forall|k: int| 0 <= k < i ==> (0x21u8 <= s@[k] && s@[k] <= 0x7eu8),
        decreases n - i,
    ))]
    while i < n {
        let b = s[i];
        if b < 0x21u8 || b > 0x7eu8 {
            return false;
        }
        i = i + 1usize;
    }
    true
}

/// Verus-verified ASCII case-insensitive byte-slice equality.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res <==> spec_eq_ignore_ascii_case(a@, b@))
)]
pub fn eq_ignore_ascii_case_bytes(a: &[u8], b: &[u8]) -> bool {
    let n = a.len();
    if n != b.len() {
        return false;
    }
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == a@.len(),
            n == b@.len(),
            0 <= i <= n,
            forall|k: int| #![auto] 0 <= k < i ==> spec_ascii_lower(a@[k]) == spec_ascii_lower(b@[k]),
        decreases n - i,
    ))]
    while i < n {
        let x = a[i];
        let y = b[i];
        let lx = if x >= 0x41u8 && x <= 0x5au8 { x + 32u8 } else { x };
        let ly = if y >= 0x41u8 && y <= 0x5au8 { y + 32u8 } else { y };
        if lx != ly {
            return false;
        }
        i = i + 1usize;
    }
    true
}

/// Verus-verified transitive memory-effect composition (`ReadOnly` is identity; writing
/// effects never downgrade back to `ReadOnly`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res == spec_compose_memory_effect(caller, callee),
            (caller != LinkedMemoryEffect::ReadOnly || callee != LinkedMemoryEffect::ReadOnly)
                ==> res != LinkedMemoryEffect::ReadOnly,
    )
)]
pub const fn compose_linked_memory_effect(
    caller: LinkedMemoryEffect,
    callee: LinkedMemoryEffect,
) -> LinkedMemoryEffect {
    match (caller, callee) {
        (LinkedMemoryEffect::ReadOnly, c) => c,
        (c, LinkedMemoryEffect::ReadOnly) => c,
        (LinkedMemoryEffect::WritesStoreWorldMemory, _) => {
            LinkedMemoryEffect::WritesStoreWorldMemory
        }
        (_, LinkedMemoryEffect::WritesStoreWorldMemory) => {
            LinkedMemoryEffect::WritesStoreWorldMemory
        }
        (LinkedMemoryEffect::WritesOutStatsU64, _) => LinkedMemoryEffect::WritesOutStatsU64,
        (_, LinkedMemoryEffect::WritesOutStatsU64) => LinkedMemoryEffect::WritesOutStatsU64,
        (LinkedMemoryEffect::WritesOutOffsetsU64, LinkedMemoryEffect::WritesOutOffsetsU64) => {
            LinkedMemoryEffect::WritesOutOffsetsU64
        }
    }
}

/// Verus-verified adapter soundness validator.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_adapter_sound(stack_init, entry_pre_inhabited, observer),
    )
)]
pub fn verify_adapter_soundness_core(
    stack_init: StackInitialStateAssumption,
    entry_pre_inhabited: bool,
    observer: ResourceObserverKind,
) -> Result<(), &'static str> {
    match stack_init {
        StackInitialStateAssumption::ArbitraryStackMem0 => {}
        StackInitialStateAssumption::Zeroed => return Err(E_ADAPTER_ZEROED_STACK_ASSUMPTION),
    }
    if !entry_pre_inhabited {
        return Err(E_ADAPTER_VACUOUS_ENTRY_PRECONDITION);
    }
    match observer {
        ResourceObserverKind::ConcreteComputable => {}
        ResourceObserverKind::ExistentialPeakOrSteps => {
            return Err(E_ADAPTER_UNCONSTRAINED_RESOURCE_OBSERVER);
        }
    }
    Ok(())
}

/// Verus-verified evidence custody & triple-kernel quorum policy validator and witness minter.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_evidence_custody_valid(*input),
            match res {
                Ok(w) => {
                    spec_evidence_custody_valid(*input)
                        && spec_custody_witness_kernels(w) == input.independent_kernels
                        && spec_custody_witness_kernels(w) >= EVIDENCE_REQUIRED_KERNELS
                        && spec_custody_witness_nanoda_stack(w)
                            == EVIDENCE_REQUIRED_NANODA_STACK_BYTES
                        && spec_custody_witness_observed_depth(w) == input.observed_depth_rank
                        && spec_custody_witness_required_depth(w) == input.required_depth_rank
                        && spec_custody_witness_observed_depth(w)
                            >= spec_custody_witness_required_depth(w)
                        && spec_custody_witness_consumer_owned(w)
                }
                Err(_) => !spec_evidence_custody_valid(*input),
            },
    )
)]
pub fn verify_evidence_custody_policy(
    input: &EvidenceCustodyPolicyInput,
) -> Result<VerifiedEvidenceCustodyWitness, EvidenceAdmitCoreError> {
    let EvidenceCustodyPolicyInput {
        independent_kernels,
        nanoda_stack_size_bytes,
        unpermitted_axiom_count,
        spec_id,
        contract_id,
        abi_id,
        ssa_blake3,
        artifact_blake3,
        export_blake3,
        manifest_blake3,
        observed_depth_rank,
        required_depth_rank,
        consumer_owned_statement,
        statement_blake3,
        stack_mem_initial,
        entry_precondition_inhabited,
        resource_observer,
    } = *input;
    if independent_kernels < EVIDENCE_REQUIRED_KERNELS {
        return Err(EvidenceAdmitCoreError::InsufficientKernelQuorum);
    }
    if nanoda_stack_size_bytes != EVIDENCE_REQUIRED_NANODA_STACK_BYTES {
        return Err(EvidenceAdmitCoreError::NanodaStackSizeMismatch);
    }
    if unpermitted_axiom_count != 0u32 {
        return Err(EvidenceAdmitCoreError::UnpermittedAxiomsPresent);
    }
    if !is_digest32_nonzero(&spec_id)
        || !is_digest32_nonzero(&contract_id)
        || !is_digest32_nonzero(&abi_id)
        || !is_digest32_nonzero(&ssa_blake3)
        || !is_digest32_nonzero(&artifact_blake3)
        || !is_digest32_nonzero(&export_blake3)
        || !is_digest32_nonzero(&manifest_blake3)
    {
        return Err(EvidenceAdmitCoreError::ZeroCustodyDigest);
    }
    if required_depth_rank < EVIDENCE_MIN_DEPTH_RANK
        || required_depth_rank > EVIDENCE_MAX_DEPTH_RANK
        || observed_depth_rank < EVIDENCE_MIN_DEPTH_RANK
        || observed_depth_rank > EVIDENCE_MAX_DEPTH_RANK
    {
        return Err(EvidenceAdmitCoreError::InvalidDepthRank);
    }
    if observed_depth_rank < required_depth_rank {
        return Err(EvidenceAdmitCoreError::DepthRankRegression);
    }
    if !consumer_owned_statement {
        return Err(EvidenceAdmitCoreError::StatementNotConsumerOwned);
    }
    if !is_digest32_nonzero(&statement_blake3) {
        return Err(EvidenceAdmitCoreError::ZeroStatementDigest);
    }
    if verify_adapter_soundness_core(
        stack_mem_initial,
        entry_precondition_inhabited,
        resource_observer,
    )
    .is_err()
    {
        return Err(EvidenceAdmitCoreError::UnsoundAdapterMeta);
    }
    Ok(VerifiedEvidenceCustodyWitness {
        independent_kernels,
        nanoda_stack_size_bytes,
        observed_depth_rank,
        required_depth_rank,
        consumer_owned_statement,
    })
}

/// Verus-verified `TheoremRef` identifier & non-zero statement-digest validator.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (
                spec_digest32_nonzero(statement_blake3@)
                && spec_ascii_graphic_bytes(module_bytes@)
                && spec_ascii_graphic_bytes(theorem_name_bytes@)
            ),
    )
)]
pub fn verify_theorem_ref_fields(
    module_bytes: &[u8],
    theorem_name_bytes: &[u8],
    statement_blake3: &[u8; 32],
) -> Result<(), &'static str> {
    if !is_digest32_nonzero(statement_blake3)
        || !is_ascii_graphic_bytes(module_bytes)
        || !is_ascii_graphic_bytes(theorem_name_bytes)
    {
        return Err(E_THEOREM_REF_INVALID);
    }
    Ok(())
}

/// Verus-verified replay-backed theorem binding validator and witness minter.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_theorem_replay_binding_valid(
                checked_decls,
                checked_theorems,
                primary_digest@,
                secondary_digest@,
                statement_blake3@,
                module_bytes@,
                theorem_name_bytes@,
            ),
            match res {
                Ok(w) => {
                    spec_theorem_replay_binding_valid(
                        checked_decls,
                        checked_theorems,
                        primary_digest@,
                        secondary_digest@,
                        statement_blake3@,
                        module_bytes@,
                        theorem_name_bytes@,
                    )
                        && spec_theorem_witness_decls(w) == checked_decls
                        && spec_theorem_witness_decls(w) > 0usize
                        && spec_theorem_witness_theorems(w) == checked_theorems
                        && spec_theorem_witness_theorems(w) > 0usize
                        && spec_theorem_witness_statement(w) == *statement_blake3
                }
                Err(_) => !spec_theorem_replay_binding_valid(
                    checked_decls,
                    checked_theorems,
                    primary_digest@,
                    secondary_digest@,
                    statement_blake3@,
                    module_bytes@,
                    theorem_name_bytes@,
                ),
            },
    )
)]
pub fn verify_theorem_replay_binding(
    checked_decls: usize,
    checked_theorems: usize,
    primary_digest: &[u8; 32],
    secondary_digest: &[u8; 32],
    statement_blake3: &[u8; 32],
    module_bytes: &[u8],
    theorem_name_bytes: &[u8],
) -> Result<VerifiedTheoremBindingWitness, EvidenceAdmitCoreError> {
    if checked_decls == 0usize {
        return Err(EvidenceAdmitCoreError::ZeroCheckedDecls);
    }
    if checked_theorems == 0usize {
        return Err(EvidenceAdmitCoreError::ZeroCheckedTheorems);
    }
    if !is_digest32_nonzero(primary_digest) || !is_digest32_nonzero(secondary_digest) {
        return Err(EvidenceAdmitCoreError::ZeroReplayDigest);
    }
    if !is_digest32_nonzero(statement_blake3) {
        return Err(EvidenceAdmitCoreError::ZeroStatementDigest);
    }
    if !is_ascii_graphic_bytes(module_bytes) || !is_ascii_graphic_bytes(theorem_name_bytes) {
        return Err(EvidenceAdmitCoreError::InvalidTheoremIdentifier);
    }
    Ok(VerifiedTheoremBindingWitness {
        checked_decls,
        checked_theorems,
        statement_blake3: *statement_blake3,
    })
}

/// Verus-verified constant-time authority statement match for `AdmissionCapability::from_verified_replay`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (
                spec_digest32_nonzero(replay_digest@)
                && spec_digest32_nonzero(theorem_stmt@)
                && theorem_stmt@ == authority_stmt@
            ),
    )
)]
pub fn verify_theorem_replay_authority_match(
    replay_digest: &[u8; 32],
    theorem_stmt: &[u8; 32],
    authority_stmt: &[u8; 32],
) -> Result<(), &'static str> {
    if !is_digest32_nonzero(replay_digest)
        || !is_digest32_nonzero(theorem_stmt)
        || !ct_eq_32(theorem_stmt, authority_stmt)
    {
        return Err(E_THEOREM_REF_UNVERIFIED_REPLAY);
    }
    Ok(())
}

/// Verus-verified total error-code mapping for [`AdmissionCoreError`].
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            (err == AdmissionCoreError::CheckerDigestRequired) ==> (res == E_POLICY_CHECKER_DIGEST_REQUIRED),
            (err == AdmissionCoreError::StatementNotConsumerOwned) ==> (res == E_ADMISSION_STATEMENT_NOT_CONSUMER_OWNED),
            (err == AdmissionCoreError::ModelNotAdmitted) ==> (res == E_ADMISSION_MODEL_ONLY_NOT_ADMITTED),
            (err == AdmissionCoreError::BoundedDomainRejected) ==> (res == E_ADMISSION_BOUNDED_DOMAIN_REJECTED),
    )
)]
pub const fn map_admission_core_error_code(err: AdmissionCoreError) -> &'static str {
    match err {
        AdmissionCoreError::CheckerDigestRequired => E_POLICY_CHECKER_DIGEST_REQUIRED,
        AdmissionCoreError::StatementNotConsumerOwned => E_ADMISSION_STATEMENT_NOT_CONSUMER_OWNED,
        AdmissionCoreError::CheckerDigestMismatch => E_ADMISSION_CHECKER_DIGEST_MISMATCH,
        AdmissionCoreError::BoundedDomainRejected => E_ADMISSION_BOUNDED_DOMAIN_REJECTED,
        AdmissionCoreError::ModelNotAdmitted => E_ADMISSION_MODEL_ONLY_NOT_ADMITTED,
        AdmissionCoreError::UntrustedBridge => E_ADMISSION_UNTRUSTED_BRIDGE,
        AdmissionCoreError::BridgePropertyNotTransferred => {
            E_ADMISSION_BRIDGE_PROPERTY_NOT_TRANSFERRED
        }
        AdmissionCoreError::BoundModelMismatch => E_EVIDENCE_BOUND_MODEL_MISMATCH,
        AdmissionCoreError::BoundRequired
        | AdmissionCoreError::BoundPlaceholderForbidden
        | AdmissionCoreError::BoundOverflow
        | AdmissionCoreError::PlaceholderSentinel => E_ADMISSION_BOUND_REQUIRED,
        AdmissionCoreError::StackBoundModelMismatch => E_ADMISSION_STACK_BOUND_MODEL_MISMATCH,
        AdmissionCoreError::MissingReturnValue => E_ADMISSION_MISSING_RETURN_VALUE,
        AdmissionCoreError::MissingAccessSafety => E_ADMISSION_MISSING_ACCESS_SAFETY,
        AdmissionCoreError::MissingAbiRestoration => E_ADMISSION_MISSING_ABI_RESTORATION,
        AdmissionCoreError::MissingTermination => E_ADMISSION_MISSING_TERMINATION,
        AdmissionCoreError::MissingSpecAgreement => E_ADMISSION_MISSING_SPEC_AGREEMENT,
        AdmissionCoreError::SpecIdMismatch => E_ADMISSION_SPEC_ID_MISMATCH,
        AdmissionCoreError::IncompleteFinalMemory => E_ADMISSION_INCOMPLETE_FINAL_MEMORY,
        AdmissionCoreError::MissingLeakagePolicy => E_ADMISSION_MISSING_LEAKAGE_POLICY,
        AdmissionCoreError::LeakageObserverMismatch
        | AdmissionCoreError::LeakagePolicyWeakened
        | AdmissionCoreError::LeakageDeclassificationEscalation => {
            E_ADMISSION_LEAKAGE_POLICY_MISMATCH
        }
    }
}

/// Verus-verified `ExecutionModel` structural & bridged compatibility check.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            (!self_is_bridged) ==> (res == exact_eq),
            (self_is_bridged && !bridge_ok) ==> !res,
            (self_is_bridged && is_stack && other_is_model_only) ==> !res,
    )
)]
pub const fn check_execution_model_compat_core(
    self_is_bridged: bool,
    self_target_tag: u8,
    other_is_model_only: bool,
    other_direct_target_tag: u8,
    exact_eq: bool,
    allow_src: bool,
    bridge_ok: bool,
    is_stack: bool,
) -> bool {
    if !self_is_bridged {
        return exact_eq;
    }
    if !bridge_ok {
        return false;
    }
    let src_allowed = allow_src && !is_stack;
    if !src_allowed && other_is_model_only {
        return false;
    }
    exact_eq
        || (other_direct_target_tag != 0u8 && other_direct_target_tag == self_target_tag)
        || (src_allowed && other_is_model_only)
}

/// Verus-verified BLAKE3 digest for `ExecutionModel` (bit-exact with `H::dom(D_EM)`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn compute_execution_model_digest_core(
    direct_tag: u8,
    bridged: bool,
    src_str: &str,
    tgt_str: &str,
    thm_mod: &str,
    thm_name: &str,
    thm_stmt: &[u8; 32],
) -> [u8; 32] {
    let mut h = Blake3CoreHasher::new();
    h.update(EXECUTION_MODEL_DIGEST_DOMAIN.as_bytes());
    h.update_byte(0u8);
    if bridged {
        h.update_byte(4u8);
        h.update(src_str.as_bytes());
        h.update_byte(0u8);
        h.update(tgt_str.as_bytes());
        h.update_byte(0u8);
        h.update_len_prefixed(thm_mod.as_bytes());
        h.update_len_prefixed(thm_name.as_bytes());
        h.update(thm_stmt);
    } else {
        h.update_byte(direct_tag);
    }
    h.finalize()
}

/// Verus-verified profile floor for `CallableCalleeWitness::from_capability`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (
                profile == ReleaseProfile::CallableCallee
                || profile == ReleaseProfile::SecretHandlingExecution
            ),
    )
)]
pub const fn check_callable_callee_profile_core(
    profile: ReleaseProfile,
) -> Result<(), &'static str> {
    match profile {
        ReleaseProfile::CallableCallee | ReleaseProfile::SecretHandlingExecution => Ok(()),
        ReleaseProfile::CompilationVerified | ReleaseProfile::SpecVerified => {
            Err(E_ADMISSION_PROFILE_TOO_WEAK_FOR_CALLEE)
        }
    }
}

/// Verus-verified linked-callee DAG composition validator and witness minter.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_linked_dag_composition_valid(*input),
            match res {
                Ok(w) => {
                    spec_linked_dag_composition_valid(*input)
                        && spec_dag_witness_depth(w) == input.depth
                        && spec_dag_witness_depth(w) >= 1usize
                        && spec_dag_witness_depth(w) <= MAX_LINKED_GRAPH_DEPTH
                        && (spec_dag_witness_stack(w) as int)
                            == (input.caller_frame_bytes as int)
                                + (input.max_callee_stack_bytes as int)
                        && spec_dag_witness_stack(w) <= input.max_stack_bytes
                        && spec_dag_witness_isa(w)
                            == (input.caller_isa_mask | input.callee_isa_mask)
                        && (input.target_isa_mask & spec_dag_witness_isa(w))
                            == spec_dag_witness_isa(w)
                        && spec_dag_witness_effect(w)
                            == spec_compose_memory_effect(
                                input.caller_effect,
                                input.callee_effect,
                            )
                }
                Err(_) => !spec_linked_dag_composition_valid(*input),
            },
    )
)]
pub fn verify_linked_dag_composition(
    input: &LinkedDagCompositionInput,
) -> Result<VerifiedLinkedDagCompositionWitness, EvidenceAdmitCoreError> {
    let LinkedDagCompositionInput {
        depth,
        disk_smuggled_builtin,
        caller_end,
        linked_image_len,
        window_end,
        global_target,
        callee_len,
        callee_bytes_blake3,
        contract_id,
        sw_import_id,
        abi_id,
        caller_frame_bytes,
        max_callee_stack_bytes,
        max_stack_bytes,
        caller_isa_mask,
        callee_isa_mask,
        target_isa_mask,
        caller_effect,
        callee_effect,
    } = *input;
    if depth == 0usize || depth > MAX_LINKED_GRAPH_DEPTH {
        return Err(EvidenceAdmitCoreError::InvalidGraphDepth);
    }
    if disk_smuggled_builtin {
        return Err(EvidenceAdmitCoreError::DiskSmuggledBuiltinOrigin);
    }
    if callee_len == 0u64 {
        return Err(EvidenceAdmitCoreError::EmptyCalleeBytes);
    }
    if !is_digest32_nonzero(&callee_bytes_blake3)
        || !is_digest32_nonzero(&contract_id)
        || !is_digest32_nonzero(&sw_import_id)
        || !is_digest32_nonzero(&abi_id)
    {
        return Err(EvidenceAdmitCoreError::ZeroCalleeDigest);
    }
    if caller_end > window_end || window_end > linked_image_len || global_target < caller_end {
        return Err(EvidenceAdmitCoreError::PlacementWindowInvalid);
    }
    let global_end = match global_target.checked_add(callee_len) {
        Some(v) => v,
        None => return Err(EvidenceAdmitCoreError::PlacementWindowInvalid),
    };
    if global_end > window_end {
        return Err(EvidenceAdmitCoreError::PlacementWindowInvalid);
    }
    let composed_stack_bytes = match caller_frame_bytes.checked_add(max_callee_stack_bytes) {
        Some(v) => v,
        None => return Err(EvidenceAdmitCoreError::ComposedStackBudgetExceeded),
    };
    if composed_stack_bytes > max_stack_bytes {
        return Err(EvidenceAdmitCoreError::ComposedStackBudgetExceeded);
    }
    let effective_isa_mask = caller_isa_mask | callee_isa_mask;
    if (target_isa_mask & effective_isa_mask) != effective_isa_mask {
        return Err(EvidenceAdmitCoreError::IsaIneligible);
    }
    let composed_memory_effect = compose_linked_memory_effect(caller_effect, callee_effect);
    Ok(VerifiedLinkedDagCompositionWitness {
        depth,
        composed_stack_bytes,
        effective_isa_mask,
        composed_memory_effect,
    })
}

/// Verus-verified `LinkedWindowError` -> canonical error code mapping.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            (err == LinkedWindowError::OutsideParentWindow && depth > 1usize)
                ==> (res == E_LINKED_NESTED_PLACEMENT_OUT_OF_WINDOW),
            (err == LinkedWindowError::OutsideParentWindow && depth <= 1usize)
                ==> (res == E_LINKED_PLACEMENT_MISMATCH),
            (err == LinkedWindowError::StackBudgetExceeded) ==> (res == stack_code),
    )
)]
pub const fn map_linked_window_error_code(
    err: LinkedWindowError,
    depth: usize,
    stack_code: &'static str,
) -> &'static str {
    match err {
        LinkedWindowError::OutsideParentWindow => {
            if depth > 1usize {
                E_LINKED_NESTED_PLACEMENT_OUT_OF_WINDOW
            } else {
                E_LINKED_PLACEMENT_MISMATCH
            }
        }
        LinkedWindowError::EmptyCallee
        | LinkedWindowError::InvalidWindowBounds
        | LinkedWindowError::TargetInsideCallerCode
        | LinkedWindowError::TargetEndOverflow
        | LinkedWindowError::TargetExceedsLinkedImage => E_LINKED_PLACEMENT_MISMATCH,
        LinkedWindowError::StackBudgetOverflow
        | LinkedWindowError::StepSumOverflow
        | LinkedWindowError::StepPlaceholderSentinel => E_EVIDENCE_BOUND_OVERFLOW,
        LinkedWindowError::StackBudgetExceeded => stack_code,
    }
}

/// Verus-verified x86_64 `call rel32` (`0xe8 <i32-le>`) decoder.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(tgt) => {
                    (o64 as int) + 5 <= (code@.len() as int)
                        && code@[o64 as int] == 0xe8u8
                        && tgt <= u64::MAX
                }
                Err(c) => c == E_LINKED_PLACEMENT_MISMATCH,
            },
    )
)]
pub fn decode_call_rel32_core(code: &[u8], o64: u64) -> Result<u64, &'static str> {
    if o64 > (usize::MAX as u64) {
        return Err(E_LINKED_PLACEMENT_MISMATCH);
    }
    let o: usize = o64 as usize;
    let end = match o.checked_add(5usize) {
        Some(v) => v,
        None => return Err(E_LINKED_PLACEMENT_MISMATCH),
    };
    if end > code.len() {
        return Err(E_LINKED_PLACEMENT_MISMATCH);
    }
    if code[o] != 0xe8u8 {
        return Err(E_LINKED_PLACEMENT_MISMATCH);
    }
    let pc = match o64.checked_add(5u64) {
        Some(v) => v,
        None => return Err(E_LINKED_PLACEMENT_MISMATCH),
    };
    let b0 = code[o + 1usize] as u32;
    let b1 = code[o + 2usize] as u32;
    let b2 = code[o + 3usize] as u32;
    let b3 = code[o + 4usize] as u32;
    let raw_u32: u32 = b0 | (b1 << 8u32) | (b2 << 16u32) | (b3 << 24u32);
    if raw_u32 < 0x8000_0000u32 {
        match pc.checked_add(raw_u32 as u64) {
            Some(tgt) => Ok(tgt),
            None => Err(E_LINKED_PLACEMENT_MISMATCH),
        }
    } else {
        let neg_mag: u64 = 0x1_0000_0000u64 - (raw_u32 as u64);
        if pc < neg_mag {
            return Err(E_LINKED_PLACEMENT_MISMATCH);
        }
        Ok(pc - neg_mag)
    }
}

/// Verus-verified x86_64 `call rel32` (`0xe8 <i32-le>`) encoder.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(enc) => {
                    enc[0] == 0xe8u8
                        && (off as int) + 5 <= (u64::MAX as int)
                        && (tgt as int) - ((off as int) + 5) >= (i32::MIN as int)
                        && (tgt as int) - ((off as int) + 5) <= (i32::MAX as int)
                }
                Err(c) => c == E_LINKED_PLACEMENT_MISMATCH,
            },
    )
)]
pub fn encode_call_rel32_core(off: u64, tgt: u64) -> Result<[u8; 5], &'static str> {
    let pc = match off.checked_add(5u64) {
        Some(v) => v,
        None => return Err(E_LINKED_PLACEMENT_MISMATCH),
    };
    let raw_u32: u32 = if tgt >= pc {
        let diff: u64 = tgt - pc;
        if diff > 0x7fff_ffffu64 {
            return Err(E_LINKED_PLACEMENT_MISMATCH);
        }
        diff as u32
    } else {
        let diff: u64 = pc - tgt;
        if diff > 0x8000_0000u64 {
            return Err(E_LINKED_PLACEMENT_MISMATCH);
        }
        (0x1_0000_0000u64 - diff) as u32
    };
    Ok([
        0xe8u8,
        (raw_u32 & 0xffu32) as u8,
        ((raw_u32 >> 8u32) & 0xffu32) as u8,
        ((raw_u32 >> 16u32) & 0xffu32) as u8,
        ((raw_u32 >> 24u32) & 0xffu32) as u8,
    ])
}

/// Verus-verified call-site leakage compatibility validator.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(out) => {
                    out == callee_out
                        && callee_obs == caller_obs
                        && caller_args@.len() == callee_args@.len()
                        && spec_no_secret_to_public_arg(caller_args@, callee_args@)
                        && spec_leakage_policy_rank(callee_policy)
                            >= spec_leakage_policy_rank(caller_req_policy)
                        && (!callee_perm_declass || caller_allow_declass)
                }
                Err(_) => true,
            },
    )
)]
pub fn verify_call_site_leakage_core(
    caller_obs: ObserverModel,
    caller_req_policy: LeakagePolicyKind,
    caller_allow_declass: bool,
    caller_args: &[SecrecyLabel],
    callee_args: &[SecrecyLabel],
    callee_out: SecrecyLabel,
    callee_perm_declass: bool,
    callee_obs: ObserverModel,
    callee_policy: LeakagePolicyKind,
    has_prov: bool,
    prov_policy: LeakagePolicyKind,
) -> Result<SecrecyLabel, &'static str> {
    if callee_obs.canonical_tag() != caller_obs.canonical_tag() {
        return Err(E_LINKED_LEAKAGE_OBSERVER_MISMATCH);
    }
    let n = caller_args.len();
    if n != callee_args.len() {
        return Err(E_LINKED_LEAKAGE_POLICY_WEAKENED);
    }
    let mut i: usize = 0usize;
    let mut any_secret = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == caller_args@.len(),
            n == callee_args@.len(),
            0 <= i <= n,
            forall|k: int|
                0 <= k < i ==> !(caller_args@[k] == SecrecyLabel::Secret
                    && callee_args@[k] == SecrecyLabel::Public),
            any_secret <==> (
                exists|k: int|
                    0 <= k < i && (caller_args@[k] == SecrecyLabel::Secret
                        || callee_args@[k] == SecrecyLabel::Secret)
            ),
        decreases n - i,
    ))]
    while i < n {
        let ca = caller_args[i];
        let ea = callee_args[i];
        if match (ca, ea) {
            (SecrecyLabel::Secret, SecrecyLabel::Public) => true,
            _ => false,
        } {
            return Err(E_LINKED_LEAKAGE_SECRET_TO_PUBLIC);
        }
        if match (ca, ea) {
            (SecrecyLabel::Secret, _) | (_, SecrecyLabel::Secret) => true,
            _ => false,
        } {
            any_secret = true;
        }
        i = i + 1usize;
    }
    let caller_rank = caller_req_policy.observer_and_rank().1;
    let callee_rank = callee_policy.observer_and_rank().1;
    let obs_is_public_only = match callee_obs {
        ObserverModel::PublicOnly => true,
        ObserverModel::ControlFlowAndAddress | ObserverModel::FullMicroarchFence => false,
    };
    let out_is_public = match callee_out {
        SecrecyLabel::Public => true,
        SecrecyLabel::Secret => false,
    };
    if (obs_is_public_only && any_secret)
        || callee_rank < caller_rank
        || (callee_perm_declass && !caller_allow_declass)
        || (any_secret && out_is_public && !callee_perm_declass)
    {
        return Err(E_LINKED_LEAKAGE_POLICY_WEAKENED);
    }
    if has_prov {
        let prov_rank = prov_policy.observer_and_rank().1;
        let req_max = if callee_rank >= caller_rank {
            callee_rank
        } else {
            caller_rank
        };
        if prov_rank < req_max {
            return Err(E_LINKED_LEAKAGE_POLICY_WEAKENED);
        }
    } else if any_secret || !obs_is_public_only {
        return Err(E_LINKED_LEAKAGE_POLICY_WEAKENED);
    }
    Ok(callee_out)
}

/// Verus-verified `PeakStackFnBinding::Concrete` validator.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(v) => {
                    v == static_peak_stack_bytes
                        && v < u64::MAX
                        && v >= witness_stack
                        && spec_ascii_graphic_bytes(fn_name@)
                        && !(v == 0u64
                            && (witness_stack > 0u64
                                || kind == BuiltinCalleeKind::StoreWorldCallee))
                }
                Err(_) => true,
            },
    )
)]
pub fn verify_peak_stack_binding_core(
    fn_name: &[u8],
    static_peak_stack_bytes: u64,
    kind: BuiltinCalleeKind,
    witness_stack: u64,
) -> Result<u64, &'static str> {
    let is_sw = match kind {
        BuiltinCalleeKind::StoreWorldCallee => true,
        _ => false,
    };
    if !is_ascii_graphic_bytes(fn_name)
        || eq_ignore_ascii_case_bytes(fn_name, &FORBIDDEN_PEAK_STACK_ZERO)
        || eq_ignore_ascii_case_bytes(fn_name, &FORBIDDEN_PEAK_STACK_CONST_ZERO)
        || eq_ignore_ascii_case_bytes(fn_name, &FORBIDDEN_PEAK_STACK_FAKE_ZERO)
        || (static_peak_stack_bytes == 0u64 && (witness_stack > 0u64 || is_sw))
    {
        return Err(E_LINKED_ZERO_PEAK_STACK);
    }
    if static_peak_stack_bytes == u64::MAX {
        return Err(E_EVIDENCE_BOUND_OVERFLOW);
    }
    if static_peak_stack_bytes < witness_stack {
        return Err(E_LINKED_STACK_BUDGET_EXCEEDED);
    }
    Ok(static_peak_stack_bytes)
}

/// Verus-verified resolved-callee binding precondition validator.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() ==> (
                !is_model_only
                && spec_digest32_nonzero(checker_digest@)
                && ids_ok
                && spec_digest32_nonzero(pre_digest@)
                && spec_digest32_nonzero(contract_id@)
                && spec_digest32_nonzero(sw_import_id@)
                && spec_digest32_nonzero(abi_id@)
                && ssa_eq
                && placed_len > 0usize
                && placed_hash_eq
                && artifact_hash_eq
                && bound_unit_ok
                && (required_isa_mask & spec_default_required_isa_mask(kind))
                    == spec_default_required_isa_mask(kind)
            ),
    )
)]
pub fn verify_resolved_callee_core(
    is_model_only: bool,
    checker_digest: &[u8; 32],
    ids_ok: bool,
    pre_digest: &[u8; 32],
    contract_id: &[u8; 32],
    sw_import_id: &[u8; 32],
    abi_id: &[u8; 32],
    ssa_eq: bool,
    placed_len: usize,
    target_offset: u64,
    placed_hash_eq: bool,
    artifact_hash_eq: bool,
    bound_unit_ok: bool,
    required_isa_mask: u32,
    kind: BuiltinCalleeKind,
) -> Result<(), &'static str> {
    if is_model_only {
        return Err(E_ADMISSION_MODEL_ONLY_NOT_ADMITTED);
    }
    if !is_digest32_nonzero(checker_digest) {
        return Err(E_LINKED_CHECKER_MISMATCH);
    }
    if !ids_ok {
        return Err(E_LINKED_INVALID_IDENTIFIER);
    }
    if !is_digest32_nonzero(pre_digest)
        || !is_digest32_nonzero(contract_id)
        || !is_digest32_nonzero(sw_import_id)
        || !is_digest32_nonzero(abi_id)
        || !ssa_eq
    {
        return Err(E_LINKED_CONTRACT_MISMATCH);
    }
    if placed_len == 0usize {
        return Err(E_LINKED_CALLEE_SUBSTITUTION);
    }
    let placed_len_u64 = match u64::try_from(placed_len) {
        Ok(v) => v,
        Err(_) => return Err(E_EVIDENCE_BOUND_OVERFLOW),
    };
    if target_offset.checked_add(placed_len_u64).is_none() {
        return Err(E_LINKED_PLACEMENT_MISMATCH);
    }
    if !placed_hash_eq || !artifact_hash_eq {
        return Err(E_LINKED_CALLEE_SUBSTITUTION);
    }
    if !bound_unit_ok {
        return Err(E_LINKED_BOUND_WRONG_UNIT);
    }
    let req_isa = kind.default_required_isa_mask();
    if (required_isa_mask & req_isa) != req_isa {
        return Err(E_LINKED_ISA_INELIGIBLE);
    }
    Ok(())
}

/// Verus-verified `ConsumerLinkedAdmissionBundle::bind` invariant validator.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (
                ssa_eq
                && spec_ok
                && artifact_eq
                && checker_eq
                && model_eq
                && bound_ok
                && (profile != ReleaseProfile::SecretHandlingExecution || leakage_checked)
            ),
    )
)]
pub fn verify_linked_bundle_binding_core(
    ssa_eq: bool,
    spec_ok: bool,
    artifact_eq: bool,
    checker_eq: bool,
    model_eq: bool,
    bound_ok: bool,
    profile: ReleaseProfile,
    leakage_checked: bool,
) -> Result<(), &'static str> {
    if !ssa_eq || !spec_ok {
        return Err(E_LINKED_CONTRACT_MISMATCH);
    }
    if !artifact_eq {
        return Err(E_LINKED_CALLEE_SUBSTITUTION);
    }
    if !checker_eq {
        return Err(E_LINKED_CHECKER_MISMATCH);
    }
    if !model_eq {
        return Err(E_LINKED_MODEL_MISMATCH);
    }
    if !bound_ok {
        return Err(E_LINKED_BOUND_WRONG_UNIT);
    }
    let is_secret_profile = match profile {
        ReleaseProfile::SecretHandlingExecution => true,
        ReleaseProfile::CompilationVerified
        | ReleaseProfile::SpecVerified
        | ReleaseProfile::CallableCallee => false,
    };
    if is_secret_profile && !leakage_checked {
        return Err(E_LINKED_LEAKAGE_POLICY_WEAKENED);
    }
    Ok(())
}

/// Verus-verified parameter domain subsumption check (`caller_dom ⊆ callee_dom`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res <==> spec_param_domain_subsumes(
                caller_min,
                caller_max,
                caller_has_max,
                callee_min,
                callee_max,
                callee_has_max,
            ),
    )
)]
pub const fn check_param_domain_subsumes(
    caller_min: u64,
    caller_max: u64,
    caller_has_max: bool,
    callee_min: u64,
    callee_max: u64,
    callee_has_max: bool,
) -> bool {
    caller_min >= callee_min && (!callee_has_max || (caller_has_max && caller_max <= callee_max))
}

/// Verus-verified overflow-safe `Option<u128>` addition for `BoundExpr` evaluation.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match (a, b, res) {
                (Some(x), Some(y), Ok(Some(z))) => (z as int) == (x as int) + (y as int),
                (Some(x), Some(y), Err(_)) => (x as int) + (y as int) > (u128::MAX as int),
                (None, _, Ok(None)) => true,
                (_, None, Ok(None)) => true,
                _ => false,
            },
    )
)]
pub fn checked_u128_add_opt(
    a: Option<u128>,
    b: Option<u128>,
) -> Result<Option<u128>, &'static str> {
    match (a, b) {
        (Some(x), Some(y)) => match x.checked_add(y) {
            Some(z) => Ok(Some(z)),
            None => Err(E_EVIDENCE_BOUND_OVERFLOW),
        },
        _ => Ok(None),
    }
}

/// Verus-verified overflow-safe `Option<u128>` multiplication (with absorbing zero).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match (a, b, res) {
                (Some(0u128), _, Ok(Some(0u128))) => true,
                (_, Some(0u128), Ok(Some(0u128))) => true,
                (Some(x), Some(y), Ok(Some(z))) => {
                    x != 0u128 && y != 0u128 && (z as int) == (x as int) * (y as int)
                }
                (Some(x), Some(y), Err(_)) => {
                    x != 0u128 && y != 0u128 && (x as int) * (y as int) > (u128::MAX as int)
                }
                (None, _, Ok(None)) => true,
                (_, None, Ok(None)) => true,
                _ => false,
            },
    )
)]
pub fn checked_u128_mul_opt(
    a: Option<u128>,
    b: Option<u128>,
) -> Result<Option<u128>, &'static str> {
    match (a, b) {
        (Some(0u128), _) | (_, Some(0u128)) => Ok(Some(0u128)),
        (Some(x), Some(y)) => match x.checked_mul(y) {
            Some(z) => Ok(Some(z)),
            None => Err(E_EVIDENCE_BOUND_OVERFLOW),
        },
        _ => Ok(None),
    }
}

/// Verus-verified monotone repackaging bitmask check: every bit set in `tgt_present_mask`
/// MUST also be set in `equal_mask` (zero widened guarantees).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> ((tgt_present_mask & equal_mask) == tgt_present_mask),
    )
)]
pub const fn check_monotone_repackage_mask(
    tgt_present_mask: u16,
    equal_mask: u16,
) -> Result<(), &'static str> {
    if (tgt_present_mask & equal_mask) != tgt_present_mask {
        return Err(E_ADAPTER_WIDENED_GUARANTEE);
    }
    Ok(())
}

/// Verus-verified polynomial monomial-wise surplus/deficit dominance check over `u128`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res ==> (
                decl_coeffs@.len() == recomp_coeffs@.len()
                && decl_coeffs@.len() == min_vals@.len()
                && decl_coeffs@.len() == max_vals@.len()
                && decl_coeffs@.len() == has_max@.len()
                && forall|i: int| #![auto]
                    0 <= i < decl_coeffs@.len() && recomp_coeffs@[i] > decl_coeffs@[i]
                        ==> has_max@[i]
            ),
    )
)]
pub fn prove_poly_surplus_deficit_core(
    decl_coeffs: &[u128],
    recomp_coeffs: &[u128],
    min_vals: &[u128],
    max_vals: &[u128],
    has_max: &[bool],
) -> bool {
    let n = decl_coeffs.len();
    if recomp_coeffs.len() != n
        || min_vals.len() != n
        || max_vals.len() != n
        || has_max.len() != n
    {
        return false;
    }
    let mut surplus: u128 = 0u128;
    let mut deficit: u128 = 0u128;
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == decl_coeffs@.len(),
            n == recomp_coeffs@.len(),
            n == min_vals@.len(),
            n == max_vals@.len(),
            n == has_max@.len(),
            0 <= i <= n,
            forall|k: int| #![auto]
                0 <= k < i && recomp_coeffs@[k] > decl_coeffs@[k] ==> has_max@[k],
        decreases n - i,
    ))]
    while i < n {
        let dm = decl_coeffs[i];
        let rm = recomp_coeffs[i];
        if dm >= rm {
            let delta = dm - rm;
            let add_term = match delta.checked_mul(min_vals[i]) {
                Some(v) => v,
                None => 0u128,
            };
            surplus = surplus.saturating_add(add_term);
        } else {
            if !has_max[i] {
                return false;
            }
            let delta = rm - dm;
            let prod = match delta.checked_mul(max_vals[i]) {
                Some(v) => v,
                None => return false,
            };
            deficit = match deficit.checked_add(prod) {
                Some(v) => v,
                None => return false,
            };
        }
        i = i + 1usize;
    }
    surplus >= deficit
}

/// Verus-verified compact `AdmissionPolicyInput` builder unpacking 8-bit property
/// establishment flags for direct invocation of [`admit_policy_decision`].
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.profile == spec_release_profile_to_core(profile),
            res.checker_digest_nonzero,
            res.checker_digest_matches == checker_digest_matches,
            res.consumer_owned_statement == consumer_owned_statement,
            res.allow_bounded_domain == allow_bounded_domain,
            res.allowed_bounded_domain == allowed_bounded_domain,
            res.model_kind == model_kind,
            res.target_model_admitted == target_model_admitted,
            res.bridge_registered == bridge_registered,
            res.bridge_transferred_mask == bridge_transferred_mask,
            res.has_proven_bound == has_proven_bound,
            res.bound_sample_value == bound_sample_value,
            res.bound_model_matches == bound_model_matches,
            res.stack_bound_model_matches == stack_bound_model_matches,
            res.has_return_value == ((prop_flags & 1u8) != 0u8),
            res.has_access_safety == ((prop_flags & 2u8) != 0u8),
            res.has_abi_restoration == ((prop_flags & 4u8) != 0u8),
            res.has_termination == ((prop_flags & 8u8) != 0u8),
            res.has_spec_agreement == ((prop_flags & 16u8) != 0u8),
            res.spec_id_matches == ((prop_flags & 32u8) != 0u8),
            res.has_complete_final_memory == ((prop_flags & 64u8) != 0u8),
            res.has_leakage_policy == ((prop_flags & 128u8) != 0u8),
            res.required_leakage_observer == required_leakage_observer,
            res.evidence_leakage_observer == evidence_leakage_observer,
            res.required_leakage_rank == required_leakage_rank,
            res.evidence_leakage_rank == evidence_leakage_rank,
    )
)]
pub fn build_admission_policy_input_core(
    profile: ReleaseProfile,
    checker_digest_matches: bool,
    consumer_owned_statement: bool,
    scope: CoreEvidenceProofScope,
    allow_bounded_domain: bool,
    allowed_bounded_domain: u64,
    model_kind: CoreExecutionModelKind,
    target_model_admitted: bool,
    bridge_registered: bool,
    bridge_transferred_mask: u32,
    has_proven_bound: bool,
    bound_sample_value: u64,
    bound_model_matches: bool,
    stack_bound_model_matches: bool,
    prop_flags: u8,
    required_leakage_observer: u8,
    evidence_leakage_observer: u8,
    required_leakage_rank: u8,
    evidence_leakage_rank: u8,
) -> AdmissionPolicyInput {
    let proof_scope = match scope {
        CoreEvidenceProofScope::UnboundedSymbolic => CoreProofScope::UnboundedSymbolic,
        CoreEvidenceProofScope::BoundedDomain { max_input_measure } => {
            CoreProofScope::BoundedDomain { max_input_measure }
        }
    };
    AdmissionPolicyInput {
        profile: profile.to_core(),
        checker_digest_nonzero: true,
        checker_digest_matches,
        consumer_owned_statement,
        proof_scope,
        allow_bounded_domain,
        allowed_bounded_domain,
        model_kind,
        target_model_admitted,
        bridge_registered,
        bridge_transferred_mask,
        has_proven_bound,
        bound_sample_value,
        bound_model_matches,
        stack_bound_model_matches,
        has_return_value: (prop_flags & 1u8) != 0u8,
        has_access_safety: (prop_flags & 2u8) != 0u8,
        has_abi_restoration: (prop_flags & 4u8) != 0u8,
        has_termination: (prop_flags & 8u8) != 0u8,
        has_spec_agreement: (prop_flags & 16u8) != 0u8,
        spec_id_matches: (prop_flags & 32u8) != 0u8,
        has_complete_final_memory: (prop_flags & 64u8) != 0u8,
        has_leakage_policy: (prop_flags & 128u8) != 0u8,
        required_leakage_observer,
        evidence_leakage_observer,
        required_leakage_rank,
        evidence_leakage_rank,
    }
}

/// Verus-verified compact evidence admission policy entrypoint delegating directly to
/// [`admit_policy_decision`] with packed 8-bit property establishment flags.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_admit_policy_ok(AdmissionPolicyInput {
                profile: spec_release_profile_to_core(profile),
                checker_digest_nonzero: true,
                checker_digest_matches,
                consumer_owned_statement,
                proof_scope: match scope {
                    CoreEvidenceProofScope::UnboundedSymbolic => CoreProofScope::UnboundedSymbolic,
                    CoreEvidenceProofScope::BoundedDomain { max_input_measure } => {
                        CoreProofScope::BoundedDomain { max_input_measure }
                    }
                },
                allow_bounded_domain,
                allowed_bounded_domain,
                model_kind,
                target_model_admitted,
                bridge_registered,
                bridge_transferred_mask,
                has_proven_bound,
                bound_sample_value,
                bound_model_matches,
                stack_bound_model_matches,
                has_return_value: (prop_flags & 1u8) != 0u8,
                has_access_safety: (prop_flags & 2u8) != 0u8,
                has_abi_restoration: (prop_flags & 4u8) != 0u8,
                has_termination: (prop_flags & 8u8) != 0u8,
                has_spec_agreement: (prop_flags & 16u8) != 0u8,
                spec_id_matches: (prop_flags & 32u8) != 0u8,
                has_complete_final_memory: (prop_flags & 64u8) != 0u8,
                has_leakage_policy: (prop_flags & 128u8) != 0u8,
                required_leakage_observer,
                evidence_leakage_observer,
                required_leakage_rank,
                evidence_leakage_rank,
            }),
    )
)]
pub fn admit_evidence_policy_core(
    profile: ReleaseProfile,
    checker_digest_matches: bool,
    consumer_owned_statement: bool,
    scope: CoreEvidenceProofScope,
    allow_bounded_domain: bool,
    allowed_bounded_domain: u64,
    model_kind: CoreExecutionModelKind,
    target_model_admitted: bool,
    bridge_registered: bool,
    bridge_transferred_mask: u32,
    has_proven_bound: bool,
    bound_sample_value: u64,
    bound_model_matches: bool,
    stack_bound_model_matches: bool,
    prop_flags: u8,
    required_leakage_observer: u8,
    evidence_leakage_observer: u8,
    required_leakage_rank: u8,
    evidence_leakage_rank: u8,
) -> Result<(), AdmissionCoreError> {
    let proof_scope = match scope {
        CoreEvidenceProofScope::UnboundedSymbolic => CoreProofScope::UnboundedSymbolic,
        CoreEvidenceProofScope::BoundedDomain { max_input_measure } => {
            CoreProofScope::BoundedDomain { max_input_measure }
        }
    };
    let input = AdmissionPolicyInput {
        profile: profile.to_core(),
        checker_digest_nonzero: true,
        checker_digest_matches,
        consumer_owned_statement,
        proof_scope,
        allow_bounded_domain,
        allowed_bounded_domain,
        model_kind,
        target_model_admitted,
        bridge_registered,
        bridge_transferred_mask,
        has_proven_bound,
        bound_sample_value,
        bound_model_matches,
        stack_bound_model_matches,
        has_return_value: (prop_flags & 1u8) != 0u8,
        has_access_safety: (prop_flags & 2u8) != 0u8,
        has_abi_restoration: (prop_flags & 4u8) != 0u8,
        has_termination: (prop_flags & 8u8) != 0u8,
        has_spec_agreement: (prop_flags & 16u8) != 0u8,
        spec_id_matches: (prop_flags & 32u8) != 0u8,
        has_complete_final_memory: (prop_flags & 64u8) != 0u8,
        has_leakage_policy: (prop_flags & 128u8) != 0u8,
        required_leakage_observer,
        evidence_leakage_observer,
        required_leakage_rank,
        evidence_leakage_rank,
    };
    admit_policy_decision(&input)
}

/// Verus-verified caller-header admission check for `ConsumerLinkedGraph::derive_and_bind`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (
                spec_ascii_graphic_bytes(caller_name@)
                && spec_ascii_graphic_bytes(bound_thm_ref@)
                && !is_model_only
                && spec_digest32_nonzero(checker_digest@)
                && consumer_owned_statement
                && spec_digest32_nonzero(statement_blake3@)
                && caller_code_len > 0usize
                && caller_code_len <= linked_image_len
            ),
    )
)]
pub fn verify_linked_caller_header_core(
    caller_name: &[u8],
    bound_thm_ref: &[u8],
    is_model_only: bool,
    checker_digest: &[u8; 32],
    consumer_owned_statement: bool,
    statement_blake3: &[u8; 32],
    caller_code_len: usize,
    linked_image_len: usize,
) -> Result<(), &'static str> {
    if !is_ascii_graphic_bytes(caller_name) || !is_ascii_graphic_bytes(bound_thm_ref) {
        return Err(E_LINKED_INVALID_IDENTIFIER);
    }
    if is_model_only {
        return Err(E_ADMISSION_MODEL_ONLY_NOT_ADMITTED);
    }
    if !is_digest32_nonzero(checker_digest) {
        return Err(E_LINKED_CHECKER_MISMATCH);
    }
    if !consumer_owned_statement || !is_digest32_nonzero(statement_blake3) {
        return Err(E_LINKED_CONTRACT_MISMATCH);
    }
    if caller_code_len == 0usize || caller_code_len > linked_image_len {
        return Err(E_LINKED_PLACEMENT_MISMATCH);
    }
    Ok(())
}

/// Verus-verified final ISA eligibility & composed stack budget gate for linked graphs.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(sbb) => {
                    (target_isa_mask & effective_isa_mask) == effective_isa_mask
                        && (sbb as int) == (caller_frame_bytes as int) + (max_callee_stack as int)
                        && sbb <= max_stack_bytes
                }
                Err(_) => true,
            },
    )
)]
pub fn verify_linked_graph_finalize_core(
    target_isa_mask: u32,
    effective_isa_mask: u32,
    caller_frame_bytes: u64,
    max_callee_stack: u64,
    max_stack_bytes: u64,
) -> Result<u64, &'static str> {
    if (target_isa_mask & effective_isa_mask) != effective_isa_mask {
        return Err(E_LINKED_ISA_INELIGIBLE);
    }
    match check_composed_stack_budget(caller_frame_bytes, max_callee_stack, max_stack_bytes) {
        Ok(v) => Ok(v),
        Err(err) => Err(map_linked_window_error_code(
            err,
            1usize,
            E_LINKED_STACK_BUDGET_EXCEEDED,
        )),
    }
}

/// Verus-verified nested callee-layout & leakage coherence check for `ResolvedLinkedCallee`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() ==> (
                kind == BuiltinCalleeKind::StoreWorldCallee
                && caller_code_len > 0usize
                && caller_code_len <= placed_len
            ),
    )
)]
pub fn verify_resolved_callee_nested_core(
    kind: BuiltinCalleeKind,
    caller_code_len: usize,
    placed_len: usize,
    nested_ctx: Option<CallerLeakageContext>,
    witness_leak: Option<LeakagePolicyKind>,
    callee_contract_leak: Option<(ObserverModel, LeakagePolicyKind, bool)>,
) -> Result<(), &'static str> {
    match kind {
        BuiltinCalleeKind::StoreWorldCallee => {}
        _ => return Err(E_LINKED_TRANSITIVE_INCOMPATIBLE),
    }
    if caller_code_len == 0usize || caller_code_len > placed_len {
        return Err(E_LINKED_PLACEMENT_MISMATCH);
    }
    if let Some(sub) = nested_ctx {
        let (has_w, w_rank) = match witness_leak {
            Some(p) => (true, p.observer_and_rank().1),
            None => (false, 0u8),
        };
        let (has_c, c_obs, c_rank, c_declass) = match callee_contract_leak {
            Some((o, p, d)) => (true, o.canonical_tag(), p.observer_and_rank().1, d),
            None => (false, 0u8, 0u8, false),
        };
        match check_witness_leakage_coherence(
            sub.observer_model.canonical_tag(),
            sub.required_policy.observer_and_rank().1,
            sub.allow_callee_declassification,
            has_w,
            w_rank,
            has_c,
            c_obs,
            c_rank,
            c_declass,
        ) {
            Ok(()) => {}
            Err(err) => return Err(map_linked_admission_core_error(err)),
        }
    }
    Ok(())
}

/// Verus-verified `AdmissionCoreError` -> linked leakage error code mapper.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            (err == AdmissionCoreError::LeakageObserverMismatch)
                <==> (res == E_LINKED_LEAKAGE_OBSERVER_MISMATCH),
    )
)]
pub const fn map_linked_admission_core_error(err: AdmissionCoreError) -> &'static str {
    match err {
        AdmissionCoreError::LeakageObserverMismatch => E_LINKED_LEAKAGE_OBSERVER_MISMATCH,
        _ => E_LINKED_LEAKAGE_POLICY_WEAKENED,
    }
}

/// Verus-verified full linked-edge placement, window policy, and DAG composition validator.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((ge, w)) => {
                    spec_dag_witness_depth(w) == depth
                        && spec_dag_witness_depth(w) >= 1usize
                        && spec_dag_witness_depth(w) <= MAX_LINKED_GRAPH_DEPTH
                        && (ge as int) == (global_target as int) + (callee_len as int)
                        && ge <= window_end
                        && window_end <= linked_image_len
                        && spec_dag_witness_isa(w) == (caller_isa_mask | callee_isa_mask)
                        && spec_dag_witness_effect(w)
                            == spec_compose_memory_effect(caller_effect, callee_effect)
                }
                Err(_) => true,
            },
    )
)]
pub fn verify_linked_edge_placement_and_dag_core(
    depth: usize,
    caller_end: u64,
    linked_image_len: u64,
    window_end: u64,
    global_target: u64,
    callee_len: u64,
    callee_bytes_blake3: &[u8; 32],
    contract_id: &[u8; 32],
    sw_import_id: &[u8; 32],
    abi_id: &[u8; 32],
    caller_isa_mask: u32,
    callee_isa_mask: u32,
    caller_effect: LinkedMemoryEffect,
    callee_effect: LinkedMemoryEffect,
) -> Result<(u64, VerifiedLinkedDagCompositionWitness), &'static str> {
    let ge = match validate_callee_placement_window(
        caller_end,
        linked_image_len,
        global_target,
        callee_len,
        caller_end,
        window_end,
    ) {
        Ok(v) => v,
        Err(err) => {
            return Err(map_linked_window_error_code(
                err,
                depth,
                E_LINKED_STACK_BUDGET_EXCEEDED,
            ));
        }
    };
    let depth_minus_1: u32 = if depth > 0usize && depth <= MAX_LINKED_GRAPH_DEPTH {
        (depth - 1usize) as u32
    } else {
        MAX_LINKED_GRAPH_DEPTH as u32
    };
    if verify_linked_callee_window_policy(
        callee_len,
        is_digest32_nonzero(callee_bytes_blake3),
        0u64,
        0u64,
        0u64,
        depth_minus_1,
        MAX_LINKED_GRAPH_DEPTH as u32,
    )
    .is_err()
    {
        return Err(E_LINKED_PLACEMENT_MISMATCH);
    }
    let dw = match verify_linked_dag_composition(&LinkedDagCompositionInput {
        depth,
        disk_smuggled_builtin: false,
        caller_end,
        linked_image_len,
        window_end,
        global_target,
        callee_len,
        callee_bytes_blake3: *callee_bytes_blake3,
        contract_id: *contract_id,
        sw_import_id: *sw_import_id,
        abi_id: *abi_id,
        caller_frame_bytes: 0u64,
        max_callee_stack_bytes: 0u64,
        max_stack_bytes: 0u64,
        caller_isa_mask,
        callee_isa_mask,
        target_isa_mask: caller_isa_mask | callee_isa_mask,
        caller_effect,
        callee_effect,
    }) {
        Ok(w) => w,
        Err(e) => return Err(e.code()),
    };
    Ok((ge, dw))
}

/// Verus-verified combined affine `u64` no-overflow & non-sentinel check.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(hi) => hi < u64::MAX,
                Err(_) => true,
            },
    )
)]
pub fn verify_affine_no_u64_ovf_core(
    c0: u128,
    coeffs: &[u128],
    maxs: &[u64],
    has_max: &[bool],
) -> Result<u64, &'static str> {
    let hi = match prove_affine_no_u64_overflow(c0, coeffs, maxs, has_max) {
        Ok(v) => v,
        Err(_) => return Err(E_EVIDENCE_BOUND_OVERFLOW),
    };
    match check_inclusive_step_sum(hi, 0u64) {
        Ok(v) => Ok(v),
        Err(err) => Err(map_linked_window_error_code(
            err,
            1usize,
            E_LINKED_STACK_BUDGET_EXCEEDED,
        )),
    }
}

/// Verus-verified BLAKE3 replay digest for `VerifiedTheoremRef::from_checked_export`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_theorem_replay_binding_valid(
                checked_decls,
                checked_theorems,
                export_blake3@,
                theorem_type_blake3@,
                theorem_type_blake3@,
                module_bytes@,
                theorem_name_bytes@,
            ),
    )
)]
pub fn verify_and_hash_export_theorem_ref_core(
    checked_decls: usize,
    checked_theorems: usize,
    export_blake3: &[u8; 32],
    theorem_type_blake3: &[u8; 32],
    module_bytes: &[u8],
    theorem_name_bytes: &[u8],
) -> Result<([u8; 32], VerifiedTheoremBindingWitness), &'static str> {
    let w = match verify_theorem_replay_binding(
        checked_decls,
        checked_theorems,
        export_blake3,
        theorem_type_blake3,
        theorem_type_blake3,
        module_bytes,
        theorem_name_bytes,
    ) {
        Ok(w) => w,
        Err(e) => return Err(e.code()),
    };
    let mut h = Blake3CoreHasher::new();
    h.update(VERIFIED_THEOREM_REF_EXPORT_DOMAIN.as_bytes());
    h.update_byte(0u8);
    h.update(export_blake3);
    h.update(theorem_type_blake3);
    h.update_u64_le(w.checked_decls() as u64);
    h.update_u64_le(w.checked_theorems() as u64);
    h.update_len_prefixed(module_bytes);
    h.update_len_prefixed(theorem_name_bytes);
    h.update(&w.statement_blake3());
    Ok((h.finalize(), w))
}

/// Verus-verified BLAKE3 replay digest for `VerifiedTheoremRef::from_binary_delta_report`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_theorem_replay_binding_valid(
                checked_decls,
                checked_theorems,
                base_closure_blake3@,
                delta_payload_blake3@,
                statement_blake3@,
                module_bytes@,
                theorem_name_bytes@,
            ),
    )
)]
pub fn verify_and_hash_delta_theorem_ref_core(
    checked_decls: usize,
    checked_theorems: usize,
    base_closure_blake3: &[u8; 32],
    delta_payload_blake3: &[u8; 32],
    meaning_closure_blake3: &[u8; 32],
    statement_blake3: &[u8; 32],
    module_bytes: &[u8],
    theorem_name_bytes: &[u8],
) -> Result<([u8; 32], VerifiedTheoremBindingWitness), &'static str> {
    let w = match verify_theorem_replay_binding(
        checked_decls,
        checked_theorems,
        base_closure_blake3,
        delta_payload_blake3,
        statement_blake3,
        module_bytes,
        theorem_name_bytes,
    ) {
        Ok(w) => w,
        Err(e) => return Err(e.code()),
    };
    let mut h = Blake3CoreHasher::new();
    h.update(VERIFIED_THEOREM_REF_DELTA_DOMAIN.as_bytes());
    h.update_byte(0u8);
    h.update(base_closure_blake3);
    h.update(delta_payload_blake3);
    h.update(meaning_closure_blake3);
    h.update(&w.statement_blake3());
    h.update_len_prefixed(module_bytes);
    h.update_len_prefixed(theorem_name_bytes);
    h.update(&w.statement_blake3());
    Ok((h.finalize(), w))
}

/// Verus-verified `CallerVisibleMemoryObligations` unit & completeness check.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (stack_unit_ok && (!require_complete || (all_six_ok && stack_present))),
    )
)]
pub const fn verify_caller_visible_mem_core(
    stack_unit_ok: bool,
    all_six_ok: bool,
    stack_present: bool,
    require_complete: bool,
) -> Result<(), &'static str> {
    if !stack_unit_ok {
        return Err(E_EVIDENCE_STACK_BOUND_WRONG_UNIT);
    }
    if require_complete && !(all_six_ok && stack_present) {
        return Err(E_ADMISSION_INCOMPLETE_FINAL_MEMORY);
    }
    Ok(())
}

/// Verus-verified `TrustedBridgeRule::new` precondition validator.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (spec_digest32_nonzero(digest@) && props_len > 0usize),
    )
)]
pub fn verify_trusted_bridge_rule_core(
    digest: &[u8; 32],
    props_len: usize,
) -> Result<(), &'static str> {
    if !is_digest32_nonzero(digest) {
        return Err(E_THEOREM_REF_INVALID);
    }
    if props_len == 0usize {
        return Err(E_ADMISSION_BRIDGE_PROPERTY_NOT_TRANSFERRED);
    }
    Ok(())
}

/// Verus-verified `ResearchEvidence::new` structural precondition validator.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (
                kernel_name_len > 0usize
                && spec_adapter_sound(stack_init, entry_pre_inhabited, observer)
                && stack_unit_ok
                && bound_model_ok
                && stack_bound_model_ok
            ),
    )
)]
pub fn verify_research_evidence_core(
    kernel_name_len: usize,
    stack_init: StackInitialStateAssumption,
    entry_pre_inhabited: bool,
    observer: ResourceObserverKind,
    stack_unit_ok: bool,
    bound_model_ok: bool,
    stack_bound_model_ok: bool,
) -> Result<(), &'static str> {
    if kernel_name_len == 0usize {
        return Err(E_EVIDENCE_INVALID_IDENTIFIER);
    }
    match verify_adapter_soundness_core(stack_init, entry_pre_inhabited, observer) {
        Ok(()) => {}
        Err(e) => return Err(e),
    }
    if !stack_unit_ok {
        return Err(E_EVIDENCE_STACK_BOUND_WRONG_UNIT);
    }
    if !bound_model_ok {
        return Err(E_EVIDENCE_BOUND_MODEL_MISMATCH);
    }
    if !stack_bound_model_ok {
        return Err(E_ADMISSION_STACK_BOUND_MODEL_MISMATCH);
    }
    Ok(())
}

/// Verus-verified `ConsumerLinkedAdmissionBundle` domain-framed BLAKE3 digest.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn hash_linked_bundle_digest_core(cap_b3: &[u8; 32], graph_b3: &[u8; 32]) -> [u8; 32] {
    let mut h = Blake3CoreHasher::new();
    h.update(LINKED_ADMISSION_BUNDLE_DIGEST_DOMAIN.as_bytes());
    h.update_byte(0u8);
    h.update(cap_b3);
    h.update(graph_b3);
    h.finalize()
}

/// Verus-verified linked-edge precondition validator (cycle, contract, model, checker, window).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (
                !ssa_cycle
                && ids_match
                && !callee_model_only
                && model_matches
                && checker_matches
                && caller_len > 0usize
                && caller_len <= window_len
            ),
    )
)]
pub const fn verify_linked_edge_preconditions_core(
    depth: usize,
    ssa_cycle: bool,
    ids_match: bool,
    callee_model_only: bool,
    model_matches: bool,
    checker_matches: bool,
    caller_len: usize,
    window_len: usize,
) -> Result<(), &'static str> {
    if ssa_cycle {
        return Err(E_LINKED_DEPENDENCY_CYCLE);
    }
    if !ids_match {
        return Err(E_LINKED_CONTRACT_MISMATCH);
    }
    if callee_model_only {
        return Err(E_ADMISSION_MODEL_ONLY_NOT_ADMITTED);
    }
    if !model_matches {
        return Err(if depth == 1usize {
            E_LINKED_MODEL_MISMATCH
        } else {
            E_LINKED_TRANSITIVE_INCOMPATIBLE
        });
    }
    if !checker_matches {
        return Err(if depth == 1usize {
            E_LINKED_CHECKER_MISMATCH
        } else {
            E_LINKED_TRANSITIVE_INCOMPATIBLE
        });
    }
    if caller_len == 0usize || caller_len > window_len {
        return Err(if depth == 1usize {
            E_LINKED_PLACEMENT_MISMATCH
        } else {
            E_LINKED_NESTED_PLACEMENT_OUT_OF_WINDOW
        });
    }
    Ok(())
}

/// Verus-verified linked-edge non-context secret-argument refusal check.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> !caller_has_secret_arg,
    )
)]
pub const fn verify_edge_unlabeled_secret_refusal_core(
    caller_has_secret_arg: bool,
    callee_has_leakage_contract: bool,
) -> Result<(), &'static str> {
    if caller_has_secret_arg {
        return Err(if !callee_has_leakage_contract {
            E_LINKED_LEAKAGE_SECRET_TO_PUBLIC
        } else {
            E_LINKED_LEAKAGE_POLICY_WEAKENED
        });
    }
    Ok(())
}

/// Verus-verified affine-dominance wrapper mapping `InvalidDomainBounds` to `E_LINKED_TRANSITIVE_INCOMPATIBLE`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(true) => {
                    decl_coeffs@.len() == recomp_coeffs@.len()
                        && decl_coeffs@.len() == mins@.len()
                        && decl_coeffs@.len() == maxs@.len()
                        && decl_coeffs@.len() == has_max@.len()
                }
                Ok(false) => true,
                Err(c) => c == E_LINKED_TRANSITIVE_INCOMPATIBLE,
            },
    )
)]
pub fn prove_affine_dominates_mapped_core(
    dc: u128,
    decl_coeffs: &[u128],
    rc: u128,
    recomp_coeffs: &[u128],
    mins: &[u64],
    maxs: &[u64],
    has_max: &[bool],
) -> Result<bool, &'static str> {
    match prove_affine_dominates_domain(dc, decl_coeffs, rc, recomp_coeffs, mins, maxs, has_max) {
        Ok(()) => Ok(true),
        Err(BoundDominanceError::InvalidDomainBounds) => Err(E_LINKED_TRANSITIVE_INCOMPATIBLE),
        Err(_) => Ok(false),
    }
}

/// Verus-verified overflow-safe `acc * base^exp` for monomial evaluation over `u128`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            exp == 0u32 ==> res == Some(acc),
            (exp > 0u32 && base == 0u64) ==> res == Some(0u128),
    )
)]
pub fn checked_u128_mul_pow(acc: u128, base: u64, exp: u32) -> Option<u128> {
    if exp == 0u32 {
        return Some(acc);
    }
    if base == 0u64 {
        return Some(0u128);
    }
    let mut p: u128 = 1u128;
    let b: u128 = base as u128;
    let mut rem: u32 = exp;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            rem <= exp,
            exp > 0u32,
            base > 0u64,
        decreases rem,
    ))]
    while rem > 0u32 {
        p = match p.checked_mul(b) {
            Some(v) => v,
            None => return None,
        };
        rem = rem - 1u32;
    }
    acc.checked_mul(p)
}

/// Verus-verified domain-framed BLAKE3 digest for `ValidatedLinkedGraph`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn hash_linked_graph_digest_core(
    caller_name: &str,
    caller_ssa: &[u8; 32],
    caller_contract: &[u8; 32],
    caller_abi: &[u8; 32],
    caller_spec: Option<[u8; 32]>,
    em_digest: &[u8; 32],
    checker_digest: &[u8; 32],
    caller_code_len: usize,
    caller_code_b3: &[u8; 32],
    linked_len: usize,
    linked_b3: &[u8; 32],
    direct_binding_b3s: &[[u8; 32]],
    topo_order: &[[u8; 32]],
    verified_edges: &[VerifiedCallEdge],
    effective_isa: u32,
    target_isa: u32,
    incl_bound_b3: &[u8; 32],
    composed_stack: u64,
    stack_bound_b3: &[u8; 32],
    max_stack: u64,
    leakage_checked: bool,
) -> [u8; 32] {
    let mut h = Blake3CoreHasher::new();
    h.update(LINKED_ADMISSION_DIGEST_DOMAIN.as_bytes());
    h.update_byte(0u8);
    h.update_len_prefixed(caller_name.as_bytes());
    h.update(caller_ssa);
    h.update(caller_contract);
    h.update(caller_abi);
    match caller_spec {
        Some(sp) => {
            h.update_byte(1u8);
            h.update(&sp);
        }
        None => {
            h.update_byte(0u8);
        }
    }
    h.update(em_digest);
    h.update(checker_digest);
    h.update_u64_le(caller_code_len as u64);
    h.update(caller_code_b3);
    h.update_u64_le(linked_len as u64);
    h.update(linked_b3);
    h.update_u64_le(direct_binding_b3s.len() as u64);
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 0 <= i <= direct_binding_b3s@.len(),
        decreases direct_binding_b3s@.len() - i,
    ))]
    while i < direct_binding_b3s.len() {
        h.update(&direct_binding_b3s[i]);
        i = i + 1usize;
    }
    h.update_u64_le(topo_order.len() as u64);
    let mut j: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 0 <= j <= topo_order@.len(),
        decreases topo_order@.len() - j,
    ))]
    while j < topo_order.len() {
        h.update(&topo_order[j]);
        j = j + 1usize;
    }
    h.update_u64_le(verified_edges.len() as u64);
    let mut k: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 0 <= k <= verified_edges@.len(),
        decreases verified_edges@.len() - k,
    ))]
    while k < verified_edges.len() {
        let e = verified_edges[k];
        h.update_u64_le(e.depth as u64);
        h.update_u64_le(e.call_insn_offset);
        h.update_u64_le(e.resolved_global_target);
        h.update(&e.callee_import_id);
        h.update(&e.callee_contract_id);
        h.update(&e.callee_binding_blake3);
        h.update_byte(e.callee_kind.canonical_tag());
        k = k + 1usize;
    }
    let ei_le: [u8; 4] = [
        (effective_isa & 0xffu32) as u8,
        ((effective_isa >> 8u32) & 0xffu32) as u8,
        ((effective_isa >> 16u32) & 0xffu32) as u8,
        ((effective_isa >> 24u32) & 0xffu32) as u8,
    ];
    let ti_le: [u8; 4] = [
        (target_isa & 0xffu32) as u8,
        ((target_isa >> 8u32) & 0xffu32) as u8,
        ((target_isa >> 16u32) & 0xffu32) as u8,
        ((target_isa >> 24u32) & 0xffu32) as u8,
    ];
    h.update(&ei_le);
    h.update(&ti_le);
    h.update(incl_bound_b3);
    h.update_u64_le(composed_stack);
    h.update(stack_bound_b3);
    h.update_u64_le(max_stack);
    h.update_byte(if leakage_checked { 1u8 } else { 0u8 });
    h.finalize()
}

/// Verus-verified domain-framed BLAKE3 prefix hasher for `ResolvedLinkedCallee`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn start_callee_binding_hasher_core<'a>(
    kind: BuiltinCalleeKind,
    memory_effect: LinkedMemoryEffect,
    arity: usize,
    lean_contract_ident: &str,
    lean_linked_callee_ident: &str,
    pre_def_name: &str,
    pre_thm: BorrowedTheoremRef<'a>,
    pre_digest: &[u8; 32],
    target_offset: u64,
    placed_b3: &[u8; 32],
    contract_id: &[u8; 32],
    sw_import_id: &[u8; 32],
    ssa_b3: &[u8; 32],
    abi_id: &[u8; 32],
    exec_fn_name: &str,
    exec_thm: BorrowedTheoremRef<'a>,
    peak_concrete: Option<(&str, BorrowedTheoremRef<'a>, u64)>,
    static_peak: u64,
    incl_bound_b3: &[u8; 32],
    em_b3: &[u8; 32],
    checker_b3: &[u8; 32],
    required_isa: u32,
) -> Blake3CoreHasher {
    let mut h = Blake3CoreHasher::new();
    h.update(LINKED_CALLEE_BINDING_DIGEST_DOMAIN.as_bytes());
    h.update_byte(0u8);
    h.update_byte(kind.canonical_tag());
    h.update_byte(memory_effect.canonical_tag());
    h.update_u64_le(arity as u64);
    h.update_len_prefixed(lean_contract_ident.as_bytes());
    h.update_len_prefixed(lean_linked_callee_ident.as_bytes());
    h.update_len_prefixed(pre_def_name.as_bytes());
    hash_borrowed_thm_core(&mut h, pre_thm);
    h.update(pre_digest);
    h.update_u64_le(target_offset);
    h.update(placed_b3);
    h.update(contract_id);
    h.update(sw_import_id);
    h.update(ssa_b3);
    h.update(abi_id);
    h.update_len_prefixed(exec_fn_name.as_bytes());
    hash_borrowed_thm_core(&mut h, exec_thm);
    match peak_concrete {
        Some((pn, pt, px)) => {
            h.update_byte(1u8);
            h.update_len_prefixed(pn.as_bytes());
            hash_borrowed_thm_core(&mut h, pt);
            h.update_u64_le(px);
        }
        None => {
            h.update_byte(0u8);
        }
    }
    h.update_u64_le(static_peak);
    h.update(incl_bound_b3);
    h.update(em_b3);
    h.update(checker_b3);
    let ri_le: [u8; 4] = [
        (required_isa & 0xffu32) as u8,
        ((required_isa >> 8u32) & 0xffu32) as u8,
        ((required_isa >> 16u32) & 0xffu32) as u8,
        ((required_isa >> 24u32) & 0xffu32) as u8,
    ];
    h.update(&ri_le);
    h
}

/// Verus-verified leakage-contract, provenance, and callee-witness tail hashing for `ResolvedLinkedCallee`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn update_callee_binding_leakage_core<'a>(
    h: &mut Blake3CoreHasher,
    lkc: Option<(
        &[SecrecyLabel],
        SecrecyLabel,
        bool,
        ObserverModel,
        LeakagePolicyKind,
        BorrowedTheoremRef<'a>,
    )>,
    prov: Option<(LeakagePolicyKind, BorrowedTheoremRef<'a>)>,
    callee_witness_b3: &[u8; 32],
    has_nested: bool,
) {
    match lkc {
        Some((arg_labels, out_label, perm_declass, obs, policy, lkc_thm)) => {
            h.update_byte(1u8);
            h.update_u64_le(arg_labels.len() as u64);
            let mut i: usize = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant 0 <= i <= arg_labels@.len(),
                decreases arg_labels@.len() - i,
            ))]
            while i < arg_labels.len() {
                h.update_byte(arg_labels[i].canonical_tag());
                i = i + 1usize;
            }
            let meta: [u8; 3] = [
                out_label.canonical_tag(),
                if perm_declass { 1u8 } else { 0u8 },
                obs.canonical_tag(),
            ];
            h.update(&meta);
            h.update_len_prefixed(policy.as_str().as_bytes());
            hash_borrowed_thm_core(h, lkc_thm);
        }
        None => {
            h.update_byte(0u8);
        }
    }
    match prov {
        Some((prov_policy, prov_thm)) => {
            h.update_byte(1u8);
            h.update_len_prefixed(prov_policy.as_str().as_bytes());
            hash_borrowed_thm_core(h, prov_thm);
        }
        None => {
            h.update_byte(0u8);
        }
    }
    h.update(callee_witness_b3);
    h.update_byte(if has_nested { 1u8 } else { 0u8 });
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn hash_borrowed_thm_core(h: &mut Blake3CoreHasher, t: BorrowedTheoremRef<'_>) {
    h.update_len_prefixed(t.module.as_bytes());
    h.update_len_prefixed(t.theorem_name.as_bytes());
    h.update(&t.statement_blake3);
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn hash_opt_labeled_thm_core(
    h: &mut Blake3CoreHasher,
    label: &str,
    t: Option<BorrowedTheoremRef<'_>>,
) {
    h.update(label.as_bytes());
    match t {
        Some(tr) => {
            h.update_byte(1u8);
            hash_borrowed_thm_core(h, tr);
        }
        None => {
            h.update_byte(0u8);
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn hash_opt_labeled_b3_core(h: &mut Blake3CoreHasher, label: &str, d: Option<[u8; 32]>) {
    h.update(label.as_bytes());
    match d {
        Some(v) => {
            h.update_byte(1u8);
            h.update(&v);
        }
        None => {
            h.update_byte(0u8);
        }
    }
}

/// Verus-verified domain-framed BLAKE3 digest for `AdmissionCapability`,
/// `AdmissionSlotBinding`, and `CallableCalleeWitness`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn hash_admission_capability_core<'a>(
    domain: &str,
    prefix_cap_b3: Option<[u8; 32]>,
    profile: ReleaseProfile,
    kernel_name: &str,
    artifact_b3: &[u8; 32],
    ssa_b3: &[u8; 32],
    spec_id: Option<[u8; 32]>,
    checker_b3: &[u8; 32],
    consumer_owned: bool,
    stmt_b3: &[u8; 32],
    em_b3: &[u8; 32],
    scope: CoreEvidenceProofScope,
    stack_init: StackInitialStateAssumption,
    entry_pre: Option<BorrowedTheoremRef<'a>>,
    observer: ResourceObserverKind,
    ret_val: Option<BorrowedTheoremRef<'a>>,
    mem_thms: [Option<BorrowedTheoremRef<'a>>; 6],
    stack_bound_b3: Option<[u8; 32]>,
    spec_agree: Option<([u8; 32], BorrowedTheoremRef<'a>)>,
    term: Option<BorrowedTheoremRef<'a>>,
    exec_bound_b3: Option<[u8; 32]>,
    access_safe: Option<BorrowedTheoremRef<'a>>,
    abi_rest: Option<BorrowedTheoremRef<'a>>,
    leakage: Option<(LeakagePolicyKind, BorrowedTheoremRef<'a>)>,
    proven_bound_b3: &[u8; 32],
) -> [u8; 32] {
    let mut h = Blake3CoreHasher::new();
    h.update(domain.as_bytes());
    h.update_byte(0u8);
    if let Some(pb) = prefix_cap_b3 {
        h.update(&pb);
    }
    h.update_len_prefixed(profile.as_str().as_bytes());
    h.update_len_prefixed(kernel_name.as_bytes());
    h.update(artifact_b3);
    h.update(ssa_b3);
    match spec_id {
        Some(sp) => {
            h.update_byte(1u8);
            h.update(&sp);
        }
        None => {
            h.update_byte(0u8);
        }
    }
    h.update(checker_b3);
    h.update_byte(if consumer_owned { 1u8 } else { 0u8 });
    h.update(stmt_b3);
    h.update(em_b3);
    match scope {
        CoreEvidenceProofScope::UnboundedSymbolic => {
            h.update_byte(0u8);
        }
        CoreEvidenceProofScope::BoundedDomain { max_input_measure } => {
            h.update_byte(1u8);
            h.update_u64_le(max_input_measure);
        }
    }
    h.update_byte(match stack_init {
        StackInitialStateAssumption::ArbitraryStackMem0 => 1u8,
        StackInitialStateAssumption::Zeroed => 0u8,
    });
    match entry_pre {
        Some(tr) => {
            h.update_byte(1u8);
            hash_borrowed_thm_core(&mut h, tr);
        }
        None => {
            h.update_byte(0u8);
        }
    }
    h.update_byte(match observer {
        ResourceObserverKind::ConcreteComputable => 1u8,
        ResourceObserverKind::ExistentialPeakOrSteps => 0u8,
    });
    hash_opt_labeled_thm_core(&mut h, "return_value", ret_val);
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 0 <= i <= 6usize,
        decreases 6usize - i,
    ))]
    while i < 6usize {
        hash_opt_labeled_thm_core(&mut h, CALLER_VISIBLE_MEM_FIELD_LABELS[i], mem_thms[i]);
        i = i + 1usize;
    }
    hash_opt_labeled_b3_core(&mut h, "stack_bound", stack_bound_b3);
    h.update("spec_agreement".as_bytes());
    match spec_agree {
        Some((sid, tr)) => {
            h.update_byte(1u8);
            h.update(&sid);
            hash_borrowed_thm_core(&mut h, tr);
        }
        None => {
            h.update_byte(0u8);
        }
    }
    hash_opt_labeled_thm_core(&mut h, "termination", term);
    hash_opt_labeled_b3_core(&mut h, "execution_bound", exec_bound_b3);
    hash_opt_labeled_thm_core(&mut h, "access_safety", access_safe);
    hash_opt_labeled_thm_core(&mut h, "abi_restoration", abi_rest);
    h.update("leakage".as_bytes());
    match leakage {
        Some((pol, tr)) => {
            h.update_byte(1u8);
            h.update_len_prefixed(pol.as_str().as_bytes());
            hash_borrowed_thm_core(&mut h, tr);
        }
        None => {
            h.update_byte(0u8);
        }
    }
    h.update(proven_bound_b3);
    h.finalize()
}

/// Verus-verified nested callee layout header hashing for `ResolvedLinkedCallee`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn update_callee_nested_header_core(
    h: &mut Blake3CoreHasher,
    caller_code_len: usize,
    local_frame_bytes: u64,
    local_non_call_json: &str,
    lctx: Option<CallerLeakageContext>,
    call_sites_len: usize,
) {
    h.update_u64_le(caller_code_len as u64);
    h.update_u64_le(local_frame_bytes);
    h.update_len_prefixed(local_non_call_json.as_bytes());
    match lctx {
        Some(x) => {
            h.update_byte(1u8);
            let meta: [u8; 2] = [
                x.observer_model.canonical_tag(),
                if x.allow_callee_declassification {
                    1u8
                } else {
                    0u8
                },
            ];
            h.update(&meta);
            h.update_len_prefixed(x.required_policy.as_str().as_bytes());
        }
        None => {
            h.update_byte(0u8);
        }
    }
    h.update_u64_le(call_sites_len as u64);
}

/// Verus-verified nested call-site entry hashing for `ResolvedLinkedCallee`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn update_callee_nested_site_core(
    h: &mut Blake3CoreHasher,
    call_insn_offset: u64,
    callee_import_id: &[u8; 32],
    expected_contract_id: &[u8; 32],
    expected_abi_id: &[u8; 32],
    expected_target_offset: u64,
    has_labels: bool,
    labels: &[SecrecyLabel],
    inv_json: &str,
) {
    h.update_u64_le(call_insn_offset);
    h.update(callee_import_id);
    h.update(expected_contract_id);
    h.update(expected_abi_id);
    h.update_u64_le(expected_target_offset);
    h.update_byte(if has_labels { 1u8 } else { 0u8 });
    if has_labels {
        h.update_u64_le(labels.len() as u64);
        let mut i: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant 0 <= i <= labels@.len(),
            decreases labels@.len() - i,
        ))]
        while i < labels.len() {
            h.update_byte(labels[i].canonical_tag());
            i = i + 1usize;
        }
    }
    h.update_len_prefixed(inv_json.as_bytes());
}

/// Verus-verified `CallerLeakageContext` nested monotonicity check.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_nested_leakage_monotone(
                spec_observer_tag(enclosing.observer_model),
                spec_leakage_policy_rank(enclosing.required_policy),
                enclosing.allow_callee_declassification,
                spec_observer_tag(nested.observer_model),
                spec_leakage_policy_rank(nested.required_policy),
                nested.allow_callee_declassification,
            ),
    )
)]
pub fn check_caller_leakage_context_monotone_core(
    enclosing: CallerLeakageContext,
    nested: CallerLeakageContext,
) -> Result<(), &'static str> {
    match check_nested_leakage_monotonicity(
        enclosing.observer_model.canonical_tag(),
        enclosing.required_policy.observer_and_rank().1,
        enclosing.allow_callee_declassification,
        nested.observer_model.canonical_tag(),
        nested.required_policy.observer_and_rank().1,
        nested.allow_callee_declassification,
    ) {
        Ok(()) => Ok(()),
        Err(err) => Err(map_linked_admission_core_error(err)),
    }
}

/// Verus-verified `Option<u64>` parameter domain subsumption check.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res <==> spec_param_domain_subsumes(
                caller_min,
                match caller_max { Some(v) => v, None => 0u64 },
                caller_max.is_some(),
                callee_min,
                match callee_max { Some(v) => v, None => 0u64 },
                callee_max.is_some(),
            ),
    )
)]
pub const fn check_param_domain_subsumes_opt(
    caller_min: u64,
    caller_max: Option<u64>,
    callee_min: u64,
    callee_max: Option<u64>,
) -> bool {
    let (cmax, chas) = match caller_max {
        Some(v) => (v, true),
        None => (0u64, false),
    };
    let (emax, ehas) = match callee_max {
        Some(v) => (v, true),
        None => (0u64, false),
    };
    check_param_domain_subsumes(caller_min, cmax, chas, callee_min, emax, ehas)
}

/// Verus-verified complete linked-edge rel32 decode, window geometry, and DAG composition validator.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok((gt, gt_u, ge_u, w)) => {
                    spec_dag_witness_depth(w) == depth
                        && spec_dag_witness_depth(w) >= 1usize
                        && spec_dag_witness_depth(w) <= MAX_LINKED_GRAPH_DEPTH
                        && gt_u <= ge_u
                        && ge_u <= linked_image@.len()
                        && (gt as int) == (gt_u as int)
                        && (ge_u as int) == (gt_u as int) + (callee_len as int)
                        && spec_dag_witness_isa(w) == (caller_isa_mask | callee_isa_mask)
                        && spec_dag_witness_effect(w)
                            == spec_compose_memory_effect(caller_effect, callee_effect)
                }
                Err(_) => true,
            },
    )
)]
pub fn verify_linked_edge_decode_and_dag_core(
    depth: usize,
    base: u64,
    caller_len: usize,
    window_len: usize,
    linked_image: &[u8],
    call_insn_offset: u64,
    expected_target_offset: u64,
    callee_target_offset: u64,
    callee_len: usize,
    callee_bytes_blake3: &[u8; 32],
    contract_id: &[u8; 32],
    sw_import_id: &[u8; 32],
    abi_id: &[u8; 32],
    caller_isa_mask: u32,
    callee_isa_mask: u32,
    caller_effect: LinkedMemoryEffect,
    callee_effect: LinkedMemoryEffect,
) -> Result<(u64, usize, usize, VerifiedLinkedDagCompositionWitness), &'static str> {
    if base > (usize::MAX as u64) {
        return Err(E_LINKED_PLACEMENT_MISMATCH);
    }
    let bu: usize = base as usize;
    let we: usize = match bu.checked_add(window_len) {
        Some(v) => v,
        None => return Err(E_LINKED_PLACEMENT_MISMATCH),
    };
    let ce: usize = match bu.checked_add(caller_len) {
        Some(v) => v,
        None => return Err(E_LINKED_PLACEMENT_MISMATCH),
    };
    if ce > linked_image.len() || bu > ce {
        return Err(E_LINKED_PLACEMENT_MISMATCH);
    }
    let (_, after_bu) = linked_image.split_at(bu);
    let (caller_slice, _) = after_bu.split_at(caller_len);
    let dec = match decode_call_rel32_core(caller_slice, call_insn_offset) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let cl64 = match u64::try_from(caller_len) {
        Ok(v) => v,
        Err(_) => return Err(E_LINKED_PLACEMENT_MISMATCH),
    };
    if dec != expected_target_offset || (depth == 1usize && dec != callee_target_offset) || dec < cl64
    {
        return Err(E_LINKED_PLACEMENT_MISMATCH);
    }
    let gt = match base.checked_add(dec) {
        Some(v) => v,
        None => return Err(E_LINKED_PLACEMENT_MISMATCH),
    };
    let ce64 = match u64::try_from(ce) {
        Ok(v) => v,
        Err(_) => return Err(E_LINKED_PLACEMENT_MISMATCH),
    };
    let img64 = match u64::try_from(linked_image.len()) {
        Ok(v) => v,
        Err(_) => return Err(E_LINKED_PLACEMENT_MISMATCH),
    };
    let we64 = match u64::try_from(we) {
        Ok(v) => v,
        Err(_) => return Err(E_LINKED_PLACEMENT_MISMATCH),
    };
    let plen64 = match u64::try_from(callee_len) {
        Ok(v) => v,
        Err(_) => return Err(E_LINKED_PLACEMENT_MISMATCH),
    };
    let (ge, dw) = match verify_linked_edge_placement_and_dag_core(
        depth,
        ce64,
        img64,
        we64,
        gt,
        plen64,
        callee_bytes_blake3,
        contract_id,
        sw_import_id,
        abi_id,
        caller_isa_mask,
        callee_isa_mask,
        caller_effect,
        callee_effect,
    ) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    if gt > (usize::MAX as u64) || ge > (usize::MAX as u64) {
        return Err(E_LINKED_PLACEMENT_MISMATCH);
    }
    let gt_u: usize = gt as usize;
    let ge_u: usize = ge as usize;
    if gt_u > ge_u || ge_u > linked_image.len() {
        return Err(E_LINKED_PLACEMENT_MISMATCH);
    }
    Ok((gt, gt_u, ge_u, dw))
}

/// Verus-verified `ConsumerAdmissionPolicy::authorize` pre-checks & leakage policy extraction.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() ==> (
                spec_digest32_nonzero(req_checker_digest@)
                && kernel_name_len > 0usize
                && spec_adapter_sound(stack_init, entry_pre_inhabited, observer)
                && stack_unit_ok
            ),
    )
)]
pub fn verify_authorize_pre_and_leakage_core(
    req_checker_digest: &[u8; 32],
    kernel_name_len: usize,
    stack_init: StackInitialStateAssumption,
    entry_pre_inhabited: bool,
    observer: ResourceObserverKind,
    stack_unit_ok: bool,
    is_bridged: bool,
    is_model_only: bool,
    ev_leakage: Option<LeakagePolicyKind>,
    req_leakage: Option<LeakagePolicyKind>,
) -> Result<(CoreExecutionModelKind, bool, u8, u8, u8, u8), &'static str> {
    if !is_digest32_nonzero(req_checker_digest) {
        return Err(E_POLICY_CHECKER_DIGEST_REQUIRED);
    }
    if kernel_name_len == 0usize {
        return Err(E_EVIDENCE_INVALID_IDENTIFIER);
    }
    match verify_adapter_soundness_core(stack_init, entry_pre_inhabited, observer) {
        Ok(()) => {}
        Err(e) => return Err(e),
    }
    if !stack_unit_ok {
        return Err(E_EVIDENCE_STACK_BOUND_WRONG_UNIT);
    }
    let mk = if is_bridged {
        CoreExecutionModelKind::BridgedToAdmitted
    } else if is_model_only {
        CoreExecutionModelKind::ModelOnly
    } else {
        CoreExecutionModelKind::DirectAdmitted
    };
    let (hlp, eo, er) = match ev_leakage {
        Some(p) => {
            let (o, r) = p.observer_and_rank();
            (true, o, r)
        }
        None => (false, 0u8, 0u8),
    };
    let (ro, rr) = match req_leakage {
        Some(p) => p.observer_and_rank(),
        None => (eo, 1u8),
    };
    Ok((mk, hlp, ro, eo, rr, er))
}

/// Verus-verified `ExecutionModel::label` helper.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn execution_model_label_core(eam: Option<AdmittedTargetModel>) -> &'static str {
    match eam {
        Some(t) => t.as_str(),
        None => "noble_region_machine",
    }
}

/// Verus-verified `ExecutionModel::as_direct_bridged_source` helper.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res.is_some() <==> is_model_only)
)]
pub const fn execution_model_direct_source_core(
    is_model_only: bool,
) -> Option<BridgedSourceModel> {
    if is_model_only {
        Some(BridgedSourceModel::NobleRegionMachine)
    } else {
        None
    }
}




