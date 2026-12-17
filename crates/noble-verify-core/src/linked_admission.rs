#![forbid(unsafe_code)]
//! Consumer-Owned Linked Option B Dependency Graph, Hostile-Store Binding, Leakage Compatibility,
//! Inclusive Native-Instruction Bound Composition & Admission (`noble-verify-core::linked_admission`).
//!
//! Pure `#![no_std]` + `alloc` zero-POSIX verification core enforcing:
//! - Closed [`BuiltinCalleeKind`] covering all 7 built-in callee kinds (never restricted to FNV-1a).
//! - [`ResolvedLinkedCallee`] constructible SOLELY from a Step 3 [`CallableCalleeWitness`]
//!   (never from raw [`crate::evidence::ResearchEvidence`] or model-only evidence) carrying all 6
//!   consumer-owned hostile-store callee bindings (`entry_precondition`, `target_offset`,
//!   `placed_bytes`/`placed_bytes_blake3`, `contract_id`/`sw_import_id`/`ssa_blake3`/`memory_effect`/`abi_id`,
//!   `exec_fn`, and concrete non-fake `peak_stack_fn`).
//! - Call-site leakage compatibility ([`check_call_site_leakage_compatibility`]) rejecting
//!   `Secret -> Public` argument downgrade, observer-model mismatch, and weakened/evasive contracts.
//! - Transitive dependency graph derivation ([`ConsumerLinkedGraph::derive_and_bind`]) with DFS
//!   cycle detection, x86-64 `call rel32` (`0xE8`) placement verification, byte-for-byte placed
//!   callee verification, transitive ISA eligibility, checked `u64` inclusive native-instruction
//!   bound composition (`caller_non_call_insns + ∑ (1 + callee.inclusive_bound)`), and transitive
//!   stack bound composition (`caller_frame + max (8 + callee_peak_stack) <= max_stack_bytes`).
//! - Sealed [`ValidatedLinkedGraph`] and [`ConsumerLinkedAdmissionBundle`] (private constructors,
//!   ZERO `Deserialize`, ZERO `..` wildcards).

use alloc::{
    boxed::Box,
    collections::{BTreeMap, BTreeSet},
    format,
    string::String,
    vec::Vec,
};
use core::fmt;

use noble_pcc_elf_core::admission_core::{
    check_nested_leakage_monotonicity, check_witness_leakage_coherence, AdmissionCoreError,
};
use noble_pcc_elf_core::bound_dominance_core::{
    prove_affine_dominates_domain, prove_affine_no_u64_overflow,
    prove_nested_siblings_non_overlapping, BoundDominanceError,
};
use noble_pcc_elf_core::linked_window_core::{
    check_composed_stack_budget, check_inclusive_step_sum, validate_callee_placement_window,
    LinkedWindowError,
};

use crate::evidence::{
    AdmissionCapability, AdmissionSlotBinding, CallableCalleeWitness, ConsumerAuthorityToken,
    ExecutionModel, LeakagePolicyEvidence, LeakagePolicyKind, PropertyStatus, ReleaseProfile,
    TheoremRef, E_ADMISSION_MODEL_ONLY_NOT_ADMITTED,
};
use crate::resource_bound::{
    AccountingRule, BoundExpr, InputDomain, ProvenBound, ResourceBoundError, ResourceUnit,
    E_BOUND_OVERFLOW,
};

/// Domain tag for canonical BLAKE3 digest of [`ResolvedLinkedCallee`].
pub const LINKED_CALLEE_BINDING_DIGEST_DOMAIN: &str = "noble-linked-callee-binding/v1";
/// Domain tag for canonical BLAKE3 digest of [`ValidatedLinkedGraph`].
pub const LINKED_ADMISSION_DIGEST_DOMAIN: &str = "noble-linked-admission-graph/v1";
/// Domain tag for canonical BLAKE3 digest of [`ConsumerLinkedAdmissionBundle`].
pub const LINKED_ADMISSION_BUNDLE_DIGEST_DOMAIN: &str = "noble-linked-admission-bundle/v1";

/// Maximum transitive call-graph depth permitted during DFS derivation.
pub const MAX_LINKED_GRAPH_DEPTH: usize = 64;

/// Hardware ISA bitmask flags matching Noble's x86-64 target eligibility model.
pub const ISA_MASK_BASELINE_X86_64: u32 = 0x0001;
pub const ISA_MASK_POPCNT: u32 = 0x0002;
pub const ISA_MASK_AVX2: u32 = 0x0004;
pub const ISA_MASK_BMI1: u32 = 0x0008;
pub const ISA_MASK_BMI2: u32 = 0x0010;
pub const ISA_MASK_AVX512F: u32 = 0x0020;
pub const ISA_MASK_AVX512BW: u32 = 0x0040;

/// Composite ISA target profiles.
pub const ISA_PROFILE_BASELINE_X86_64: u32 = ISA_MASK_BASELINE_X86_64;
pub const ISA_PROFILE_AVX2: u32 = ISA_MASK_BASELINE_X86_64 | ISA_MASK_POPCNT | ISA_MASK_AVX2;
pub const ISA_PROFILE_AVX512: u32 =
    ISA_PROFILE_AVX2 | ISA_MASK_BMI1 | ISA_MASK_BMI2 | ISA_MASK_AVX512F | ISA_MASK_AVX512BW;

/// Denial code: caller passes a `Secret` value into a callee parameter declared `Public`.
pub const E_LINKED_LEAKAGE_SECRET_TO_PUBLIC: &str = "E_LINKED_LEAKAGE_SECRET_TO_PUBLIC";
/// Denial code: caller and callee disagree on constant-time observer model.
pub const E_LINKED_LEAKAGE_OBSERVER_MISMATCH: &str = "E_LINKED_LEAKAGE_OBSERVER_MISMATCH";
/// Denial code: callee leakage contract weakens policy, evades declassification, or lacks proof.
pub const E_LINKED_LEAKAGE_POLICY_WEAKENED: &str = "E_LINKED_LEAKAGE_POLICY_WEAKENED";
/// Denial code: secret-handling caller invokes a call edge without explicit `caller_arg_labels`.
pub const E_LINKED_LEAKAGE_MISSING_CALLER_ARG_LABELS: &str =
    "E_LINKED_LEAKAGE_MISSING_CALLER_ARG_LABELS";
/// Denial code: secret-handling caller invokes a callee lacking a declared `CalleeLeakageContract`.
pub const E_LINKED_LEAKAGE_MISSING_CALLEE_CONTRACT: &str =
    "E_LINKED_LEAKAGE_MISSING_CALLEE_CONTRACT";
/// Denial code: secret-handling caller invokes a callee lacking proven `LeakagePolicyEvidence`.
pub const E_LINKED_LEAKAGE_UNPROVEN: &str = "E_LINKED_LEAKAGE_UNPROVEN";
/// Denial code: nested callee (`depth > 1`) placed byte range escapes its enclosing callee's `placed_bytes` window.
pub const E_LINKED_NESTED_PLACEMENT_OUT_OF_WINDOW: &str =
    "E_LINKED_NESTED_PLACEMENT_OUT_OF_WINDOW";
/// Denial code: callee carries a fake/zero `peakStackFn` instead of a concrete execution-derived bound.
pub const E_LINKED_ZERO_PEAK_STACK: &str = "E_LINKED_ZERO_PEAK_STACK";
/// Denial code: dependency graph contains a cycle (direct or transitive recursion).
pub const E_LINKED_DEPENDENCY_CYCLE: &str = "E_LINKED_DEPENDENCY_CYCLE";
/// Denial code: call site references an import missing from the resolved callee catalog.
pub const E_LINKED_MISSING_CALLEE: &str = "E_LINKED_MISSING_CALLEE";
/// Denial code: `call rel32` instruction decoding, offset, or layout placement mismatch.
pub const E_LINKED_PLACEMENT_MISMATCH: &str = "E_LINKED_PLACEMENT_MISMATCH";
/// Denial code: placed bytes in linked image disagree with certified callee bytes or digest.
pub const E_LINKED_CALLEE_SUBSTITUTION: &str = "E_LINKED_CALLEE_SUBSTITUTION";
/// Denial code: callee contract_id, sw_import_id, ssa_blake3, or abi_id disagrees with call site.
pub const E_LINKED_CONTRACT_MISMATCH: &str = "E_LINKED_CONTRACT_MISMATCH";
/// Denial code: caller and callee execution models disagree.
pub const E_LINKED_MODEL_MISMATCH: &str = "E_LINKED_MODEL_MISMATCH";
/// Denial code: caller and callee checker digests disagree (or digest is all-zero).
pub const E_LINKED_CHECKER_MISMATCH: &str = "E_LINKED_CHECKER_MISMATCH";
/// Denial code: target hardware ISA profile does not cover caller ∪ transitive callees.
pub const E_LINKED_ISA_INELIGIBLE: &str = "E_LINKED_ISA_INELIGIBLE";
/// Denial code: composed transitive stack bound exceeds caller `max_stack_bytes`.
pub const E_LINKED_STACK_BUDGET_EXCEEDED: &str = "E_LINKED_STACK_BUDGET_EXCEEDED";
/// Denial code: transitive callee dependency is incompatible (model, checker, domain, bound, or stack).
pub const E_LINKED_TRANSITIVE_INCOMPATIBLE: &str = "E_LINKED_TRANSITIVE_INCOMPATIBLE";
/// Denial code: invalid empty or non-ASCII identifier in linked admission metadata.
pub const E_LINKED_INVALID_IDENTIFIER: &str = "E_LINKED_INVALID_IDENTIFIER";
/// Denial code: callee or caller bound does not use `ResourceUnit::InclusiveNativeInstructions`.
pub const E_LINKED_BOUND_WRONG_UNIT: &str = "E_LINKED_BOUND_WRONG_UNIT";

/// Fail-closed error returned by linked callee binding, graph derivation, or admission bundling.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LinkedAdmissionError {
    pub code: &'static str,
    pub message: String,
}

impl LinkedAdmissionError {
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }

    fn from_bound_err(err: ResourceBoundError) -> Self {
        Self {
            code: err.code,
            message: err.message,
        }
    }
}

impl fmt::Display for LinkedAdmissionError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

/// Closed enum covering ALL 7 built-in callee kinds admitted in linked Option B composition.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BuiltinCalleeKind {
    Fnv1aHashU8,
    Rfc1071CksumU8,
    BytesEqAvx512,
    MemEqU8,
    RespIndexLfAvx512,
    RespCtrlScanAvx2,
    StoreWorldCallee,
}

/// Exhaustive array of all 7 [`BuiltinCalleeKind`] variants.
pub const ALL_BUILTIN_CALLEE_KINDS: [BuiltinCalleeKind; 7] = [
    BuiltinCalleeKind::Fnv1aHashU8,
    BuiltinCalleeKind::Rfc1071CksumU8,
    BuiltinCalleeKind::BytesEqAvx512,
    BuiltinCalleeKind::MemEqU8,
    BuiltinCalleeKind::RespIndexLfAvx512,
    BuiltinCalleeKind::RespCtrlScanAvx2,
    BuiltinCalleeKind::StoreWorldCallee,
];

impl BuiltinCalleeKind {
    pub const fn canonical_name(self) -> &'static str {
        match self {
            Self::Fnv1aHashU8 => "fnv1a_hash_u8",
            Self::Rfc1071CksumU8 => "rfc1071_cksum_u8",
            Self::BytesEqAvx512 => "bytes_eq_avx512",
            Self::MemEqU8 => "mem_eq_u8",
            Self::RespIndexLfAvx512 => "resp_index_lf_avx512",
            Self::RespCtrlScanAvx2 => "resp_ctrl_scan_avx2",
            Self::StoreWorldCallee => "store_world_callee",
        }
    }

    pub const fn canonical_tag(self) -> u8 {
        match self {
            Self::Fnv1aHashU8 => 1,
            Self::Rfc1071CksumU8 => 2,
            Self::BytesEqAvx512 => 3,
            Self::MemEqU8 => 4,
            Self::RespIndexLfAvx512 => 5,
            Self::RespCtrlScanAvx2 => 6,
            Self::StoreWorldCallee => 7,
        }
    }

    pub const fn lean_contract_ident(self) -> &'static str {
        match self {
            Self::Fnv1aHashU8 => "X86_64CallLinkSem.fnv1aHashU8Contract",
            Self::Rfc1071CksumU8 => "X86_64CallLinkSem.rfc1071CksumU8Contract",
            Self::BytesEqAvx512 => "X86_64CallLinkSem.bytesEqAvx512Contract",
            Self::MemEqU8 => "X86_64MemEqSem.memEqU8Contract",
            Self::RespIndexLfAvx512 => "X86_64CallLinkSem.respIndexLfAvx512Contract",
            Self::RespCtrlScanAvx2 => "X86_64ContractSwapSem.byteClassScannerContract",
            Self::StoreWorldCallee => "X86_64StoreWorldSem.storeWorldToCalleeContract",
        }
    }

    /// Minimum hardware ISA bitmask required by each built-in callee kind.
    pub const fn default_required_isa_mask(self) -> u32 {
        match self {
            Self::Fnv1aHashU8 | Self::Rfc1071CksumU8 | Self::MemEqU8 | Self::StoreWorldCallee => {
                ISA_MASK_BASELINE_X86_64
            }
            Self::RespCtrlScanAvx2 => ISA_PROFILE_AVX2,
            Self::BytesEqAvx512 => ISA_MASK_BASELINE_X86_64 | ISA_MASK_AVX512F | ISA_MASK_AVX512BW,
            Self::RespIndexLfAvx512 => ISA_PROFILE_AVX512,
        }
    }
}

/// Closed memory-effect classification for linked callees.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum LinkedMemoryEffect {
    ReadOnly,
    WritesOutOffsetsU64,
    WritesOutStatsU64,
    WritesStoreWorldMemory,
}

impl LinkedMemoryEffect {
    pub const fn canonical_tag(self) -> u8 {
        match self {
            Self::ReadOnly => 1,
            Self::WritesOutOffsetsU64 => 2,
            Self::WritesOutStatsU64 => 3,
            Self::WritesStoreWorldMemory => 4,
        }
    }
}

/// Closed information-flow secrecy label for call-site arguments and return values.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SecrecyLabel {
    Public,
    Secret,
}

impl SecrecyLabel {
    pub const fn canonical_tag(self) -> u8 {
        match self {
            Self::Public => 0,
            Self::Secret => 1,
        }
    }
}

/// Closed adversary observation model for constant-time linked call compatibility.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ObserverModel {
    PublicOnly,
    ControlFlowAndAddress,
    FullMicroarchFence,
}

impl ObserverModel {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::PublicOnly => "public_only",
            Self::ControlFlowAndAddress => "control_flow_and_address",
            Self::FullMicroarchFence => "full_microarch_fence",
        }
    }

    pub const fn canonical_tag(self) -> u8 {
        match self {
            Self::PublicOnly => 0,
            Self::ControlFlowAndAddress => 1,
            Self::FullMicroarchFence => 2,
        }
    }
}

const fn leakage_policy_rank(policy: LeakagePolicyKind) -> u8 {
    match policy {
        LeakagePolicyKind::ConstantTimeControlAndAddress => 1,
        LeakagePolicyKind::ConstantTimeFullMicroarchFence => 2,
    }
}

/// Caller's required constant-time observer and policy context at call sites.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CallerLeakageContext {
    pub observer_model: ObserverModel,
    pub required_policy: LeakagePolicyKind,
    pub allow_callee_declassification: bool,
}

/// Callee's declared information-flow & constant-time leakage contract.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CalleeLeakageContract {
    pub arg_labels: Vec<SecrecyLabel>,
    pub output_label: SecrecyLabel,
    pub permitted_declassification: bool,
    pub observer_model: ObserverModel,
    pub policy_kind: LeakagePolicyKind,
    pub non_evasion_theorem: TheoremRef,
}

impl CalleeLeakageContract {
    fn hash_into(&self, h: &mut blake3::Hasher) {
        let Self {
            arg_labels,
            output_label,
            permitted_declassification,
            observer_model,
            policy_kind,
            non_evasion_theorem,
        } = self;
        h.update(&(arg_labels.len() as u64).to_le_bytes());
        for lbl in arg_labels {
            h.update(&[lbl.canonical_tag()]);
        }
        h.update(&[output_label.canonical_tag()]);
        h.update(&[u8::from(*permitted_declassification)]);
        h.update(&[observer_model.canonical_tag()]);
        let pk = policy_kind.as_str();
        h.update(&(pk.len() as u64).to_le_bytes());
        h.update(pk.as_bytes());
        hash_theorem_ref(h, non_evasion_theorem);
    }
}

/// Verifies fail-closed call-site information-flow & constant-time leakage compatibility.
///
/// Rejects:
/// - Observer-model mismatch (`E_LINKED_LEAKAGE_OBSERVER_MISMATCH`),
/// - Passing a `Secret` caller argument into a callee arg declared `Public`
///   (`E_LINKED_LEAKAGE_SECRET_TO_PUBLIC`),
/// - Weakened/evasive callee contracts (`E_LINKED_LEAKAGE_POLICY_WEAKENED`): arity mismatch,
///   weaker policy than caller requires, `PublicOnly` observer accepting secrets, unauthorized
///   or implicit declassification, or unproven witness leakage policy.
pub fn check_call_site_leakage_compatibility(
    caller_ctx: &CallerLeakageContext,
    caller_arg_labels: &[SecrecyLabel],
    callee_contract: &CalleeLeakageContract,
    callee_proven_leakage: Option<&LeakagePolicyEvidence>,
) -> Result<SecrecyLabel, LinkedAdmissionError> {
    let CallerLeakageContext {
        observer_model: caller_observer,
        required_policy,
        allow_callee_declassification,
    } = caller_ctx;
    let CalleeLeakageContract {
        arg_labels,
        output_label,
        permitted_declassification,
        observer_model: callee_observer,
        policy_kind,
        non_evasion_theorem: _,
    } = callee_contract;

    if callee_observer != caller_observer {
        return Err(LinkedAdmissionError::new(
            E_LINKED_LEAKAGE_OBSERVER_MISMATCH,
            format!(
                "call-site observer model mismatch: caller requires `{}`, callee declares `{}`",
                caller_observer.as_str(),
                callee_observer.as_str()
            ),
        ));
    }

    if caller_arg_labels.len() != arg_labels.len() {
        return Err(LinkedAdmissionError::new(
            E_LINKED_LEAKAGE_POLICY_WEAKENED,
            format!(
                "call-site leakage arity mismatch: caller passed {} labels, callee contract declares {}",
                caller_arg_labels.len(),
                arg_labels.len()
            ),
        ));
    }

    for (idx, (caller_lbl, callee_lbl)) in caller_arg_labels.iter().zip(arg_labels.iter()).enumerate()
    {
        if matches!(caller_lbl, SecrecyLabel::Secret) && matches!(callee_lbl, SecrecyLabel::Public) {
            return Err(LinkedAdmissionError::new(
                E_LINKED_LEAKAGE_SECRET_TO_PUBLIC,
                format!("call-site argument {idx} passes Secret value into callee parameter declared Public"),
            ));
        }
    }

    let any_secret_arg = caller_arg_labels.contains(&SecrecyLabel::Secret)
        || arg_labels.contains(&SecrecyLabel::Secret);

    if matches!(callee_observer, ObserverModel::PublicOnly) && any_secret_arg {
        return Err(LinkedAdmissionError::new(
            E_LINKED_LEAKAGE_POLICY_WEAKENED,
            "evasive callee contract declares PublicOnly observer while accepting Secret argument",
        ));
    }

    if leakage_policy_rank(*policy_kind) < leakage_policy_rank(*required_policy) {
        return Err(LinkedAdmissionError::new(
            E_LINKED_LEAKAGE_POLICY_WEAKENED,
            format!(
                "callee leakage policy `{}` is weaker than caller requirement `{}`",
                policy_kind.as_str(),
                required_policy.as_str()
            ),
        ));
    }

    if *permitted_declassification && !*allow_callee_declassification {
        return Err(LinkedAdmissionError::new(
            E_LINKED_LEAKAGE_POLICY_WEAKENED,
            "callee contract claims permitted_declassification forbidden by caller leakage context",
        ));
    }

    if any_secret_arg && matches!(output_label, SecrecyLabel::Public) && !*permitted_declassification
    {
        return Err(LinkedAdmissionError::new(
            E_LINKED_LEAKAGE_POLICY_WEAKENED,
            "evasive callee contract outputs Public from Secret argument without permitted_declassification",
        ));
    }

    match callee_proven_leakage {
        Some(ev) => {
            let LeakagePolicyEvidence {
                policy,
                theorem_ref: _,
            } = ev;
            if leakage_policy_rank(*policy) < leakage_policy_rank(*policy_kind)
                || leakage_policy_rank(*policy) < leakage_policy_rank(*required_policy)
            {
                return Err(LinkedAdmissionError::new(
                    E_LINKED_LEAKAGE_POLICY_WEAKENED,
                    format!(
                        "callee witness leakage proof `{}` does not back declared/required policy",
                        policy.as_str()
                    ),
                ));
            }
        }
        None => {
            if any_secret_arg || !matches!(callee_observer, ObserverModel::PublicOnly) {
                return Err(LinkedAdmissionError::new(
                    E_LINKED_LEAKAGE_POLICY_WEAKENED,
                    "callee CallableCalleeWitness lacks proven LeakagePolicyEvidence backing its contract",
                ));
            }
        }
    }

    Ok(*output_label)
}

/// Hostile-store binding #1: callee entry precondition & non-vacuity witness.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EntryPreconditionBinding {
    pub lean_def_name: String,
    pub nonvacuous_theorem: TheoremRef,
    pub pre_digest_blake3: [u8; 32],
}

impl EntryPreconditionBinding {
    fn validate(&self) -> Result<(), LinkedAdmissionError> {
        let Self {
            lean_def_name,
            nonvacuous_theorem: _,
            pre_digest_blake3,
        } = self;
        if !is_valid_ascii_ident(lean_def_name) {
            return Err(LinkedAdmissionError::new(
                E_LINKED_INVALID_IDENTIFIER,
                "EntryPreconditionBinding.lean_def_name must be a non-empty printable ASCII identifier",
            ));
        }
        if *pre_digest_blake3 == [0u8; 32] {
            return Err(LinkedAdmissionError::new(
                E_LINKED_CONTRACT_MISMATCH,
                "EntryPreconditionBinding rejects all-zero pre_digest_blake3",
            ));
        }
        Ok(())
    }

    fn hash_into(&self, h: &mut blake3::Hasher) {
        let Self {
            lean_def_name,
            nonvacuous_theorem,
            pre_digest_blake3,
        } = self;
        h.update(&(lean_def_name.len() as u64).to_le_bytes());
        h.update(lean_def_name.as_bytes());
        hash_theorem_ref(h, nonvacuous_theorem);
        h.update(pre_digest_blake3);
    }
}

/// Hostile-store binding #5: concrete execution function name & soundness theorem digest.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExecFnBinding {
    pub fn_name: String,
    pub soundness_theorem: TheoremRef,
}

impl ExecFnBinding {
    fn validate(&self) -> Result<(), LinkedAdmissionError> {
        let Self {
            fn_name,
            soundness_theorem: _,
        } = self;
        if !is_valid_ascii_ident(fn_name) {
            return Err(LinkedAdmissionError::new(
                E_LINKED_INVALID_IDENTIFIER,
                "ExecFnBinding.fn_name must be a non-empty printable ASCII identifier",
            ));
        }
        Ok(())
    }

    fn hash_into(&self, h: &mut blake3::Hasher) {
        let Self {
            fn_name,
            soundness_theorem,
        } = self;
        h.update(&(fn_name.len() as u64).to_le_bytes());
        h.update(fn_name.as_bytes());
        hash_theorem_ref(h, soundness_theorem);
    }
}

/// Hostile-store binding #6: concrete execution-derived `peakStackFn` (NEVER a fake zero stub!).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PeakStackFnBinding {
    Concrete {
        fn_name: String,
        soundness_theorem: TheoremRef,
        static_peak_stack_bytes: u64,
    },
    /// Unsound vacuous `fun _ _ _ _ => some 0` stub — ALWAYS rejected fail-closed.
    FakeZeroStub,
}

impl PeakStackFnBinding {
    fn validate(
        &self,
        kind: BuiltinCalleeKind,
        witness_stack_bytes: u64,
    ) -> Result<u64, LinkedAdmissionError> {
        match self {
            Self::FakeZeroStub => Err(LinkedAdmissionError::new(
                E_LINKED_ZERO_PEAK_STACK,
                "fake zero peakStackFn stub is forbidden in linked admission",
            )),
            Self::Concrete {
                fn_name,
                soundness_theorem: _,
                static_peak_stack_bytes,
            } => {
                if !is_valid_ascii_ident(fn_name)
                    || fn_name.eq_ignore_ascii_case("zero")
                    || fn_name.eq_ignore_ascii_case("const_zero")
                    || fn_name.eq_ignore_ascii_case("fake_zero")
                {
                    return Err(LinkedAdmissionError::new(
                        E_LINKED_ZERO_PEAK_STACK,
                        format!("invalid or fake-zero peakStackFn identifier `{fn_name}`"),
                    ));
                }
                if *static_peak_stack_bytes == u64::MAX {
                    return Err(LinkedAdmissionError::new(
                        E_BOUND_OVERFLOW,
                        "peakStackFn static_peak_stack_bytes rejects u64::MAX placeholder",
                    ));
                }
                if *static_peak_stack_bytes == 0
                    && (witness_stack_bytes > 0
                        || matches!(kind, BuiltinCalleeKind::StoreWorldCallee))
                {
                    return Err(LinkedAdmissionError::new(
                        E_LINKED_ZERO_PEAK_STACK,
                        format!(
                            "zero peakStackFn bound rejected for `{}` (witness stack bound = {witness_stack_bytes} B)",
                            kind.canonical_name()
                        ),
                    ));
                }
                if *static_peak_stack_bytes < witness_stack_bytes {
                    return Err(LinkedAdmissionError::new(
                        E_LINKED_STACK_BUDGET_EXCEEDED,
                        format!(
                            "peakStackFn static_peak_stack_bytes ({static_peak_stack_bytes}) is smaller than witness stack bound ({witness_stack_bytes})"
                        ),
                    ));
                }
                Ok(*static_peak_stack_bytes)
            }
        }
    }

    pub const fn static_peak_stack_bytes(&self) -> Option<u64> {
        match self {
            Self::Concrete {
                fn_name: _,
                soundness_theorem: _,
                static_peak_stack_bytes,
            } => Some(*static_peak_stack_bytes),
            Self::FakeZeroStub => None,
        }
    }

    fn hash_into(&self, h: &mut blake3::Hasher) {
        match self {
            Self::FakeZeroStub => {
                h.update(&[0u8]);
            }
            Self::Concrete {
                fn_name,
                soundness_theorem,
                static_peak_stack_bytes,
            } => {
                h.update(&[1u8]);
                h.update(&(fn_name.len() as u64).to_le_bytes());
                h.update(fn_name.as_bytes());
                hash_theorem_ref(h, soundness_theorem);
                h.update(&static_peak_stack_bytes.to_le_bytes());
            }
        }
    }
}

/// One declared call site inside a caller (or nested composed callee).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeclaredCallSite {
    pub call_insn_offset: u64,
    pub callee_import_id: [u8; 32],
    pub expected_contract_id: [u8; 32],
    pub expected_abi_id: [u8; 32],
    pub expected_target_offset: u64,
    pub caller_arg_labels: Option<Vec<SecrecyLabel>>,
    pub invocation_count: BoundExpr,
}

/// Transitive call-site layout carried by an intermediate composed [`BuiltinCalleeKind::StoreWorldCallee`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NestedCalleeLayout {
    pub caller_code_len: usize,
    pub local_frame_bytes: u64,
    pub local_non_call_insns: BoundExpr,
    pub call_sites: Vec<DeclaredCallSite>,
    pub leakage_context: Option<CallerLeakageContext>,
}

/// Consumer-supplied hostile-store binding metadata verified against a Step 3
/// [`CallableCalleeWitness`] inside [`ResolvedLinkedCallee::from_callee_witness`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LinkedCalleeBindingSpec {
    pub kind: BuiltinCalleeKind,
    pub arity: usize,
    pub lean_contract_ident: String,
    pub lean_linked_callee_ident: String,
    pub entry_precondition: EntryPreconditionBinding,
    pub target_offset: u64,
    pub placed_bytes: Vec<u8>,
    pub placed_bytes_blake3: [u8; 32],
    pub contract_id: [u8; 32],
    pub sw_import_id: [u8; 32],
    pub ssa_blake3: [u8; 32],
    pub memory_effect: LinkedMemoryEffect,
    pub abi_id: [u8; 32],
    pub exec_fn: ExecFnBinding,
    pub peak_stack_fn: PeakStackFnBinding,
    pub required_isa_mask: u32,
    pub leakage_contract: Option<CalleeLeakageContract>,
    pub nested_layout: Option<NestedCalleeLayout>,
}

/// Sealed, consumer-verified linked callee binding (private constructor, ZERO `Deserialize`).
///
/// Constructible ONLY via [`ResolvedLinkedCallee::from_callee_witness`] from an admitted Step 3
/// [`CallableCalleeWitness`], carrying all 6 consumer-owned hostile-store bindings.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResolvedLinkedCallee {
    kind: BuiltinCalleeKind,
    arity: usize,
    lean_contract_ident: String,
    lean_linked_callee_ident: String,
    entry_precondition: EntryPreconditionBinding,
    target_offset: u64,
    placed_bytes: Vec<u8>,
    placed_bytes_blake3: [u8; 32],
    contract_id: [u8; 32],
    sw_import_id: [u8; 32],
    ssa_blake3: [u8; 32],
    memory_effect: LinkedMemoryEffect,
    abi_id: [u8; 32],
    exec_fn: ExecFnBinding,
    peak_stack_fn: PeakStackFnBinding,
    static_peak_stack_bytes: u64,
    inclusive_bound: ProvenBound,
    execution_model: ExecutionModel,
    checker_digest: [u8; 32],
    required_isa_mask: u32,
    leakage_contract: Option<CalleeLeakageContract>,
    callee_proven_leakage: Option<LeakagePolicyEvidence>,
    callee_witness_blake3: [u8; 32],
    nested_layout: Option<NestedCalleeLayout>,
    binding_blake3: [u8; 32],
}

impl ResolvedLinkedCallee {
    /// Constructs a [`ResolvedLinkedCallee`] strictly from a Step 3 [`CallableCalleeWitness`],
    /// validating all 6 hostile-store bindings, inclusive bound unit, ISA mask, and concrete
    /// non-fake `peak_stack_fn`.
    pub fn from_callee_witness(
        witness: &CallableCalleeWitness,
        spec: LinkedCalleeBindingSpec,
    ) -> Result<Self, LinkedAdmissionError> {
        let LinkedCalleeBindingSpec {
            kind,
            arity,
            lean_contract_ident,
            lean_linked_callee_ident,
            entry_precondition,
            target_offset,
            placed_bytes,
            placed_bytes_blake3,
            contract_id,
            sw_import_id,
            ssa_blake3,
            memory_effect,
            abi_id,
            exec_fn,
            peak_stack_fn,
            required_isa_mask,
            leakage_contract,
            nested_layout,
        } = spec;

        let execution_model = witness.execution_model().clone();
        if execution_model.is_model_only() {
            return Err(LinkedAdmissionError::new(
                E_ADMISSION_MODEL_ONLY_NOT_ADMITTED,
                "ResolvedLinkedCallee rejects model-only execution model",
            ));
        }

        let checker_digest = witness.identities().checker_digest;
        if checker_digest == [0u8; 32] {
            return Err(LinkedAdmissionError::new(
                E_LINKED_CHECKER_MISMATCH,
                "callee CallableCalleeWitness has all-zero checker_digest",
            ));
        }

        if !is_valid_ascii_ident(&lean_contract_ident)
            || !is_valid_ascii_ident(&lean_linked_callee_ident)
        {
            return Err(LinkedAdmissionError::new(
                E_LINKED_INVALID_IDENTIFIER,
                "callee lean_contract_ident and lean_linked_callee_ident must be valid ASCII identifiers",
            ));
        }

        // Binding #1: entry precondition
        entry_precondition.validate()?;

        // Binding #2 & #3: placement geometry & placed bytes digest
        if placed_bytes.is_empty() {
            return Err(LinkedAdmissionError::new(
                E_LINKED_CALLEE_SUBSTITUTION,
                "callee placed_bytes must be non-empty",
            ));
        }
        let placed_len_u64 = u64::try_from(placed_bytes.len()).map_err(|_| {
            LinkedAdmissionError::new(E_BOUND_OVERFLOW, "callee placed_bytes length overflows u64")
        })?;
        target_offset.checked_add(placed_len_u64).ok_or_else(|| {
            LinkedAdmissionError::new(
                E_LINKED_PLACEMENT_MISMATCH,
                "callee target_offset + placed_bytes.len() overflows u64",
            )
        })?;
        let actual_bytes_blake3 = *blake3::hash(&placed_bytes).as_bytes();
        if actual_bytes_blake3 != placed_bytes_blake3
            || actual_bytes_blake3 != witness.identities().artifact_blake3
        {
            return Err(LinkedAdmissionError::new(
                E_LINKED_CALLEE_SUBSTITUTION,
                "callee placed_bytes BLAKE3 disagrees with declared placed_bytes_blake3 or CallableCalleeWitness artifact_blake3",
            ));
        }

        // Binding #4: contract_id / sw_import_id / ssa_blake3 / abi_id
        if contract_id == [0u8; 32] || sw_import_id == [0u8; 32] || abi_id == [0u8; 32] {
            return Err(LinkedAdmissionError::new(
                E_LINKED_CONTRACT_MISMATCH,
                "callee contract_id, sw_import_id, and abi_id must all be non-zero",
            ));
        }
        if ssa_blake3 != witness.identities().source_ssa_blake3 {
            return Err(LinkedAdmissionError::new(
                E_LINKED_CONTRACT_MISMATCH,
                "callee ssa_blake3 disagrees with CallableCalleeWitness source_ssa_blake3",
            ));
        }

        // Binding #5: exec_fn
        exec_fn.validate()?;

        // Binding #6: concrete peak_stack_fn matching witness stack bound
        let witness_stack_bytes = extract_witness_stack_bytes(witness)?;
        let static_peak_stack_bytes = peak_stack_fn.validate(kind, witness_stack_bytes)?;

        // Inclusive native-instruction bound check
        let inclusive_bound = witness.proven_bound().clone();
        if inclusive_bound.unit() != ResourceUnit::InclusiveNativeInstructions
            || inclusive_bound.accounting_rule() != AccountingRule::InclusiveNativeInsnCount
        {
            return Err(LinkedAdmissionError::new(
                E_LINKED_BOUND_WRONG_UNIT,
                format!(
                    "callee proven_bound must use inclusive_native_instructions, got `{}`",
                    inclusive_bound.unit().as_str()
                ),
            ));
        }

        // Hardware ISA minimum requirement check
        let min_isa = kind.default_required_isa_mask();
        if (required_isa_mask & min_isa) != min_isa {
            return Err(LinkedAdmissionError::new(
                E_LINKED_ISA_INELIGIBLE,
                format!(
                    "callee `{}` required_isa_mask 0x{required_isa_mask:x} omits mandatory ISA bits 0x{min_isa:x}",
                    kind.canonical_name()
                ),
            ));
        }

        // Leakage contract coherence check against witness
        let callee_proven_leakage = witness.properties().leakage.clone();
        if let Some(ref lc) = leakage_contract {
            if lc.arg_labels.len() != arity {
                return Err(LinkedAdmissionError::new(
                    E_LINKED_LEAKAGE_POLICY_WEAKENED,
                    format!(
                        "callee leakage contract arg_labels length ({}) != arity ({arity})",
                        lc.arg_labels.len()
                    ),
                ));
            }
            if lc.arg_labels.contains(&SecrecyLabel::Secret) && callee_proven_leakage.is_none() {
                return Err(LinkedAdmissionError::new(
                    E_LINKED_LEAKAGE_POLICY_WEAKENED,
                    "callee leakage contract declares Secret args without witness LeakagePolicyEvidence",
                ));
            }
        }

        // Nested layout check (only for composed StoreWorldCallee)
        if let Some(ref nested) = nested_layout {
            if !matches!(kind, BuiltinCalleeKind::StoreWorldCallee) {
                return Err(LinkedAdmissionError::new(
                    E_LINKED_TRANSITIVE_INCOMPATIBLE,
                    format!(
                        "non-StoreWorld built-in leaf `{}` cannot declare nested_layout call sites",
                        kind.canonical_name()
                    ),
                ));
            }
            if nested.caller_code_len == 0 || nested.caller_code_len > placed_bytes.len() {
                return Err(LinkedAdmissionError::new(
                    E_LINKED_PLACEMENT_MISMATCH,
                    "nested callee caller_code_len must lie in 1..=placed_bytes.len()",
                ));
            }
            nested
                .local_non_call_insns
                .validate_no_placeholder()
                .map_err(LinkedAdmissionError::from_bound_err)?;
            for cs in &nested.call_sites {
                cs.invocation_count
                    .validate_no_placeholder()
                    .map_err(LinkedAdmissionError::from_bound_err)?;
            }
            if let Some(ref sub_ctx) = nested.leakage_context {
                let (has_witness_evidence, witness_rank) = match callee_proven_leakage {
                    Some(ref ev) => (true, leakage_policy_rank(ev.policy)),
                    None => (false, 0u8),
                };
                let (
                    has_callee_contract,
                    contract_observer,
                    contract_rank,
                    contract_allow_declass,
                ) = match leakage_contract {
                    Some(ref lc) => (
                        true,
                        lc.observer_model.canonical_tag(),
                        leakage_policy_rank(lc.policy_kind),
                        lc.permitted_declassification,
                    ),
                    None => (false, 0u8, 0u8, false),
                };
                if let Err(err) = check_witness_leakage_coherence(
                    sub_ctx.observer_model.canonical_tag(),
                    leakage_policy_rank(sub_ctx.required_policy),
                    sub_ctx.allow_callee_declassification,
                    has_witness_evidence,
                    witness_rank,
                    has_callee_contract,
                    contract_observer,
                    contract_rank,
                    contract_allow_declass,
                ) {
                    return Err(map_leakage_core_err(
                        err,
                        "nested callee leakage_context is incoherent with callee witness evidence or contract",
                    ));
                }
            }
        }

        let callee_witness_blake3 = witness.callee_witness_blake3();
        let mut out = Self {
            kind,
            arity,
            lean_contract_ident,
            lean_linked_callee_ident,
            entry_precondition,
            target_offset,
            placed_bytes,
            placed_bytes_blake3,
            contract_id,
            sw_import_id,
            ssa_blake3,
            memory_effect,
            abi_id,
            exec_fn,
            peak_stack_fn,
            static_peak_stack_bytes,
            inclusive_bound,
            execution_model,
            checker_digest,
            required_isa_mask,
            leakage_contract,
            callee_proven_leakage,
            callee_witness_blake3,
            nested_layout,
            binding_blake3: [0u8; 32],
        };
        out.binding_blake3 = out.compute_binding_blake3();
        Ok(out)
    }

    pub const fn kind(&self) -> BuiltinCalleeKind {
        self.kind
    }

    pub const fn arity(&self) -> usize {
        self.arity
    }

    pub fn lean_contract_ident(&self) -> &str {
        &self.lean_contract_ident
    }

    pub fn lean_linked_callee_ident(&self) -> &str {
        &self.lean_linked_callee_ident
    }

    pub fn entry_precondition(&self) -> &EntryPreconditionBinding {
        &self.entry_precondition
    }

    pub const fn target_offset(&self) -> u64 {
        self.target_offset
    }

    pub fn placed_bytes(&self) -> &[u8] {
        &self.placed_bytes
    }

    pub const fn placed_bytes_blake3(&self) -> [u8; 32] {
        self.placed_bytes_blake3
    }

    pub const fn contract_id(&self) -> [u8; 32] {
        self.contract_id
    }

    pub const fn sw_import_id(&self) -> [u8; 32] {
        self.sw_import_id
    }

    pub const fn ssa_blake3(&self) -> [u8; 32] {
        self.ssa_blake3
    }

    pub const fn memory_effect(&self) -> LinkedMemoryEffect {
        self.memory_effect
    }

    pub const fn abi_id(&self) -> [u8; 32] {
        self.abi_id
    }

    pub fn exec_fn(&self) -> &ExecFnBinding {
        &self.exec_fn
    }

    pub fn peak_stack_fn(&self) -> &PeakStackFnBinding {
        &self.peak_stack_fn
    }

    pub const fn static_peak_stack_bytes(&self) -> u64 {
        self.static_peak_stack_bytes
    }

    pub fn inclusive_bound(&self) -> &ProvenBound {
        &self.inclusive_bound
    }

    pub fn execution_model(&self) -> &ExecutionModel {
        &self.execution_model
    }

    pub const fn checker_digest(&self) -> [u8; 32] {
        self.checker_digest
    }

    pub const fn required_isa_mask(&self) -> u32 {
        self.required_isa_mask
    }

    pub fn leakage_contract(&self) -> Option<&CalleeLeakageContract> {
        self.leakage_contract.as_ref()
    }

    pub fn callee_proven_leakage(&self) -> Option<&LeakagePolicyEvidence> {
        self.callee_proven_leakage.as_ref()
    }

    pub const fn callee_witness_blake3(&self) -> [u8; 32] {
        self.callee_witness_blake3
    }

    pub fn nested_layout(&self) -> Option<&NestedCalleeLayout> {
        self.nested_layout.as_ref()
    }

    pub const fn binding_blake3(&self) -> [u8; 32] {
        self.binding_blake3
    }
}

/// Caller specification submitted to [`ConsumerLinkedGraph::derive_and_bind`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CallerLinkedSpec {
    pub caller_name: String,
    pub caller_ssa_blake3: [u8; 32],
    pub caller_contract_id: [u8; 32],
    pub caller_abi_id: [u8; 32],
    pub caller_spec_id: Option<[u8; 32]>,
    pub execution_model: ExecutionModel,
    pub checker_digest: [u8; 32],
    pub caller_frame_bytes: u64,
    pub max_stack_bytes: u64,
    pub caller_non_call_insns: BoundExpr,
    pub input_domain: InputDomain,
    pub bound_theorem_ref: String,
    pub caller_isa_mask: u32,
    pub target_isa_mask: u32,
    pub caller_code_len: usize,
    pub linked_image_bytes: Vec<u8>,
    pub call_sites: Vec<DeclaredCallSite>,
    pub leakage_context: Option<CallerLeakageContext>,
    pub statement_authority: ConsumerAuthorityToken,
}

/// One consumer-verified call edge recorded inside [`ValidatedLinkedGraph`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedCallEdge {
    pub depth: usize,
    pub call_insn_offset: u64,
    pub resolved_global_target: u64,
    pub callee_import_id: [u8; 32],
    pub callee_contract_id: [u8; 32],
    pub callee_binding_blake3: [u8; 32],
    pub callee_kind: BuiltinCalleeKind,
}

/// Sealed, consumer-verified transitive linked dependency graph (private constructor,
/// ZERO `Deserialize`, ZERO `Default`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ValidatedLinkedGraph {
    caller_name: String,
    caller_ssa_blake3: [u8; 32],
    caller_contract_id: [u8; 32],
    caller_abi_id: [u8; 32],
    caller_spec_id: Option<[u8; 32]>,
    execution_model: ExecutionModel,
    checker_digest: [u8; 32],
    caller_code_len: usize,
    caller_code_blake3: [u8; 32],
    linked_image_len: usize,
    linked_image_blake3: [u8; 32],
    direct_callees: Vec<ResolvedLinkedCallee>,
    transitive_topo_order: Vec<[u8; 32]>,
    verified_edges: Vec<VerifiedCallEdge>,
    effective_isa_mask: u32,
    target_isa_mask: u32,
    composed_inclusive_bound: ProvenBound,
    composed_stack_bytes: u64,
    composed_stack_bound: ProvenBound,
    max_stack_bytes: u64,
    leakage_checked: bool,
    graph_blake3: [u8; 32],
}

impl ValidatedLinkedGraph {
    pub fn caller_name(&self) -> &str {
        &self.caller_name
    }

    pub const fn caller_ssa_blake3(&self) -> [u8; 32] {
        self.caller_ssa_blake3
    }

    pub const fn caller_contract_id(&self) -> [u8; 32] {
        self.caller_contract_id
    }

    pub const fn caller_abi_id(&self) -> [u8; 32] {
        self.caller_abi_id
    }

    pub const fn caller_spec_id(&self) -> Option<[u8; 32]> {
        self.caller_spec_id
    }

    pub fn execution_model(&self) -> &ExecutionModel {
        &self.execution_model
    }

    pub const fn checker_digest(&self) -> [u8; 32] {
        self.checker_digest
    }

    pub const fn caller_code_len(&self) -> usize {
        self.caller_code_len
    }

    pub const fn caller_code_blake3(&self) -> [u8; 32] {
        self.caller_code_blake3
    }

    pub const fn linked_image_len(&self) -> usize {
        self.linked_image_len
    }

    pub const fn linked_image_blake3(&self) -> [u8; 32] {
        self.linked_image_blake3
    }

    pub fn direct_callees(&self) -> &[ResolvedLinkedCallee] {
        &self.direct_callees
    }

    pub fn transitive_topo_order(&self) -> &[[u8; 32]] {
        &self.transitive_topo_order
    }

    pub fn verified_edges(&self) -> &[VerifiedCallEdge] {
        &self.verified_edges
    }

    pub const fn effective_isa_mask(&self) -> u32 {
        self.effective_isa_mask
    }

    pub const fn target_isa_mask(&self) -> u32 {
        self.target_isa_mask
    }

    pub fn composed_inclusive_bound(&self) -> &ProvenBound {
        &self.composed_inclusive_bound
    }

    pub const fn composed_stack_bytes(&self) -> u64 {
        self.composed_stack_bytes
    }

    pub fn composed_stack_bound(&self) -> &ProvenBound {
        &self.composed_stack_bound
    }

    pub const fn max_stack_bytes(&self) -> u64 {
        self.max_stack_bytes
    }

    pub const fn leakage_checked(&self) -> bool {
        self.leakage_checked
    }

    pub const fn graph_blake3(&self) -> [u8; 32] {
        self.graph_blake3
    }
}

/// Entry point for consumer-owned linked dependency derivation and binding.
pub struct ConsumerLinkedGraph;

impl ConsumerLinkedGraph {
    /// Derives the complete transitive dependency graph for `caller`, verifies every call site's
    /// `call rel32` (`0xE8`) placement, placed callee bytes, contract/ABI/source identity,
    /// execution-model & checker consistency, transitive ISA eligibility, leakage compatibility,
    /// checked inclusive native-instruction bound, and transitive stack budget.
    pub fn derive_and_bind(
        caller: &CallerLinkedSpec,
        callee_catalog: &BTreeMap<[u8; 32], ResolvedLinkedCallee>,
    ) -> Result<ValidatedLinkedGraph, LinkedAdmissionError> {
        let CallerLinkedSpec {
            caller_name,
            caller_ssa_blake3,
            caller_contract_id,
            caller_abi_id,
            caller_spec_id,
            execution_model,
            checker_digest,
            caller_frame_bytes,
            max_stack_bytes,
            caller_non_call_insns,
            input_domain,
            bound_theorem_ref,
            caller_isa_mask,
            target_isa_mask,
            caller_code_len,
            linked_image_bytes,
            call_sites,
            leakage_context,
            statement_authority,
        } = caller;

        if !is_valid_ascii_ident(caller_name) || !is_valid_ascii_ident(bound_theorem_ref) {
            return Err(LinkedAdmissionError::new(
                E_LINKED_INVALID_IDENTIFIER,
                "caller_name and bound_theorem_ref must be valid non-empty ASCII identifiers",
            ));
        }
        if execution_model.is_model_only() {
            return Err(LinkedAdmissionError::new(
                E_ADMISSION_MODEL_ONLY_NOT_ADMITTED,
                "model-only execution model cannot undergo linked admission",
            ));
        }
        if *checker_digest == [0u8; 32] {
            return Err(LinkedAdmissionError::new(
                E_LINKED_CHECKER_MISMATCH,
                "caller checker_digest must be non-zero",
            ));
        }
        if !statement_authority.is_consumer_owned()
            || statement_authority.statement_blake3() == [0u8; 32]
        {
            return Err(LinkedAdmissionError::new(
                E_LINKED_CONTRACT_MISMATCH,
                "linked admission requires a consumer-minted ConsumerAuthorityToken",
            ));
        }
        if *caller_code_len == 0 || *caller_code_len > linked_image_bytes.len() {
            return Err(LinkedAdmissionError::new(
                E_LINKED_PLACEMENT_MISMATCH,
                "caller_code_len must lie in 1..=linked_image_bytes.len()",
            ));
        }
        input_domain
            .validate()
            .map_err(LinkedAdmissionError::from_bound_err)?;
        caller_non_call_insns
            .validate_no_placeholder()
            .map_err(LinkedAdmissionError::from_bound_err)?;
        caller_non_call_insns
            .validate_vars_declared(input_domain)
            .map_err(LinkedAdmissionError::from_bound_err)?;

        let mut ctx = DfsVerifyCtx {
            root_ssa_blake3: *caller_ssa_blake3,
            root_model: execution_model,
            root_checker_digest: *checker_digest,
            root_domain: input_domain,
            linked_image_bytes,
            callee_catalog,
            visiting: BTreeSet::new(),
            visited: BTreeSet::new(),
            topo_order: Vec::new(),
            verified_edges: Vec::new(),
            effective_isa_mask: *caller_isa_mask,
            leakage_checked: leakage_context.is_some(),
        };
        ctx.visiting.insert(*caller_ssa_blake3);

        let mut direct_callees: Vec<ResolvedLinkedCallee> = Vec::new();
        let mut seen_direct_ids: BTreeSet<[u8; 32]> = BTreeSet::new();
        let mut seen_call_offs: BTreeSet<u64> = BTreeSet::new();
        let mut max_child_stack_edge: u64 = 0;
        let mut bound_terms: Vec<BoundExpr> = Vec::with_capacity(call_sites.len().saturating_add(1));
        bound_terms.push(caller_non_call_insns.clone());

        for site in call_sites {
            if !seen_call_offs.insert(site.call_insn_offset) {
                return Err(LinkedAdmissionError::new(
                    E_LINKED_PLACEMENT_MISMATCH,
                    format!("duplicate call_insn_offset {} in caller", site.call_insn_offset),
                ));
            }
            let callee = verify_edge_recursive(
                &mut ctx,
                1,
                0,
                *caller_code_len,
                linked_image_bytes.len(),
                site,
                leakage_context.as_ref(),
            )?;

            if seen_direct_ids.insert(callee.sw_import_id()) {
                direct_callees.push(callee.clone());
            }

            // Inclusive native-instruction accounting: `1 + callee.inclusive_bound` (scaled by invocation_count)
            check_domain_covers(input_domain, callee.inclusive_bound().input_domain())?;
            site.invocation_count
                .validate_no_placeholder()
                .map_err(LinkedAdmissionError::from_bound_err)?;
            site.invocation_count
                .validate_vars_declared(input_domain)
                .map_err(LinkedAdmissionError::from_bound_err)?;
            let call_plus_callee = BoundExpr::Add(
                Box::new(BoundExpr::Const(1)),
                Box::new(callee.inclusive_bound().expr().clone()),
            );
            let site_term = match &site.invocation_count {
                BoundExpr::Const(1) => call_plus_callee,
                other => BoundExpr::Mul(Box::new(other.clone()), Box::new(call_plus_callee)),
            };
            bound_terms.push(site_term);

            // Transitive stack accounting: `8 + callee_peak_stack` (Verus-verified checked sum)
            let edge_stack = check_inclusive_step_sum(8u64, callee.static_peak_stack_bytes())
                .map_err(|err| {
                    map_window_core_err(
                        err,
                        1,
                        "u64 overflow computing 8 + callee_peak_stack",
                        E_LINKED_STACK_BUDGET_EXCEEDED,
                    )
                })?;
            if edge_stack > max_child_stack_edge {
                max_child_stack_edge = edge_stack;
            }
        }

        // Pairwise non-overlap of distinct direct callee placements in linked_image_bytes.
        verify_direct_callee_non_overlap(&direct_callees)?;

        // Transitive hardware ISA eligibility check.
        if (*target_isa_mask & ctx.effective_isa_mask) != ctx.effective_isa_mask {
            return Err(LinkedAdmissionError::new(
                E_LINKED_ISA_INELIGIBLE,
                format!(
                    "target ISA mask 0x{target_isa_mask:x} does not satisfy transitive required ISA mask 0x{:x}",
                    ctx.effective_isa_mask
                ),
            ));
        }

        // Certify composed inclusive native-instruction bound & check u64 overflow eagerly.
        let composed_expr = if bound_terms.len() == 1 {
            bound_terms.remove(0)
        } else {
            BoundExpr::Sum(bound_terms)
        };
        let composed_inclusive_bound = ProvenBound::new(
            ResourceUnit::InclusiveNativeInstructions,
            input_domain.clone(),
            composed_expr,
            execution_model.clone(),
            AccountingRule::InclusiveNativeInsnCount,
            bound_theorem_ref.clone(),
        )
        .map_err(LinkedAdmissionError::from_bound_err)?;
        check_bound_no_u64_overflow(&composed_inclusive_bound)?;

        // Certify composed transitive stack bound: `caller_frame + max_call_site(8 + callee_peak_stack)`.
        let composed_stack_bytes =
            check_composed_stack_budget(*caller_frame_bytes, max_child_stack_edge, *max_stack_bytes)
                .map_err(|err| {
                    map_window_core_err(
                        err,
                        1,
                        "composed transitive stack check failed",
                        E_LINKED_STACK_BUDGET_EXCEEDED,
                    )
                })?;
        let stack_domain = InputDomain::new("static_linked_stack", BTreeMap::new())
            .map_err(LinkedAdmissionError::from_bound_err)?;
        let composed_stack_bound = ProvenBound::new(
            ResourceUnit::StackBytes,
            stack_domain,
            BoundExpr::Const(composed_stack_bytes),
            execution_model.clone(),
            AccountingRule::StaticPeakStackBytes,
            format!("{bound_theorem_ref}_stack"),
        )
        .map_err(LinkedAdmissionError::from_bound_err)?;

        let caller_code_blake3 = *blake3::hash(&linked_image_bytes[..*caller_code_len]).as_bytes();
        let linked_image_blake3 = *blake3::hash(linked_image_bytes).as_bytes();
        let linked_image_len = linked_image_bytes.len();

        let mut graph = ValidatedLinkedGraph {
            caller_name: caller_name.clone(),
            caller_ssa_blake3: *caller_ssa_blake3,
            caller_contract_id: *caller_contract_id,
            caller_abi_id: *caller_abi_id,
            caller_spec_id: *caller_spec_id,
            execution_model: execution_model.clone(),
            checker_digest: *checker_digest,
            caller_code_len: *caller_code_len,
            caller_code_blake3,
            linked_image_len,
            linked_image_blake3,
            direct_callees,
            transitive_topo_order: ctx.topo_order,
            verified_edges: ctx.verified_edges,
            effective_isa_mask: ctx.effective_isa_mask,
            target_isa_mask: *target_isa_mask,
            composed_inclusive_bound,
            composed_stack_bytes,
            composed_stack_bound,
            max_stack_bytes: *max_stack_bytes,
            leakage_checked: ctx.leakage_checked,
            graph_blake3: [0u8; 32],
        };
        graph.graph_blake3 = graph.compute_graph_blake3();
        Ok(graph)
    }
}

/// Sealed bundle binding a Step 3 [`AdmissionCapability`] to a consumer-verified
/// [`ValidatedLinkedGraph`] (private constructor, ZERO `Deserialize`, ZERO `Default`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConsumerLinkedAdmissionBundle {
    capability: AdmissionCapability,
    linked_graph: ValidatedLinkedGraph,
    bundle_blake3: [u8; 32],
}

impl ConsumerLinkedAdmissionBundle {
    /// Binds an authorized [`AdmissionCapability`] to a consumer-derived [`ValidatedLinkedGraph`],
    /// rejecting any identity, image, checker, model, bound, or leakage mismatch fail-closed.
    pub fn bind(
        capability: &AdmissionCapability,
        linked_graph: ValidatedLinkedGraph,
    ) -> Result<Self, LinkedAdmissionError> {
        let cap_ids = capability.identities();
        if cap_ids.source_ssa_blake3 != linked_graph.caller_ssa_blake3 {
            return Err(LinkedAdmissionError::new(
                E_LINKED_CONTRACT_MISMATCH,
                "AdmissionCapability source_ssa_blake3 disagrees with ValidatedLinkedGraph caller_ssa_blake3",
            ));
        }
        if let Some(expected_spec_id) = linked_graph.caller_spec_id {
            if cap_ids.spec_id != Some(expected_spec_id) {
                return Err(LinkedAdmissionError::new(
                    E_LINKED_CONTRACT_MISMATCH,
                    "AdmissionCapability spec_id disagrees with ValidatedLinkedGraph caller_spec_id",
                ));
            }
        }
        if cap_ids.artifact_blake3 != linked_graph.linked_image_blake3 {
            return Err(LinkedAdmissionError::new(
                E_LINKED_CALLEE_SUBSTITUTION,
                "AdmissionCapability artifact_blake3 disagrees with ValidatedLinkedGraph linked_image_blake3",
            ));
        }
        if cap_ids.checker_digest != linked_graph.checker_digest {
            return Err(LinkedAdmissionError::new(
                E_LINKED_CHECKER_MISMATCH,
                "AdmissionCapability checker_digest disagrees with ValidatedLinkedGraph checker_digest",
            ));
        }
        if capability.execution_model().effective_admitted_model()
            != linked_graph.execution_model.effective_admitted_model()
        {
            return Err(LinkedAdmissionError::new(
                E_LINKED_MODEL_MISMATCH,
                "AdmissionCapability execution_model disagrees with ValidatedLinkedGraph execution_model",
            ));
        }
        if capability.proven_bound().unit() != ResourceUnit::InclusiveNativeInstructions
            || capability.proven_bound().digest_blake3()
                != linked_graph.composed_inclusive_bound.digest_blake3()
        {
            return Err(LinkedAdmissionError::new(
                E_LINKED_BOUND_WRONG_UNIT,
                "AdmissionCapability proven_bound disagrees with ValidatedLinkedGraph composed inclusive bound",
            ));
        }
        if matches!(capability.profile(), ReleaseProfile::SecretHandlingExecution)
            && !linked_graph.leakage_checked
        {
            return Err(LinkedAdmissionError::new(
                E_LINKED_LEAKAGE_POLICY_WEAKENED,
                "SecretHandlingExecution linked admission requires call-site leakage checking",
            ));
        }

        let mut h = blake3::Hasher::new();
        h.update(LINKED_ADMISSION_BUNDLE_DIGEST_DOMAIN.as_bytes());
        h.update(&[0u8]);
        h.update(&capability.capability_blake3());
        h.update(&linked_graph.graph_blake3);
        let bundle_blake3 = *h.finalize().as_bytes();

        Ok(Self {
            capability: capability.clone(),
            linked_graph,
            bundle_blake3,
        })
    }

    pub fn capability(&self) -> &AdmissionCapability {
        &self.capability
    }

    pub fn linked_graph(&self) -> &ValidatedLinkedGraph {
        &self.linked_graph
    }

    pub const fn bundle_blake3(&self) -> [u8; 32] {
        self.bundle_blake3
    }

    /// Derives a Step 3 [`AdmissionSlotBinding`] directly from the bound capability.
    pub fn to_slot_binding(&self) -> Result<AdmissionSlotBinding, LinkedAdmissionError> {
        AdmissionSlotBinding::from_capability(&self.capability).map_err(|e| {
            LinkedAdmissionError::new(e.code, format!("linked slot binding failed: {}", e.message))
        })
    }

    /// Derives a Step 3 [`CallableCalleeWitness`] directly from the bound capability so this
    /// certified linked caller can itself be invoked as a nested callee by higher-level callers.
    pub fn to_callable_callee_witness(&self) -> Result<CallableCalleeWitness, LinkedAdmissionError> {
        CallableCalleeWitness::from_capability(&self.capability).map_err(|e| {
            LinkedAdmissionError::new(
                e.code,
                format!("linked callable callee witness failed: {}", e.message),
            )
        })
    }
}

/// Decodes a 5-byte x86-64 `call rel32` (`0xE8 <i32 le>`) instruction at `call_insn_offset`
/// inside `code_bytes` and returns the exact resolved relative target offset.
pub fn decode_call_rel32_at(
    code_bytes: &[u8],
    call_insn_offset: u64,
) -> Result<u64, LinkedAdmissionError> {
    let off = usize::try_from(call_insn_offset).map_err(|_| {
        LinkedAdmissionError::new(E_LINKED_PLACEMENT_MISMATCH, "call_insn_offset exceeds usize")
    })?;
    let end = off.checked_add(5).ok_or_else(|| {
        LinkedAdmissionError::new(E_LINKED_PLACEMENT_MISMATCH, "call_insn_offset + 5 overflows")
    })?;
    let slice = code_bytes.get(off..end).ok_or_else(|| {
        LinkedAdmissionError::new(
            E_LINKED_PLACEMENT_MISMATCH,
            format!("call rel32 at offset {call_insn_offset} exceeds code slice len {}", code_bytes.len()),
        )
    })?;
    if slice[0] != 0xe8 {
        return Err(LinkedAdmissionError::new(
            E_LINKED_PLACEMENT_MISMATCH,
            format!(
                "expected x86-64 call rel32 opcode 0xE8 at offset {call_insn_offset}, got 0x{:02x}",
                slice[0]
            ),
        ));
    }
    let disp = i32::from_le_bytes([slice[1], slice[2], slice[3], slice[4]]);
    let next_pc = call_insn_offset.checked_add(5).ok_or_else(|| {
        LinkedAdmissionError::new(E_LINKED_PLACEMENT_MISMATCH, "call next_pc overflows u64")
    })?;
    let target = if disp >= 0 {
        next_pc.checked_add(disp as u64)
    } else {
        next_pc.checked_sub(disp.unsigned_abs() as u64)
    };
    target.ok_or_else(|| {
        LinkedAdmissionError::new(
            E_LINKED_PLACEMENT_MISMATCH,
            format!("call rel32 target from {next_pc} + ({disp}) underflows/overflows"),
        )
    })
}

/// Encodes a 5-byte x86-64 `call rel32` (`0xE8 <i32 le>`) instruction jumping from
/// `call_insn_offset` to `target_offset`.
pub fn encode_call_rel32(
    call_insn_offset: u64,
    target_offset: u64,
) -> Result<[u8; 5], LinkedAdmissionError> {
    let next_pc = call_insn_offset.checked_add(5).ok_or_else(|| {
        LinkedAdmissionError::new(E_LINKED_PLACEMENT_MISMATCH, "call next_pc overflows u64")
    })?;
    let disp_i128 = i128::from(target_offset) - i128::from(next_pc);
    let disp = i32::try_from(disp_i128).map_err(|_| {
        LinkedAdmissionError::new(
            E_LINKED_PLACEMENT_MISMATCH,
            format!("call rel32 displacement {disp_i128} exceeds i32 range"),
        )
    })?;
    let le = disp.to_le_bytes();
    Ok([0xe8, le[0], le[1], le[2], le[3]])
}

struct DfsVerifyCtx<'a> {
    root_ssa_blake3: [u8; 32],
    root_model: &'a ExecutionModel,
    root_checker_digest: [u8; 32],
    root_domain: &'a InputDomain,
    linked_image_bytes: &'a [u8],
    callee_catalog: &'a BTreeMap<[u8; 32], ResolvedLinkedCallee>,
    visiting: BTreeSet<[u8; 32]>,
    visited: BTreeSet<[u8; 32]>,
    topo_order: Vec<[u8; 32]>,
    verified_edges: Vec<VerifiedCallEdge>,
    effective_isa_mask: u32,
    leakage_checked: bool,
}

fn verify_edge_recursive<'a>(
    ctx: &mut DfsVerifyCtx<'a>,
    depth: usize,
    enclosing_base: u64,
    enclosing_code_len: usize,
    enclosing_window_len: usize,
    site: &DeclaredCallSite,
    enclosing_leakage_ctx: Option<&CallerLeakageContext>,
) -> Result<&'a ResolvedLinkedCallee, LinkedAdmissionError> {
    if depth > MAX_LINKED_GRAPH_DEPTH {
        return Err(LinkedAdmissionError::new(
            E_LINKED_DEPENDENCY_CYCLE,
            format!("linked call graph depth exceeded maximum {MAX_LINKED_GRAPH_DEPTH}"),
        ));
    }

    let DeclaredCallSite {
        call_insn_offset,
        callee_import_id,
        expected_contract_id,
        expected_abi_id,
        expected_target_offset,
        caller_arg_labels,
        invocation_count: _,
    } = site;

    if ctx.visiting.contains(callee_import_id) {
        return Err(LinkedAdmissionError::new(
            E_LINKED_DEPENDENCY_CYCLE,
            "detected dependency cycle in linked callee graph",
        ));
    }

    let callee = ctx.callee_catalog.get(callee_import_id).ok_or_else(|| {
        LinkedAdmissionError::new(
            E_LINKED_MISSING_CALLEE,
            "call site references callee sw_import_id absent from resolved callee catalog",
        )
    })?;

    if callee.ssa_blake3 == ctx.root_ssa_blake3 || ctx.visiting.contains(&callee.ssa_blake3) {
        return Err(LinkedAdmissionError::new(
            E_LINKED_DEPENDENCY_CYCLE,
            "detected cyclic dependency on caller/ancestor ssa_blake3",
        ));
    }

    // Contract, import, and ABI identity verification
    if callee.sw_import_id != *callee_import_id
        || callee.contract_id != *expected_contract_id
        || callee.abi_id != *expected_abi_id
    {
        return Err(LinkedAdmissionError::new(
            E_LINKED_CONTRACT_MISMATCH,
            format!(
                "callee `{}` contract_id/sw_import_id/abi_id disagrees with call-site expectation",
                callee.kind.canonical_name()
            ),
        ));
    }

    // Execution-model & checker-digest consistency
    if callee.execution_model.is_model_only() {
        return Err(LinkedAdmissionError::new(
            E_ADMISSION_MODEL_ONLY_NOT_ADMITTED,
            "callee carries model-only execution model",
        ));
    }
    if callee.execution_model.effective_admitted_model() != ctx.root_model.effective_admitted_model()
    {
        let code = if depth == 1 {
            E_LINKED_MODEL_MISMATCH
        } else {
            E_LINKED_TRANSITIVE_INCOMPATIBLE
        };
        return Err(LinkedAdmissionError::new(
            code,
            format!(
                "callee execution model `{}` disagrees with caller `{}` at depth {depth}",
                callee.execution_model.label(),
                ctx.root_model.label()
            ),
        ));
    }
    if callee.checker_digest != ctx.root_checker_digest {
        let code = if depth == 1 {
            E_LINKED_CHECKER_MISMATCH
        } else {
            E_LINKED_TRANSITIVE_INCOMPATIBLE
        };
        return Err(LinkedAdmissionError::new(
            code,
            format!("callee checker_digest disagrees with caller pin at depth {depth}"),
        ));
    }

    // Decode `call rel32` inside enclosing code prefix and verify exact placement
    if enclosing_code_len == 0 || enclosing_code_len > enclosing_window_len {
        let code = if depth > 1 {
            E_LINKED_NESTED_PLACEMENT_OUT_OF_WINDOW
        } else {
            E_LINKED_PLACEMENT_MISMATCH
        };
        return Err(LinkedAdmissionError::new(
            code,
            format!(
                "enclosing_code_len ({enclosing_code_len}) must lie in 1..={enclosing_window_len} at depth {depth}"
            ),
        ));
    }
    let base_usize = usize::try_from(enclosing_base).map_err(|_| {
        LinkedAdmissionError::new(E_LINKED_PLACEMENT_MISMATCH, "enclosing_base exceeds usize")
    })?;
    let enclosing_window_end = base_usize
        .checked_add(enclosing_window_len)
        .ok_or_else(|| {
            LinkedAdmissionError::new(E_LINKED_PLACEMENT_MISMATCH, "enclosing window end overflow")
        })?;
    let code_end = base_usize.checked_add(enclosing_code_len).ok_or_else(|| {
        LinkedAdmissionError::new(E_LINKED_PLACEMENT_MISMATCH, "enclosing code end overflow")
    })?;
    let enclosing_code = ctx
        .linked_image_bytes
        .get(base_usize..code_end)
        .ok_or_else(|| {
            LinkedAdmissionError::new(
                E_LINKED_PLACEMENT_MISMATCH,
                "enclosing code prefix falls outside linked_image_bytes",
            )
        })?;
    let decoded_local_target = decode_call_rel32_at(enclosing_code, *call_insn_offset)?;
    if decoded_local_target != *expected_target_offset {
        return Err(LinkedAdmissionError::new(
            E_LINKED_PLACEMENT_MISMATCH,
            format!(
                "call rel32 at offset {call_insn_offset} decodes to target {decoded_local_target}, expected {expected_target_offset}"
            ),
        ));
    }
    if depth == 1 && decoded_local_target != callee.target_offset {
        return Err(LinkedAdmissionError::new(
            E_LINKED_PLACEMENT_MISMATCH,
            format!(
                "call rel32 target {decoded_local_target} disagrees with callee bound target_offset {}",
                callee.target_offset
            ),
        ));
    }
    let enclosing_code_len_u64 = u64::try_from(enclosing_code_len).map_err(|_| {
        LinkedAdmissionError::new(E_LINKED_PLACEMENT_MISMATCH, "enclosing_code_len overflows u64")
    })?;
    if decoded_local_target < enclosing_code_len_u64 {
        return Err(LinkedAdmissionError::new(
            E_LINKED_PLACEMENT_MISMATCH,
            format!(
                "call rel32 target {decoded_local_target} falls inside enclosing caller code prefix 0..{enclosing_code_len_u64}"
            ),
        ));
    }
    let global_target = enclosing_base
        .checked_add(decoded_local_target)
        .ok_or_else(|| {
            LinkedAdmissionError::new(E_LINKED_PLACEMENT_MISMATCH, "global target offset overflows u64")
        })?;
    let code_end_u64 = u64::try_from(code_end).map_err(|_| {
        LinkedAdmissionError::new(E_LINKED_PLACEMENT_MISMATCH, "enclosing code_end exceeds u64")
    })?;
    let linked_len_u64 = u64::try_from(ctx.linked_image_bytes.len()).map_err(|_| {
        LinkedAdmissionError::new(E_LINKED_PLACEMENT_MISMATCH, "linked_image_bytes len exceeds u64")
    })?;
    let callee_len_u64 = u64::try_from(callee.placed_bytes.len()).map_err(|_| {
        LinkedAdmissionError::new(E_LINKED_PLACEMENT_MISMATCH, "callee placed_bytes len exceeds u64")
    })?;
    let parent_win_end_u64 = u64::try_from(enclosing_window_end).map_err(|_| {
        LinkedAdmissionError::new(E_LINKED_PLACEMENT_MISMATCH, "enclosing window end exceeds u64")
    })?;
    let global_end_u64 = validate_callee_placement_window(
        code_end_u64,
        linked_len_u64,
        global_target,
        callee_len_u64,
        code_end_u64,
        parent_win_end_u64,
    )
    .map_err(|err| {
        map_window_core_err(
            err,
            depth,
            "callee placement window check failed",
            E_LINKED_STACK_BUDGET_EXCEEDED,
        )
    })?;
    let global_start = usize::try_from(global_target).map_err(|_| {
        LinkedAdmissionError::new(E_LINKED_PLACEMENT_MISMATCH, "global target exceeds usize")
    })?;
    let global_end = usize::try_from(global_end_u64).map_err(|_| {
        LinkedAdmissionError::new(E_LINKED_PLACEMENT_MISMATCH, "callee placed end exceeds usize")
    })?;
    let image_slice = ctx
        .linked_image_bytes
        .get(global_start..global_end)
        .ok_or_else(|| {
            LinkedAdmissionError::new(
                E_LINKED_PLACEMENT_MISMATCH,
                format!(
                    "callee placed range [{global_start}..{global_end}) exceeds linked_image_bytes len {}",
                    ctx.linked_image_bytes.len()
                ),
            )
        })?;
    if image_slice != callee.placed_bytes.as_slice()
        || *blake3::hash(image_slice).as_bytes() != callee.placed_bytes_blake3
    {
        return Err(LinkedAdmissionError::new(
            E_LINKED_CALLEE_SUBSTITUTION,
            format!(
                "linked image bytes at [{global_start}..{global_end}) disagree with certified `{}` placed bytes",
                callee.kind.canonical_name()
            ),
        ));
    }

    // Leakage compatibility check (fail-closed on EVERY edge under a secret-handling context)
    if let Some(lctx) = enclosing_leakage_ctx {
        let Some(arg_labels) = caller_arg_labels else {
            return Err(LinkedAdmissionError::new(
                E_LINKED_LEAKAGE_MISSING_CALLER_ARG_LABELS,
                format!(
                    "secret-handling call site to `{}` at depth {depth} omits required caller_arg_labels",
                    callee.kind.canonical_name()
                ),
            ));
        };
        let Some(contract) = &callee.leakage_contract else {
            return Err(LinkedAdmissionError::new(
                E_LINKED_LEAKAGE_MISSING_CALLEE_CONTRACT,
                format!(
                    "secret-handling call site invokes `{}` at depth {depth} lacking a declared CalleeLeakageContract",
                    callee.kind.canonical_name()
                ),
            ));
        };
        let Some(proven_leakage) = callee.callee_proven_leakage.as_ref() else {
            return Err(LinkedAdmissionError::new(
                E_LINKED_LEAKAGE_UNPROVEN,
                format!(
                    "secret-handling call site invokes `{}` at depth {depth} lacking proven LeakagePolicyEvidence",
                    callee.kind.canonical_name()
                ),
            ));
        };
        check_call_site_leakage_compatibility(lctx, arg_labels, contract, Some(proven_leakage))?;
        ctx.leakage_checked = true;
    } else if let Some(arg_labels) = caller_arg_labels {
        if arg_labels.contains(&SecrecyLabel::Secret) {
            if callee.leakage_contract.is_none() {
                return Err(LinkedAdmissionError::new(
                    E_LINKED_LEAKAGE_SECRET_TO_PUBLIC,
                    "call site passes Secret argument to callee lacking a leakage contract (defaults to Public)",
                ));
            }
            return Err(LinkedAdmissionError::new(
                E_LINKED_LEAKAGE_POLICY_WEAKENED,
                "call site passes Secret argument without CallerLeakageContext",
            ));
        }
    }

    ctx.effective_isa_mask |= callee.required_isa_mask;
    ctx.verified_edges.push(VerifiedCallEdge {
        depth,
        call_insn_offset: *call_insn_offset,
        resolved_global_target: global_target,
        callee_import_id: callee.sw_import_id,
        callee_contract_id: callee.contract_id,
        callee_binding_blake3: callee.binding_blake3,
        callee_kind: callee.kind,
    });

    // Recurse into transitive children for composed StoreWorld callees
    ctx.visiting.insert(callee.sw_import_id);
    if let Some(ref nested) = callee.nested_layout {
        let mut nested_max_edge_stack: u64 = 0;
        let mut nested_bound_terms: Vec<BoundExpr> =
            Vec::with_capacity(nested.call_sites.len().saturating_add(1));
        nested_bound_terms.push(nested.local_non_call_insns.clone());
        let mut nested_seen_offs: BTreeSet<u64> = BTreeSet::new();
        let mut nested_seen_callees: BTreeMap<[u8; 32], u64> = BTreeMap::new();
        let mut nested_distinct_callees: Vec<ResolvedLinkedCallee> = Vec::new();

        for child_site in &nested.call_sites {
            if !nested_seen_offs.insert(child_site.call_insn_offset) {
                ctx.visiting.remove(&callee.sw_import_id);
                return Err(LinkedAdmissionError::new(
                    E_LINKED_PLACEMENT_MISMATCH,
                    "duplicate call_insn_offset inside nested callee",
                ));
            }
            let child_leakage_ctx = match (enclosing_leakage_ctx, nested.leakage_context.as_ref()) {
                (Some(enc), Some(sub)) => {
                    if let Err(err) = check_nested_leakage_monotonicity(
                        enc.observer_model.canonical_tag(),
                        leakage_policy_rank(enc.required_policy),
                        enc.allow_callee_declassification,
                        sub.observer_model.canonical_tag(),
                        leakage_policy_rank(sub.required_policy),
                        sub.allow_callee_declassification,
                    ) {
                        ctx.visiting.remove(&callee.sw_import_id);
                        return Err(map_leakage_core_err(
                            err,
                            "nested callee leakage_context violates monotonicity w.r.t. enclosing caller",
                        ));
                    }
                    Some(sub)
                }
                (Some(enc), None) => Some(enc),
                (None, Some(sub)) => Some(sub),
                (None, None) => None,
            };
            let child = verify_edge_recursive(
                ctx,
                depth + 1,
                global_target,
                nested.caller_code_len,
                callee.placed_bytes.len(),
                child_site,
                child_leakage_ctx,
            )?;
            if let Some(&prior_off) = nested_seen_callees.get(&child.sw_import_id) {
                if prior_off != child.target_offset {
                    ctx.visiting.remove(&callee.sw_import_id);
                    return Err(LinkedAdmissionError::new(
                        E_LINKED_PLACEMENT_MISMATCH,
                        format!(
                            "nested sibling calls to sw_import_id={:?} disagree on target_offset ({prior_off} vs {})",
                            child.sw_import_id, child.target_offset
                        ),
                    ));
                }
            } else {
                nested_seen_callees.insert(child.sw_import_id, child.target_offset);
                nested_distinct_callees.push(child.clone());
            }
            check_domain_covers(ctx.root_domain, child.inclusive_bound().input_domain())?;
            let child_stack_edge = check_inclusive_step_sum(8u64, child.static_peak_stack_bytes)
                .map_err(|err| {
                    map_window_core_err(
                        err,
                        depth,
                        "u64 overflow computing nested 8 + child_peak_stack",
                        E_LINKED_TRANSITIVE_INCOMPATIBLE,
                    )
                })?;
            if child_stack_edge > nested_max_edge_stack {
                nested_max_edge_stack = child_stack_edge;
            }
            let child_term = BoundExpr::Add(
                Box::new(BoundExpr::Const(1)),
                Box::new(child.inclusive_bound.expr().clone()),
            );
            let scaled = match &child_site.invocation_count {
                BoundExpr::Const(1) => child_term,
                other => BoundExpr::Mul(Box::new(other.clone()), Box::new(child_term)),
            };
            nested_bound_terms.push(scaled);
        }

        // Pairwise non-overlap across distinct nested sibling callee placements (P3-12).
        if let Err(err) = verify_direct_callee_non_overlap(&nested_distinct_callees) {
            ctx.visiting.remove(&callee.sw_import_id);
            return Err(err);
        }

        // Verify transitive stack budget consistency of intermediate callee
        if let Err(err) = check_composed_stack_budget(
            nested.local_frame_bytes,
            nested_max_edge_stack,
            callee.static_peak_stack_bytes,
        ) {
            ctx.visiting.remove(&callee.sw_import_id);
            return Err(map_window_core_err(
                err,
                depth,
                "nested callee declared peak stack violates transitive stack budget",
                E_LINKED_TRANSITIVE_INCOMPATIBLE,
            ));
        }

        // Verify transitive inclusive-bound consistency at root domain boundary points
        let recomputed_nested_expr = if nested_bound_terms.len() == 1 {
            nested_bound_terms.remove(0)
        } else {
            BoundExpr::Sum(nested_bound_terms)
        };
        verify_nested_bound_dominates(
            ctx.root_domain,
            &callee.inclusive_bound,
            &recomputed_nested_expr,
        )?;
    }
    ctx.visiting.remove(&callee.sw_import_id);

    if ctx.visited.insert(callee.sw_import_id) {
        ctx.topo_order.push(callee.sw_import_id);
    }

    Ok(callee)
}

fn verify_direct_callee_non_overlap(
    direct_callees: &[ResolvedLinkedCallee],
) -> Result<(), LinkedAdmissionError> {
    let (mut offsets, mut lens) = (Vec::with_capacity(direct_callees.len()), Vec::with_capacity(direct_callees.len()));
    for c in direct_callees {
        let len_u64 = u64::try_from(c.placed_bytes.len())
            .map_err(|_| LinkedAdmissionError::new(E_BOUND_OVERFLOW, "callee placed_bytes len overflows u64"))?;
        offsets.push(c.target_offset);
        lens.push(len_u64);
    }
    prove_nested_siblings_non_overlapping(&offsets, &lens).map_err(|err| match err {
        BoundDominanceError::SiblingRangeOverflow => {
            LinkedAdmissionError::new(E_LINKED_PLACEMENT_MISMATCH, "callee range end overflows u64")
        }
        BoundDominanceError::SiblingRangesOverlap | BoundDominanceError::DimensionMismatch
        | BoundDominanceError::InvalidDomainBounds | BoundDominanceError::UnboundedDeficit
        | BoundDominanceError::UnboundedVariable | BoundDominanceError::ArithmeticOverflow
        | BoundDominanceError::NotDominated | BoundDominanceError::U64Overflow => LinkedAdmissionError::new(
            E_LINKED_PLACEMENT_MISMATCH, "overlapping callee byte placements rejected by Verus bound_dominance_core",
        ),
    })
}

fn check_domain_covers(
    caller_domain: &InputDomain,
    callee_domain: &InputDomain,
) -> Result<(), LinkedAdmissionError> {
    for (param, callee_range) in &callee_domain.params {
        let Some(caller_range) = caller_domain.params.get(param) else {
            return Err(LinkedAdmissionError::new(
                E_LINKED_TRANSITIVE_INCOMPATIBLE,
                format!(
                    "callee bound parameter `{param}` is not declared in caller InputDomain `{}`",
                    caller_domain.name
                ),
            ));
        };
        if caller_range.min < callee_range.min {
            return Err(LinkedAdmissionError::new(
                E_LINKED_TRANSITIVE_INCOMPATIBLE,
                format!(
                    "caller InputDomain `{param}` min ({}) < callee min ({})",
                    caller_range.min, callee_range.min
                ),
            ));
        }
        if let Some(callee_max) = callee_range.max {
            match caller_range.max {
                Some(caller_max) if caller_max <= callee_max => {}
                _ => {
                    return Err(LinkedAdmissionError::new(
                        E_LINKED_TRANSITIVE_INCOMPATIBLE,
                        format!(
                            "caller InputDomain `{param}` exceeds callee max ({callee_max})"
                        ),
                    ));
                }
            }
        }
    }
    Ok(())
}

const MAX_DOMINANCE_AST_DEPTH: usize = 64;
const MAX_POLY_TERMS: usize = 128;
const MAX_CORNER_CHECK_VARS: usize = 8;

type Monomial = BTreeMap<String, u32>;
type PolyU128 = BTreeMap<Monomial, u128>;

fn eval_lower_bound_u128(
    expr: &BoundExpr,
    domain: &InputDomain,
    depth: usize,
) -> Result<u128, LinkedAdmissionError> {
    if depth > MAX_DOMINANCE_AST_DEPTH {
        return Err(LinkedAdmissionError::new(
            E_LINKED_TRANSITIVE_INCOMPATIBLE,
            "BoundExpr exceeds dominance AST depth cap",
        ));
    }
    let ovf = || LinkedAdmissionError::new(E_BOUND_OVERFLOW, "BoundExpr lower bound overflowed u128");
    let lookup_min = |var: &str| -> Result<u128, LinkedAdmissionError> {
        let range = domain.params.get(var).ok_or_else(|| {
            LinkedAdmissionError::new(
                E_LINKED_TRANSITIVE_INCOMPATIBLE,
                format!("BoundExpr references undeclared variable `{var}`"),
            )
        })?;
        Ok(u128::from(range.min))
    };
    match expr {
        BoundExpr::Const(c) => Ok(u128::from(*c)),
        BoundExpr::Var(v) => lookup_min(v),
        BoundExpr::Linear { coeff, var, offset } => {
            let x = lookup_min(var)?;
            u128::from(*coeff)
                .checked_mul(x)
                .and_then(|p| p.checked_add(u128::from(*offset)))
                .ok_or_else(ovf)
        }
        BoundExpr::Affine2 {
            coeff_a,
            var_a,
            coeff_b,
            var_b,
            offset,
        } => {
            let a = lookup_min(var_a)?;
            let b = lookup_min(var_b)?;
            let ta = u128::from(*coeff_a).checked_mul(a).ok_or_else(ovf)?;
            let tb = u128::from(*coeff_b).checked_mul(b).ok_or_else(ovf)?;
            ta.checked_add(tb)
                .and_then(|s| s.checked_add(u128::from(*offset)))
                .ok_or_else(ovf)
        }
        BoundExpr::Add(a, b) => {
            let va = eval_lower_bound_u128(a, domain, depth.saturating_add(1))?;
            let vb = eval_lower_bound_u128(b, domain, depth.saturating_add(1))?;
            va.checked_add(vb).ok_or_else(ovf)
        }
        BoundExpr::Sum(xs) => {
            let mut acc = 0u128;
            for x in xs {
                let vx = eval_lower_bound_u128(x, domain, depth.saturating_add(1))?;
                acc = acc.checked_add(vx).ok_or_else(ovf)?;
            }
            Ok(acc)
        }
        BoundExpr::Mul(a, b) => {
            let va = eval_lower_bound_u128(a, domain, depth.saturating_add(1))?;
            let vb = eval_lower_bound_u128(b, domain, depth.saturating_add(1))?;
            va.checked_mul(vb).ok_or_else(ovf)
        }
        BoundExpr::Max(a, b) => {
            let va = eval_lower_bound_u128(a, domain, depth.saturating_add(1))?;
            let vb = eval_lower_bound_u128(b, domain, depth.saturating_add(1))?;
            Ok(if va >= vb { va } else { vb })
        }
    }
}

/// Evaluates the exact supremum of monotone non-decreasing `expr` over `domain`.
/// Returns `Ok(None)` iff `expr` can grow without bound because a variable with non-zero
/// contribution has `range.max == None` (never collapses `max: None` to `range.min`!).
fn eval_upper_bound_u128(
    expr: &BoundExpr,
    domain: &InputDomain,
    depth: usize,
) -> Result<Option<u128>, LinkedAdmissionError> {
    if depth > MAX_DOMINANCE_AST_DEPTH {
        return Err(LinkedAdmissionError::new(
            E_LINKED_TRANSITIVE_INCOMPATIBLE,
            "BoundExpr exceeds dominance AST depth cap",
        ));
    }
    let ovf = || LinkedAdmissionError::new(E_BOUND_OVERFLOW, "BoundExpr upper bound overflowed u128");
    let lookup_max = |var: &str| -> Result<Option<u128>, LinkedAdmissionError> {
        let range = domain.params.get(var).ok_or_else(|| {
            LinkedAdmissionError::new(
                E_LINKED_TRANSITIVE_INCOMPATIBLE,
                format!("BoundExpr references undeclared variable `{var}`"),
            )
        })?;
        Ok(range.max.map(u128::from))
    };
    match expr {
        BoundExpr::Const(c) => Ok(Some(u128::from(*c))),
        BoundExpr::Var(v) => lookup_max(v),
        BoundExpr::Linear { coeff, var, offset } => {
            let max_opt = lookup_max(var)?;
            if *coeff == 0 {
                return Ok(Some(u128::from(*offset)));
            }
            let Some(hi) = max_opt else {
                return Ok(None);
            };
            u128::from(*coeff)
                .checked_mul(hi)
                .and_then(|p| p.checked_add(u128::from(*offset)))
                .map(Some)
                .ok_or_else(ovf)
        }
        BoundExpr::Affine2 {
            coeff_a,
            var_a,
            coeff_b,
            var_b,
            offset,
        } => {
            let max_a = lookup_max(var_a)?;
            let max_b = lookup_max(var_b)?;
            let ta = if *coeff_a == 0 {
                0u128
            } else {
                let Some(hi_a) = max_a else {
                    return Ok(None);
                };
                u128::from(*coeff_a).checked_mul(hi_a).ok_or_else(ovf)?
            };
            let tb = if *coeff_b == 0 {
                0u128
            } else {
                let Some(hi_b) = max_b else {
                    return Ok(None);
                };
                u128::from(*coeff_b).checked_mul(hi_b).ok_or_else(ovf)?
            };
            ta.checked_add(tb)
                .and_then(|s| s.checked_add(u128::from(*offset)))
                .map(Some)
                .ok_or_else(ovf)
        }
        BoundExpr::Add(a, b) => {
            let va = eval_upper_bound_u128(a, domain, depth.saturating_add(1))?;
            let vb = eval_upper_bound_u128(b, domain, depth.saturating_add(1))?;
            match (va, vb) {
                (Some(x), Some(y)) => x.checked_add(y).map(Some).ok_or_else(ovf),
                _ => Ok(None),
            }
        }
        BoundExpr::Sum(xs) => {
            let mut acc: Option<u128> = Some(0);
            for x in xs {
                let vx = eval_upper_bound_u128(x, domain, depth.saturating_add(1))?;
                acc = match (acc, vx) {
                    (Some(a), Some(b)) => Some(a.checked_add(b).ok_or_else(ovf)?),
                    _ => None,
                };
            }
            Ok(acc)
        }
        BoundExpr::Mul(a, b) => {
            let va = eval_upper_bound_u128(a, domain, depth.saturating_add(1))?;
            let vb = eval_upper_bound_u128(b, domain, depth.saturating_add(1))?;
            match (va, vb) {
                (Some(0), _) | (_, Some(0)) => Ok(Some(0)),
                (Some(x), Some(y)) => x.checked_mul(y).map(Some).ok_or_else(ovf),
                _ => Ok(None),
            }
        }
        BoundExpr::Max(a, b) => {
            let va = eval_upper_bound_u128(a, domain, depth.saturating_add(1))?;
            let vb = eval_upper_bound_u128(b, domain, depth.saturating_add(1))?;
            match (va, vb) {
                (Some(x), Some(y)) => Ok(Some(if x >= y { x } else { y })),
                _ => Ok(None),
            }
        }
    }
}

fn poly_add_term(poly: &mut PolyU128, mono: Monomial, coeff: u128) -> Option<()> {
    if coeff == 0 {
        return Some(());
    }
    if !poly.contains_key(&mono) && poly.len() >= MAX_POLY_TERMS {
        return None;
    }
    let entry = poly.entry(mono).or_insert(0);
    *entry = entry.checked_add(coeff)?;
    Some(())
}

fn try_to_poly_u128(expr: &BoundExpr, depth: usize) -> Option<PolyU128> {
    if depth > MAX_DOMINANCE_AST_DEPTH {
        return None;
    }
    let mut out = PolyU128::new();
    match expr {
        BoundExpr::Const(c) => {
            poly_add_term(&mut out, Monomial::new(), u128::from(*c))?;
            Some(out)
        }
        BoundExpr::Var(v) => {
            let mut m = Monomial::new();
            m.insert(v.clone(), 1);
            poly_add_term(&mut out, m, 1)?;
            Some(out)
        }
        BoundExpr::Linear { coeff, var, offset } => {
            poly_add_term(&mut out, Monomial::new(), u128::from(*offset))?;
            if *coeff > 0 {
                let mut m = Monomial::new();
                m.insert(var.clone(), 1);
                poly_add_term(&mut out, m, u128::from(*coeff))?;
            }
            Some(out)
        }
        BoundExpr::Affine2 {
            coeff_a,
            var_a,
            coeff_b,
            var_b,
            offset,
        } => {
            poly_add_term(&mut out, Monomial::new(), u128::from(*offset))?;
            if *coeff_a > 0 {
                let mut ma = Monomial::new();
                ma.insert(var_a.clone(), 1);
                poly_add_term(&mut out, ma, u128::from(*coeff_a))?;
            }
            if *coeff_b > 0 {
                let mut mb = Monomial::new();
                mb.insert(var_b.clone(), 1);
                poly_add_term(&mut out, mb, u128::from(*coeff_b))?;
            }
            Some(out)
        }
        BoundExpr::Add(a, b) => {
            let mut pa = try_to_poly_u128(a, depth.saturating_add(1))?;
            let pb = try_to_poly_u128(b, depth.saturating_add(1))?;
            for (m, c) in pb {
                poly_add_term(&mut pa, m, c)?;
            }
            Some(pa)
        }
        BoundExpr::Sum(xs) => {
            for x in xs {
                let px = try_to_poly_u128(x, depth.saturating_add(1))?;
                for (m, c) in px {
                    poly_add_term(&mut out, m, c)?;
                }
            }
            Some(out)
        }
        BoundExpr::Mul(a, b) => {
            let pa = try_to_poly_u128(a, depth.saturating_add(1))?;
            let pb = try_to_poly_u128(b, depth.saturating_add(1))?;
            for (ma, ca) in &pa {
                for (mb, cb) in &pb {
                    let prod_c = ca.checked_mul(*cb)?;
                    let mut m = ma.clone();
                    for (var, &deg) in mb {
                        let entry = m.entry(var.clone()).or_insert(0);
                        *entry = entry.checked_add(deg)?;
                    }
                    poly_add_term(&mut out, m, prod_c)?;
                }
            }
            Some(out)
        }
        BoundExpr::Max(_, _) => None,
    }
}

fn eval_monomial_min_u128(mono: &Monomial, domain: &InputDomain) -> Option<u128> {
    let mut acc = 1u128;
    for (var, &deg) in mono {
        let lo = u128::from(domain.params.get(var)?.min);
        for _ in 0..deg {
            acc = acc.checked_mul(lo)?;
        }
    }
    Some(acc)
}

fn eval_monomial_max_u128(mono: &Monomial, domain: &InputDomain) -> Option<u128> {
    let mut acc = 1u128;
    for (var, &deg) in mono {
        let hi = u128::from(domain.params.get(var)?.max?);
        for _ in 0..deg {
            acc = acc.checked_mul(hi)?;
        }
    }
    Some(acc)
}

fn try_extract_affine_over_domain(poly: &PolyU128, domain: &InputDomain) -> Option<(u128, Vec<u128>)> {
    let (mut const_term, mut coeffs) = (0u128, alloc::vec![0u128; domain.params.len()]);
    for (mono, &c) in poly {
        if mono.is_empty() {
            const_term = const_term.checked_add(c)?;
        } else if mono.len() == 1 {
            let (var, &deg) = mono.iter().next()?;
            if deg != 1 { return None; }
            let idx = domain.params.keys().position(|k| k == var)?;
            coeffs[idx] = coeffs[idx].checked_add(c)?;
        } else { return None; }
    }
    Some((const_term, coeffs))
}

fn domain_box_slices(domain: &InputDomain) -> (Vec<u64>, Vec<u64>, Vec<bool>) {
    let n = domain.params.len();
    let (mut mins, mut maxs, mut has_max) = (Vec::with_capacity(n), Vec::with_capacity(n), Vec::with_capacity(n));
    for r in domain.params.values() {
        mins.push(r.min); maxs.push(r.max.unwrap_or(0)); has_max.push(r.max.is_some());
    }
    (mins, maxs, has_max)
}

/// Sound symbolic dominance prover: returns `Ok(true)` ONLY when `∀ x ∈ domain: declared(x) >= recomputed(x)`.
fn prove_expr_dominates(
    domain: &InputDomain, declared: &BoundExpr, recomputed: &BoundExpr, depth: usize,
) -> Result<bool, LinkedAdmissionError> {
    if depth > MAX_DOMINANCE_AST_DEPTH { return Ok(false); }
    if let BoundExpr::Max(r1, r2) = recomputed {
        return Ok(prove_expr_dominates(domain, declared, r1, depth.saturating_add(1))?
            && prove_expr_dominates(domain, declared, r2, depth.saturating_add(1))?);
    }
    if let BoundExpr::Max(d1, d2) = declared {
        if prove_expr_dominates(domain, d1, recomputed, depth.saturating_add(1))?
            || prove_expr_dominates(domain, d2, recomputed, depth.saturating_add(1))? { return Ok(true); }
    }
    if let (Some(poly_d), Some(poly_r)) = (try_to_poly_u128(declared, 0), try_to_poly_u128(recomputed, 0)) {
        if let (Some((dc, dcoeffs)), Some((rc, rcoeffs))) = (
            try_extract_affine_over_domain(&poly_d, domain),
            try_extract_affine_over_domain(&poly_r, domain),
        ) {
            let (mins, maxs, has_max) = domain_box_slices(domain);
            match prove_affine_dominates_domain(dc, &dcoeffs, rc, &rcoeffs, &mins, &maxs, &has_max) {
                Ok(()) => return Ok(true),
                Err(BoundDominanceError::InvalidDomainBounds) => {
                    return Err(LinkedAdmissionError::new(
                        E_LINKED_TRANSITIVE_INCOMPATIBLE,
                        "invalid InputDomain bounds (min > max) rejected by Verus bound_dominance_core",
                    ));
                }
                Err(
                    BoundDominanceError::DimensionMismatch
                    | BoundDominanceError::UnboundedDeficit
                    | BoundDominanceError::UnboundedVariable
                    | BoundDominanceError::ArithmeticOverflow
                    | BoundDominanceError::NotDominated
                    | BoundDominanceError::U64Overflow
                    | BoundDominanceError::SiblingRangeOverflow
                    | BoundDominanceError::SiblingRangesOverlap,
                ) => {}
            }
        } else {
            let all_monos: BTreeSet<&Monomial> = poly_d.keys().chain(poly_r.keys()).collect();
            let (mut surplus, mut deficit, mut ok) = (0u128, 0u128, true);
            for m in all_monos {
                let (dm, rm) = (poly_d.get(m).copied().unwrap_or(0), poly_r.get(m).copied().unwrap_or(0));
                if dm >= rm {
                    if let Some(t) = (dm - rm).checked_mul(eval_monomial_min_u128(m, domain).unwrap_or(0)) {
                        surplus = surplus.saturating_add(t);
                    }
                } else if let Some(nd) = eval_monomial_max_u128(m, domain)
                    .and_then(|mx| (rm - dm).checked_mul(mx))
                    .and_then(|t| deficit.checked_add(t)) { deficit = nd; } else { ok = false; break; }
            }
            if ok && surplus >= deficit { return Ok(true); }
        }
    }
    if let Some(r_hi) = eval_upper_bound_u128(recomputed, domain, 0)? {
        if eval_lower_bound_u128(declared, domain, 0)? >= r_hi { return Ok(true); }
    }
    Ok(false)
}

fn check_bound_no_u64_overflow(bound: &ProvenBound) -> Result<(), LinkedAdmissionError> {
    let domain = bound.input_domain();
    let lo = u64::try_from(eval_lower_bound_u128(bound.expr(), domain, 0)?)
        .map_err(|_| LinkedAdmissionError::new(E_BOUND_OVERFLOW, "composed inclusive bound lower value overflows u64"))?;
    check_inclusive_step_sum(lo, 0u64).map_err(|err| {
        map_window_core_err(err, 1, "composed inclusive bound evaluated to invalid/sentinel u64", E_LINKED_STACK_BUDGET_EXCEEDED)
    })?;
    let hi = if let Some((c0, coeffs)) =
        try_to_poly_u128(bound.expr(), 0).and_then(|p| try_extract_affine_over_domain(&p, domain))
    {
        let (_mins, maxs, has_max) = domain_box_slices(domain);
        prove_affine_no_u64_overflow(c0, &coeffs, &maxs, &has_max)
            .map_err(|_| LinkedAdmissionError::new(E_BOUND_OVERFLOW, "composed affine bound overflows u64 or depends on unbounded variable"))?
    } else {
        let hi_u128 = eval_upper_bound_u128(bound.expr(), domain, 0)?.ok_or_else(|| {
            LinkedAdmissionError::new(E_BOUND_OVERFLOW, "composed inclusive bound depends on an unbounded InputDomain variable (max: None)")
        })?;
        u64::try_from(hi_u128)
            .map_err(|_| LinkedAdmissionError::new(E_BOUND_OVERFLOW, "composed inclusive bound upper value overflows u64"))?
    };
    check_inclusive_step_sum(hi, 0u64).map_err(|err| {
        map_window_core_err(
            err,
            1,
            "composed inclusive bound evaluated to invalid/sentinel u64",
            E_LINKED_STACK_BUDGET_EXCEEDED,
        )
    })?;
    Ok(())
}

fn verify_nested_bound_dominates(
    root_domain: &InputDomain,
    declared_mid_bound: &ProvenBound,
    recomputed_expr: &BoundExpr,
) -> Result<(), LinkedAdmissionError> {
    declared_mid_bound
        .expr()
        .validate_vars_declared(root_domain)
        .map_err(LinkedAdmissionError::from_bound_err)?;
    recomputed_expr
        .validate_vars_declared(root_domain)
        .map_err(LinkedAdmissionError::from_bound_err)?;

    if !prove_expr_dominates(root_domain, declared_mid_bound.expr(), recomputed_expr, 0)? {
        return Err(LinkedAdmissionError::new(
            E_LINKED_TRANSITIVE_INCOMPATIBLE,
            "nested callee declared inclusive bound could not be soundly proved to dominate recomputed transitive inclusive bound across full InputDomain",
        ));
    }

    // Secondary defense-in-depth: enumerate all 2^k corners when k <= 8 and all vars bounded.
    let bounded_vars: Vec<(&String, u64, u64)> = root_domain
        .params
        .iter()
        .filter_map(|(k, r)| r.max.map(|hi| (k, r.min, hi)))
        .collect();
    if bounded_vars.len() == root_domain.params.len() && bounded_vars.len() <= MAX_CORNER_CHECK_VARS {
        let total_corners = 1usize << bounded_vars.len();
        for mask in 0..total_corners {
            let mut pt = BTreeMap::new();
            for (bit, &(k, lo, hi)) in bounded_vars.iter().enumerate() {
                pt.insert(k.clone(), if ((mask >> bit) & 1) == 0 { lo } else { hi });
            }
            let declared_val = declared_mid_bound
                .eval_u64(&pt)
                .map_err(LinkedAdmissionError::from_bound_err)?;
            let recomputed_val = recomputed_expr
                .eval_u64(&pt)
                .map_err(LinkedAdmissionError::from_bound_err)?;
            if declared_val < recomputed_val {
                return Err(LinkedAdmissionError::new(
                    E_LINKED_TRANSITIVE_INCOMPATIBLE,
                    format!(
                        "nested callee declared inclusive bound ({declared_val}) < recomputed transitive inclusive bound ({recomputed_val}) at domain corner"
                    ),
                ));
            }
        }
    }
    Ok(())
}

fn extract_witness_stack_bytes(
    witness: &CallableCalleeWitness,
) -> Result<u64, LinkedAdmissionError> {
    let PropertyStatus::Established(ref sb) = witness.properties().final_memory.stack_bound else {
        return Err(LinkedAdmissionError::new(
            E_LINKED_ZERO_PEAK_STACK,
            "CallableCalleeWitness missing established final_memory.stack_bound",
        ));
    };
    let Some(hi_u128) = eval_upper_bound_u128(sb.expr(), sb.input_domain(), 0)? else {
        return Err(LinkedAdmissionError::new(
            E_LINKED_STACK_BUDGET_EXCEEDED,
            "CallableCalleeWitness stack_bound depends on an unbounded InputDomain variable (max: None)",
        ));
    };
    u64::try_from(hi_u128).map_err(|_| {
        LinkedAdmissionError::new(
            E_LINKED_STACK_BUDGET_EXCEEDED,
            "CallableCalleeWitness stack_bound upper value overflows u64",
        )
    })
}

fn map_leakage_core_err(err: AdmissionCoreError, detail: &'static str) -> LinkedAdmissionError {
    match err {
        AdmissionCoreError::LeakageObserverMismatch => {
            LinkedAdmissionError::new(E_LINKED_LEAKAGE_OBSERVER_MISMATCH, detail)
        }
        AdmissionCoreError::LeakagePolicyWeakened
        | AdmissionCoreError::LeakageDeclassificationEscalation
        | AdmissionCoreError::CheckerDigestRequired
        | AdmissionCoreError::StatementNotConsumerOwned
        | AdmissionCoreError::CheckerDigestMismatch
        | AdmissionCoreError::BoundedDomainRejected
        | AdmissionCoreError::ModelNotAdmitted
        | AdmissionCoreError::UntrustedBridge
        | AdmissionCoreError::BridgePropertyNotTransferred
        | AdmissionCoreError::BoundRequired
        | AdmissionCoreError::BoundPlaceholderForbidden
        | AdmissionCoreError::BoundModelMismatch
        | AdmissionCoreError::StackBoundModelMismatch
        | AdmissionCoreError::MissingReturnValue
        | AdmissionCoreError::MissingAccessSafety
        | AdmissionCoreError::MissingAbiRestoration
        | AdmissionCoreError::MissingTermination
        | AdmissionCoreError::MissingSpecAgreement
        | AdmissionCoreError::SpecIdMismatch
        | AdmissionCoreError::IncompleteFinalMemory
        | AdmissionCoreError::MissingLeakagePolicy
        | AdmissionCoreError::BoundOverflow
        | AdmissionCoreError::PlaceholderSentinel => {
            LinkedAdmissionError::new(E_LINKED_LEAKAGE_POLICY_WEAKENED, detail)
        }
    }
}

fn map_window_core_err(
    err: LinkedWindowError,
    depth: usize,
    detail: &'static str,
    stack_exceeded_code: &'static str,
) -> LinkedAdmissionError {
    match err {
        LinkedWindowError::OutsideParentWindow => {
            let code = if depth > 1 {
                E_LINKED_NESTED_PLACEMENT_OUT_OF_WINDOW
            } else {
                E_LINKED_PLACEMENT_MISMATCH
            };
            LinkedAdmissionError::new(code, detail)
        }
        LinkedWindowError::EmptyCallee
        | LinkedWindowError::InvalidWindowBounds
        | LinkedWindowError::TargetInsideCallerCode
        | LinkedWindowError::TargetEndOverflow
        | LinkedWindowError::TargetExceedsLinkedImage => {
            LinkedAdmissionError::new(E_LINKED_PLACEMENT_MISMATCH, detail)
        }
        LinkedWindowError::StackBudgetOverflow
        | LinkedWindowError::StepSumOverflow
        | LinkedWindowError::StepPlaceholderSentinel => {
            LinkedAdmissionError::new(E_BOUND_OVERFLOW, detail)
        }
        LinkedWindowError::StackBudgetExceeded => {
            LinkedAdmissionError::new(stack_exceeded_code, detail)
        }
    }
}

fn is_valid_ascii_ident(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(|b| b.is_ascii_graphic())
}

fn hash_theorem_ref(h: &mut blake3::Hasher, tr: &TheoremRef) {
    let m = tr.module();
    let n = tr.theorem_name();
    h.update(&(m.len() as u64).to_le_bytes());
    h.update(m.as_bytes());
    h.update(&(n.len() as u64).to_le_bytes());
    h.update(n.as_bytes());
    h.update(&tr.statement_blake3());
}

impl ResolvedLinkedCallee {
    fn compute_binding_blake3(&self) -> [u8; 32] {
        let Self {
            kind,
            arity,
            lean_contract_ident,
            lean_linked_callee_ident,
            entry_precondition,
            target_offset,
            placed_bytes: _,
            placed_bytes_blake3,
            contract_id,
            sw_import_id,
            ssa_blake3,
            memory_effect,
            abi_id,
            exec_fn,
            peak_stack_fn,
            static_peak_stack_bytes,
            inclusive_bound,
            execution_model,
            checker_digest,
            required_isa_mask,
            leakage_contract,
            callee_proven_leakage,
            callee_witness_blake3,
            nested_layout,
            binding_blake3: _,
        } = self;
        let mut h = blake3::Hasher::new();
        h.update(LINKED_CALLEE_BINDING_DIGEST_DOMAIN.as_bytes());
        h.update(&[0u8, kind.canonical_tag(), memory_effect.canonical_tag()]);
        h.update(&(*arity as u64).to_le_bytes());
        h.update(&(lean_contract_ident.len() as u64).to_le_bytes());
        h.update(lean_contract_ident.as_bytes());
        h.update(&(lean_linked_callee_ident.len() as u64).to_le_bytes());
        h.update(lean_linked_callee_ident.as_bytes());
        entry_precondition.hash_into(&mut h);
        h.update(&target_offset.to_le_bytes());
        h.update(placed_bytes_blake3);
        h.update(contract_id);
        h.update(sw_import_id);
        h.update(ssa_blake3);
        h.update(abi_id);
        exec_fn.hash_into(&mut h);
        peak_stack_fn.hash_into(&mut h);
        h.update(&static_peak_stack_bytes.to_le_bytes());
        h.update(&inclusive_bound.digest_blake3());
        h.update(&execution_model.digest_blake3());
        h.update(checker_digest);
        h.update(&required_isa_mask.to_le_bytes());
        match leakage_contract {
            None => {
                h.update(&[0u8]);
            }
            Some(lc) => {
                h.update(&[1u8]);
                lc.hash_into(&mut h);
            }
        }
        match callee_proven_leakage {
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
                hash_theorem_ref(&mut h, theorem_ref);
            }
        }
        h.update(callee_witness_blake3);
        match nested_layout {
            None => {
                h.update(&[0u8]);
            }
            Some(NestedCalleeLayout {
                caller_code_len,
                local_frame_bytes,
                local_non_call_insns,
                call_sites,
                leakage_context,
            }) => {
                h.update(&[1u8]);
                h.update(&(*caller_code_len as u64).to_le_bytes());
                h.update(&local_frame_bytes.to_le_bytes());
                let json = local_non_call_insns.to_canonical_json();
                h.update(&(json.len() as u64).to_le_bytes());
                h.update(json.as_bytes());
                match leakage_context {
                    None => {
                        h.update(&[0u8]);
                    }
                    Some(CallerLeakageContext {
                        observer_model,
                        required_policy,
                        allow_callee_declassification,
                    }) => {
                        h.update(&[
                            1u8,
                            observer_model.canonical_tag(),
                            u8::from(*allow_callee_declassification),
                        ]);
                        let rp = required_policy.as_str();
                        h.update(&(rp.len() as u64).to_le_bytes());
                        h.update(rp.as_bytes());
                    }
                }
                h.update(&(call_sites.len() as u64).to_le_bytes());
                for cs in call_sites {
                    let DeclaredCallSite {
                        call_insn_offset,
                        callee_import_id,
                        expected_contract_id,
                        expected_abi_id,
                        expected_target_offset,
                        caller_arg_labels,
                        invocation_count,
                    } = cs;
                    h.update(&call_insn_offset.to_le_bytes());
                    h.update(callee_import_id);
                    h.update(expected_contract_id);
                    h.update(expected_abi_id);
                    h.update(&expected_target_offset.to_le_bytes());
                    match caller_arg_labels {
                        None => {
                            h.update(&[0u8]);
                        }
                        Some(labels) => {
                            h.update(&[1u8]);
                            h.update(&(labels.len() as u64).to_le_bytes());
                            for lbl in labels {
                                h.update(&[lbl.canonical_tag()]);
                            }
                        }
                    }
                    let inv_json = invocation_count.to_canonical_json();
                    h.update(&(inv_json.len() as u64).to_le_bytes());
                    h.update(inv_json.as_bytes());
                }
            }
        }
        *h.finalize().as_bytes()
    }
}

impl ValidatedLinkedGraph {
    fn compute_graph_blake3(&self) -> [u8; 32] {
        let Self {
            caller_name,
            caller_ssa_blake3,
            caller_contract_id,
            caller_abi_id,
            caller_spec_id,
            execution_model,
            checker_digest,
            caller_code_len,
            caller_code_blake3,
            linked_image_len,
            linked_image_blake3,
            direct_callees,
            transitive_topo_order,
            verified_edges,
            effective_isa_mask,
            target_isa_mask,
            composed_inclusive_bound,
            composed_stack_bytes,
            composed_stack_bound,
            max_stack_bytes,
            leakage_checked,
            graph_blake3: _,
        } = self;
        let mut h = blake3::Hasher::new();
        h.update(LINKED_ADMISSION_DIGEST_DOMAIN.as_bytes());
        h.update(&[0u8]);
        h.update(&(caller_name.len() as u64).to_le_bytes());
        h.update(caller_name.as_bytes());
        h.update(caller_ssa_blake3);
        h.update(caller_contract_id);
        h.update(caller_abi_id);
        match caller_spec_id {
            None => {
                h.update(&[0u8]);
            }
            Some(sid) => {
                h.update(&[1u8]);
                h.update(sid);
            }
        }
        h.update(&execution_model.digest_blake3());
        h.update(checker_digest);
        h.update(&(*caller_code_len as u64).to_le_bytes());
        h.update(caller_code_blake3);
        h.update(&(*linked_image_len as u64).to_le_bytes());
        h.update(linked_image_blake3);
        h.update(&(direct_callees.len() as u64).to_le_bytes());
        for lc in direct_callees {
            h.update(&lc.binding_blake3);
        }
        h.update(&(transitive_topo_order.len() as u64).to_le_bytes());
        for id in transitive_topo_order {
            h.update(id);
        }
        h.update(&(verified_edges.len() as u64).to_le_bytes());
        for edge in verified_edges {
            let VerifiedCallEdge {
                depth,
                call_insn_offset,
                resolved_global_target,
                callee_import_id,
                callee_contract_id,
                callee_binding_blake3,
                callee_kind,
            } = edge;
            h.update(&(*depth as u64).to_le_bytes());
            h.update(&call_insn_offset.to_le_bytes());
            h.update(&resolved_global_target.to_le_bytes());
            h.update(callee_import_id);
            h.update(callee_contract_id);
            h.update(callee_binding_blake3);
            h.update(&[callee_kind.canonical_tag()]);
        }
        h.update(&effective_isa_mask.to_le_bytes());
        h.update(&target_isa_mask.to_le_bytes());
        h.update(&composed_inclusive_bound.digest_blake3());
        h.update(&composed_stack_bytes.to_le_bytes());
        h.update(&composed_stack_bound.digest_blake3());
        h.update(&max_stack_bytes.to_le_bytes());
        h.update(&[u8::from(*leakage_checked)]);
        *h.finalize().as_bytes()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::{string::ToString, vec};
    use crate::evidence::{
        AdapterSoundnessMeta, CallerVisibleMemoryObligations, ConsumerAdmissionPolicy,
        EntryPreconditionWitness, EstablishedProperties, EvidenceIdentities, ProofScope,
        ResearchEvidence, ResourceObserverKind, SpecAgreementEvidence,
        StackInitialStateAssumption,
    };
    use crate::resource_bound::{InputParamRange, ResourceEvidence};

    fn thm(name: &str, tag: u8) -> TheoremRef {
        TheoremRef::new("NobleStep5Test", name, [tag; 32]).expect("valid TheoremRef")
    }

    fn sound_meta() -> AdapterSoundnessMeta {
        AdapterSoundnessMeta {
            stack_mem_initial: StackInitialStateAssumption::ArbitraryStackMem0,
            entry_precondition: EntryPreconditionWitness::Inhabited(thm("entry_ok", 0x10)),
            resource_observer: ResourceObserverKind::ConcreteComputable,
        }
    }

    fn linear_domain(max_n: u64) -> InputDomain {
        let mut params = BTreeMap::new();
        params.insert(
            "n".to_string(),
            InputParamRange {
                min: 0,
                max: Some(max_n),
            },
        );
        InputDomain::new("len_n", params).expect("valid domain")
    }

    fn make_callee_witness(
        policy: &ConsumerAdmissionPolicy,
        name: &str,
        bytes: &[u8],
        ids_pair: ([u8; 32], [u8; 32]),
        bound_expr: BoundExpr,
        stack_bytes: u64,
        leakage: Option<LeakagePolicyEvidence>,
    ) -> CallableCalleeWitness {
        let (ssa_b3, spec_id) = ids_pair;
        let model = ExecutionModel::X86_64StoreWorld;
        let auth = policy
            .mint_verified_authority([0xA1u8; 32])
            .expect("mint authority");
        let bound = ProvenBound::new(
            ResourceUnit::InclusiveNativeInstructions,
            linear_domain(1024),
            bound_expr,
            model.clone(),
            AccountingRule::InclusiveNativeInsnCount,
            format!("NobleStep5.{name}_bound"),
        )
        .expect("bound");
        let stack_b = ProvenBound::new(
            ResourceUnit::StackBytes,
            InputDomain::new("static_stack", BTreeMap::new()).expect("stack dom"),
            BoundExpr::Const(stack_bytes),
            model.clone(),
            AccountingRule::StaticPeakStackBytes,
            format!("NobleStep5.{name}_stack"),
        )
        .expect("stack bound");
        let props = EstablishedProperties {
            return_value: PropertyStatus::Established(thm("ret", 0x21)),
            final_memory: CallerVisibleMemoryObligations {
                output_bytes_match_source: PropertyStatus::Established(thm("out", 0x22)),
                preservation_outside_write_footprint: PropertyStatus::Established(thm("pres", 0x23)),
                private_frame_extent: PropertyStatus::Established(thm("frame", 0x24)),
                stack_safety: PropertyStatus::Established(thm("ss", 0x25)),
                return_slot_integrity: PropertyStatus::Established(thm("rsi", 0x26)),
                region_frame_disjointness: PropertyStatus::Established(thm("disj", 0x27)),
                stack_bound: PropertyStatus::Established(stack_b),
            },
            spec_agreement: PropertyStatus::Established(SpecAgreementEvidence {
                spec_id,
                behavioral_spec_ref: thm("spec", 0x28),
            }),
            termination: PropertyStatus::Established(thm("term", 0x29)),
            execution_bound: ResourceEvidence::proven(bound),
            access_safety: PropertyStatus::Established(thm("acc", 0x2A)),
            abi_restoration: PropertyStatus::Established(thm("abi", 0x2B)),
            leakage,
        };
        let ev = ResearchEvidence::new(
            EvidenceIdentities {
                kernel_name: name.to_string(),
                artifact_blake3: *blake3::hash(bytes).as_bytes(),
                source_ssa_blake3: ssa_b3,
                spec_id: Some(spec_id),
                checker_digest: policy.required_checker_digest,
                statement_authority: auth,
            },
            model,
            ProofScope::UnboundedSymbolic,
            sound_meta(),
            props,
        )
        .expect("research evidence");
        let cap = policy
            .authorize(&ev, ReleaseProfile::CallableCallee)
            .expect("authorize callee");
        CallableCalleeWitness::from_capability(&cap).expect("callee witness")
    }

    #[test]
    fn all_seven_builtin_kinds_and_call_rel32_roundtrip() {
        assert_eq!(ALL_BUILTIN_CALLEE_KINDS.len(), 7);
        let mut tags = BTreeSet::new();
        for k in ALL_BUILTIN_CALLEE_KINDS {
            assert!(tags.insert(k.canonical_tag()));
            assert!(!k.canonical_name().is_empty());
            assert!(!k.lean_contract_ident().is_empty());
        }
        let encoded = encode_call_rel32(10, 64).expect("encode call rel32");
        let mut buf = vec![0x90u8; 20];
        buf[10..15].copy_from_slice(&encoded);
        assert_eq!(decode_call_rel32_at(&buf, 10).expect("decode"), 64);
    }

    #[test]
    fn leakage_checks_and_cycle_and_overflow_fail_closed() {
        let checker = [0xCCu8; 32];
        let policy = ConsumerAdmissionPolicy::strict(checker).expect("policy");
        let callee_bytes = vec![0x31, 0xc0, 0xc3];
        let ssa = [0x11u8; 32];
        let spec_id = [0x22u8; 32];
        let w = make_callee_witness(
            &policy,
            "rfc1071_cksum_u8",
            &callee_bytes,
            (ssa, spec_id),
            BoundExpr::Const(u64::MAX - 2),
            0,
            Some(LeakagePolicyEvidence {
                policy: LeakagePolicyKind::ConstantTimeControlAndAddress,
                theorem_ref: thm("ct_ok", 0x41),
            }),
        );

        // Fake zero peakStackFn fails closed
        let fake_err = ResolvedLinkedCallee::from_callee_witness(
            &w,
            LinkedCalleeBindingSpec {
                kind: BuiltinCalleeKind::Rfc1071CksumU8,
                arity: 3,
                lean_contract_ident: "X86_64CallLinkSem.rfc1071CksumU8Contract".to_string(),
                lean_linked_callee_ident: "Step5.rfc1071Callee".to_string(),
                entry_precondition: EntryPreconditionBinding {
                    lean_def_name: "Step5.rfc1071Pre".to_string(),
                    nonvacuous_theorem: thm("nv", 0x51),
                    pre_digest_blake3: [0x52u8; 32],
                },
                target_offset: 16,
                placed_bytes: callee_bytes.clone(),
                placed_bytes_blake3: *blake3::hash(&callee_bytes).as_bytes(),
                contract_id: [0x33u8; 32],
                sw_import_id: [0x44u8; 32],
                ssa_blake3: ssa,
                memory_effect: LinkedMemoryEffect::ReadOnly,
                abi_id: [0x55u8; 32],
                exec_fn: ExecFnBinding {
                    fn_name: "X86_64CallLinkSem.execRfc1071Callee".to_string(),
                    soundness_theorem: thm("exec_sound", 0x53),
                },
                peak_stack_fn: PeakStackFnBinding::FakeZeroStub,
                required_isa_mask: ISA_MASK_BASELINE_X86_64,
                leakage_contract: None,
                nested_layout: None,
            },
        )
        .expect_err("fake zero peakStackFn must fail");
        assert_eq!(fake_err.code, E_LINKED_ZERO_PEAK_STACK);

        // Leakage compatibility checks: observer mismatch, secret->public, policy weakened
        let caller_ctx = CallerLeakageContext {
            observer_model: ObserverModel::ControlFlowAndAddress,
            required_policy: LeakagePolicyKind::ConstantTimeControlAndAddress,
            allow_callee_declassification: false,
        };
        let contract = CalleeLeakageContract {
            arg_labels: vec![SecrecyLabel::Public, SecrecyLabel::Public],
            output_label: SecrecyLabel::Public,
            permitted_declassification: false,
            observer_model: ObserverModel::ControlFlowAndAddress,
            policy_kind: LeakagePolicyKind::ConstantTimeControlAndAddress,
            non_evasion_theorem: thm("no_evade", 0x61),
        };
        let s2p = check_call_site_leakage_compatibility(
            &caller_ctx,
            &[SecrecyLabel::Secret, SecrecyLabel::Public],
            &contract,
            w.properties().leakage.as_ref(),
        )
        .expect_err("secret to public must fail");
        assert_eq!(s2p.code, E_LINKED_LEAKAGE_SECRET_TO_PUBLIC);

        let mut bad_obs = contract.clone();
        bad_obs.observer_model = ObserverModel::PublicOnly;
        let obs_err = check_call_site_leakage_compatibility(
            &caller_ctx,
            &[SecrecyLabel::Public, SecrecyLabel::Public],
            &bad_obs,
            w.properties().leakage.as_ref(),
        )
        .expect_err("observer mismatch must fail");
        assert_eq!(obs_err.code, E_LINKED_LEAKAGE_OBSERVER_MISMATCH);

        let strong_ctx = CallerLeakageContext {
            observer_model: ObserverModel::ControlFlowAndAddress,
            required_policy: LeakagePolicyKind::ConstantTimeFullMicroarchFence,
            allow_callee_declassification: false,
        };
        let weak_err = check_call_site_leakage_compatibility(
            &strong_ctx,
            &[SecrecyLabel::Public, SecrecyLabel::Public],
            &contract,
            w.properties().leakage.as_ref(),
        )
        .expect_err("weakened policy must fail");
        assert_eq!(weak_err.code, E_LINKED_LEAKAGE_POLICY_WEAKENED);

        // Inclusive bound overflow -> E_BOUND_OVERFLOW
        let resolved = ResolvedLinkedCallee::from_callee_witness(
            &w,
            LinkedCalleeBindingSpec {
                kind: BuiltinCalleeKind::Rfc1071CksumU8,
                arity: 3,
                lean_contract_ident: "X86_64CallLinkSem.rfc1071CksumU8Contract".to_string(),
                lean_linked_callee_ident: "Step5.rfc1071Callee".to_string(),
                entry_precondition: EntryPreconditionBinding {
                    lean_def_name: "Step5.rfc1071Pre".to_string(),
                    nonvacuous_theorem: thm("nv", 0x51),
                    pre_digest_blake3: [0x52u8; 32],
                },
                target_offset: 16,
                placed_bytes: callee_bytes.clone(),
                placed_bytes_blake3: *blake3::hash(&callee_bytes).as_bytes(),
                contract_id: [0x33u8; 32],
                sw_import_id: [0x44u8; 32],
                ssa_blake3: ssa,
                memory_effect: LinkedMemoryEffect::ReadOnly,
                abi_id: [0x55u8; 32],
                exec_fn: ExecFnBinding {
                    fn_name: "X86_64CallLinkSem.execRfc1071Callee".to_string(),
                    soundness_theorem: thm("exec_sound", 0x53),
                },
                peak_stack_fn: PeakStackFnBinding::Concrete {
                    fn_name: "X86_64CallLinkSem.execRfc1071PeakStack".to_string(),
                    soundness_theorem: thm("pk_sound", 0x54),
                    static_peak_stack_bytes: 0,
                },
                required_isa_mask: ISA_MASK_BASELINE_X86_64,
                leakage_contract: None,
                nested_layout: None,
            },
        )
        .expect("resolved callee");
        let mut catalog = BTreeMap::new();
        catalog.insert(resolved.sw_import_id(), resolved);

        let mut img = vec![0x90u8; 16];
        img[4..9].copy_from_slice(&encode_call_rel32(4, 16).expect("call"));
        img.extend_from_slice(&callee_bytes);

        let caller_spec = CallerLinkedSpec {
            caller_name: "overflow_caller".to_string(),
            caller_ssa_blake3: [0x99u8; 32],
            caller_contract_id: [0x98u8; 32],
            caller_abi_id: [0x97u8; 32],
            caller_spec_id: Some(spec_id),
            execution_model: ExecutionModel::X86_64StoreWorld,
            checker_digest: checker,
            caller_frame_bytes: 48,
            max_stack_bytes: 64,
            caller_non_call_insns: BoundExpr::Const(10),
            input_domain: linear_domain(1024),
            bound_theorem_ref: "NobleStep5.overflow_bound".to_string(),
            caller_isa_mask: ISA_MASK_BASELINE_X86_64,
            target_isa_mask: ISA_PROFILE_BASELINE_X86_64,
            caller_code_len: 16,
            linked_image_bytes: img,
            call_sites: vec![DeclaredCallSite {
                call_insn_offset: 4,
                callee_import_id: [0x44u8; 32],
                expected_contract_id: [0x33u8; 32],
                expected_abi_id: [0x55u8; 32],
                expected_target_offset: 16,
                caller_arg_labels: None,
                invocation_count: BoundExpr::Const(1),
            }],
            leakage_context: None,
            statement_authority: policy.mint_verified_authority([0xBBu8; 32]).expect("auth"),
        };
        let ov_err = ConsumerLinkedGraph::derive_and_bind(&caller_spec, &catalog)
            .expect_err("u64 overflow in inclusive bound must fail closed");
        assert_eq!(ov_err.code, E_BOUND_OVERFLOW);
    }

    #[test]
    fn p0_2_secret_handling_leakage_bypasses_and_nested_window_escape_fail_closed() {
        let checker = [0xCDu8; 32];
        let policy = ConsumerAdmissionPolicy::strict(checker).expect("policy");
        let model = ExecutionModel::X86_64StoreWorld;
        let leaf_bytes = vec![0x31, 0xc0, 0xc3];
        let leaf_ssa = [0x21u8; 32];
        let leaf_spec = [0x22u8; 32];
        let leaf_contract_id = [0x23u8; 32];
        let leaf_import_id = [0x24u8; 32];
        let leaf_abi_id = [0x25u8; 32];

        let mk_callee = |proven: Option<LeakagePolicyEvidence>,
                         contract: Option<CalleeLeakageContract>| {
            let w = make_callee_witness(
                &policy,
                "rfc1071_cksum_u8",
                &leaf_bytes,
                (leaf_ssa, leaf_spec),
                BoundExpr::Const(10),
                0,
                proven,
            );
            ResolvedLinkedCallee::from_callee_witness(
                &w,
                LinkedCalleeBindingSpec {
                    kind: BuiltinCalleeKind::Rfc1071CksumU8,
                    arity: 3,
                    lean_contract_ident: BuiltinCalleeKind::Rfc1071CksumU8
                        .lean_contract_ident()
                        .to_string(),
                    lean_linked_callee_ident: "P02.leafCallee".to_string(),
                    entry_precondition: EntryPreconditionBinding {
                        lean_def_name: "P02.leafPre".to_string(),
                        nonvacuous_theorem: thm("nv_p02", 0x51),
                        pre_digest_blake3: [0x52u8; 32],
                    },
                    target_offset: 16,
                    placed_bytes: leaf_bytes.clone(),
                    placed_bytes_blake3: *blake3::hash(&leaf_bytes).as_bytes(),
                    contract_id: leaf_contract_id,
                    sw_import_id: leaf_import_id,
                    ssa_blake3: leaf_ssa,
                    memory_effect: LinkedMemoryEffect::ReadOnly,
                    abi_id: leaf_abi_id,
                    exec_fn: ExecFnBinding {
                        fn_name: "X86_64CallLinkSem.execCksumCallee".to_string(),
                        soundness_theorem: thm("exec_p02", 0x53),
                    },
                    peak_stack_fn: PeakStackFnBinding::Concrete {
                        fn_name: "X86_64CallLinkSem.execCksumPeakStack".to_string(),
                        soundness_theorem: thm("pk_p02", 0x54),
                        static_peak_stack_bytes: 0,
                    },
                    required_isa_mask: ISA_MASK_BASELINE_X86_64,
                    leakage_contract: contract,
                    nested_layout: None,
                },
            )
            .expect("resolved callee")
        };

        let mut img = vec![0x90u8; 16];
        img[4..9].copy_from_slice(&encode_call_rel32(4, 16).expect("call"));
        img.extend_from_slice(&leaf_bytes);

        let ct_ctx = CallerLeakageContext {
            observer_model: ObserverModel::ControlFlowAndAddress,
            required_policy: LeakagePolicyKind::ConstantTimeControlAndAddress,
            allow_callee_declassification: false,
        };
        let ct_contract = CalleeLeakageContract {
            arg_labels: vec![SecrecyLabel::Secret, SecrecyLabel::Public, SecrecyLabel::Public],
            output_label: SecrecyLabel::Secret,
            permitted_declassification: false,
            observer_model: ObserverModel::ControlFlowAndAddress,
            policy_kind: LeakagePolicyKind::ConstantTimeControlAndAddress,
            non_evasion_theorem: thm("ne_p02", 0x55),
        };
        let ct_proven = LeakagePolicyEvidence {
            policy: LeakagePolicyKind::ConstantTimeControlAndAddress,
            theorem_ref: thm("ct_p02", 0x56),
        };

        let mk_caller = |labels: Option<Vec<SecrecyLabel>>| CallerLinkedSpec {
            caller_name: "secret_caller".to_string(),
            caller_ssa_blake3: [0x99u8; 32],
            caller_contract_id: [0x98u8; 32],
            caller_abi_id: [0x97u8; 32],
            caller_spec_id: Some(leaf_spec),
            execution_model: model.clone(),
            checker_digest: checker,
            caller_frame_bytes: 48,
            max_stack_bytes: 64,
            caller_non_call_insns: BoundExpr::Const(10),
            input_domain: linear_domain(1024),
            bound_theorem_ref: "P02.caller_bound".to_string(),
            caller_isa_mask: ISA_MASK_BASELINE_X86_64,
            target_isa_mask: ISA_PROFILE_BASELINE_X86_64,
            caller_code_len: 16,
            linked_image_bytes: img.clone(),
            call_sites: vec![DeclaredCallSite {
                call_insn_offset: 4,
                callee_import_id: leaf_import_id,
                expected_contract_id: leaf_contract_id,
                expected_abi_id: leaf_abi_id,
                expected_target_offset: 16,
                caller_arg_labels: labels,
                invocation_count: BoundExpr::Const(1),
            }],
            leakage_context: Some(ct_ctx.clone()),
            statement_authority: policy.mint_verified_authority([0xBCu8; 32]).expect("auth"),
        };

        // PoC 1: caller_arg_labels: None + callee.leakage_contract: None MUST fail closed!
        let mut cat_none = BTreeMap::new();
        cat_none.insert(leaf_import_id, mk_callee(None, None));
        assert_eq!(
            ConsumerLinkedGraph::derive_and_bind(&mk_caller(None), &cat_none)
                .expect_err("missing caller_arg_labels under SecretHandlingExecution must fail")
                .code,
            E_LINKED_LEAKAGE_MISSING_CALLER_ARG_LABELS
        );

        // PoC 2: caller_arg_labels: Some(...) + callee.leakage_contract: None MUST fail closed!
        let all_pub = Some(vec![
            SecrecyLabel::Public,
            SecrecyLabel::Public,
            SecrecyLabel::Public,
        ]);
        assert_eq!(
            ConsumerLinkedGraph::derive_and_bind(&mk_caller(all_pub.clone()), &cat_none)
                .expect_err("missing callee leakage contract under SecretHandlingExecution must fail")
                .code,
            E_LINKED_LEAKAGE_MISSING_CALLEE_CONTRACT
        );

        // PoC 3: caller_arg_labels: Some(...) + callee.leakage_contract: Some(all-Public) + unproven callee MUST fail closed!
        let pub_contract = CalleeLeakageContract {
            arg_labels: vec![SecrecyLabel::Public, SecrecyLabel::Public, SecrecyLabel::Public],
            output_label: SecrecyLabel::Public,
            permitted_declassification: false,
            observer_model: ObserverModel::ControlFlowAndAddress,
            policy_kind: LeakagePolicyKind::ConstantTimeControlAndAddress,
            non_evasion_theorem: thm("ne_pub_p02", 0x57),
        };
        let mut cat_unproven = BTreeMap::new();
        cat_unproven.insert(leaf_import_id, mk_callee(None, Some(pub_contract)));
        assert_eq!(
            ConsumerLinkedGraph::derive_and_bind(&mk_caller(all_pub.clone()), &cat_unproven)
                .expect_err("unproven callee leakage under SecretHandlingExecution must fail")
                .code,
            E_LINKED_LEAKAGE_UNPROVEN
        );

        // Positive control: caller_arg_labels + callee contract + proven leakage PASSES!
        let mut cat_ok = BTreeMap::new();
        cat_ok.insert(
            leaf_import_id,
            mk_callee(Some(ct_proven.clone()), Some(ct_contract.clone())),
        );
        let ok_graph = ConsumerLinkedGraph::derive_and_bind(&mk_caller(all_pub), &cat_ok)
            .expect("fully proven secret-handling edge must pass");
        assert!(ok_graph.leakage_checked());

        // PoC 4: Nested placement escape at depth == 2 MUST fail closed with E_LINKED_NESTED_PLACEMENT_OUT_OF_WINDOW!
        // `mid.placed_bytes` is 32 B (code prefix = 16 B, window = [0..32)), but mid's `call rel32`
        // targets local offset 36 (OUTSIDE mid's 32 B placed_bytes window, landing in outer's tail)!
        let mut mid_placed = vec![0x90u8; 32];
        mid_placed[4..9].copy_from_slice(&encode_call_rel32(4, 36).expect("escaped call"));
        let mid_ssa = [0x31u8; 32];
        let mid_spec = [0x32u8; 32];
        let mid_contract_id = [0x33u8; 32];
        let mid_import_id = [0x34u8; 32];
        let mid_abi_id = [0x35u8; 32];
        let mid_w = make_callee_witness(
            &policy,
            "mid_escape",
            &mid_placed,
            (mid_ssa, mid_spec),
            BoundExpr::Const(40),
            64,
            None,
        );
        let mid_resolved = ResolvedLinkedCallee::from_callee_witness(
            &mid_w,
            LinkedCalleeBindingSpec {
                kind: BuiltinCalleeKind::StoreWorldCallee,
                arity: 3,
                lean_contract_ident: BuiltinCalleeKind::StoreWorldCallee
                    .lean_contract_ident()
                    .to_string(),
                lean_linked_callee_ident: "P02.midEscape".to_string(),
                entry_precondition: EntryPreconditionBinding {
                    lean_def_name: "P02.midPre".to_string(),
                    nonvacuous_theorem: thm("nv_mid", 0x61),
                    pre_digest_blake3: [0x62u8; 32],
                },
                target_offset: 32,
                placed_bytes: mid_placed.clone(),
                placed_bytes_blake3: *blake3::hash(&mid_placed).as_bytes(),
                contract_id: mid_contract_id,
                sw_import_id: mid_import_id,
                ssa_blake3: mid_ssa,
                memory_effect: LinkedMemoryEffect::ReadOnly,
                abi_id: mid_abi_id,
                exec_fn: ExecFnBinding {
                    fn_name: "X86_64StoreWorldSem.execSWLinkedCalleeInclusiveFn".to_string(),
                    soundness_theorem: thm("exec_mid", 0x63),
                },
                peak_stack_fn: PeakStackFnBinding::Concrete {
                    fn_name: "X86_64StoreWorldSem.peakStackSWLinkedCalleeInclusiveFn".to_string(),
                    soundness_theorem: thm("pk_mid", 0x64),
                    static_peak_stack_bytes: 64,
                },
                required_isa_mask: ISA_MASK_BASELINE_X86_64,
                leakage_contract: None,
                nested_layout: Some(NestedCalleeLayout {
                    caller_code_len: 16,
                    local_frame_bytes: 56,
                    local_non_call_insns: BoundExpr::Const(10),
                    call_sites: vec![DeclaredCallSite {
                        call_insn_offset: 4,
                        callee_import_id: leaf_import_id,
                        expected_contract_id: leaf_contract_id,
                        expected_abi_id: leaf_abi_id,
                        expected_target_offset: 36,
                        caller_arg_labels: None,
                        invocation_count: BoundExpr::Const(1),
                    }],
                    leakage_context: None,
                }),
            },
        )
        .expect("resolved mid");
        let mut nest_cat = BTreeMap::new();
        nest_cat.insert(leaf_import_id, mk_callee(None, None));
        nest_cat.insert(mid_import_id, mid_resolved);

        // Outer image: [0..32) outer code calling mid@32, [32..64) mid_placed, [64..68) pad, [68..71) leaf_bytes!
        let mut outer_img = vec![0x90u8; 32];
        outer_img[8..13].copy_from_slice(&encode_call_rel32(8, 32).expect("outer call mid"));
        outer_img.extend_from_slice(&mid_placed);
        outer_img.resize(32 + 36, 0x90);
        outer_img.extend_from_slice(&leaf_bytes);

        let outer_spec = CallerLinkedSpec {
            caller_name: "outer_escape_caller".to_string(),
            caller_ssa_blake3: [0xA9u8; 32],
            caller_contract_id: [0xA8u8; 32],
            caller_abi_id: [0xA7u8; 32],
            caller_spec_id: Some(mid_spec),
            execution_model: model,
            checker_digest: checker,
            caller_frame_bytes: 72,
            max_stack_bytes: 160,
            caller_non_call_insns: BoundExpr::Const(15),
            input_domain: linear_domain(1024),
            bound_theorem_ref: "P02.outer_bound".to_string(),
            caller_isa_mask: ISA_MASK_BASELINE_X86_64,
            target_isa_mask: ISA_PROFILE_BASELINE_X86_64,
            caller_code_len: 32,
            linked_image_bytes: outer_img,
            call_sites: vec![DeclaredCallSite {
                call_insn_offset: 8,
                callee_import_id: mid_import_id,
                expected_contract_id: mid_contract_id,
                expected_abi_id: mid_abi_id,
                expected_target_offset: 32,
                caller_arg_labels: None,
                invocation_count: BoundExpr::Const(1),
            }],
            leakage_context: None,
            statement_authority: policy.mint_verified_authority([0xBDu8; 32]).expect("auth"),
        };
        assert_eq!(
            ConsumerLinkedGraph::derive_and_bind(&outer_spec, &nest_cat)
                .expect_err("nested callee placed past enclosing mid window must fail closed")
                .code,
            E_LINKED_NESTED_PLACEMENT_OUT_OF_WINDOW
        );
    }

    #[test]
    fn p1_nested_leakage_context_cannot_weaken_root_policy() {
        let checker = [0x91u8; 32];
        let policy = ConsumerAdmissionPolicy::strict(checker).expect("strict policy");
        let model = ExecutionModel::X86_64StoreWorld;

        let strict_ctx = CallerLeakageContext {
            observer_model: ObserverModel::FullMicroarchFence,
            required_policy: LeakagePolicyKind::ConstantTimeFullMicroarchFence,
            allow_callee_declassification: false,
        };
        let weak_ctx_policy = CallerLeakageContext {
            observer_model: ObserverModel::FullMicroarchFence,
            required_policy: LeakagePolicyKind::ConstantTimeControlAndAddress,
            allow_callee_declassification: false,
        };
        let weak_ctx_declass = CallerLeakageContext {
            observer_model: ObserverModel::FullMicroarchFence,
            required_policy: LeakagePolicyKind::ConstantTimeFullMicroarchFence,
            allow_callee_declassification: true,
        };
        let weak_ctx_obs = CallerLeakageContext {
            observer_model: ObserverModel::ControlFlowAndAddress,
            required_policy: LeakagePolicyKind::ConstantTimeFullMicroarchFence,
            allow_callee_declassification: false,
        };

        let leaf_bytes = vec![0x31u8, 0xc0, 0xc3];
        let leaf_ssa = [0xC1u8; 32];
        let leaf_contract_id = [0xC2u8; 32];
        let leaf_abi_id = [0xC3u8; 32];
        let leaf_import_id = [0xC4u8; 32];
        let leaf_spec = [0xC5u8; 32];

        let weak_leaf_witness = make_callee_witness(
            &policy,
            "weak_leaf",
            &leaf_bytes,
            (leaf_ssa, leaf_spec),
            BoundExpr::Const(10),
            32,
            Some(LeakagePolicyEvidence {
                policy: LeakagePolicyKind::ConstantTimeControlAndAddress,
                theorem_ref: thm("leaf_ct", 0xC6),
            }),
        );
        let weak_leaf_resolved = ResolvedLinkedCallee::from_callee_witness(
            &weak_leaf_witness,
            LinkedCalleeBindingSpec {
                kind: BuiltinCalleeKind::Rfc1071CksumU8,
                arity: 3,
                lean_contract_ident: BuiltinCalleeKind::Rfc1071CksumU8
                    .lean_contract_ident()
                    .to_string(),
                lean_linked_callee_ident: "P1.weakLeaf".to_string(),
                entry_precondition: EntryPreconditionBinding {
                    lean_def_name: "P1.leafPre".to_string(),
                    nonvacuous_theorem: thm("nv_leaf", 0xC8),
                    pre_digest_blake3: [0xC8u8; 32],
                },
                target_offset: 16,
                placed_bytes: leaf_bytes.clone(),
                placed_bytes_blake3: *blake3::hash(&leaf_bytes).as_bytes(),
                contract_id: leaf_contract_id,
                sw_import_id: leaf_import_id,
                ssa_blake3: leaf_ssa,
                memory_effect: LinkedMemoryEffect::ReadOnly,
                abi_id: leaf_abi_id,
                exec_fn: ExecFnBinding {
                    fn_name: "X86_64CksumSem.execRfc1071".to_string(),
                    soundness_theorem: thm("exec_leaf", 0xC9),
                },
                peak_stack_fn: PeakStackFnBinding::Concrete {
                    fn_name: "X86_64CksumSem.peakStackRfc1071".to_string(),
                    soundness_theorem: thm("pk_leaf", 0xCA),
                    static_peak_stack_bytes: 32,
                },
                required_isa_mask: ISA_MASK_BASELINE_X86_64,
                leakage_contract: Some(CalleeLeakageContract {
                    arg_labels: vec![SecrecyLabel::Secret, SecrecyLabel::Public, SecrecyLabel::Public],
                    output_label: SecrecyLabel::Public,
                    permitted_declassification: true,
                    observer_model: ObserverModel::ControlFlowAndAddress,
                    policy_kind: LeakagePolicyKind::ConstantTimeControlAndAddress,
                    non_evasion_theorem: thm("ne_leaf", 0xCB),
                }),
                nested_layout: None,
            },
        )
        .expect("weak leaf resolved");

        // Mid callee: placed [0..16) mid caller calling leaf@16, [16..19) leaf_bytes
        let mut mid_placed = vec![0x90u8; 16];
        mid_placed[4..9].copy_from_slice(&encode_call_rel32(4, 16).expect("mid call leaf"));
        mid_placed.extend_from_slice(&leaf_bytes);
        let mid_ssa = [0xD1u8; 32];
        let mid_contract_id = [0xD2u8; 32];
        let mid_abi_id = [0xD3u8; 32];
        let mid_import_id = [0xD4u8; 32];
        let mid_spec = [0xD5u8; 32];

        let mid_witness = make_callee_witness(
            &policy,
            "strict_mid",
            &mid_placed,
            (mid_ssa, mid_spec),
            BoundExpr::Const(64),
            96,
            Some(LeakagePolicyEvidence {
                policy: LeakagePolicyKind::ConstantTimeFullMicroarchFence,
                theorem_ref: thm("mid_ct", 0xD6),
            }),
        );

        let mk_mid_spec = |nested_ctx: Option<CallerLeakageContext>| LinkedCalleeBindingSpec {
            kind: BuiltinCalleeKind::StoreWorldCallee,
            arity: 3,
            lean_contract_ident: BuiltinCalleeKind::StoreWorldCallee
                .lean_contract_ident()
                .to_string(),
            lean_linked_callee_ident: "P1.mid".to_string(),
            entry_precondition: EntryPreconditionBinding {
                lean_def_name: "P1.midPre".to_string(),
                nonvacuous_theorem: thm("nv_mid", 0xD8),
                pre_digest_blake3: [0xD8u8; 32],
            },
            target_offset: 32,
            placed_bytes: mid_placed.clone(),
            placed_bytes_blake3: *blake3::hash(&mid_placed).as_bytes(),
            contract_id: mid_contract_id,
            sw_import_id: mid_import_id,
            ssa_blake3: mid_ssa,
            memory_effect: LinkedMemoryEffect::ReadOnly,
            abi_id: mid_abi_id,
            exec_fn: ExecFnBinding {
                fn_name: "X86_64StoreWorldSem.execSWLinkedCalleeInclusiveFn".to_string(),
                soundness_theorem: thm("exec_mid", 0xD9),
            },
            peak_stack_fn: PeakStackFnBinding::Concrete {
                fn_name: "X86_64StoreWorldSem.peakStackSWLinkedCalleeInclusiveFn".to_string(),
                soundness_theorem: thm("pk_mid", 0xDA),
                static_peak_stack_bytes: 96,
            },
            required_isa_mask: ISA_MASK_BASELINE_X86_64,
            leakage_contract: Some(CalleeLeakageContract {
                arg_labels: vec![SecrecyLabel::Secret, SecrecyLabel::Public, SecrecyLabel::Public],
                output_label: SecrecyLabel::Secret,
                permitted_declassification: false,
                observer_model: ObserverModel::FullMicroarchFence,
                policy_kind: LeakagePolicyKind::ConstantTimeFullMicroarchFence,
                non_evasion_theorem: thm("ne_mid", 0xDB),
            }),
            nested_layout: Some(NestedCalleeLayout {
                caller_code_len: 16,
                local_frame_bytes: 32,
                local_non_call_insns: BoundExpr::Const(10),
                call_sites: vec![DeclaredCallSite {
                    call_insn_offset: 4,
                    callee_import_id: leaf_import_id,
                    expected_contract_id: leaf_contract_id,
                    expected_abi_id: leaf_abi_id,
                    expected_target_offset: 16,
                    caller_arg_labels: Some(vec![
                        SecrecyLabel::Secret,
                        SecrecyLabel::Public,
                        SecrecyLabel::Public,
                    ]),
                    invocation_count: BoundExpr::Const(1),
                }],
                leakage_context: nested_ctx,
            }),
        };

        // 1. Weakened nested leakage_context rejected at witness binding itself!
        assert_eq!(
            ResolvedLinkedCallee::from_callee_witness(&mid_witness, mk_mid_spec(Some(weak_ctx_obs)))
                .expect_err("weakened observer nested_layout must fail closed")
                .code,
            E_LINKED_LEAKAGE_OBSERVER_MISMATCH
        );
        assert_eq!(
            ResolvedLinkedCallee::from_callee_witness(
                &mid_witness,
                mk_mid_spec(Some(weak_ctx_policy))
            )
            .expect_err("weakened policy nested_layout must fail closed")
            .code,
            E_LINKED_LEAKAGE_POLICY_WEAKENED
        );
        assert_eq!(
            ResolvedLinkedCallee::from_callee_witness(
                &mid_witness,
                mk_mid_spec(Some(weak_ctx_declass))
            )
            .expect_err("declassification-enabling nested_layout must fail closed")
            .code,
            E_LINKED_LEAKAGE_POLICY_WEAKENED
        );

        // 2. Even with nested_layout.leakage_context == None, root strict_ctx inherits to grandchild
        //    and rejects weak_leaf_resolved!
        let mid_resolved = ResolvedLinkedCallee::from_callee_witness(&mid_witness, mk_mid_spec(None))
            .expect("mid with inherited leakage_context resolves");
        let mut cat = BTreeMap::new();
        cat.insert(leaf_import_id, weak_leaf_resolved);
        cat.insert(mid_import_id, mid_resolved);

        let mut outer_img = vec![0x90u8; 32];
        outer_img[8..13].copy_from_slice(&encode_call_rel32(8, 32).expect("outer call mid"));
        outer_img.extend_from_slice(&mid_placed);

        let outer_spec = CallerLinkedSpec {
            caller_name: "outer_strict_ct".to_string(),
            caller_ssa_blake3: [0xE1u8; 32],
            caller_contract_id: [0xE2u8; 32],
            caller_abi_id: [0xE3u8; 32],
            caller_spec_id: Some(mid_spec),
            execution_model: model,
            checker_digest: checker,
            caller_frame_bytes: 64,
            max_stack_bytes: 256,
            caller_non_call_insns: BoundExpr::Const(12),
            input_domain: linear_domain(1024),
            bound_theorem_ref: "P1.outer_bound".to_string(),
            caller_isa_mask: ISA_MASK_BASELINE_X86_64,
            target_isa_mask: ISA_PROFILE_BASELINE_X86_64,
            caller_code_len: 32,
            linked_image_bytes: outer_img,
            call_sites: vec![DeclaredCallSite {
                call_insn_offset: 8,
                callee_import_id: mid_import_id,
                expected_contract_id: mid_contract_id,
                expected_abi_id: mid_abi_id,
                expected_target_offset: 32,
                caller_arg_labels: Some(vec![
                    SecrecyLabel::Secret,
                    SecrecyLabel::Public,
                    SecrecyLabel::Public,
                ]),
                invocation_count: BoundExpr::Const(1),
            }],
            leakage_context: Some(strict_ctx),
            statement_authority: policy.mint_verified_authority([0xE4u8; 32]).expect("auth"),
        };
        assert_eq!(
            ConsumerLinkedGraph::derive_and_bind(&outer_spec, &cat)
                .expect_err("root strict CT context must reject weak grandchild")
                .code,
            E_LINKED_LEAKAGE_OBSERVER_MISMATCH
        );
    }

    #[test]
    fn p2_4_dominance_and_overflow_reject_unbounded_mixed_corner_and_nonlinear_crossings() {
        let make_bound = |expr: BoundExpr, domain: InputDomain| {
            ProvenBound::new(
                ResourceUnit::InclusiveNativeInstructions,
                domain,
                expr,
                ExecutionModel::X86_64StoreWorld,
                AccountingRule::InclusiveNativeInsnCount,
                "Test.bound".to_string(),
            )
            .expect("proven bound")
        };

        // 1. Unbounded `max: None` bypass: declared=100 vs recomputed=x on x in [0, None] MUST fail!
        let mut unbounded_params = BTreeMap::new();
        unbounded_params.insert("x".to_string(), InputParamRange { min: 0, max: None });
        let unbounded_dom = InputDomain::new("unbounded_x", unbounded_params).expect("domain");
        let d_const = make_bound(BoundExpr::Const(100), unbounded_dom.clone());
        let r_var = BoundExpr::Var("x".to_string());
        assert_eq!(
            verify_nested_bound_dominates(&unbounded_dom, &d_const, &r_var)
                .expect_err("unbounded max: None bypass must fail closed")
                .code,
            E_LINKED_TRANSITIVE_INCOMPATIBLE
        );
        let b_unbounded = make_bound(
            BoundExpr::Linear {
                coeff: 2,
                var: "x".to_string(),
                offset: 1,
            },
            unbounded_dom.clone(),
        );
        assert_eq!(
            check_bound_no_u64_overflow(&b_unbounded)
                .expect_err("unbounded non-constant bound must fail u64 overflow check")
                .code,
            E_BOUND_OVERFLOW
        );
        // Legitimate unbounded dominance: 2*x + 5 >= x + 5 on x in [0, None] MUST pass!
        let d_2x5 = make_bound(
            BoundExpr::Linear {
                coeff: 2,
                var: "x".to_string(),
                offset: 5,
            },
            unbounded_dom.clone(),
        );
        let r_x5 = BoundExpr::Linear {
            coeff: 1,
            var: "x".to_string(),
            offset: 5,
        };
        verify_nested_bound_dominates(&unbounded_dom, &d_2x5, &r_x5)
            .expect("2*x + 5 dominates x + 5 on [0, +inf)");

        // 2. Mixed-corner (10, 0) multi-var bypass: declared = x + y vs recomputed = 2*x on [0, 10]^2.
        // At (0,0): 0 >= 0; at (10,10): 20 >= 20; at (10,0): 10 < 20!
        let mut box2_params = BTreeMap::new();
        box2_params.insert("x".to_string(), InputParamRange { min: 0, max: Some(10) });
        box2_params.insert("y".to_string(), InputParamRange { min: 0, max: Some(10) });
        let box2 = InputDomain::new("box2", box2_params).expect("box2");
        let d_xy = make_bound(
            BoundExpr::Affine2 {
                coeff_a: 1,
                var_a: "x".to_string(),
                coeff_b: 1,
                var_b: "y".to_string(),
                offset: 0,
            },
            box2.clone(),
        );
        let r_2x = BoundExpr::Linear {
            coeff: 2,
            var: "x".to_string(),
            offset: 0,
        };
        assert_eq!(
            verify_nested_bound_dominates(&box2, &d_xy, &r_2x)
                .expect_err("mixed-corner (10, 0) bypass must fail closed")
                .code,
            E_LINKED_TRANSITIVE_INCOMPATIBLE
        );

        // 3. Nonlinear interior crossing: declared = x*x + 20 vs recomputed = 10*x on x in [0, 10].
        // At x=0: 20 >= 0; at x=10: 120 >= 100; at interior x=5: 45 < 50!
        let mut box1_params = BTreeMap::new();
        box1_params.insert("x".to_string(), InputParamRange { min: 0, max: Some(10) });
        let box1 = InputDomain::new("box1", box1_params).expect("box1");
        let d_quad = make_bound(
            BoundExpr::Add(
                Box::new(BoundExpr::Mul(
                    Box::new(BoundExpr::Var("x".to_string())),
                    Box::new(BoundExpr::Var("x".to_string())),
                )),
                Box::new(BoundExpr::Const(20)),
            ),
            box1.clone(),
        );
        let r_10x = BoundExpr::Linear {
            coeff: 10,
            var: "x".to_string(),
            offset: 0,
        };
        assert_eq!(
            verify_nested_bound_dominates(&box1, &d_quad, &r_10x)
                .expect_err("nonlinear x*x + 20 vs 10*x interior crossing must fail closed")
                .code,
            E_LINKED_TRANSITIVE_INCOMPATIBLE
        );
    }
}
