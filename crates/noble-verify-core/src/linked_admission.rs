#![forbid(unsafe_code)]
//! Consumer-Owned Linked Option B Dependency Graph, Hostile-Store Binding, Leakage Compatibility,
//! Inclusive Native-Instruction Bound Composition & Admission (`noble-verify-core::linked_admission`).

use alloc::{boxed::Box, collections::{BTreeMap, BTreeSet}, format, string::String, vec::Vec};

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
use crate::recipe::{
    define_coded_error, hash_domain, hash_len_str, hash_opt_32, impl_getters,
    is_ascii_graphic_ident,
};
use crate::resource_bound::{
    AccountingRule, BoundExpr, InputDomain, ProvenBound, ResourceBoundError, ResourceUnit,
    E_BOUND_OVERFLOW,
};

pub const LINKED_CALLEE_BINDING_DIGEST_DOMAIN: &str = "noble-linked-callee-binding/v1";
pub const LINKED_ADMISSION_DIGEST_DOMAIN: &str = "noble-linked-admission-graph/v1";
pub const LINKED_ADMISSION_BUNDLE_DIGEST_DOMAIN: &str = "noble-linked-admission-bundle/v1";
pub const MAX_LINKED_GRAPH_DEPTH: usize = 64;

pub const ISA_MASK_BASELINE_X86_64: u32 = 0x0001;
pub const ISA_MASK_POPCNT: u32 = 0x0002;
pub const ISA_MASK_AVX2: u32 = 0x0004;
pub const ISA_MASK_BMI1: u32 = 0x0008;
pub const ISA_MASK_BMI2: u32 = 0x0010;
pub const ISA_MASK_AVX512F: u32 = 0x0020;
pub const ISA_MASK_AVX512BW: u32 = 0x0040;
pub const ISA_PROFILE_BASELINE_X86_64: u32 = ISA_MASK_BASELINE_X86_64;
pub const ISA_PROFILE_AVX2: u32 = ISA_MASK_BASELINE_X86_64 | ISA_MASK_POPCNT | ISA_MASK_AVX2;
pub const ISA_PROFILE_AVX512: u32 =
    ISA_PROFILE_AVX2 | ISA_MASK_BMI1 | ISA_MASK_BMI2 | ISA_MASK_AVX512F | ISA_MASK_AVX512BW;

pub const E_LINKED_LEAKAGE_SECRET_TO_PUBLIC: &str = "E_LINKED_LEAKAGE_SECRET_TO_PUBLIC";
pub const E_LINKED_LEAKAGE_OBSERVER_MISMATCH: &str = "E_LINKED_LEAKAGE_OBSERVER_MISMATCH";
pub const E_LINKED_LEAKAGE_POLICY_WEAKENED: &str = "E_LINKED_LEAKAGE_POLICY_WEAKENED";
pub const E_LINKED_LEAKAGE_MISSING_CALLER_ARG_LABELS: &str = "E_LINKED_LEAKAGE_MISSING_CALLER_ARG_LABELS";
pub const E_LINKED_LEAKAGE_MISSING_CALLEE_CONTRACT: &str = "E_LINKED_LEAKAGE_MISSING_CALLEE_CONTRACT";
pub const E_LINKED_LEAKAGE_UNPROVEN: &str = "E_LINKED_LEAKAGE_UNPROVEN";
pub const E_LINKED_NESTED_PLACEMENT_OUT_OF_WINDOW: &str = "E_LINKED_NESTED_PLACEMENT_OUT_OF_WINDOW";
pub const E_LINKED_ZERO_PEAK_STACK: &str = "E_LINKED_ZERO_PEAK_STACK";
pub const E_LINKED_DEPENDENCY_CYCLE: &str = "E_LINKED_DEPENDENCY_CYCLE";
pub const E_LINKED_MISSING_CALLEE: &str = "E_LINKED_MISSING_CALLEE";
pub const E_LINKED_PLACEMENT_MISMATCH: &str = "E_LINKED_PLACEMENT_MISMATCH";
pub const E_LINKED_CALLEE_SUBSTITUTION: &str = "E_LINKED_CALLEE_SUBSTITUTION";
pub const E_LINKED_CONTRACT_MISMATCH: &str = "E_LINKED_CONTRACT_MISMATCH";
pub const E_LINKED_MODEL_MISMATCH: &str = "E_LINKED_MODEL_MISMATCH";
pub const E_LINKED_CHECKER_MISMATCH: &str = "E_LINKED_CHECKER_MISMATCH";
pub const E_LINKED_ISA_INELIGIBLE: &str = "E_LINKED_ISA_INELIGIBLE";
pub const E_LINKED_STACK_BUDGET_EXCEEDED: &str = "E_LINKED_STACK_BUDGET_EXCEEDED";
pub const E_LINKED_TRANSITIVE_INCOMPATIBLE: &str = "E_LINKED_TRANSITIVE_INCOMPATIBLE";
pub const E_LINKED_INVALID_IDENTIFIER: &str = "E_LINKED_INVALID_IDENTIFIER";
pub const E_LINKED_BOUND_WRONG_UNIT: &str = "E_LINKED_BOUND_WRONG_UNIT";

define_coded_error!(LinkedAdmissionError);
impl LinkedAdmissionError {
    fn from_bound_err(err: ResourceBoundError) -> Self { Self { code: err.code, message: err.message } }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BuiltinCalleeKind {
    Fnv1aHashU8, Rfc1071CksumU8, BytesEqAvx512, MemEqU8, RespIndexLfAvx512, RespCtrlScanAvx2, StoreWorldCallee,
}

pub const ALL_BUILTIN_CALLEE_KINDS: [BuiltinCalleeKind; 7] = [
    BuiltinCalleeKind::Fnv1aHashU8, BuiltinCalleeKind::Rfc1071CksumU8, BuiltinCalleeKind::BytesEqAvx512,
    BuiltinCalleeKind::MemEqU8, BuiltinCalleeKind::RespIndexLfAvx512, BuiltinCalleeKind::RespCtrlScanAvx2,
    BuiltinCalleeKind::StoreWorldCallee,
];

impl BuiltinCalleeKind {
    const fn meta(self) -> (&'static str, u8, &'static str, u32) {
        match self {
            Self::Fnv1aHashU8 => ("fnv1a_hash_u8", 1, "X86_64CallLinkSem.fnv1aHashU8Contract", ISA_MASK_BASELINE_X86_64),
            Self::Rfc1071CksumU8 => ("rfc1071_cksum_u8", 2, "X86_64CallLinkSem.rfc1071CksumU8Contract", ISA_MASK_BASELINE_X86_64),
            Self::BytesEqAvx512 => ("bytes_eq_avx512", 3, "X86_64CallLinkSem.bytesEqAvx512Contract", ISA_MASK_BASELINE_X86_64 | ISA_MASK_AVX512F | ISA_MASK_AVX512BW),
            Self::MemEqU8 => ("mem_eq_u8", 4, "X86_64MemEqSem.memEqU8Contract", ISA_MASK_BASELINE_X86_64),
            Self::RespIndexLfAvx512 => ("resp_index_lf_avx512", 5, "X86_64CallLinkSem.respIndexLfAvx512Contract", ISA_PROFILE_AVX512),
            Self::RespCtrlScanAvx2 => ("resp_ctrl_scan_avx2", 6, "X86_64ContractSwapSem.byteClassScannerContract", ISA_PROFILE_AVX2),
            Self::StoreWorldCallee => ("store_world_callee", 7, "X86_64StoreWorldSem.storeWorldToCalleeContract", ISA_MASK_BASELINE_X86_64),
        }
    }
    pub const fn canonical_name(self) -> &'static str { self.meta().0 }
    pub const fn canonical_tag(self) -> u8 { self.meta().1 }
    pub const fn lean_contract_ident(self) -> &'static str { self.meta().2 }
    pub const fn default_required_isa_mask(self) -> u32 { self.meta().3 }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum LinkedMemoryEffect { ReadOnly, WritesOutOffsetsU64, WritesOutStatsU64, WritesStoreWorldMemory }
impl LinkedMemoryEffect {
    pub const fn canonical_tag(self) -> u8 {
        match self { Self::ReadOnly => 1, Self::WritesOutOffsetsU64 => 2, Self::WritesOutStatsU64 => 3, Self::WritesStoreWorldMemory => 4 }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SecrecyLabel { Public, Secret }
impl SecrecyLabel { pub const fn canonical_tag(self) -> u8 { match self { Self::Public => 0, Self::Secret => 1 } } }

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ObserverModel { PublicOnly, ControlFlowAndAddress, FullMicroarchFence }
impl ObserverModel {
    pub const fn as_str(self) -> &'static str {
        match self { Self::PublicOnly => "public_only", Self::ControlFlowAndAddress => "control_flow_and_address", Self::FullMicroarchFence => "full_microarch_fence" }
    }
    pub const fn canonical_tag(self) -> u8 {
        match self { Self::PublicOnly => 0, Self::ControlFlowAndAddress => 1, Self::FullMicroarchFence => 2 }
    }
}

const fn leakage_policy_rank(policy: LeakagePolicyKind) -> u8 {
    match policy { LeakagePolicyKind::ConstantTimeControlAndAddress => 1, LeakagePolicyKind::ConstantTimeFullMicroarchFence => 2 }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CallerLeakageContext {
    pub observer_model: ObserverModel,
    pub required_policy: LeakagePolicyKind,
    pub allow_callee_declassification: bool,
}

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
        let Self { arg_labels, output_label, permitted_declassification, observer_model, policy_kind, non_evasion_theorem } = self;
        h.update(&(arg_labels.len() as u64).to_le_bytes());
        for lbl in arg_labels { h.update(&[lbl.canonical_tag()]); }
        h.update(&[output_label.canonical_tag(), u8::from(*permitted_declassification), observer_model.canonical_tag()]);
        hash_len_str(h, policy_kind.as_str());
        non_evasion_theorem.hash_into(h);
    }
}

pub fn check_call_site_leakage_compatibility(
    caller_ctx: &CallerLeakageContext, caller_arg_labels: &[SecrecyLabel],
    callee_contract: &CalleeLeakageContract, callee_proven_leakage: Option<&LeakagePolicyEvidence>,
) -> Result<SecrecyLabel, LinkedAdmissionError> {
    let CallerLeakageContext { observer_model: caller_obs, required_policy, allow_callee_declassification } = caller_ctx;
    let CalleeLeakageContract { arg_labels, output_label, permitted_declassification, observer_model: callee_obs, policy_kind, non_evasion_theorem: _ } = callee_contract;

    if callee_obs != caller_obs {
        return Err(LinkedAdmissionError::new(E_LINKED_LEAKAGE_OBSERVER_MISMATCH, format!("call-site observer model mismatch: caller requires `{}`, callee declares `{}`", caller_obs.as_str(), callee_obs.as_str())));
    }
    if caller_arg_labels.len() != arg_labels.len() {
        return Err(LinkedAdmissionError::new(E_LINKED_LEAKAGE_POLICY_WEAKENED, format!("call-site leakage arity mismatch: caller passed {} labels, callee contract declares {}", caller_arg_labels.len(), arg_labels.len())));
    }
    for (idx, (c, e)) in caller_arg_labels.iter().zip(arg_labels.iter()).enumerate() {
        if matches!(c, SecrecyLabel::Secret) && matches!(e, SecrecyLabel::Public) {
            return Err(LinkedAdmissionError::new(E_LINKED_LEAKAGE_SECRET_TO_PUBLIC, format!("call-site argument {idx} passes Secret value into callee parameter declared Public")));
        }
    }
    let any_secret = caller_arg_labels.contains(&SecrecyLabel::Secret) || arg_labels.contains(&SecrecyLabel::Secret);
    if matches!(callee_obs, ObserverModel::PublicOnly) && any_secret {
        return Err(LinkedAdmissionError::new(E_LINKED_LEAKAGE_POLICY_WEAKENED, "evasive callee contract declares PublicOnly observer while accepting Secret argument"));
    }
    if leakage_policy_rank(*policy_kind) < leakage_policy_rank(*required_policy) {
        return Err(LinkedAdmissionError::new(E_LINKED_LEAKAGE_POLICY_WEAKENED, format!("callee leakage policy `{}` is weaker than caller requirement `{}`", policy_kind.as_str(), required_policy.as_str())));
    }
    if *permitted_declassification && !*allow_callee_declassification {
        return Err(LinkedAdmissionError::new(E_LINKED_LEAKAGE_POLICY_WEAKENED, "callee contract claims permitted_declassification forbidden by caller leakage context"));
    }
    if any_secret && matches!(output_label, SecrecyLabel::Public) && !*permitted_declassification {
        return Err(LinkedAdmissionError::new(E_LINKED_LEAKAGE_POLICY_WEAKENED, "evasive callee contract outputs Public from Secret argument without permitted_declassification"));
    }
    match callee_proven_leakage {
        Some(LeakagePolicyEvidence { policy, theorem_ref: _ }) => {
            if leakage_policy_rank(*policy) < leakage_policy_rank(*policy_kind) || leakage_policy_rank(*policy) < leakage_policy_rank(*required_policy) {
                return Err(LinkedAdmissionError::new(E_LINKED_LEAKAGE_POLICY_WEAKENED, format!("callee witness leakage proof `{}` does not back declared/required policy", policy.as_str())));
            }
        }
        None if any_secret || !matches!(callee_obs, ObserverModel::PublicOnly) => {
            return Err(LinkedAdmissionError::new(E_LINKED_LEAKAGE_POLICY_WEAKENED, "callee CallableCalleeWitness lacks proven LeakagePolicyEvidence backing its contract"));
        }
        None => {}
    }
    Ok(*output_label)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EntryPreconditionBinding { pub lean_def_name: String, pub nonvacuous_theorem: TheoremRef, pub pre_digest_blake3: [u8; 32] }
impl EntryPreconditionBinding {
    fn validate(&self) -> Result<(), LinkedAdmissionError> {
        let Self { lean_def_name, nonvacuous_theorem: _, pre_digest_blake3 } = self;
        if !is_ascii_graphic_ident(lean_def_name) {
            return Err(LinkedAdmissionError::new(E_LINKED_INVALID_IDENTIFIER, "EntryPreconditionBinding.lean_def_name must be a non-empty printable ASCII identifier"));
        }
        if *pre_digest_blake3 == [0u8; 32] {
            return Err(LinkedAdmissionError::new(E_LINKED_CONTRACT_MISMATCH, "EntryPreconditionBinding rejects all-zero pre_digest_blake3"));
        }
        Ok(())
    }
    fn hash_into(&self, h: &mut blake3::Hasher) {
        let Self { lean_def_name, nonvacuous_theorem, pre_digest_blake3 } = self;
        hash_len_str(h, lean_def_name);
        nonvacuous_theorem.hash_into(h);
        h.update(pre_digest_blake3);
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExecFnBinding { pub fn_name: String, pub soundness_theorem: TheoremRef }
impl ExecFnBinding {
    fn validate(&self) -> Result<(), LinkedAdmissionError> {
        let Self { fn_name, soundness_theorem: _ } = self;
        if !is_ascii_graphic_ident(fn_name) {
            Err(LinkedAdmissionError::new(E_LINKED_INVALID_IDENTIFIER, "ExecFnBinding.fn_name must be a non-empty printable ASCII identifier"))
        } else { Ok(()) }
    }
    fn hash_into(&self, h: &mut blake3::Hasher) {
        let Self { fn_name, soundness_theorem } = self;
        hash_len_str(h, fn_name);
        soundness_theorem.hash_into(h);
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PeakStackFnBinding {
    Concrete { fn_name: String, soundness_theorem: TheoremRef, static_peak_stack_bytes: u64 },
    FakeZeroStub,
}

impl PeakStackFnBinding {
    fn validate(&self, kind: BuiltinCalleeKind, witness_stack_bytes: u64) -> Result<u64, LinkedAdmissionError> {
        let Self::Concrete { fn_name, soundness_theorem: _, static_peak_stack_bytes } = self else {
            return Err(LinkedAdmissionError::new(E_LINKED_ZERO_PEAK_STACK, "fake zero peakStackFn stub is forbidden in linked admission"));
        };
        if !is_ascii_graphic_ident(fn_name) || fn_name.eq_ignore_ascii_case("zero") || fn_name.eq_ignore_ascii_case("const_zero") || fn_name.eq_ignore_ascii_case("fake_zero") {
            return Err(LinkedAdmissionError::new(E_LINKED_ZERO_PEAK_STACK, format!("invalid or fake-zero peakStackFn identifier `{fn_name}`")));
        }
        if *static_peak_stack_bytes == u64::MAX {
            return Err(LinkedAdmissionError::new(E_BOUND_OVERFLOW, "peakStackFn static_peak_stack_bytes rejects u64::MAX placeholder"));
        }
        if *static_peak_stack_bytes == 0 && (witness_stack_bytes > 0 || matches!(kind, BuiltinCalleeKind::StoreWorldCallee)) {
            return Err(LinkedAdmissionError::new(E_LINKED_ZERO_PEAK_STACK, format!("zero peakStackFn bound rejected for `{}` (witness stack bound = {witness_stack_bytes} B)", kind.canonical_name())));
        }
        if *static_peak_stack_bytes < witness_stack_bytes {
            return Err(LinkedAdmissionError::new(E_LINKED_STACK_BUDGET_EXCEEDED, format!("peakStackFn static_peak_stack_bytes ({static_peak_stack_bytes}) is smaller than witness stack bound ({witness_stack_bytes})")));
        }
        Ok(*static_peak_stack_bytes)
    }

    pub const fn static_peak_stack_bytes(&self) -> Option<u64> {
        match self { Self::Concrete { fn_name: _, soundness_theorem: _, static_peak_stack_bytes } => Some(*static_peak_stack_bytes), Self::FakeZeroStub => None }
    }

    fn hash_into(&self, h: &mut blake3::Hasher) {
        match self {
            Self::FakeZeroStub => { h.update(&[0u8]); }
            Self::Concrete { fn_name, soundness_theorem, static_peak_stack_bytes } => {
                h.update(&[1u8]); hash_len_str(h, fn_name); soundness_theorem.hash_into(h); h.update(&static_peak_stack_bytes.to_le_bytes());
            }
        }
    }
}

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

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NestedCalleeLayout {
    pub caller_code_len: usize,
    pub local_frame_bytes: u64,
    pub local_non_call_insns: BoundExpr,
    pub call_sites: Vec<DeclaredCallSite>,
    pub leakage_context: Option<CallerLeakageContext>,
}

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

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResolvedLinkedCallee {
    kind: BuiltinCalleeKind, arity: usize, lean_contract_ident: String, lean_linked_callee_ident: String,
    entry_precondition: EntryPreconditionBinding, target_offset: u64, placed_bytes: Vec<u8>,
    placed_bytes_blake3: [u8; 32], contract_id: [u8; 32], sw_import_id: [u8; 32], ssa_blake3: [u8; 32],
    memory_effect: LinkedMemoryEffect, abi_id: [u8; 32], exec_fn: ExecFnBinding,
    peak_stack_fn: PeakStackFnBinding, static_peak_stack_bytes: u64, inclusive_bound: ProvenBound,
    execution_model: ExecutionModel, checker_digest: [u8; 32], required_isa_mask: u32,
    leakage_contract: Option<CalleeLeakageContract>, callee_proven_leakage: Option<LeakagePolicyEvidence>,
    callee_witness_blake3: [u8; 32], nested_layout: Option<NestedCalleeLayout>, binding_blake3: [u8; 32],
}

impl_getters!(ResolvedLinkedCallee {
    copy kind: BuiltinCalleeKind, copy arity: usize, ref lean_contract_ident: str,
    ref lean_linked_callee_ident: str, ref entry_precondition: EntryPreconditionBinding,
    copy target_offset: u64, ref placed_bytes: [u8], copy placed_bytes_blake3: [u8; 32],
    copy contract_id: [u8; 32], copy sw_import_id: [u8; 32], copy ssa_blake3: [u8; 32],
    copy memory_effect: LinkedMemoryEffect, copy abi_id: [u8; 32], ref exec_fn: ExecFnBinding,
    ref peak_stack_fn: PeakStackFnBinding, copy static_peak_stack_bytes: u64,
    ref inclusive_bound: ProvenBound, ref execution_model: ExecutionModel,
    copy checker_digest: [u8; 32], copy required_isa_mask: u32,
    opt leakage_contract: CalleeLeakageContract, opt callee_proven_leakage: LeakagePolicyEvidence,
    copy callee_witness_blake3: [u8; 32], opt nested_layout: NestedCalleeLayout, copy binding_blake3: [u8; 32],
});

impl ResolvedLinkedCallee {
    pub fn from_callee_witness(witness: &CallableCalleeWitness, spec: LinkedCalleeBindingSpec) -> Result<Self, LinkedAdmissionError> {
        let LinkedCalleeBindingSpec {
            kind, arity, lean_contract_ident, lean_linked_callee_ident, entry_precondition,
            target_offset, placed_bytes, placed_bytes_blake3, contract_id, sw_import_id, ssa_blake3,
            memory_effect, abi_id, exec_fn, peak_stack_fn, required_isa_mask, leakage_contract, nested_layout,
        } = spec;

        let execution_model = witness.execution_model().clone();
        if execution_model.is_model_only() {
            return Err(LinkedAdmissionError::new(E_ADMISSION_MODEL_ONLY_NOT_ADMITTED, "ResolvedLinkedCallee rejects model-only execution model"));
        }
        let checker_digest = witness.identities().checker_digest;
        if checker_digest == [0u8; 32] {
            return Err(LinkedAdmissionError::new(E_LINKED_CHECKER_MISMATCH, "callee CallableCalleeWitness has all-zero checker_digest"));
        }
        if !is_ascii_graphic_ident(&lean_contract_ident) || !is_ascii_graphic_ident(&lean_linked_callee_ident) {
            return Err(LinkedAdmissionError::new(E_LINKED_INVALID_IDENTIFIER, "callee lean_contract_ident and lean_linked_callee_ident must be valid ASCII identifiers"));
        }
        entry_precondition.validate()?;
        if placed_bytes.is_empty() {
            return Err(LinkedAdmissionError::new(E_LINKED_CALLEE_SUBSTITUTION, "callee placed_bytes must be non-empty"));
        }
        let placed_len_u64 = u64::try_from(placed_bytes.len()).map_err(|_| LinkedAdmissionError::new(E_BOUND_OVERFLOW, "callee placed_bytes length overflows u64"))?;
        target_offset.checked_add(placed_len_u64).ok_or_else(|| LinkedAdmissionError::new(E_LINKED_PLACEMENT_MISMATCH, "callee target_offset + placed_bytes.len() overflows u64"))?;
        let actual_b3 = *blake3::hash(&placed_bytes).as_bytes();
        if actual_b3 != placed_bytes_blake3 || actual_b3 != witness.identities().artifact_blake3 {
            return Err(LinkedAdmissionError::new(E_LINKED_CALLEE_SUBSTITUTION, "callee placed_bytes BLAKE3 disagrees with declared placed_bytes_blake3 or CallableCalleeWitness artifact_blake3"));
        }
        if contract_id == [0u8; 32] || sw_import_id == [0u8; 32] || abi_id == [0u8; 32] {
            return Err(LinkedAdmissionError::new(E_LINKED_CONTRACT_MISMATCH, "callee contract_id, sw_import_id, and abi_id must all be non-zero"));
        }
        if ssa_blake3 != witness.identities().source_ssa_blake3 {
            return Err(LinkedAdmissionError::new(E_LINKED_CONTRACT_MISMATCH, "callee ssa_blake3 disagrees with CallableCalleeWitness source_ssa_blake3"));
        }
        exec_fn.validate()?;
        let static_peak_stack_bytes = peak_stack_fn.validate(kind, extract_witness_stack_bytes(witness)?)?;

        let inclusive_bound = witness.proven_bound().clone();
        if inclusive_bound.unit() != ResourceUnit::InclusiveNativeInstructions || inclusive_bound.accounting_rule() != AccountingRule::InclusiveNativeInsnCount {
            return Err(LinkedAdmissionError::new(E_LINKED_BOUND_WRONG_UNIT, format!("callee proven_bound must use inclusive_native_instructions, got `{}`", inclusive_bound.unit().as_str())));
        }
        let min_isa = kind.default_required_isa_mask();
        if (required_isa_mask & min_isa) != min_isa {
            return Err(LinkedAdmissionError::new(E_LINKED_ISA_INELIGIBLE, format!("callee `{}` required_isa_mask 0x{required_isa_mask:x} omits mandatory ISA bits 0x{min_isa:x}", kind.canonical_name())));
        }
        let callee_proven_leakage = witness.properties().leakage.clone();
        if let Some(ref lc) = leakage_contract {
            if lc.arg_labels.len() != arity {
                return Err(LinkedAdmissionError::new(E_LINKED_LEAKAGE_POLICY_WEAKENED, format!("callee leakage contract arg_labels length ({}) != arity ({arity})", lc.arg_labels.len())));
            }
            if lc.arg_labels.contains(&SecrecyLabel::Secret) && callee_proven_leakage.is_none() {
                return Err(LinkedAdmissionError::new(E_LINKED_LEAKAGE_POLICY_WEAKENED, "callee leakage contract declares Secret args without witness LeakagePolicyEvidence"));
            }
        }
        if let Some(ref nested) = nested_layout {
            if !matches!(kind, BuiltinCalleeKind::StoreWorldCallee) {
                return Err(LinkedAdmissionError::new(E_LINKED_TRANSITIVE_INCOMPATIBLE, format!("non-StoreWorld built-in leaf `{}` cannot declare nested_layout call sites", kind.canonical_name())));
            }
            if nested.caller_code_len == 0 || nested.caller_code_len > placed_bytes.len() {
                return Err(LinkedAdmissionError::new(E_LINKED_PLACEMENT_MISMATCH, "nested callee caller_code_len must lie in 1..=placed_bytes.len()"));
            }
            nested.local_non_call_insns.validate_no_placeholder().map_err(LinkedAdmissionError::from_bound_err)?;
            for cs in &nested.call_sites { cs.invocation_count.validate_no_placeholder().map_err(LinkedAdmissionError::from_bound_err)?; }
            if let Some(ref sub_ctx) = nested.leakage_context {
                let (has_ev, ev_rank) = callee_proven_leakage.as_ref().map_or((false, 0), |ev| (true, leakage_policy_rank(ev.policy)));
                let (has_lc, lc_obs, lc_rank, lc_dec) = leakage_contract.as_ref()
                    .map_or((false, 0, 0, false), |lc| (true, lc.observer_model.canonical_tag(), leakage_policy_rank(lc.policy_kind), lc.permitted_declassification));
                check_witness_leakage_coherence(
                    sub_ctx.observer_model.canonical_tag(), leakage_policy_rank(sub_ctx.required_policy), sub_ctx.allow_callee_declassification,
                    has_ev, ev_rank, has_lc, lc_obs, lc_rank, lc_dec,
                ).map_err(|e| map_leakage_core_err(e, "nested callee leakage_context is incoherent with callee witness evidence or contract"))?;
            }
        }

        let mut out = Self {
            kind, arity, lean_contract_ident, lean_linked_callee_ident, entry_precondition,
            target_offset, placed_bytes, placed_bytes_blake3, contract_id, sw_import_id, ssa_blake3,
            memory_effect, abi_id, exec_fn, peak_stack_fn, static_peak_stack_bytes, inclusive_bound,
            execution_model, checker_digest, required_isa_mask, leakage_contract, callee_proven_leakage,
            callee_witness_blake3: witness.callee_witness_blake3(), nested_layout, binding_blake3: [0u8; 32],
        };
        out.binding_blake3 = out.compute_binding_blake3();
        Ok(out)
    }

    fn compute_binding_blake3(&self) -> [u8; 32] {
        let Self {
            kind, arity, lean_contract_ident, lean_linked_callee_ident, entry_precondition,
            target_offset, placed_bytes: _, placed_bytes_blake3, contract_id, sw_import_id,
            ssa_blake3, memory_effect, abi_id, exec_fn, peak_stack_fn, static_peak_stack_bytes,
            inclusive_bound, execution_model, checker_digest, required_isa_mask, leakage_contract,
            callee_proven_leakage, callee_witness_blake3, nested_layout, binding_blake3: _,
        } = self;
        let mut h = hash_domain(LINKED_CALLEE_BINDING_DIGEST_DOMAIN);
        h.update(&[kind.canonical_tag(), memory_effect.canonical_tag()]);
        h.update(&(*arity as u64).to_le_bytes());
        hash_len_str(&mut h, lean_contract_ident);
        hash_len_str(&mut h, lean_linked_callee_ident);
        entry_precondition.hash_into(&mut h);
        h.update(&target_offset.to_le_bytes());
        for d in [placed_bytes_blake3, contract_id, sw_import_id, ssa_blake3, abi_id] { h.update(d); }
        exec_fn.hash_into(&mut h);
        peak_stack_fn.hash_into(&mut h);
        h.update(&static_peak_stack_bytes.to_le_bytes());
        h.update(&inclusive_bound.digest_blake3());
        h.update(&execution_model.digest_blake3());
        h.update(checker_digest);
        h.update(&required_isa_mask.to_le_bytes());
        match leakage_contract { None => { h.update(&[0u8]); } Some(lc) => { h.update(&[1u8]); lc.hash_into(&mut h); } }
        match callee_proven_leakage {
            None => { h.update(&[0u8]); }
            Some(LeakagePolicyEvidence { policy, theorem_ref }) => { h.update(&[1u8]); hash_len_str(&mut h, policy.as_str()); theorem_ref.hash_into(&mut h); }
        }
        h.update(callee_witness_blake3);
        match nested_layout {
            None => { h.update(&[0u8]); }
            Some(NestedCalleeLayout { caller_code_len, local_frame_bytes, local_non_call_insns, call_sites, leakage_context }) => {
                h.update(&[1u8]);
                h.update(&(*caller_code_len as u64).to_le_bytes());
                h.update(&local_frame_bytes.to_le_bytes());
                hash_len_str(&mut h, &local_non_call_insns.to_canonical_json());
                match leakage_context {
                    None => { h.update(&[0u8]); }
                    Some(CallerLeakageContext { observer_model, required_policy, allow_callee_declassification }) => {
                        h.update(&[1u8, observer_model.canonical_tag(), u8::from(*allow_callee_declassification)]);
                        hash_len_str(&mut h, required_policy.as_str());
                    }
                }
                h.update(&(call_sites.len() as u64).to_le_bytes());
                for DeclaredCallSite { call_insn_offset, callee_import_id, expected_contract_id, expected_abi_id, expected_target_offset, caller_arg_labels, invocation_count } in call_sites {
                    h.update(&call_insn_offset.to_le_bytes());
                    h.update(callee_import_id); h.update(expected_contract_id); h.update(expected_abi_id);
                    h.update(&expected_target_offset.to_le_bytes());
                    match caller_arg_labels {
                        None => { h.update(&[0u8]); }
                        Some(labels) => {
                            h.update(&[1u8]); h.update(&(labels.len() as u64).to_le_bytes());
                            for l in labels { h.update(&[l.canonical_tag()]); }
                        }
                    }
                    hash_len_str(&mut h, &invocation_count.to_canonical_json());
                }
            }
        }
        *h.finalize().as_bytes()
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CallerLinkedSpec {
    pub caller_name: String, pub caller_ssa_blake3: [u8; 32], pub caller_contract_id: [u8; 32],
    pub caller_abi_id: [u8; 32], pub caller_spec_id: Option<[u8; 32]>, pub execution_model: ExecutionModel,
    pub checker_digest: [u8; 32], pub caller_frame_bytes: u64, pub max_stack_bytes: u64,
    pub caller_non_call_insns: BoundExpr, pub input_domain: InputDomain, pub bound_theorem_ref: String,
    pub caller_isa_mask: u32, pub target_isa_mask: u32, pub caller_code_len: usize,
    pub linked_image_bytes: Vec<u8>, pub call_sites: Vec<DeclaredCallSite>,
    pub leakage_context: Option<CallerLeakageContext>, pub statement_authority: ConsumerAuthorityToken,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedCallEdge {
    pub depth: usize, pub call_insn_offset: u64, pub resolved_global_target: u64,
    pub callee_import_id: [u8; 32], pub callee_contract_id: [u8; 32],
    pub callee_binding_blake3: [u8; 32], pub callee_kind: BuiltinCalleeKind,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ValidatedLinkedGraph {
    caller_name: String, caller_ssa_blake3: [u8; 32], caller_contract_id: [u8; 32],
    caller_abi_id: [u8; 32], caller_spec_id: Option<[u8; 32]>, execution_model: ExecutionModel,
    checker_digest: [u8; 32], caller_code_len: usize, caller_code_blake3: [u8; 32],
    linked_image_len: usize, linked_image_blake3: [u8; 32], direct_callees: Vec<ResolvedLinkedCallee>,
    transitive_topo_order: Vec<[u8; 32]>, verified_edges: Vec<VerifiedCallEdge>,
    effective_isa_mask: u32, target_isa_mask: u32, composed_inclusive_bound: ProvenBound,
    composed_stack_bytes: u64, composed_stack_bound: ProvenBound, max_stack_bytes: u64,
    leakage_checked: bool, graph_blake3: [u8; 32],
}

impl_getters!(ValidatedLinkedGraph {
    ref caller_name: str, copy caller_ssa_blake3: [u8; 32], copy caller_contract_id: [u8; 32],
    copy caller_abi_id: [u8; 32], copy caller_spec_id: Option<[u8; 32]>, ref execution_model: ExecutionModel,
    copy checker_digest: [u8; 32], copy caller_code_len: usize, copy caller_code_blake3: [u8; 32],
    copy linked_image_len: usize, copy linked_image_blake3: [u8; 32],
    ref direct_callees: [ResolvedLinkedCallee], ref transitive_topo_order: [[u8; 32]],
    ref verified_edges: [VerifiedCallEdge], copy effective_isa_mask: u32, copy target_isa_mask: u32,
    ref composed_inclusive_bound: ProvenBound, copy composed_stack_bytes: u64,
    ref composed_stack_bound: ProvenBound, copy max_stack_bytes: u64,
    copy leakage_checked: bool, copy graph_blake3: [u8; 32],
});

impl ValidatedLinkedGraph {
    fn compute_graph_blake3(&self) -> [u8; 32] {
        let Self {
            caller_name, caller_ssa_blake3, caller_contract_id, caller_abi_id, caller_spec_id,
            execution_model, checker_digest, caller_code_len, caller_code_blake3, linked_image_len,
            linked_image_blake3, direct_callees, transitive_topo_order, verified_edges,
            effective_isa_mask, target_isa_mask, composed_inclusive_bound, composed_stack_bytes,
            composed_stack_bound, max_stack_bytes, leakage_checked, graph_blake3: _,
        } = self;
        let mut h = hash_domain(LINKED_ADMISSION_DIGEST_DOMAIN);
        hash_len_str(&mut h, caller_name);
        h.update(caller_ssa_blake3); h.update(caller_contract_id); h.update(caller_abi_id);
        hash_opt_32(&mut h, caller_spec_id.as_ref());
        h.update(&execution_model.digest_blake3());
        h.update(checker_digest);
        h.update(&(*caller_code_len as u64).to_le_bytes()); h.update(caller_code_blake3);
        h.update(&(*linked_image_len as u64).to_le_bytes()); h.update(linked_image_blake3);
        h.update(&(direct_callees.len() as u64).to_le_bytes());
        for lc in direct_callees { h.update(&lc.binding_blake3); }
        h.update(&(transitive_topo_order.len() as u64).to_le_bytes());
        for id in transitive_topo_order { h.update(id); }
        h.update(&(verified_edges.len() as u64).to_le_bytes());
        for VerifiedCallEdge { depth, call_insn_offset, resolved_global_target, callee_import_id, callee_contract_id, callee_binding_blake3, callee_kind } in verified_edges {
            h.update(&(*depth as u64).to_le_bytes());
            h.update(&call_insn_offset.to_le_bytes());
            h.update(&resolved_global_target.to_le_bytes());
            h.update(callee_import_id); h.update(callee_contract_id); h.update(callee_binding_blake3);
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

fn scale_call_bound(inv_count: &BoundExpr, callee_expr: &BoundExpr) -> BoundExpr {
    let call_plus = BoundExpr::Add(Box::new(BoundExpr::Const(1)), Box::new(callee_expr.clone()));
    match inv_count { BoundExpr::Const(1) => call_plus, other => BoundExpr::Mul(Box::new(other.clone()), Box::new(call_plus)) }
}

fn sum_bound_terms(mut terms: Vec<BoundExpr>) -> BoundExpr {
    if terms.len() == 1 { terms.remove(0) } else { BoundExpr::Sum(terms) }
}

pub struct ConsumerLinkedGraph;

impl ConsumerLinkedGraph {
    pub fn derive_and_bind(
        caller: &CallerLinkedSpec, callee_catalog: &BTreeMap<[u8; 32], ResolvedLinkedCallee>,
    ) -> Result<ValidatedLinkedGraph, LinkedAdmissionError> {
        let CallerLinkedSpec {
            caller_name, caller_ssa_blake3, caller_contract_id, caller_abi_id, caller_spec_id,
            execution_model, checker_digest, caller_frame_bytes, max_stack_bytes,
            caller_non_call_insns, input_domain, bound_theorem_ref, caller_isa_mask,
            target_isa_mask, caller_code_len, linked_image_bytes, call_sites, leakage_context, statement_authority,
        } = caller;

        if !is_ascii_graphic_ident(caller_name) || !is_ascii_graphic_ident(bound_theorem_ref) {
            return Err(LinkedAdmissionError::new(E_LINKED_INVALID_IDENTIFIER, "caller_name and bound_theorem_ref must be valid non-empty ASCII identifiers"));
        }
        if execution_model.is_model_only() {
            return Err(LinkedAdmissionError::new(E_ADMISSION_MODEL_ONLY_NOT_ADMITTED, "model-only execution model cannot undergo linked admission"));
        }
        if *checker_digest == [0u8; 32] {
            return Err(LinkedAdmissionError::new(E_LINKED_CHECKER_MISMATCH, "caller checker_digest must be non-zero"));
        }
        if !statement_authority.is_consumer_owned() || statement_authority.statement_blake3() == [0u8; 32] {
            return Err(LinkedAdmissionError::new(E_LINKED_CONTRACT_MISMATCH, "linked admission requires a consumer-minted ConsumerAuthorityToken"));
        }
        if *caller_code_len == 0 || *caller_code_len > linked_image_bytes.len() {
            return Err(LinkedAdmissionError::new(E_LINKED_PLACEMENT_MISMATCH, "caller_code_len must lie in 1..=linked_image_bytes.len()"));
        }
        input_domain.validate().map_err(LinkedAdmissionError::from_bound_err)?;
        caller_non_call_insns.validate_no_placeholder().map_err(LinkedAdmissionError::from_bound_err)?;
        caller_non_call_insns.validate_vars_declared(input_domain).map_err(LinkedAdmissionError::from_bound_err)?;

        let mut ctx = DfsVerifyCtx {
            root_ssa_blake3: *caller_ssa_blake3, root_model: execution_model, root_checker_digest: *checker_digest,
            root_domain: input_domain, linked_image_bytes, callee_catalog,
            visiting: BTreeSet::from([*caller_ssa_blake3]), visited: BTreeSet::new(),
            topo_order: Vec::new(), verified_edges: Vec::new(),
            effective_isa_mask: *caller_isa_mask, leakage_checked: leakage_context.is_some(),
        };
        let (mut direct_callees, mut seen_direct_ids, mut seen_offs, mut max_child_stack) = (Vec::new(), BTreeSet::new(), BTreeSet::new(), 0u64);
        let mut bound_terms = Vec::with_capacity(call_sites.len().saturating_add(1));
        bound_terms.push(caller_non_call_insns.clone());

        for site in call_sites {
            if !seen_offs.insert(site.call_insn_offset) {
                return Err(LinkedAdmissionError::new(E_LINKED_PLACEMENT_MISMATCH, format!("duplicate call_insn_offset {} in caller", site.call_insn_offset)));
            }
            let callee = verify_edge_recursive(&mut ctx, 1, 0, *caller_code_len, linked_image_bytes.len(), site, leakage_context.as_ref())?;
            if seen_direct_ids.insert(callee.sw_import_id()) { direct_callees.push(callee.clone()); }
            check_domain_covers(input_domain, callee.inclusive_bound().input_domain())?;
            site.invocation_count.validate_no_placeholder().map_err(LinkedAdmissionError::from_bound_err)?;
            site.invocation_count.validate_vars_declared(input_domain).map_err(LinkedAdmissionError::from_bound_err)?;
            bound_terms.push(scale_call_bound(&site.invocation_count, callee.inclusive_bound().expr()));
            let edge_stack = check_inclusive_step_sum(8, callee.static_peak_stack_bytes())
                .map_err(|e| map_window_core_err(e, 1, "u64 overflow computing 8 + callee_peak_stack", E_LINKED_STACK_BUDGET_EXCEEDED))?;
            max_child_stack = max_child_stack.max(edge_stack);
        }

        verify_direct_callee_non_overlap(&direct_callees)?;
        if (*target_isa_mask & ctx.effective_isa_mask) != ctx.effective_isa_mask {
            return Err(LinkedAdmissionError::new(E_LINKED_ISA_INELIGIBLE, format!("target ISA mask 0x{target_isa_mask:x} does not satisfy transitive required ISA mask 0x{:x}", ctx.effective_isa_mask)));
        }
        let composed_inclusive_bound = ProvenBound::new(
            ResourceUnit::InclusiveNativeInstructions, input_domain.clone(), sum_bound_terms(bound_terms),
            execution_model.clone(), AccountingRule::InclusiveNativeInsnCount, bound_theorem_ref.clone(),
        ).map_err(LinkedAdmissionError::from_bound_err)?;
        check_bound_no_u64_overflow(&composed_inclusive_bound)?;

        let composed_stack_bytes = check_composed_stack_budget(*caller_frame_bytes, max_child_stack, *max_stack_bytes)
            .map_err(|e| map_window_core_err(e, 1, "composed transitive stack check failed", E_LINKED_STACK_BUDGET_EXCEEDED))?;
        let composed_stack_bound = ProvenBound::new(
            ResourceUnit::StackBytes, InputDomain::new("static_linked_stack", BTreeMap::new()).map_err(LinkedAdmissionError::from_bound_err)?,
            BoundExpr::Const(composed_stack_bytes), execution_model.clone(), AccountingRule::StaticPeakStackBytes, format!("{bound_theorem_ref}_stack"),
        ).map_err(LinkedAdmissionError::from_bound_err)?;

        let mut graph = ValidatedLinkedGraph {
            caller_name: caller_name.clone(), caller_ssa_blake3: *caller_ssa_blake3, caller_contract_id: *caller_contract_id,
            caller_abi_id: *caller_abi_id, caller_spec_id: *caller_spec_id, execution_model: execution_model.clone(),
            checker_digest: *checker_digest, caller_code_len: *caller_code_len,
            caller_code_blake3: *blake3::hash(&linked_image_bytes[..*caller_code_len]).as_bytes(),
            linked_image_len: linked_image_bytes.len(), linked_image_blake3: *blake3::hash(linked_image_bytes).as_bytes(),
            direct_callees, transitive_topo_order: ctx.topo_order, verified_edges: ctx.verified_edges,
            effective_isa_mask: ctx.effective_isa_mask, target_isa_mask: *target_isa_mask,
            composed_inclusive_bound, composed_stack_bytes, composed_stack_bound,
            max_stack_bytes: *max_stack_bytes, leakage_checked: ctx.leakage_checked, graph_blake3: [0u8; 32],
        };
        graph.graph_blake3 = graph.compute_graph_blake3();
        Ok(graph)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConsumerLinkedAdmissionBundle {
    capability: AdmissionCapability,
    linked_graph: ValidatedLinkedGraph,
    bundle_blake3: [u8; 32],
}

impl_getters!(ConsumerLinkedAdmissionBundle { ref capability: AdmissionCapability, ref linked_graph: ValidatedLinkedGraph, copy bundle_blake3: [u8; 32] });

impl ConsumerLinkedAdmissionBundle {
    pub fn bind(capability: &AdmissionCapability, linked_graph: ValidatedLinkedGraph) -> Result<Self, LinkedAdmissionError> {
        let ids = capability.identities();
        if ids.source_ssa_blake3 != linked_graph.caller_ssa_blake3 {
            return Err(LinkedAdmissionError::new(E_LINKED_CONTRACT_MISMATCH, "AdmissionCapability source_ssa_blake3 disagrees with ValidatedLinkedGraph caller_ssa_blake3"));
        }
        if let Some(expected_spec) = linked_graph.caller_spec_id {
            if ids.spec_id != Some(expected_spec) {
                return Err(LinkedAdmissionError::new(E_LINKED_CONTRACT_MISMATCH, "AdmissionCapability spec_id disagrees with ValidatedLinkedGraph caller_spec_id"));
            }
        }
        if ids.artifact_blake3 != linked_graph.linked_image_blake3 {
            return Err(LinkedAdmissionError::new(E_LINKED_CALLEE_SUBSTITUTION, "AdmissionCapability artifact_blake3 disagrees with ValidatedLinkedGraph linked_image_blake3"));
        }
        if ids.checker_digest != linked_graph.checker_digest {
            return Err(LinkedAdmissionError::new(E_LINKED_CHECKER_MISMATCH, "AdmissionCapability checker_digest disagrees with ValidatedLinkedGraph checker_digest"));
        }
        if capability.execution_model().effective_admitted_model() != linked_graph.execution_model.effective_admitted_model() {
            return Err(LinkedAdmissionError::new(E_LINKED_MODEL_MISMATCH, "AdmissionCapability execution_model disagrees with ValidatedLinkedGraph execution_model"));
        }
        if capability.proven_bound().unit() != ResourceUnit::InclusiveNativeInstructions
            || capability.proven_bound().digest_blake3() != linked_graph.composed_inclusive_bound.digest_blake3()
        {
            return Err(LinkedAdmissionError::new(E_LINKED_BOUND_WRONG_UNIT, "AdmissionCapability proven_bound disagrees with ValidatedLinkedGraph composed inclusive bound"));
        }
        if matches!(capability.profile(), ReleaseProfile::SecretHandlingExecution) && !linked_graph.leakage_checked {
            return Err(LinkedAdmissionError::new(E_LINKED_LEAKAGE_POLICY_WEAKENED, "SecretHandlingExecution linked admission requires call-site leakage checking"));
        }
        let mut h = hash_domain(LINKED_ADMISSION_BUNDLE_DIGEST_DOMAIN);
        h.update(&capability.capability_blake3());
        h.update(&linked_graph.graph_blake3);
        Ok(Self { capability: capability.clone(), linked_graph, bundle_blake3: *h.finalize().as_bytes() })
    }

    pub fn to_slot_binding(&self) -> Result<AdmissionSlotBinding, LinkedAdmissionError> {
        AdmissionSlotBinding::from_capability(&self.capability)
            .map_err(|e| LinkedAdmissionError::new(e.code, format!("linked slot binding failed: {}", e.message)))
    }

    pub fn to_callable_callee_witness(&self) -> Result<CallableCalleeWitness, LinkedAdmissionError> {
        CallableCalleeWitness::from_capability(&self.capability)
            .map_err(|e| LinkedAdmissionError::new(e.code, format!("linked callable callee witness failed: {}", e.message)))
    }
}

pub fn decode_call_rel32_at(code_bytes: &[u8], call_insn_offset: u64) -> Result<u64, LinkedAdmissionError> {
    let off = usize::try_from(call_insn_offset).map_err(|_| LinkedAdmissionError::new(E_LINKED_PLACEMENT_MISMATCH, "call_insn_offset exceeds usize"))?;
    let end = off.checked_add(5).ok_or_else(|| LinkedAdmissionError::new(E_LINKED_PLACEMENT_MISMATCH, "call_insn_offset + 5 overflows"))?;
    let slice = code_bytes.get(off..end).ok_or_else(|| LinkedAdmissionError::new(E_LINKED_PLACEMENT_MISMATCH, format!("call rel32 at offset {call_insn_offset} exceeds code slice len {}", code_bytes.len())))?;
    if slice[0] != 0xe8 {
        return Err(LinkedAdmissionError::new(E_LINKED_PLACEMENT_MISMATCH, format!("expected x86-64 call rel32 opcode 0xE8 at offset {call_insn_offset}, got 0x{:02x}", slice[0])));
    }
    let disp = i32::from_le_bytes([slice[1], slice[2], slice[3], slice[4]]);
    let next_pc = call_insn_offset.checked_add(5).ok_or_else(|| LinkedAdmissionError::new(E_LINKED_PLACEMENT_MISMATCH, "call next_pc overflows u64"))?;
    let target = if disp >= 0 { next_pc.checked_add(disp as u64) } else { next_pc.checked_sub(disp.unsigned_abs() as u64) };
    target.ok_or_else(|| LinkedAdmissionError::new(E_LINKED_PLACEMENT_MISMATCH, format!("call rel32 target from {next_pc} + ({disp}) underflows/overflows")))
}

pub fn encode_call_rel32(call_insn_offset: u64, target_offset: u64) -> Result<[u8; 5], LinkedAdmissionError> {
    let next_pc = call_insn_offset.checked_add(5).ok_or_else(|| LinkedAdmissionError::new(E_LINKED_PLACEMENT_MISMATCH, "call next_pc overflows u64"))?;
    let disp_i128 = i128::from(target_offset) - i128::from(next_pc);
    let disp = i32::try_from(disp_i128).map_err(|_| LinkedAdmissionError::new(E_LINKED_PLACEMENT_MISMATCH, format!("call rel32 displacement {disp_i128} exceeds i32 range")))?;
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
    ctx: &mut DfsVerifyCtx<'a>, depth: usize, enclosing_base: u64, enclosing_code_len: usize,
    enclosing_window_len: usize, site: &DeclaredCallSite, enclosing_leakage_ctx: Option<&CallerLeakageContext>,
) -> Result<&'a ResolvedLinkedCallee, LinkedAdmissionError> {
    if depth > MAX_LINKED_GRAPH_DEPTH {
        return Err(LinkedAdmissionError::new(E_LINKED_DEPENDENCY_CYCLE, format!("linked call graph depth exceeded maximum {MAX_LINKED_GRAPH_DEPTH}")));
    }
    let DeclaredCallSite { call_insn_offset, callee_import_id, expected_contract_id, expected_abi_id, expected_target_offset, caller_arg_labels, invocation_count: _ } = site;
    if ctx.visiting.contains(callee_import_id) {
        return Err(LinkedAdmissionError::new(E_LINKED_DEPENDENCY_CYCLE, "detected dependency cycle in linked callee graph"));
    }
    let callee = ctx.callee_catalog.get(callee_import_id)
        .ok_or_else(|| LinkedAdmissionError::new(E_LINKED_MISSING_CALLEE, "call site references callee sw_import_id absent from resolved callee catalog"))?;
    if callee.ssa_blake3 == ctx.root_ssa_blake3 || ctx.visiting.contains(&callee.ssa_blake3) {
        return Err(LinkedAdmissionError::new(E_LINKED_DEPENDENCY_CYCLE, "detected cyclic dependency on caller/ancestor ssa_blake3"));
    }
    if callee.sw_import_id != *callee_import_id || callee.contract_id != *expected_contract_id || callee.abi_id != *expected_abi_id {
        return Err(LinkedAdmissionError::new(E_LINKED_CONTRACT_MISMATCH, format!("callee `{}` contract_id/sw_import_id/abi_id disagrees with call-site expectation", callee.kind.canonical_name())));
    }
    if callee.execution_model.is_model_only() {
        return Err(LinkedAdmissionError::new(E_ADMISSION_MODEL_ONLY_NOT_ADMITTED, "callee carries model-only execution model"));
    }
    if callee.execution_model.effective_admitted_model() != ctx.root_model.effective_admitted_model() {
        let code = if depth == 1 { E_LINKED_MODEL_MISMATCH } else { E_LINKED_TRANSITIVE_INCOMPATIBLE };
        return Err(LinkedAdmissionError::new(code, format!("callee execution model `{}` disagrees with caller `{}` at depth {depth}", callee.execution_model.label(), ctx.root_model.label())));
    }
    if callee.checker_digest != ctx.root_checker_digest {
        let code = if depth == 1 { E_LINKED_CHECKER_MISMATCH } else { E_LINKED_TRANSITIVE_INCOMPATIBLE };
        return Err(LinkedAdmissionError::new(code, format!("callee checker_digest disagrees with caller pin at depth {depth}")));
    }

    let pm = |msg: &str| LinkedAdmissionError::new(E_LINKED_PLACEMENT_MISMATCH, msg);
    if enclosing_code_len == 0 || enclosing_code_len > enclosing_window_len {
        let code = if depth > 1 { E_LINKED_NESTED_PLACEMENT_OUT_OF_WINDOW } else { E_LINKED_PLACEMENT_MISMATCH };
        return Err(LinkedAdmissionError::new(code, format!("enclosing_code_len ({enclosing_code_len}) must lie in 1..={enclosing_window_len} at depth {depth}")));
    }
    let base_u = usize::try_from(enclosing_base).map_err(|_| pm("enclosing_base exceeds usize"))?;
    let win_end = base_u.checked_add(enclosing_window_len).ok_or_else(|| pm("enclosing window end overflow"))?;
    let code_end = base_u.checked_add(enclosing_code_len).ok_or_else(|| pm("enclosing code end overflow"))?;
    let enclosing_code = ctx.linked_image_bytes.get(base_u..code_end).ok_or_else(|| pm("enclosing code prefix falls outside linked_image_bytes"))?;
    let decoded_local = decode_call_rel32_at(enclosing_code, *call_insn_offset)?;
    if decoded_local != *expected_target_offset {
        return Err(LinkedAdmissionError::new(E_LINKED_PLACEMENT_MISMATCH, format!("call rel32 at offset {call_insn_offset} decodes to target {decoded_local}, expected {expected_target_offset}")));
    }
    if depth == 1 && decoded_local != callee.target_offset {
        return Err(LinkedAdmissionError::new(E_LINKED_PLACEMENT_MISMATCH, format!("call rel32 target {decoded_local} disagrees with callee bound target_offset {}", callee.target_offset)));
    }
    let enc_code_u64 = u64::try_from(enclosing_code_len).map_err(|_| pm("enclosing_code_len overflows u64"))?;
    if decoded_local < enc_code_u64 {
        return Err(LinkedAdmissionError::new(E_LINKED_PLACEMENT_MISMATCH, format!("call rel32 target {decoded_local} falls inside enclosing caller code prefix 0..{enc_code_u64}")));
    }
    let global_target = enclosing_base.checked_add(decoded_local).ok_or_else(|| pm("global target offset overflows u64"))?;
    let code_end_u64 = u64::try_from(code_end).map_err(|_| pm("enclosing code_end exceeds u64"))?;
    let global_end_u64 = validate_callee_placement_window(
        code_end_u64, u64::try_from(ctx.linked_image_bytes.len()).map_err(|_| pm("linked_image_bytes len exceeds u64"))?,
        global_target, u64::try_from(callee.placed_bytes.len()).map_err(|_| pm("callee placed_bytes len exceeds u64"))?,
        code_end_u64, u64::try_from(win_end).map_err(|_| pm("enclosing window end exceeds u64"))?,
    ).map_err(|e| map_window_core_err(e, depth, "callee placement window check failed", E_LINKED_STACK_BUDGET_EXCEEDED))?;
    let (g_start, g_end) = (
        usize::try_from(global_target).map_err(|_| pm("global target exceeds usize"))?,
        usize::try_from(global_end_u64).map_err(|_| pm("callee placed end exceeds usize"))?,
    );
    let image_slice = ctx.linked_image_bytes.get(g_start..g_end).ok_or_else(|| {
        LinkedAdmissionError::new(E_LINKED_PLACEMENT_MISMATCH, format!("callee placed range [{g_start}..{g_end}) exceeds linked_image_bytes len {}", ctx.linked_image_bytes.len()))
    })?;
    if image_slice != callee.placed_bytes.as_slice() || *blake3::hash(image_slice).as_bytes() != callee.placed_bytes_blake3 {
        return Err(LinkedAdmissionError::new(E_LINKED_CALLEE_SUBSTITUTION, format!("linked image bytes at [{g_start}..{g_end}) disagree with certified `{}` placed bytes", callee.kind.canonical_name())));
    }

    if let Some(lctx) = enclosing_leakage_ctx {
        let arg_labels = caller_arg_labels.as_ref().ok_or_else(|| LinkedAdmissionError::new(E_LINKED_LEAKAGE_MISSING_CALLER_ARG_LABELS, format!("secret-handling call site to `{}` at depth {depth} omits required caller_arg_labels", callee.kind.canonical_name())))?;
        let contract = callee.leakage_contract.as_ref().ok_or_else(|| LinkedAdmissionError::new(E_LINKED_LEAKAGE_MISSING_CALLEE_CONTRACT, format!("secret-handling call site invokes `{}` at depth {depth} lacking a declared CalleeLeakageContract", callee.kind.canonical_name())))?;
        let proven = callee.callee_proven_leakage.as_ref().ok_or_else(|| LinkedAdmissionError::new(E_LINKED_LEAKAGE_UNPROVEN, format!("secret-handling call site invokes `{}` at depth {depth} lacking proven LeakagePolicyEvidence", callee.kind.canonical_name())))?;
        check_call_site_leakage_compatibility(lctx, arg_labels, contract, Some(proven))?;
        ctx.leakage_checked = true;
    } else if let Some(arg_labels) = caller_arg_labels {
        if arg_labels.contains(&SecrecyLabel::Secret) {
            return Err(if callee.leakage_contract.is_none() {
                LinkedAdmissionError::new(E_LINKED_LEAKAGE_SECRET_TO_PUBLIC, "call site passes Secret argument to callee lacking a leakage contract (defaults to Public)")
            } else {
                LinkedAdmissionError::new(E_LINKED_LEAKAGE_POLICY_WEAKENED, "call site passes Secret argument without CallerLeakageContext")
            });
        }
    }

    ctx.effective_isa_mask |= callee.required_isa_mask;
    ctx.verified_edges.push(VerifiedCallEdge {
        depth, call_insn_offset: *call_insn_offset, resolved_global_target: global_target,
        callee_import_id: callee.sw_import_id, callee_contract_id: callee.contract_id,
        callee_binding_blake3: callee.binding_blake3, callee_kind: callee.kind,
    });

    ctx.visiting.insert(callee.sw_import_id);
    if let Some(ref nested) = callee.nested_layout {
        let res = verify_nested_callee(ctx, depth, global_target, callee, nested, enclosing_leakage_ctx);
        ctx.visiting.remove(&callee.sw_import_id);
        res?;
    } else {
        ctx.visiting.remove(&callee.sw_import_id);
    }
    if ctx.visited.insert(callee.sw_import_id) { ctx.topo_order.push(callee.sw_import_id); }
    Ok(callee)
}

fn verify_nested_callee<'a>(
    ctx: &mut DfsVerifyCtx<'a>, depth: usize, global_target: u64, callee: &'a ResolvedLinkedCallee,
    nested: &NestedCalleeLayout, enclosing_leakage_ctx: Option<&CallerLeakageContext>,
) -> Result<(), LinkedAdmissionError> {
    let (mut max_edge_stack, mut seen_offs, mut seen_callees, mut distinct) = (0u64, BTreeSet::new(), BTreeMap::new(), Vec::new());
    let mut terms = Vec::with_capacity(nested.call_sites.len().saturating_add(1));
    terms.push(nested.local_non_call_insns.clone());
    for cs in &nested.call_sites {
        if !seen_offs.insert(cs.call_insn_offset) {
            return Err(LinkedAdmissionError::new(E_LINKED_PLACEMENT_MISMATCH, "duplicate call_insn_offset inside nested callee"));
        }
        let child_lctx = match (enclosing_leakage_ctx, nested.leakage_context.as_ref()) {
            (Some(enc), Some(sub)) => {
                check_nested_leakage_monotonicity(
                    enc.observer_model.canonical_tag(), leakage_policy_rank(enc.required_policy), enc.allow_callee_declassification,
                    sub.observer_model.canonical_tag(), leakage_policy_rank(sub.required_policy), sub.allow_callee_declassification,
                ).map_err(|e| map_leakage_core_err(e, "nested callee leakage_context violates monotonicity w.r.t. enclosing caller"))?;
                Some(sub)
            }
            (Some(enc), None) => Some(enc),
            (None, sub) => sub,
        };
        let child = verify_edge_recursive(ctx, depth + 1, global_target, nested.caller_code_len, callee.placed_bytes.len(), cs, child_lctx)?;
        if let Some(&prior) = seen_callees.get(&child.sw_import_id) {
            if prior != child.target_offset {
                return Err(LinkedAdmissionError::new(E_LINKED_PLACEMENT_MISMATCH, format!("nested sibling calls to sw_import_id={:?} disagree on target_offset ({prior} vs {})", child.sw_import_id, child.target_offset)));
            }
        } else {
            seen_callees.insert(child.sw_import_id, child.target_offset);
            distinct.push(child.clone());
        }
        check_domain_covers(ctx.root_domain, child.inclusive_bound().input_domain())?;
        let edge_stack = check_inclusive_step_sum(8, child.static_peak_stack_bytes)
            .map_err(|e| map_window_core_err(e, depth, "u64 overflow computing nested 8 + child_peak_stack", E_LINKED_TRANSITIVE_INCOMPATIBLE))?;
        max_edge_stack = max_edge_stack.max(edge_stack);
        terms.push(scale_call_bound(&cs.invocation_count, child.inclusive_bound.expr()));
    }
    verify_direct_callee_non_overlap(&distinct)?;
    check_composed_stack_budget(nested.local_frame_bytes, max_edge_stack, callee.static_peak_stack_bytes)
        .map_err(|e| map_window_core_err(e, depth, "nested callee declared peak stack violates transitive stack budget", E_LINKED_TRANSITIVE_INCOMPATIBLE))?;
    verify_nested_bound_dominates(ctx.root_domain, &callee.inclusive_bound, &sum_bound_terms(terms))
}

fn verify_direct_callee_non_overlap(direct_callees: &[ResolvedLinkedCallee]) -> Result<(), LinkedAdmissionError> {
    let (mut offsets, mut lens) = (Vec::with_capacity(direct_callees.len()), Vec::with_capacity(direct_callees.len()));
    for c in direct_callees {
        lens.push(u64::try_from(c.placed_bytes.len()).map_err(|_| LinkedAdmissionError::new(E_BOUND_OVERFLOW, "callee placed_bytes len overflows u64"))?);
        offsets.push(c.target_offset);
    }
    prove_nested_siblings_non_overlapping(&offsets, &lens).map_err(|e| match e {
        BoundDominanceError::SiblingRangeOverflow => LinkedAdmissionError::new(E_LINKED_PLACEMENT_MISMATCH, "callee range end overflows u64"),
        BoundDominanceError::SiblingRangesOverlap | BoundDominanceError::DimensionMismatch | BoundDominanceError::InvalidDomainBounds
        | BoundDominanceError::UnboundedDeficit | BoundDominanceError::UnboundedVariable | BoundDominanceError::ArithmeticOverflow
        | BoundDominanceError::NotDominated | BoundDominanceError::U64Overflow => {
            LinkedAdmissionError::new(E_LINKED_PLACEMENT_MISMATCH, "overlapping callee byte placements rejected by Verus bound_dominance_core")
        }
    })
}

fn check_domain_covers(caller_domain: &InputDomain, callee_domain: &InputDomain) -> Result<(), LinkedAdmissionError> {
    for (param, callee_r) in &callee_domain.params {
        let caller_r = caller_domain.params.get(param).ok_or_else(|| LinkedAdmissionError::new(E_LINKED_TRANSITIVE_INCOMPATIBLE, format!("callee bound parameter `{param}` is not declared in caller InputDomain `{}`", caller_domain.name)))?;
        if caller_r.min < callee_r.min {
            return Err(LinkedAdmissionError::new(E_LINKED_TRANSITIVE_INCOMPATIBLE, format!("caller InputDomain `{param}` min ({}) < callee min ({})", caller_r.min, callee_r.min)));
        }
        if let Some(cmax) = callee_r.max {
            if !matches!(caller_r.max, Some(m) if m <= cmax) {
                return Err(LinkedAdmissionError::new(E_LINKED_TRANSITIVE_INCOMPATIBLE, format!("caller InputDomain `{param}` exceeds callee max ({cmax})")));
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
#[derive(Clone, Copy)]
enum MonoBound { Min, Max }

fn eval_lower_bound_u128(expr: &BoundExpr, domain: &InputDomain, depth: usize) -> Result<u128, LinkedAdmissionError> {
    if depth > MAX_DOMINANCE_AST_DEPTH { return Err(LinkedAdmissionError::new(E_LINKED_TRANSITIVE_INCOMPATIBLE, "BoundExpr exceeds dominance AST depth cap")); }
    let ovf = || LinkedAdmissionError::new(E_BOUND_OVERFLOW, "BoundExpr lower bound overflowed u128");
    let min_of = |v: &str| domain.params.get(v).map(|r| u128::from(r.min)).ok_or_else(|| LinkedAdmissionError::new(E_LINKED_TRANSITIVE_INCOMPATIBLE, format!("BoundExpr references undeclared variable `{v}`")));
    match expr {
        BoundExpr::Const(c) => Ok(u128::from(*c)),
        BoundExpr::Var(v) => min_of(v),
        BoundExpr::Linear { coeff, var, offset } => u128::from(*coeff).checked_mul(min_of(var)?).and_then(|p| p.checked_add(u128::from(*offset))).ok_or_else(ovf),
        BoundExpr::Affine2 { coeff_a, var_a, coeff_b, var_b, offset } => {
            let ta = u128::from(*coeff_a).checked_mul(min_of(var_a)?).ok_or_else(ovf)?;
            let tb = u128::from(*coeff_b).checked_mul(min_of(var_b)?).ok_or_else(ovf)?;
            ta.checked_add(tb).and_then(|s| s.checked_add(u128::from(*offset))).ok_or_else(ovf)
        }
        BoundExpr::Add(a, b) => eval_lower_bound_u128(a, domain, depth + 1)?.checked_add(eval_lower_bound_u128(b, domain, depth + 1)?).ok_or_else(ovf),
        BoundExpr::Sum(xs) => xs.iter().try_fold(0u128, |acc, x| acc.checked_add(eval_lower_bound_u128(x, domain, depth + 1)?).ok_or_else(ovf)),
        BoundExpr::Mul(a, b) => eval_lower_bound_u128(a, domain, depth + 1)?.checked_mul(eval_lower_bound_u128(b, domain, depth + 1)?).ok_or_else(ovf),
        BoundExpr::Max(a, b) => Ok(eval_lower_bound_u128(a, domain, depth + 1)?.max(eval_lower_bound_u128(b, domain, depth + 1)?)),
    }
}

fn eval_upper_bound_u128(expr: &BoundExpr, domain: &InputDomain, depth: usize) -> Result<Option<u128>, LinkedAdmissionError> {
    if depth > MAX_DOMINANCE_AST_DEPTH { return Err(LinkedAdmissionError::new(E_LINKED_TRANSITIVE_INCOMPATIBLE, "BoundExpr exceeds dominance AST depth cap")); }
    let ovf = || LinkedAdmissionError::new(E_BOUND_OVERFLOW, "BoundExpr upper bound overflowed u128");
    let max_of = |v: &str| domain.params.get(v).map(|r| r.max.map(u128::from)).ok_or_else(|| LinkedAdmissionError::new(E_LINKED_TRANSITIVE_INCOMPATIBLE, format!("BoundExpr references undeclared variable `{v}`")));
    let scaled = |coeff: u64, var: &str| -> Result<Option<u128>, LinkedAdmissionError> {
        let hi = max_of(var)?;
        if coeff == 0 { return Ok(Some(0)); }
        hi.map(|h| u128::from(coeff).checked_mul(h).ok_or_else(ovf)).transpose()
    };
    match expr {
        BoundExpr::Const(c) => Ok(Some(u128::from(*c))),
        BoundExpr::Var(v) => max_of(v),
        BoundExpr::Linear { coeff, var, offset } => scaled(*coeff, var)?.map(|p| p.checked_add(u128::from(*offset)).ok_or_else(ovf)).transpose(),
        BoundExpr::Affine2 { coeff_a, var_a, coeff_b, var_b, offset } => {
            let (Some(ta), Some(tb)) = (scaled(*coeff_a, var_a)?, scaled(*coeff_b, var_b)?) else { return Ok(None) };
            ta.checked_add(tb).and_then(|s| s.checked_add(u128::from(*offset))).map(Some).ok_or_else(ovf)
        }
        BoundExpr::Add(a, b) => match (eval_upper_bound_u128(a, domain, depth + 1)?, eval_upper_bound_u128(b, domain, depth + 1)?) {
            (Some(x), Some(y)) => x.checked_add(y).map(Some).ok_or_else(ovf),
            _ => Ok(None),
        },
        BoundExpr::Sum(xs) => {
            let mut acc = Some(0u128);
            for x in xs {
                acc = match (acc, eval_upper_bound_u128(x, domain, depth + 1)?) {
                    (Some(a), Some(b)) => Some(a.checked_add(b).ok_or_else(ovf)?),
                    _ => None,
                };
            }
            Ok(acc)
        }
        BoundExpr::Mul(a, b) => match (eval_upper_bound_u128(a, domain, depth + 1)?, eval_upper_bound_u128(b, domain, depth + 1)?) {
            (Some(0), _) | (_, Some(0)) => Ok(Some(0)),
            (Some(x), Some(y)) => x.checked_mul(y).map(Some).ok_or_else(ovf),
            _ => Ok(None),
        },
        BoundExpr::Max(a, b) => match (eval_upper_bound_u128(a, domain, depth + 1)?, eval_upper_bound_u128(b, domain, depth + 1)?) {
            (Some(x), Some(y)) => Ok(Some(x.max(y))),
            _ => Ok(None),
        },
    }
}

fn poly_add_term(poly: &mut PolyU128, mono: Monomial, coeff: u128) -> Option<()> {
    if coeff == 0 { return Some(()); }
    if !poly.contains_key(&mono) && poly.len() >= MAX_POLY_TERMS { return None; }
    let e = poly.entry(mono).or_insert(0);
    *e = e.checked_add(coeff)?;
    Some(())
}

fn poly_add_var(poly: &mut PolyU128, var: &str, coeff: u128) -> Option<()> {
    if coeff == 0 { return Some(()); }
    let mut m = Monomial::new();
    m.insert(String::from(var), 1);
    poly_add_term(poly, m, coeff)
}

fn try_to_poly_u128(expr: &BoundExpr, depth: usize) -> Option<PolyU128> {
    if depth > MAX_DOMINANCE_AST_DEPTH { return None; }
    let mut out = PolyU128::new();
    match expr {
        BoundExpr::Const(c) => { poly_add_term(&mut out, Monomial::new(), u128::from(*c))?; Some(out) }
        BoundExpr::Var(v) => { poly_add_var(&mut out, v, 1)?; Some(out) }
        BoundExpr::Linear { coeff, var, offset } => {
            poly_add_term(&mut out, Monomial::new(), u128::from(*offset))?;
            poly_add_var(&mut out, var, u128::from(*coeff))?;
            Some(out)
        }
        BoundExpr::Affine2 { coeff_a, var_a, coeff_b, var_b, offset } => {
            poly_add_term(&mut out, Monomial::new(), u128::from(*offset))?;
            poly_add_var(&mut out, var_a, u128::from(*coeff_a))?;
            poly_add_var(&mut out, var_b, u128::from(*coeff_b))?;
            Some(out)
        }
        BoundExpr::Add(a, b) => {
            let mut pa = try_to_poly_u128(a, depth + 1)?;
            for (m, c) in try_to_poly_u128(b, depth + 1)? { poly_add_term(&mut pa, m, c)?; }
            Some(pa)
        }
        BoundExpr::Sum(xs) => {
            for x in xs { for (m, c) in try_to_poly_u128(x, depth + 1)? { poly_add_term(&mut out, m, c)?; } }
            Some(out)
        }
        BoundExpr::Mul(a, b) => {
            let (pa, pb) = (try_to_poly_u128(a, depth + 1)?, try_to_poly_u128(b, depth + 1)?);
            for (ma, ca) in &pa {
                for (mb, cb) in &pb {
                    let prod = ca.checked_mul(*cb)?;
                    let mut m = ma.clone();
                    for (var, &deg) in mb { let e = m.entry(var.clone()).or_insert(0); *e = e.checked_add(deg)?; }
                    poly_add_term(&mut out, m, prod)?;
                }
            }
            Some(out)
        }
        BoundExpr::Max(_, _) => None,
    }
}

fn eval_monomial_bound_u128(mono: &Monomial, domain: &InputDomain, bound: MonoBound) -> Option<u128> {
    let mut acc = 1u128;
    for (var, &deg) in mono {
        let r = domain.params.get(var)?;
        let val = u128::from(match bound { MonoBound::Min => r.min, MonoBound::Max => r.max? });
        for _ in 0..deg { acc = acc.checked_mul(val)?; }
    }
    Some(acc)
}

fn try_extract_affine_over_domain(poly: &PolyU128, domain: &InputDomain) -> Option<(u128, Vec<u128>)> {
    let (mut c0, mut coeffs) = (0u128, alloc::vec![0u128; domain.params.len()]);
    for (mono, &c) in poly {
        if mono.is_empty() { c0 = c0.checked_add(c)?; }
        else if mono.len() == 1 {
            let (var, &deg) = mono.iter().next()?;
            if deg != 1 { return None; }
            let idx = domain.params.keys().position(|k| k == var)?;
            coeffs[idx] = coeffs[idx].checked_add(c)?;
        } else { return None; }
    }
    Some((c0, coeffs))
}

fn domain_box_slices(domain: &InputDomain) -> (Vec<u64>, Vec<u64>, Vec<bool>) {
    let n = domain.params.len();
    let (mut mins, mut maxs, mut has_max) = (Vec::with_capacity(n), Vec::with_capacity(n), Vec::with_capacity(n));
    for r in domain.params.values() { mins.push(r.min); maxs.push(r.max.unwrap_or(0)); has_max.push(r.max.is_some()); }
    (mins, maxs, has_max)
}

fn prove_expr_dominates(domain: &InputDomain, declared: &BoundExpr, recomputed: &BoundExpr, depth: usize) -> Result<bool, LinkedAdmissionError> {
    if depth > MAX_DOMINANCE_AST_DEPTH { return Ok(false); }
    if let BoundExpr::Max(r1, r2) = recomputed {
        return Ok(prove_expr_dominates(domain, declared, r1, depth + 1)? && prove_expr_dominates(domain, declared, r2, depth + 1)?);
    }
    if let BoundExpr::Max(d1, d2) = declared {
        if prove_expr_dominates(domain, d1, recomputed, depth + 1)? || prove_expr_dominates(domain, d2, recomputed, depth + 1)? { return Ok(true); }
    }
    if let (Some(pd), Some(pr)) = (try_to_poly_u128(declared, 0), try_to_poly_u128(recomputed, 0)) {
        if let (Some((dc, dco)), Some((rc, rco))) = (try_extract_affine_over_domain(&pd, domain), try_extract_affine_over_domain(&pr, domain)) {
            let (mins, maxs, has_max) = domain_box_slices(domain);
            match prove_affine_dominates_domain(dc, &dco, rc, &rco, &mins, &maxs, &has_max) {
                Ok(()) => return Ok(true),
                Err(BoundDominanceError::InvalidDomainBounds) => return Err(LinkedAdmissionError::new(E_LINKED_TRANSITIVE_INCOMPATIBLE, "invalid InputDomain bounds (min > max) rejected by Verus bound_dominance_core")),
                Err(BoundDominanceError::DimensionMismatch | BoundDominanceError::UnboundedDeficit | BoundDominanceError::UnboundedVariable
                    | BoundDominanceError::ArithmeticOverflow | BoundDominanceError::NotDominated | BoundDominanceError::U64Overflow
                    | BoundDominanceError::SiblingRangeOverflow | BoundDominanceError::SiblingRangesOverlap) => {}
            }
        } else {
            let (mut surplus, mut deficit, mut ok) = (0u128, 0u128, true);
            for m in pd.keys().chain(pr.keys()).collect::<BTreeSet<_>>() {
                let (dm, rm) = (pd.get(m).copied().unwrap_or(0), pr.get(m).copied().unwrap_or(0));
                if dm >= rm {
                    if let Some(t) = (dm - rm).checked_mul(eval_monomial_bound_u128(m, domain, MonoBound::Min).unwrap_or(0)) { surplus = surplus.saturating_add(t); }
                } else if let Some(nd) = eval_monomial_bound_u128(m, domain, MonoBound::Max).and_then(|mx| (rm - dm).checked_mul(mx)).and_then(|t| deficit.checked_add(t)) {
                    deficit = nd;
                } else { ok = false; break; }
            }
            if ok && surplus >= deficit { return Ok(true); }
        }
    }
    Ok(eval_upper_bound_u128(recomputed, domain, 0)?.is_some_and(|r_hi| eval_lower_bound_u128(declared, domain, 0).is_ok_and(|d_lo| d_lo >= r_hi)))
}

fn check_bound_no_u64_overflow(bound: &ProvenBound) -> Result<(), LinkedAdmissionError> {
    let domain = bound.input_domain();
    let lo = u64::try_from(eval_lower_bound_u128(bound.expr(), domain, 0)?)
        .map_err(|_| LinkedAdmissionError::new(E_BOUND_OVERFLOW, "composed inclusive bound lower value overflows u64"))?;
    check_inclusive_step_sum(lo, 0).map_err(|e| map_window_core_err(e, 1, "composed inclusive bound evaluated to invalid/sentinel u64", E_LINKED_STACK_BUDGET_EXCEEDED))?;
    let hi = if let Some((c0, coeffs)) = try_to_poly_u128(bound.expr(), 0).and_then(|p| try_extract_affine_over_domain(&p, domain)) {
        let (_, maxs, has_max) = domain_box_slices(domain);
        prove_affine_no_u64_overflow(c0, &coeffs, &maxs, &has_max)
            .map_err(|_| LinkedAdmissionError::new(E_BOUND_OVERFLOW, "composed affine bound overflows u64 or depends on unbounded variable"))?
    } else {
        let hi_u128 = eval_upper_bound_u128(bound.expr(), domain, 0)?
            .ok_or_else(|| LinkedAdmissionError::new(E_BOUND_OVERFLOW, "composed inclusive bound depends on an unbounded InputDomain variable (max: None)"))?;
        u64::try_from(hi_u128).map_err(|_| LinkedAdmissionError::new(E_BOUND_OVERFLOW, "composed inclusive bound upper value overflows u64"))?
    };
    check_inclusive_step_sum(hi, 0).map_err(|e| map_window_core_err(e, 1, "composed inclusive bound evaluated to invalid/sentinel u64", E_LINKED_STACK_BUDGET_EXCEEDED))?;
    Ok(())
}

fn verify_nested_bound_dominates(root_domain: &InputDomain, declared_mid_bound: &ProvenBound, recomputed_expr: &BoundExpr) -> Result<(), LinkedAdmissionError> {
    declared_mid_bound.expr().validate_vars_declared(root_domain).map_err(LinkedAdmissionError::from_bound_err)?;
    recomputed_expr.validate_vars_declared(root_domain).map_err(LinkedAdmissionError::from_bound_err)?;
    if !prove_expr_dominates(root_domain, declared_mid_bound.expr(), recomputed_expr, 0)? {
        return Err(LinkedAdmissionError::new(E_LINKED_TRANSITIVE_INCOMPATIBLE, "nested callee declared inclusive bound could not be soundly proved to dominate recomputed transitive inclusive bound across full InputDomain"));
    }
    let bounded: Vec<_> = root_domain.params.iter().filter_map(|(k, r)| r.max.map(|hi| (k, r.min, hi))).collect();
    if bounded.len() == root_domain.params.len() && bounded.len() <= MAX_CORNER_CHECK_VARS {
        for mask in 0..(1usize << bounded.len()) {
            let pt: BTreeMap<_, _> = bounded.iter().enumerate().map(|(b, &(k, lo, hi))| (k.clone(), if ((mask >> b) & 1) == 0 { lo } else { hi })).collect();
            let d = declared_mid_bound.eval_u64(&pt).map_err(LinkedAdmissionError::from_bound_err)?;
            let r = recomputed_expr.eval_u64(&pt).map_err(LinkedAdmissionError::from_bound_err)?;
            if d < r {
                return Err(LinkedAdmissionError::new(E_LINKED_TRANSITIVE_INCOMPATIBLE, format!("nested callee declared inclusive bound ({d}) < recomputed transitive inclusive bound ({r}) at domain corner")));
            }
        }
    }
    Ok(())
}

fn extract_witness_stack_bytes(witness: &CallableCalleeWitness) -> Result<u64, LinkedAdmissionError> {
    let PropertyStatus::Established(ref sb) = witness.properties().final_memory.stack_bound else {
        return Err(LinkedAdmissionError::new(E_LINKED_ZERO_PEAK_STACK, "CallableCalleeWitness missing established final_memory.stack_bound"));
    };
    let hi = eval_upper_bound_u128(sb.expr(), sb.input_domain(), 0)?
        .ok_or_else(|| LinkedAdmissionError::new(E_LINKED_STACK_BUDGET_EXCEEDED, "CallableCalleeWitness stack_bound depends on an unbounded InputDomain variable (max: None)"))?;
    u64::try_from(hi).map_err(|_| LinkedAdmissionError::new(E_LINKED_STACK_BUDGET_EXCEEDED, "CallableCalleeWitness stack_bound upper value overflows u64"))
}

fn map_leakage_core_err(err: AdmissionCoreError, detail: &'static str) -> LinkedAdmissionError {
    let code = match err {
        AdmissionCoreError::LeakageObserverMismatch => E_LINKED_LEAKAGE_OBSERVER_MISMATCH,
        AdmissionCoreError::LeakagePolicyWeakened | AdmissionCoreError::LeakageDeclassificationEscalation
        | AdmissionCoreError::CheckerDigestRequired | AdmissionCoreError::StatementNotConsumerOwned
        | AdmissionCoreError::CheckerDigestMismatch | AdmissionCoreError::BoundedDomainRejected
        | AdmissionCoreError::ModelNotAdmitted | AdmissionCoreError::UntrustedBridge
        | AdmissionCoreError::BridgePropertyNotTransferred | AdmissionCoreError::BoundRequired
        | AdmissionCoreError::BoundPlaceholderForbidden | AdmissionCoreError::BoundModelMismatch
        | AdmissionCoreError::StackBoundModelMismatch | AdmissionCoreError::MissingReturnValue
        | AdmissionCoreError::MissingAccessSafety | AdmissionCoreError::MissingAbiRestoration
        | AdmissionCoreError::MissingTermination | AdmissionCoreError::MissingSpecAgreement
        | AdmissionCoreError::SpecIdMismatch | AdmissionCoreError::IncompleteFinalMemory
        | AdmissionCoreError::MissingLeakagePolicy | AdmissionCoreError::BoundOverflow
        | AdmissionCoreError::PlaceholderSentinel => E_LINKED_LEAKAGE_POLICY_WEAKENED,
    };
    LinkedAdmissionError::new(code, detail)
}

fn map_window_core_err(err: LinkedWindowError, depth: usize, detail: &'static str, stack_exceeded_code: &'static str) -> LinkedAdmissionError {
    let code = match err {
        LinkedWindowError::OutsideParentWindow => if depth > 1 { E_LINKED_NESTED_PLACEMENT_OUT_OF_WINDOW } else { E_LINKED_PLACEMENT_MISMATCH },
        LinkedWindowError::EmptyCallee | LinkedWindowError::InvalidWindowBounds | LinkedWindowError::TargetInsideCallerCode
        | LinkedWindowError::TargetEndOverflow | LinkedWindowError::TargetExceedsLinkedImage => E_LINKED_PLACEMENT_MISMATCH,
        LinkedWindowError::StackBudgetOverflow | LinkedWindowError::StepSumOverflow | LinkedWindowError::StepPlaceholderSentinel => E_BOUND_OVERFLOW,
        LinkedWindowError::StackBudgetExceeded => stack_exceeded_code,
    };
    LinkedAdmissionError::new(code, detail)
}
