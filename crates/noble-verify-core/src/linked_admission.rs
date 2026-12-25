#![forbid(unsafe_code)]
use crate::{evidence::*, recipe::*, resource_bound::*};
use alloc::{
    boxed::Box,
    collections::{BTreeMap, BTreeSet},
    format,
    string::String,
    vec::Vec,
};
use noble_pcc_elf_core::{admission_core::*, bound_dominance_core::*, linked_window_core::*};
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
pub_err_codes!(
    E_LINKED_LEAKAGE_SECRET_TO_PUBLIC,
    E_LINKED_LEAKAGE_OBSERVER_MISMATCH,
    E_LINKED_LEAKAGE_POLICY_WEAKENED,
    E_LINKED_LEAKAGE_MISSING_CALLER_ARG_LABELS,
    E_LINKED_LEAKAGE_MISSING_CALLEE_CONTRACT,
    E_LINKED_LEAKAGE_UNPROVEN,
    E_LINKED_NESTED_PLACEMENT_OUT_OF_WINDOW,
    E_LINKED_ZERO_PEAK_STACK,
    E_LINKED_DEPENDENCY_CYCLE,
    E_LINKED_MISSING_CALLEE,
    E_LINKED_PLACEMENT_MISMATCH,
    E_LINKED_CALLEE_SUBSTITUTION,
    E_LINKED_CONTRACT_MISMATCH,
    E_LINKED_MODEL_MISMATCH,
    E_LINKED_CHECKER_MISMATCH,
    E_LINKED_ISA_INELIGIBLE,
    E_LINKED_STACK_BUDGET_EXCEEDED,
    E_LINKED_TRANSITIVE_INCOMPATIBLE,
    E_LINKED_INVALID_IDENTIFIER,
    E_LINKED_BOUND_WRONG_UNIT
);
define_coded_error!(LinkedAdmissionError);
impl From<ResourceBoundError> for LinkedAdmissionError {
    fn from(err: ResourceBoundError) -> Self {
        Self {
            code: err.code,
            message: err.message,
        }
    }
}
#[inline]
fn lerr(code: &'static str, msg: impl Into<String>) -> LinkedAdmissionError {
    LinkedAdmissionError::new(code, msg)
}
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
    const fn meta(self) -> (&'static str, u8, &'static str, u32) {
        match self {
            Self::Fnv1aHashU8 => (
                "fnv1a_hash_u8",
                1,
                "X86_64CallLinkSem.fnv1aHashU8Contract",
                ISA_MASK_BASELINE_X86_64,
            ),
            Self::Rfc1071CksumU8 => (
                "rfc1071_cksum_u8",
                2,
                "X86_64CallLinkSem.rfc1071CksumU8Contract",
                ISA_MASK_BASELINE_X86_64,
            ),
            Self::BytesEqAvx512 => (
                "bytes_eq_avx512",
                3,
                "X86_64CallLinkSem.bytesEqAvx512Contract",
                ISA_MASK_BASELINE_X86_64 | ISA_MASK_AVX512F | ISA_MASK_AVX512BW,
            ),
            Self::MemEqU8 => (
                "mem_eq_u8",
                4,
                "X86_64MemEqSem.memEqU8Contract",
                ISA_MASK_BASELINE_X86_64,
            ),
            Self::RespIndexLfAvx512 => (
                "resp_index_lf_avx512",
                5,
                "X86_64CallLinkSem.respIndexLfAvx512Contract",
                ISA_PROFILE_AVX512,
            ),
            Self::RespCtrlScanAvx2 => (
                "resp_ctrl_scan_avx2",
                6,
                "X86_64ContractSwapSem.byteClassScannerContract",
                ISA_PROFILE_AVX2,
            ),
            Self::StoreWorldCallee => (
                "store_world_callee",
                7,
                "X86_64StoreWorldSem.storeWorldToCalleeContract",
                ISA_MASK_BASELINE_X86_64,
            ),
        }
    }
    pub const fn canonical_name(self) -> &'static str {
        self.meta().0
    }
    pub const fn canonical_tag(self) -> u8 {
        self.meta().1
    }
    pub const fn lean_contract_ident(self) -> &'static str {
        self.meta().2
    }
    pub const fn default_required_isa_mask(self) -> u32 {
        self.meta().3
    }
}
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum LinkedMemoryEffect {
    ReadOnly = 1,
    WritesOutOffsetsU64 = 2,
    WritesOutStatsU64 = 3,
    WritesStoreWorldMemory = 4,
}
impl LinkedMemoryEffect {
    pub const fn canonical_tag(self) -> u8 {
        self as u8
    }
}
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SecrecyLabel {
    Public = 0,
    Secret = 1,
}
impl SecrecyLabel {
    pub const fn canonical_tag(self) -> u8 {
        self as u8
    }
}
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ObserverModel {
    PublicOnly = 0,
    ControlFlowAndAddress = 1,
    FullMicroarchFence = 2,
}
impl_str_enum!(ObserverModel, as_str {
    PublicOnly => "public_only",
    ControlFlowAndAddress => "control_flow_and_address",
    FullMicroarchFence => "full_microarch_fence",
});
impl ObserverModel {
    pub const fn canonical_tag(self) -> u8 {
        self as u8
    }
}
const fn leakage_policy_rank(p: LeakagePolicyKind) -> u8 {
    match p {
        LeakagePolicyKind::ConstantTimeControlAndAddress => 1,
        LeakagePolicyKind::ConstantTimeFullMicroarchFence => 2,
    }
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
        let Self {
            arg_labels,
            output_label,
            permitted_declassification,
            observer_model,
            policy_kind,
            non_evasion_theorem,
        } = self;
        hash_u64(h, arg_labels.len() as u64);
        for l in arg_labels {
            h.update(&[l.canonical_tag()]);
        }
        h.update(&[
            output_label.canonical_tag(),
            u8::from(*permitted_declassification),
            observer_model.canonical_tag(),
        ]);
        hash_len_str(h, policy_kind.as_str());
        non_evasion_theorem.hash_into(h);
    }
}
pub fn check_call_site_leakage_compatibility(
    caller_ctx: &CallerLeakageContext,
    caller_arg_labels: &[SecrecyLabel],
    callee_contract: &CalleeLeakageContract,
    callee_proven_leakage: Option<&LeakagePolicyEvidence>,
) -> Result<SecrecyLabel, LinkedAdmissionError> {
    let (
        CallerLeakageContext {
            observer_model: c_obs,
            required_policy,
            allow_callee_declassification,
        },
        CalleeLeakageContract {
            arg_labels,
            output_label,
            permitted_declassification,
            observer_model: e_obs,
            policy_kind,
            non_evasion_theorem: _,
        },
    ) = (caller_ctx, callee_contract);
    ensure!(
        e_obs == c_obs,
        lerr(E_LINKED_LEAKAGE_OBSERVER_MISMATCH, "observer mismatch")
    );
    ensure!(
        caller_arg_labels.len() == arg_labels.len(),
        lerr(E_LINKED_LEAKAGE_POLICY_WEAKENED, "arity mismatch")
    );
    for (i, (c, e)) in caller_arg_labels.iter().zip(arg_labels).enumerate() {
        ensure!(
            !(matches!(c, SecrecyLabel::Secret) && matches!(e, SecrecyLabel::Public)),
            lerr(
                E_LINKED_LEAKAGE_SECRET_TO_PUBLIC,
                format!("arg {i} Secret->Public")
            )
        );
    }
    let any_secret = caller_arg_labels.contains(&SecrecyLabel::Secret)
        || arg_labels.contains(&SecrecyLabel::Secret);
    ensure!(
        !(matches!(e_obs, ObserverModel::PublicOnly) && any_secret)
            && leakage_policy_rank(*policy_kind) >= leakage_policy_rank(*required_policy)
            && !(*permitted_declassification && !*allow_callee_declassification)
            && !(any_secret
                && matches!(output_label, SecrecyLabel::Public)
                && !*permitted_declassification),
        lerr(E_LINKED_LEAKAGE_POLICY_WEAKENED, "leakage incompatible")
    );
    match callee_proven_leakage {
        Some(LeakagePolicyEvidence {
            policy,
            theorem_ref: _,
        }) => ensure!(
            leakage_policy_rank(*policy) >= leakage_policy_rank(*policy_kind)
                && leakage_policy_rank(*policy) >= leakage_policy_rank(*required_policy),
            lerr(E_LINKED_LEAKAGE_POLICY_WEAKENED, "witness leakage weak")
        ),
        None if any_secret || !matches!(e_obs, ObserverModel::PublicOnly) => {
            return Err(lerr(
                E_LINKED_LEAKAGE_POLICY_WEAKENED,
                "missing LeakagePolicyEvidence",
            ))
        }
        None => {}
    }
    Ok(*output_label)
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EntryPreconditionBinding {
    pub lean_def_name: String,
    pub nonvacuous_theorem: TheoremRef,
    pub pre_digest_blake3: [u8; 32],
}
impl EntryPreconditionBinding {
    fn validate(&self) -> Result<(), LinkedAdmissionError> {
        ensure!(
            is_ascii_graphic_ident(&self.lean_def_name),
            lerr(E_LINKED_INVALID_IDENTIFIER, "bad lean_def_name")
        );
        ensure!(
            self.pre_digest_blake3 != [0u8; 32],
            lerr(E_LINKED_CONTRACT_MISMATCH, "zero pre_digest")
        );
        Ok(())
    }
    fn hash_into(&self, h: &mut blake3::Hasher) {
        let Self {
            lean_def_name,
            nonvacuous_theorem,
            pre_digest_blake3,
        } = self;
        hash_len_str(h, lean_def_name);
        nonvacuous_theorem.hash_into(h);
        h.update(pre_digest_blake3);
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExecFnBinding {
    pub fn_name: String,
    pub soundness_theorem: TheoremRef,
}
impl ExecFnBinding {
    fn validate(&self) -> Result<(), LinkedAdmissionError> {
        ensure!(
            is_ascii_graphic_ident(&self.fn_name),
            lerr(E_LINKED_INVALID_IDENTIFIER, "bad fn_name")
        );
        Ok(())
    }
    fn hash_into(&self, h: &mut blake3::Hasher) {
        let Self {
            fn_name,
            soundness_theorem,
        } = self;
        hash_len_str(h, fn_name);
        soundness_theorem.hash_into(h);
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PeakStackFnBinding {
    Concrete {
        fn_name: String,
        soundness_theorem: TheoremRef,
        static_peak_stack_bytes: u64,
    },
    FakeZeroStub,
}
impl PeakStackFnBinding {
    fn validate(&self, kind: BuiltinCalleeKind, w_stack: u64) -> Result<u64, LinkedAdmissionError> {
        let Self::Concrete {
            fn_name,
            soundness_theorem: _,
            static_peak_stack_bytes: s,
        } = self
        else {
            return Err(lerr(E_LINKED_ZERO_PEAK_STACK, "fake zero peakStackFn"));
        };
        ensure!(
            is_ascii_graphic_ident(fn_name)
                && !["zero", "const_zero", "fake_zero"]
                    .iter()
                    .any(|&b| fn_name.eq_ignore_ascii_case(b))
                && !(*s == 0
                    && (w_stack > 0 || matches!(kind, BuiltinCalleeKind::StoreWorldCallee))),
            lerr(E_LINKED_ZERO_PEAK_STACK, "bad/zero peakStackFn")
        );
        ensure!(*s != u64::MAX, lerr(E_BOUND_OVERFLOW, "u64::MAX"));
        ensure!(
            *s >= w_stack,
            lerr(E_LINKED_STACK_BUDGET_EXCEEDED, "peakStackFn < witness")
        );
        Ok(*s)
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
                h.update(&[0]);
            }
            Self::Concrete {
                fn_name,
                soundness_theorem,
                static_peak_stack_bytes,
            } => {
                h.update(&[1]);
                hash_len_str(h, fn_name);
                soundness_theorem.hash_into(h);
                hash_u64(h, *static_peak_stack_bytes);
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
    spec: LinkedCalleeBindingSpec,
    static_peak_stack_bytes: u64,
    inclusive_bound: ProvenBound,
    execution_model: ExecutionModel,
    checker_digest: [u8; 32],
    callee_proven_leakage: Option<LeakagePolicyEvidence>,
    callee_witness_blake3: [u8; 32],
    binding_blake3: [u8; 32],
}
impl_getters!(ResolvedLinkedCallee {
    copy static_peak_stack_bytes: u64,
    ref inclusive_bound: ProvenBound,
    ref execution_model: ExecutionModel,
    copy checker_digest: [u8; 32],
    opt callee_proven_leakage: LeakagePolicyEvidence,
    copy callee_witness_blake3: [u8; 32],
    copy binding_blake3: [u8; 32],
});
delegate_getters!(ResolvedLinkedCallee => spec {
    copy kind: BuiltinCalleeKind,
    copy arity: usize,
    ref lean_contract_ident: str,
    ref lean_linked_callee_ident: str,
    ref entry_precondition: EntryPreconditionBinding,
    copy target_offset: u64,
    ref placed_bytes: [u8],
    copy placed_bytes_blake3: [u8; 32],
    copy contract_id: [u8; 32],
    copy sw_import_id: [u8; 32],
    copy ssa_blake3: [u8; 32],
    copy memory_effect: LinkedMemoryEffect,
    copy abi_id: [u8; 32],
    ref exec_fn: ExecFnBinding,
    ref peak_stack_fn: PeakStackFnBinding,
    copy required_isa_mask: u32,
    opt leakage_contract: CalleeLeakageContract,
    opt nested_layout: NestedCalleeLayout,
});
impl ResolvedLinkedCallee {
    pub fn from_callee_witness(
        witness: &CallableCalleeWitness,
        spec: LinkedCalleeBindingSpec,
    ) -> Result<Self, LinkedAdmissionError> {
        let (execution_model, checker_digest) = (
            witness.execution_model().clone(),
            witness.identities().checker_digest,
        );
        ensure!(
            !execution_model.is_model_only(),
            lerr(E_ADMISSION_MODEL_ONLY_NOT_ADMITTED, "model-only rejected")
        );
        ensure!(
            checker_digest != [0u8; 32],
            lerr(E_LINKED_CHECKER_MISMATCH, "zero checker_digest")
        );
        ensure!(
            is_ascii_graphic_ident(&spec.lean_contract_ident)
                && is_ascii_graphic_ident(&spec.lean_linked_callee_ident),
            lerr(E_LINKED_INVALID_IDENTIFIER, "bad Lean idents")
        );
        spec.entry_precondition.validate()?;
        spec.exec_fn.validate()?;
        ensure!(
            !spec.placed_bytes.is_empty(),
            lerr(E_LINKED_CALLEE_SUBSTITUTION, "empty placed_bytes")
        );
        spec.target_offset
            .checked_add(
                u64::try_from(spec.placed_bytes.len())
                    .map_err(|_| lerr(E_BOUND_OVERFLOW, "len ovf"))?,
            )
            .ok_or_else(|| lerr(E_LINKED_PLACEMENT_MISMATCH, "target_offset ovf"))?;
        let actual_b3 = blake3_bytes(&spec.placed_bytes);
        ensure!(
            actual_b3 == spec.placed_bytes_blake3
                && actual_b3 == witness.identities().artifact_blake3,
            lerr(E_LINKED_CALLEE_SUBSTITUTION, "placed_bytes hash mismatch")
        );
        ensure!(
            spec.contract_id != [0u8; 32]
                && spec.sw_import_id != [0u8; 32]
                && spec.abi_id != [0u8; 32]
                && spec.ssa_blake3 == witness.identities().source_ssa_blake3,
            lerr(
                E_LINKED_CONTRACT_MISMATCH,
                "contract/import/abi/ssa mismatch"
            )
        );
        let PropertyStatus::Established(ref sb) = witness.properties().final_memory.stack_bound
        else {
            return Err(lerr(E_LINKED_ZERO_PEAK_STACK, "missing stack_bound"));
        };
        let w_stack = u64::try_from(
            eval_bound_u128(sb.expr(), sb.input_domain(), MonoBound::Max, 0)?
                .ok_or_else(|| lerr(E_LINKED_STACK_BUDGET_EXCEEDED, "unbounded stack"))?,
        )
        .map_err(|_| lerr(E_LINKED_STACK_BUDGET_EXCEEDED, "stack ovf"))?;
        let (static_peak_stack_bytes, inclusive_bound, callee_proven_leakage) = (
            spec.peak_stack_fn.validate(spec.kind, w_stack)?,
            witness.proven_bound().clone(),
            witness.properties().leakage.clone(),
        );
        ensure!(
            inclusive_bound.unit() == ResourceUnit::InclusiveNativeInstructions
                && inclusive_bound.accounting_rule() == AccountingRule::InclusiveNativeInsnCount,
            lerr(E_LINKED_BOUND_WRONG_UNIT, "callee bound unit wrong")
        );
        ensure!(
            (spec.required_isa_mask & spec.kind.default_required_isa_mask())
                == spec.kind.default_required_isa_mask(),
            lerr(E_LINKED_ISA_INELIGIBLE, "ISA mask incomplete")
        );
        if let Some(ref lc) = spec.leakage_contract {
            ensure!(
                lc.arg_labels.len() == spec.arity
                    && (!lc.arg_labels.contains(&SecrecyLabel::Secret)
                        || callee_proven_leakage.is_some()),
                lerr(E_LINKED_LEAKAGE_POLICY_WEAKENED, "bad leakage_contract")
            );
        }
        if let Some(ref n) = spec.nested_layout {
            ensure!(
                matches!(spec.kind, BuiltinCalleeKind::StoreWorldCallee),
                lerr(
                    E_LINKED_TRANSITIVE_INCOMPATIBLE,
                    "only StoreWorldCallee nests"
                )
            );
            ensure!(
                n.caller_code_len != 0 && n.caller_code_len <= spec.placed_bytes.len(),
                lerr(E_LINKED_PLACEMENT_MISMATCH, "nested caller_code_len OOB")
            );
            n.local_non_call_insns.validate_no_placeholder()?;
            for cs in &n.call_sites {
                cs.invocation_count.validate_no_placeholder()?;
            }
            if let Some(ref sub) = n.leakage_context {
                let ((has_ev, ev_r), (has_lc, lc_o, lc_r, lc_d)) = (
                    callee_proven_leakage
                        .as_ref()
                        .map_or((false, 0), |ev| (true, leakage_policy_rank(ev.policy))),
                    spec.leakage_contract
                        .as_ref()
                        .map_or((false, 0, 0, false), |lc| {
                            (
                                true,
                                lc.observer_model.canonical_tag(),
                                leakage_policy_rank(lc.policy_kind),
                                lc.permitted_declassification,
                            )
                        }),
                );
                check_witness_leakage_coherence(
                    sub.observer_model.canonical_tag(),
                    leakage_policy_rank(sub.required_policy),
                    sub.allow_callee_declassification,
                    has_ev,
                    ev_r,
                    has_lc,
                    lc_o,
                    lc_r,
                    lc_d,
                )
                .map_err(|e| map_leakage_core_err(e, "nested leakage incoherent"))?;
            }
        }
        let mut out = Self {
            spec,
            static_peak_stack_bytes,
            inclusive_bound,
            execution_model,
            checker_digest,
            callee_proven_leakage,
            callee_witness_blake3: witness.callee_witness_blake3(),
            binding_blake3: [0u8; 32],
        };
        out.binding_blake3 = out.compute_binding_blake3();
        Ok(out)
    }
    fn compute_binding_blake3(&self) -> [u8; 32] {
        let Self {
            spec:
                LinkedCalleeBindingSpec {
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
                    required_isa_mask,
                    leakage_contract,
                    nested_layout,
                },
            static_peak_stack_bytes,
            inclusive_bound,
            execution_model,
            checker_digest,
            callee_proven_leakage,
            callee_witness_blake3,
            binding_blake3: _,
        } = self;
        let mut h = hash_domain(LINKED_CALLEE_BINDING_DIGEST_DOMAIN);
        h.update(&[kind.canonical_tag(), memory_effect.canonical_tag()]);
        hash_u64(&mut h, *arity as u64);
        hash_len_str(&mut h, lean_contract_ident);
        hash_len_str(&mut h, lean_linked_callee_ident);
        entry_precondition.hash_into(&mut h);
        hash_u64(&mut h, *target_offset);
        hash_slices(
            &mut h,
            &[
                placed_bytes_blake3,
                contract_id,
                sw_import_id,
                ssa_blake3,
                abi_id,
            ],
        );
        exec_fn.hash_into(&mut h);
        peak_stack_fn.hash_into(&mut h);
        hash_u64(&mut h, *static_peak_stack_bytes);
        hash_slices(
            &mut h,
            &[
                &inclusive_bound.digest_blake3(),
                &execution_model.digest_blake3(),
                checker_digest,
            ],
        );
        hash_u32(&mut h, *required_isa_mask);
        hash_opt(&mut h, leakage_contract.as_ref(), |h, lc| lc.hash_into(h));
        hash_opt(
            &mut h,
            callee_proven_leakage.as_ref(),
            |h,
             LeakagePolicyEvidence {
                 policy,
                 theorem_ref,
             }| {
                hash_len_str(h, policy.as_str());
                theorem_ref.hash_into(h);
            },
        );
        h.update(callee_witness_blake3);
        hash_opt(
            &mut h,
            nested_layout.as_ref(),
            |h,
             NestedCalleeLayout {
                 caller_code_len,
                 local_frame_bytes,
                 local_non_call_insns,
                 call_sites,
                 leakage_context,
             }| {
                hash_u64(h, *caller_code_len as u64);
                hash_u64(h, *local_frame_bytes);
                hash_len_str(h, &local_non_call_insns.to_canonical_json());
                hash_opt(
                    h,
                    leakage_context.as_ref(),
                    |h,
                     CallerLeakageContext {
                         observer_model,
                         required_policy,
                         allow_callee_declassification,
                     }| {
                        h.update(&[
                            observer_model.canonical_tag(),
                            u8::from(*allow_callee_declassification),
                        ]);
                        hash_len_str(h, required_policy.as_str());
                    },
                );
                hash_u64(h, call_sites.len() as u64);
                for DeclaredCallSite {
                    call_insn_offset,
                    callee_import_id,
                    expected_contract_id,
                    expected_abi_id,
                    expected_target_offset,
                    caller_arg_labels,
                    invocation_count,
                } in call_sites
                {
                    hash_u64(h, *call_insn_offset);
                    hash_slices(
                        h,
                        &[callee_import_id, expected_contract_id, expected_abi_id],
                    );
                    hash_u64(h, *expected_target_offset);
                    hash_opt(h, caller_arg_labels.as_ref(), |h, ls| {
                        hash_u64(h, ls.len() as u64);
                        for l in ls {
                            h.update(&[l.canonical_tag()]);
                        }
                    });
                    hash_len_str(h, &invocation_count.to_canonical_json());
                }
            },
        );
        *h.finalize().as_bytes()
    }
}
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
impl_getters!(ValidatedLinkedGraph {
    ref caller_name: str,
    copy caller_ssa_blake3: [u8; 32],
    copy caller_contract_id: [u8; 32],
    copy caller_abi_id: [u8; 32],
    copy caller_spec_id: Option<[u8; 32]>,
    ref execution_model: ExecutionModel,
    copy checker_digest: [u8; 32],
    copy caller_code_len: usize,
    copy caller_code_blake3: [u8; 32],
    copy linked_image_len: usize,
    copy linked_image_blake3: [u8; 32],
    ref direct_callees: [ResolvedLinkedCallee],
    ref transitive_topo_order: [[u8; 32]],
    ref verified_edges: [VerifiedCallEdge],
    copy effective_isa_mask: u32,
    copy target_isa_mask: u32,
    ref composed_inclusive_bound: ProvenBound,
    copy composed_stack_bytes: u64,
    ref composed_stack_bound: ProvenBound,
    copy max_stack_bytes: u64,
    copy leakage_checked: bool,
    copy graph_blake3: [u8; 32],
});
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
        let mut h = hash_domain(LINKED_ADMISSION_DIGEST_DOMAIN);
        hash_len_str(&mut h, caller_name);
        hash_slices(
            &mut h,
            &[caller_ssa_blake3, caller_contract_id, caller_abi_id],
        );
        hash_opt_32(&mut h, caller_spec_id.as_ref());
        hash_slices(&mut h, &[&execution_model.digest_blake3(), checker_digest]);
        hash_u64(&mut h, *caller_code_len as u64);
        h.update(caller_code_blake3);
        hash_u64(&mut h, *linked_image_len as u64);
        h.update(linked_image_blake3);
        hash_u64(&mut h, direct_callees.len() as u64);
        for lc in direct_callees {
            h.update(&lc.binding_blake3);
        }
        hash_u64(&mut h, transitive_topo_order.len() as u64);
        for id in transitive_topo_order {
            h.update(id);
        }
        hash_u64(&mut h, verified_edges.len() as u64);
        for VerifiedCallEdge {
            depth,
            call_insn_offset,
            resolved_global_target,
            callee_import_id,
            callee_contract_id,
            callee_binding_blake3,
            callee_kind,
        } in verified_edges
        {
            for v in [*depth as u64, *call_insn_offset, *resolved_global_target] {
                hash_u64(&mut h, v);
            }
            hash_slices(
                &mut h,
                &[
                    callee_import_id,
                    callee_contract_id,
                    callee_binding_blake3,
                    &[callee_kind.canonical_tag()],
                ],
            );
        }
        hash_u32(&mut h, *effective_isa_mask);
        hash_u32(&mut h, *target_isa_mask);
        h.update(&composed_inclusive_bound.digest_blake3());
        hash_u64(&mut h, *composed_stack_bytes);
        h.update(&composed_stack_bound.digest_blake3());
        hash_u64(&mut h, *max_stack_bytes);
        h.update(&[u8::from(*leakage_checked)]);
        *h.finalize().as_bytes()
    }
}
fn sum_bound_terms(mut ts: Vec<BoundExpr>) -> BoundExpr {
    if ts.len() == 1 {
        ts.remove(0)
    } else {
        BoundExpr::Sum(ts)
    }
}
pub struct ConsumerLinkedGraph;
impl ConsumerLinkedGraph {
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
        ensure!(
            is_ascii_graphic_ident(caller_name) && is_ascii_graphic_ident(bound_theorem_ref),
            lerr(E_LINKED_INVALID_IDENTIFIER, "bad ident")
        );
        ensure!(
            !execution_model.is_model_only(),
            lerr(E_ADMISSION_MODEL_ONLY_NOT_ADMITTED, "model-only")
        );
        ensure!(
            *checker_digest != [0u8; 32],
            lerr(E_LINKED_CHECKER_MISMATCH, "zero checker")
        );
        ensure!(
            statement_authority.is_consumer_owned()
                && statement_authority.statement_blake3() != [0u8; 32],
            lerr(E_LINKED_CONTRACT_MISMATCH, "consumer authority required")
        );
        ensure!(
            *caller_code_len != 0 && *caller_code_len <= linked_image_bytes.len(),
            lerr(E_LINKED_PLACEMENT_MISMATCH, "caller_code_len OOB")
        );
        input_domain.validate()?;
        caller_non_call_insns.validate_no_placeholder()?;
        caller_non_call_insns.validate_vars_declared(input_domain)?;
        let mut ctx = DfsVerifyCtx {
            root_ssa_blake3: *caller_ssa_blake3,
            root_model: execution_model,
            root_checker_digest: *checker_digest,
            root_domain: input_domain,
            linked_image_bytes,
            callee_catalog,
            visiting: BTreeSet::from([*caller_ssa_blake3]),
            visited: BTreeSet::new(),
            topo_order: Vec::new(),
            verified_edges: Vec::new(),
            effective_isa_mask: *caller_isa_mask,
            leakage_checked: leakage_context.is_some(),
        };
        let (direct_callees, bound_terms, max_child_stack) = verify_call_site_batch(
            &mut ctx,
            1,
            0,
            *caller_code_len,
            linked_image_bytes.len(),
            caller_non_call_insns,
            call_sites,
            leakage_context.as_ref(),
            None,
            E_LINKED_STACK_BUDGET_EXCEEDED,
        )?;
        ensure!(
            (*target_isa_mask & ctx.effective_isa_mask) == ctx.effective_isa_mask,
            lerr(E_LINKED_ISA_INELIGIBLE, "target ISA insufficient")
        );
        let composed_inclusive_bound = ProvenBound::new(
            ResourceUnit::InclusiveNativeInstructions,
            input_domain.clone(),
            sum_bound_terms(bound_terms),
            execution_model.clone(),
            AccountingRule::InclusiveNativeInsnCount,
            bound_theorem_ref.clone(),
        )?;
        check_bound_no_u64_overflow(&composed_inclusive_bound)?;
        let composed_stack_bytes =
            check_composed_stack_budget(*caller_frame_bytes, max_child_stack, *max_stack_bytes)
                .map_err(|e| {
                    map_window_core_err(e, 1, "stack check", E_LINKED_STACK_BUDGET_EXCEEDED)
                })?;
        let composed_stack_bound = ProvenBound::new(
            ResourceUnit::StackBytes,
            InputDomain::new("static_linked_stack", BTreeMap::new())?,
            BoundExpr::Const(composed_stack_bytes),
            execution_model.clone(),
            AccountingRule::StaticPeakStackBytes,
            format!("{bound_theorem_ref}_stack"),
        )?;
        let mut graph = ValidatedLinkedGraph {
            caller_name: caller_name.clone(),
            caller_ssa_blake3: *caller_ssa_blake3,
            caller_contract_id: *caller_contract_id,
            caller_abi_id: *caller_abi_id,
            caller_spec_id: *caller_spec_id,
            execution_model: execution_model.clone(),
            checker_digest: *checker_digest,
            caller_code_len: *caller_code_len,
            caller_code_blake3: blake3_bytes(&linked_image_bytes[..*caller_code_len]),
            linked_image_len: linked_image_bytes.len(),
            linked_image_blake3: blake3_bytes(linked_image_bytes),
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
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConsumerLinkedAdmissionBundle {
    capability: AdmissionCapability,
    linked_graph: ValidatedLinkedGraph,
    bundle_blake3: [u8; 32],
}
impl_getters!(ConsumerLinkedAdmissionBundle {
    ref capability: AdmissionCapability,
    ref linked_graph: ValidatedLinkedGraph,
    copy bundle_blake3: [u8; 32],
});
impl ConsumerLinkedAdmissionBundle {
    pub fn bind(
        capability: &AdmissionCapability,
        linked_graph: ValidatedLinkedGraph,
    ) -> Result<Self, LinkedAdmissionError> {
        let ids = capability.identities();
        ensure!(
            ids.source_ssa_blake3 == linked_graph.caller_ssa_blake3
                && linked_graph
                    .caller_spec_id
                    .is_none_or(|s| ids.spec_id == Some(s)),
            lerr(E_LINKED_CONTRACT_MISMATCH, "ssa/spec mismatch")
        );
        ensure!(
            ids.artifact_blake3 == linked_graph.linked_image_blake3,
            lerr(E_LINKED_CALLEE_SUBSTITUTION, "artifact mismatch")
        );
        ensure!(
            ids.checker_digest == linked_graph.checker_digest,
            lerr(E_LINKED_CHECKER_MISMATCH, "checker mismatch")
        );
        ensure!(
            capability.execution_model().effective_admitted_model()
                == linked_graph.execution_model.effective_admitted_model(),
            lerr(E_LINKED_MODEL_MISMATCH, "model mismatch")
        );
        ensure!(
            capability.proven_bound().unit() == ResourceUnit::InclusiveNativeInstructions
                && capability.proven_bound().digest_blake3()
                    == linked_graph.composed_inclusive_bound.digest_blake3(),
            lerr(E_LINKED_BOUND_WRONG_UNIT, "bound mismatch")
        );
        ensure!(
            !matches!(
                capability.profile(),
                ReleaseProfile::SecretHandlingExecution
            ) || linked_graph.leakage_checked,
            lerr(E_LINKED_LEAKAGE_POLICY_WEAKENED, "requires leakage")
        );
        let mut h = hash_domain(LINKED_ADMISSION_BUNDLE_DIGEST_DOMAIN);
        hash_slices(
            &mut h,
            &[&capability.capability_blake3(), &linked_graph.graph_blake3],
        );
        Ok(Self {
            capability: capability.clone(),
            linked_graph,
            bundle_blake3: *h.finalize().as_bytes(),
        })
    }
    pub fn to_slot_binding(&self) -> Result<AdmissionSlotBinding, LinkedAdmissionError> {
        AdmissionSlotBinding::from_capability(&self.capability).map_err(|e| lerr(e.code, e.message))
    }
    pub fn to_callable_callee_witness(
        &self,
    ) -> Result<CallableCalleeWitness, LinkedAdmissionError> {
        CallableCalleeWitness::from_capability(&self.capability)
            .map_err(|e| lerr(e.code, e.message))
    }
}
pub fn decode_call_rel32_at(
    code_bytes: &[u8],
    call_insn_offset: u64,
) -> Result<u64, LinkedAdmissionError> {
    let pm = |m: &str| lerr(E_LINKED_PLACEMENT_MISMATCH, m);
    let off = usize::try_from(call_insn_offset).map_err(|_| pm("off ovf"))?;
    let s = off
        .checked_add(5)
        .and_then(|e| code_bytes.get(off..e))
        .ok_or_else(|| pm("rel32 OOB"))?;
    ensure!(s[0] == 0xe8, pm("expected 0xE8"));
    let (disp, next_pc) = (
        i32::from_le_bytes([s[1], s[2], s[3], s[4]]),
        call_insn_offset
            .checked_add(5)
            .ok_or_else(|| pm("pc ovf"))?,
    );
    (if disp >= 0 {
        next_pc.checked_add(disp as u64)
    } else {
        next_pc.checked_sub(disp.unsigned_abs() as u64)
    })
    .ok_or_else(|| pm("rel32 target ovf"))
}
pub fn encode_call_rel32(
    call_insn_offset: u64,
    target_offset: u64,
) -> Result<[u8; 5], LinkedAdmissionError> {
    let next_pc = call_insn_offset
        .checked_add(5)
        .ok_or_else(|| lerr(E_LINKED_PLACEMENT_MISMATCH, "pc ovf"))?;
    let le = i32::try_from(i128::from(target_offset) - i128::from(next_pc))
        .map_err(|_| lerr(E_LINKED_PLACEMENT_MISMATCH, "rel32 ovf"))?
        .to_le_bytes();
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
fn verify_call_site_batch<'a>(
    ctx: &mut DfsVerifyCtx<'a>,
    depth: usize,
    enclosing_base: u64,
    enclosing_code_len: usize,
    enclosing_window_len: usize,
    local_non_call: &BoundExpr,
    call_sites: &[DeclaredCallSite],
    enclosing_lctx: Option<&CallerLeakageContext>,
    sub_lctx: Option<&CallerLeakageContext>,
    stack_err: &'static str,
) -> Result<(Vec<ResolvedLinkedCallee>, Vec<BoundExpr>, u64), LinkedAdmissionError> {
    let (mut max_stack, mut seen_offs, mut seen_callees, mut distinct, mut terms) = (
        0u64,
        BTreeSet::new(),
        BTreeMap::new(),
        Vec::new(),
        alloc::vec![local_non_call.clone()],
    );
    for site in call_sites {
        ensure!(
            seen_offs.insert(site.call_insn_offset),
            lerr(E_LINKED_PLACEMENT_MISMATCH, "dup call_insn_offset")
        );
        let edge_lctx = match (enclosing_lctx, sub_lctx) {
            (Some(enc), Some(sub)) => {
                check_nested_leakage_monotonicity(
                    enc.observer_model.canonical_tag(),
                    leakage_policy_rank(enc.required_policy),
                    enc.allow_callee_declassification,
                    sub.observer_model.canonical_tag(),
                    leakage_policy_rank(sub.required_policy),
                    sub.allow_callee_declassification,
                )
                .map_err(|e| map_leakage_core_err(e, "leakage mono"))?;
                Some(sub)
            }
            (Some(enc), None) => Some(enc),
            (None, sub) => sub,
        };
        let callee = verify_edge_recursive(
            ctx,
            depth,
            enclosing_base,
            enclosing_code_len,
            enclosing_window_len,
            site,
            edge_lctx,
        )?;
        if let Some(&prior) = seen_callees.get(&callee.spec.sw_import_id) {
            ensure!(
                depth == 1 || prior == callee.spec.target_offset,
                lerr(E_LINKED_PLACEMENT_MISMATCH, "sibling offset mismatch")
            );
        } else {
            seen_callees.insert(callee.spec.sw_import_id, callee.spec.target_offset);
            distinct.push(callee.clone());
        }
        for (p, cr) in &callee.inclusive_bound().input_domain().params {
            let r = ctx.root_domain.params.get(p).ok_or_else(|| {
                lerr(
                    E_LINKED_TRANSITIVE_INCOMPATIBLE,
                    format!("undeclared `{p}`"),
                )
            })?;
            ensure!(
                r.min >= cr.min && cr.max.is_none_or(|cm| r.max.is_some_and(|m| m <= cm)),
                lerr(E_LINKED_TRANSITIVE_INCOMPATIBLE, "outside callee range")
            );
        }
        if depth == 1 {
            site.invocation_count.validate_no_placeholder()?;
            site.invocation_count
                .validate_vars_declared(ctx.root_domain)?;
        }
        let cp = BoundExpr::Add(
            Box::new(BoundExpr::Const(1)),
            Box::new(callee.inclusive_bound().expr().clone()),
        );
        terms.push(match &site.invocation_count {
            BoundExpr::Const(1) => cp,
            o => BoundExpr::Mul(Box::new(o.clone()), Box::new(cp)),
        });
        max_stack = max_stack.max(
            check_inclusive_step_sum(8, callee.static_peak_stack_bytes())
                .map_err(|e| map_window_core_err(e, depth, "stack ovf", stack_err))?,
        );
    }
    let (offsets, lens): (Vec<u64>, Vec<u64>) = (
        distinct.iter().map(|c| c.spec.target_offset).collect(),
        distinct
            .iter()
            .map(|c| {
                u64::try_from(c.spec.placed_bytes.len())
                    .map_err(|_| lerr(E_BOUND_OVERFLOW, "len ovf"))
            })
            .collect::<Result<_, _>>()?,
    );
    prove_nested_siblings_non_overlapping(&offsets, &lens)
        .map_err(|e| lerr(E_LINKED_PLACEMENT_MISMATCH, format!("overlapping: {e:?}")))?;
    Ok((distinct, terms, max_stack))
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
    let DeclaredCallSite {
        call_insn_offset,
        callee_import_id,
        expected_contract_id,
        expected_abi_id,
        expected_target_offset,
        caller_arg_labels,
        invocation_count: _,
    } = site;
    ensure!(
        depth <= MAX_LINKED_GRAPH_DEPTH && !ctx.visiting.contains(callee_import_id),
        lerr(E_LINKED_DEPENDENCY_CYCLE, "cycle/depth")
    );
    let callee = ctx
        .callee_catalog
        .get(callee_import_id)
        .ok_or_else(|| lerr(E_LINKED_MISSING_CALLEE, "missing callee"))?;
    let sp = &callee.spec;
    ensure!(
        sp.ssa_blake3 != ctx.root_ssa_blake3 && !ctx.visiting.contains(&sp.ssa_blake3),
        lerr(E_LINKED_DEPENDENCY_CYCLE, "cyclic ssa")
    );
    ensure!(
        sp.sw_import_id == *callee_import_id
            && sp.contract_id == *expected_contract_id
            && sp.abi_id == *expected_abi_id,
        lerr(E_LINKED_CONTRACT_MISMATCH, "contract mismatch")
    );
    ensure!(
        !callee.execution_model.is_model_only(),
        lerr(E_ADMISSION_MODEL_ONLY_NOT_ADMITTED, "callee model-only")
    );
    ensure!(
        callee.execution_model.effective_admitted_model()
            == ctx.root_model.effective_admitted_model(),
        lerr(
            if depth == 1 {
                E_LINKED_MODEL_MISMATCH
            } else {
                E_LINKED_TRANSITIVE_INCOMPATIBLE
            },
            "model mismatch"
        )
    );
    ensure!(
        callee.checker_digest == ctx.root_checker_digest,
        lerr(
            if depth == 1 {
                E_LINKED_CHECKER_MISMATCH
            } else {
                E_LINKED_TRANSITIVE_INCOMPATIBLE
            },
            "checker mismatch"
        )
    );
    let pm = |m: &str| lerr(E_LINKED_PLACEMENT_MISMATCH, m);
    ensure!(
        enclosing_code_len != 0 && enclosing_code_len <= enclosing_window_len,
        lerr(
            if depth > 1 {
                E_LINKED_NESTED_PLACEMENT_OUT_OF_WINDOW
            } else {
                E_LINKED_PLACEMENT_MISMATCH
            },
            "code_len OOB"
        )
    );
    let base_u = usize::try_from(enclosing_base).map_err(|_| pm("base ovf"))?;
    let (win_end, code_end) = (
        base_u
            .checked_add(enclosing_window_len)
            .ok_or_else(|| pm("win_end"))?,
        base_u
            .checked_add(enclosing_code_len)
            .ok_or_else(|| pm("code_end"))?,
    );
    let decoded_local = decode_call_rel32_at(
        ctx.linked_image_bytes
            .get(base_u..code_end)
            .ok_or_else(|| pm("code OOB"))?,
        *call_insn_offset,
    )?;
    ensure!(
        decoded_local == *expected_target_offset
            && (depth != 1 || decoded_local == sp.target_offset)
            && decoded_local >= u64::try_from(enclosing_code_len).map_err(|_| pm("len"))?,
        pm("rel32 target invalid")
    );
    let (global_target, code_end_u64) = (
        enclosing_base
            .checked_add(decoded_local)
            .ok_or_else(|| pm("global_target"))?,
        u64::try_from(code_end).map_err(|_| pm("code_end"))?,
    );
    let global_end_u64 = validate_callee_placement_window(
        code_end_u64,
        u64::try_from(ctx.linked_image_bytes.len()).map_err(|_| pm("img"))?,
        global_target,
        u64::try_from(sp.placed_bytes.len()).map_err(|_| pm("callee"))?,
        code_end_u64,
        u64::try_from(win_end).map_err(|_| pm("win"))?,
    )
    .map_err(|e| {
        map_window_core_err(e, depth, "placement window", E_LINKED_STACK_BUDGET_EXCEEDED)
    })?;
    let img_slice = ctx
        .linked_image_bytes
        .get(
            usize::try_from(global_target).map_err(|_| pm("gs"))?
                ..usize::try_from(global_end_u64).map_err(|_| pm("ge"))?,
        )
        .ok_or_else(|| pm("range OOB"))?;
    ensure!(
        img_slice == sp.placed_bytes.as_slice()
            && blake3_bytes(img_slice) == sp.placed_bytes_blake3,
        lerr(E_LINKED_CALLEE_SUBSTITUTION, "linked bytes disagree")
    );
    if let Some(lctx) = enclosing_leakage_ctx {
        let (al, lc, pv) = (
            caller_arg_labels.as_ref().ok_or_else(|| {
                lerr(
                    E_LINKED_LEAKAGE_MISSING_CALLER_ARG_LABELS,
                    "missing arg_labels",
                )
            })?,
            sp.leakage_contract.as_ref().ok_or_else(|| {
                lerr(E_LINKED_LEAKAGE_MISSING_CALLEE_CONTRACT, "missing contract")
            })?,
            callee
                .callee_proven_leakage
                .as_ref()
                .ok_or_else(|| lerr(E_LINKED_LEAKAGE_UNPROVEN, "missing evidence"))?,
        );
        check_call_site_leakage_compatibility(lctx, al, lc, Some(pv))?;
        ctx.leakage_checked = true;
    } else if caller_arg_labels
        .as_ref()
        .is_some_and(|ls| ls.contains(&SecrecyLabel::Secret))
    {
        return Err(lerr(
            if sp.leakage_contract.is_none() {
                E_LINKED_LEAKAGE_SECRET_TO_PUBLIC
            } else {
                E_LINKED_LEAKAGE_POLICY_WEAKENED
            },
            "Secret arg without ctx",
        ));
    }
    ctx.effective_isa_mask |= sp.required_isa_mask;
    ctx.verified_edges.push(VerifiedCallEdge {
        depth,
        call_insn_offset: *call_insn_offset,
        resolved_global_target: global_target,
        callee_import_id: sp.sw_import_id,
        callee_contract_id: sp.contract_id,
        callee_binding_blake3: callee.binding_blake3,
        callee_kind: sp.kind,
    });
    ctx.visiting.insert(sp.sw_import_id);
    let nested_res = match sp.nested_layout {
        Some(ref n) => {
            let (_, terms, max_s) = verify_call_site_batch(
                ctx,
                depth + 1,
                global_target,
                n.caller_code_len,
                sp.placed_bytes.len(),
                &n.local_non_call_insns,
                &n.call_sites,
                enclosing_leakage_ctx,
                n.leakage_context.as_ref(),
                E_LINKED_TRANSITIVE_INCOMPATIBLE,
            )?;
            check_composed_stack_budget(n.local_frame_bytes, max_s, callee.static_peak_stack_bytes)
                .map_err(|e| {
                    map_window_core_err(e, depth, "nested stack", E_LINKED_TRANSITIVE_INCOMPATIBLE)
                })?;
            verify_nested_bound_dominates(
                ctx.root_domain,
                &callee.inclusive_bound,
                &sum_bound_terms(terms),
            )
        }
        None => Ok(()),
    };
    ctx.visiting.remove(&sp.sw_import_id);
    nested_res?;
    if ctx.visited.insert(sp.sw_import_id) {
        ctx.topo_order.push(sp.sw_import_id);
    }
    Ok(callee)
}
const MAX_DOMINANCE_AST_DEPTH: usize = 64;
const MAX_POLY_TERMS: usize = 128;
const MAX_CORNER_CHECK_VARS: usize = 8;
#[derive(Clone, Copy)]
enum MonoBound {
    Min,
    Max,
}
fn eval_bound_u128(
    expr: &BoundExpr,
    domain: &InputDomain,
    bound: MonoBound,
    depth: usize,
) -> Result<Option<u128>, LinkedAdmissionError> {
    ensure!(
        depth <= MAX_DOMINANCE_AST_DEPTH,
        lerr(E_LINKED_TRANSITIVE_INCOMPATIBLE, "AST depth")
    );
    let (ovf, var_b) = (
        || lerr(E_BOUND_OVERFLOW, "bound ovf"),
        |v: &str| {
            domain
                .params
                .get(v)
                .map(|r| match bound {
                    MonoBound::Min => Some(u128::from(r.min)),
                    MonoBound::Max => r.max.map(u128::from),
                })
                .ok_or_else(|| {
                    lerr(
                        E_LINKED_TRANSITIVE_INCOMPATIBLE,
                        format!("undeclared `{v}`"),
                    )
                })
        },
    );
    let (mul_opt, add_opt) = (
        |x: Option<u128>, y: Option<u128>| match (x, y) {
            (Some(0), _) | (_, Some(0)) => Ok(Some(0)),
            (Some(a), Some(b)) => a.checked_mul(b).map(Some).ok_or_else(ovf),
            _ => Ok(None),
        },
        |x: Option<u128>, y: Option<u128>| match (x, y) {
            (Some(a), Some(b)) => a.checked_add(b).map(Some).ok_or_else(ovf),
            _ => Ok(None),
        },
    );
    match expr {
        BoundExpr::Const(c) => Ok(Some(u128::from(*c))),
        BoundExpr::Var(v) => var_b(v),
        BoundExpr::Linear { coeff, var, offset } => add_opt(
            mul_opt(Some(u128::from(*coeff)), var_b(var)?)?,
            Some(u128::from(*offset)),
        ),
        BoundExpr::Affine2 {
            coeff_a,
            var_a,
            coeff_b,
            var_b: vb,
            offset,
        } => add_opt(
            add_opt(
                mul_opt(Some(u128::from(*coeff_a)), var_b(var_a)?)?,
                mul_opt(Some(u128::from(*coeff_b)), var_b(vb)?)?,
            )?,
            Some(u128::from(*offset)),
        ),
        BoundExpr::Add(a, b) => add_opt(
            eval_bound_u128(a, domain, bound, depth + 1)?,
            eval_bound_u128(b, domain, bound, depth + 1)?,
        ),
        BoundExpr::Sum(xs) => xs.iter().try_fold(Some(0u128), |acc, x| {
            add_opt(acc, eval_bound_u128(x, domain, bound, depth + 1)?)
        }),
        BoundExpr::Mul(a, b) => mul_opt(
            eval_bound_u128(a, domain, bound, depth + 1)?,
            eval_bound_u128(b, domain, bound, depth + 1)?,
        ),
        BoundExpr::Max(a, b) => Ok(
            match (
                eval_bound_u128(a, domain, bound, depth + 1)?,
                eval_bound_u128(b, domain, bound, depth + 1)?,
            ) {
                (Some(x), Some(y)) => Some(x.max(y)),
                _ => None,
            },
        ),
    }
}
fn eval_monomial_bound_u128(
    mono: &Monomial,
    domain: &InputDomain,
    bound: MonoBound,
) -> Option<u128> {
    let mut acc = 1u128;
    for (var, &deg) in mono {
        let r = domain.params.get(var)?;
        let val = u128::from(match bound {
            MonoBound::Min => r.min,
            MonoBound::Max => r.max?,
        });
        for _ in 0..deg {
            acc = acc.checked_mul(val)?;
        }
    }
    Some(acc)
}
fn try_extract_affine_over_domain(
    poly: &PolyU128,
    domain: &InputDomain,
) -> Option<(u128, Vec<u128>)> {
    let (c0, map) = try_extract_affine_u128(poly)?;
    let mut coeffs = alloc::vec![0u128; domain.params.len()];
    for (var, c) in map {
        coeffs[domain.params.keys().position(|k| k == &var)?] = c;
    }
    Some((c0, coeffs))
}
fn domain_box_slices(domain: &InputDomain) -> (Vec<u64>, Vec<u64>, Vec<bool>) {
    (
        domain.params.values().map(|r| r.min).collect(),
        domain.params.values().map(|r| r.max.unwrap_or(0)).collect(),
        domain.params.values().map(|r| r.max.is_some()).collect(),
    )
}
fn prove_expr_dominates(
    domain: &InputDomain,
    declared: &BoundExpr,
    recomputed: &BoundExpr,
    depth: usize,
) -> Result<bool, LinkedAdmissionError> {
    if depth > MAX_DOMINANCE_AST_DEPTH {
        return Ok(false);
    }
    if let BoundExpr::Max(r1, r2) = recomputed {
        return Ok(prove_expr_dominates(domain, declared, r1, depth + 1)?
            && prove_expr_dominates(domain, declared, r2, depth + 1)?);
    }
    if let BoundExpr::Max(d1, d2) = declared {
        if prove_expr_dominates(domain, d1, recomputed, depth + 1)?
            || prove_expr_dominates(domain, d2, recomputed, depth + 1)?
        {
            return Ok(true);
        }
    }
    if let (Some(pd), Some(pr)) = (
        try_to_poly_u128(declared, 0, MAX_DOMINANCE_AST_DEPTH, MAX_POLY_TERMS),
        try_to_poly_u128(recomputed, 0, MAX_DOMINANCE_AST_DEPTH, MAX_POLY_TERMS),
    ) {
        if let (Some((dc, dco)), Some((rc, rco))) = (
            try_extract_affine_over_domain(&pd, domain),
            try_extract_affine_over_domain(&pr, domain),
        ) {
            let (mins, maxs, has_max) = domain_box_slices(domain);
            match prove_affine_dominates_domain(dc, &dco, rc, &rco, &mins, &maxs, &has_max) {
                Ok(()) => return Ok(true),
                Err(BoundDominanceError::InvalidDomainBounds) => {
                    return Err(lerr(E_LINKED_TRANSITIVE_INCOMPATIBLE, "bad domain"))
                }
                Err(_) => {}
            }
        } else {
            let (mut surplus, mut deficit, mut ok) = (0u128, 0u128, true);
            for m in pd.keys().chain(pr.keys()).collect::<BTreeSet<_>>() {
                let (dm, rm) = (
                    pd.get(m).copied().unwrap_or(0),
                    pr.get(m).copied().unwrap_or(0),
                );
                if dm >= rm {
                    if let Some(t) = (dm - rm).checked_mul(
                        eval_monomial_bound_u128(m, domain, MonoBound::Min).unwrap_or(0),
                    ) {
                        surplus = surplus.saturating_add(t);
                    }
                } else if let Some(nd) = eval_monomial_bound_u128(m, domain, MonoBound::Max)
                    .and_then(|mx| (rm - dm).checked_mul(mx))
                    .and_then(|t| deficit.checked_add(t))
                {
                    deficit = nd;
                } else {
                    ok = false;
                    break;
                }
            }
            if ok && surplus >= deficit {
                return Ok(true);
            }
        }
    }
    Ok(
        eval_bound_u128(recomputed, domain, MonoBound::Max, 0)?.is_some_and(|r_hi| {
            eval_bound_u128(declared, domain, MonoBound::Min, 0)
                .ok()
                .flatten()
                .is_some_and(|d_lo| d_lo >= r_hi)
        }),
    )
}
fn check_bound_no_u64_overflow(bound: &ProvenBound) -> Result<(), LinkedAdmissionError> {
    let domain = bound.input_domain();
    let lo = u64::try_from(
        eval_bound_u128(bound.expr(), domain, MonoBound::Min, 0)?
            .ok_or_else(|| lerr(E_BOUND_OVERFLOW, "missing lower"))?,
    )
    .map_err(|_| lerr(E_BOUND_OVERFLOW, "lo ovf"))?;
    check_inclusive_step_sum(lo, 0)
        .map_err(|e| map_window_core_err(e, 1, "lo u64", E_LINKED_STACK_BUDGET_EXCEEDED))?;
    let hi = if let Some((c0, coeffs)) =
        try_to_poly_u128(bound.expr(), 0, MAX_DOMINANCE_AST_DEPTH, MAX_POLY_TERMS)
            .and_then(|p| try_extract_affine_over_domain(&p, domain))
    {
        let (_, maxs, has_max) = domain_box_slices(domain);
        prove_affine_no_u64_overflow(c0, &coeffs, &maxs, &has_max)
            .map_err(|_| lerr(E_BOUND_OVERFLOW, "affine ovf"))?
    } else {
        u64::try_from(
            eval_bound_u128(bound.expr(), domain, MonoBound::Max, 0)?
                .ok_or_else(|| lerr(E_BOUND_OVERFLOW, "unbounded"))?,
        )
        .map_err(|_| lerr(E_BOUND_OVERFLOW, "hi ovf"))?
    };
    check_inclusive_step_sum(hi, 0)
        .map_err(|e| map_window_core_err(e, 1, "hi u64", E_LINKED_STACK_BUDGET_EXCEEDED))?;
    Ok(())
}
fn verify_nested_bound_dominates(
    root_domain: &InputDomain,
    declared: &ProvenBound,
    recomputed: &BoundExpr,
) -> Result<(), LinkedAdmissionError> {
    declared.expr().validate_vars_declared(root_domain)?;
    recomputed.validate_vars_declared(root_domain)?;
    ensure!(
        prove_expr_dominates(root_domain, declared.expr(), recomputed, 0)?,
        lerr(
            E_LINKED_TRANSITIVE_INCOMPATIBLE,
            "nested bound not dominating"
        )
    );
    let bounded: Vec<_> = root_domain
        .params
        .iter()
        .filter_map(|(k, r)| r.max.map(|hi| (k, r.min, hi)))
        .collect();
    if bounded.len() == root_domain.params.len() && bounded.len() <= MAX_CORNER_CHECK_VARS {
        for mask in 0..(1usize << bounded.len()) {
            let pt: BTreeMap<_, _> = bounded
                .iter()
                .enumerate()
                .map(|(b, &(k, lo, hi))| (k.clone(), if ((mask >> b) & 1) == 0 { lo } else { hi }))
                .collect();
            ensure!(
                declared.eval_u64(&pt)? >= recomputed.eval_u64(&pt)?,
                lerr(E_LINKED_TRANSITIVE_INCOMPATIBLE, "corner fail")
            );
        }
    }
    Ok(())
}
fn map_leakage_core_err(err: AdmissionCoreError, detail: &'static str) -> LinkedAdmissionError {
    lerr(
        if matches!(err, AdmissionCoreError::LeakageObserverMismatch) {
            E_LINKED_LEAKAGE_OBSERVER_MISMATCH
        } else {
            E_LINKED_LEAKAGE_POLICY_WEAKENED
        },
        detail,
    )
}
fn map_window_core_err(
    err: LinkedWindowError,
    depth: usize,
    detail: &'static str,
    stack_code: &'static str,
) -> LinkedAdmissionError {
    lerr(
        match err {
            LinkedWindowError::OutsideParentWindow => {
                if depth > 1 {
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
            | LinkedWindowError::StepPlaceholderSentinel => E_BOUND_OVERFLOW,
            LinkedWindowError::StackBudgetExceeded => stack_code,
        },
        detail,
    )
}
