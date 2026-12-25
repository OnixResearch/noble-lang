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
pub_strs!(
    LINKED_CALLEE_BINDING_DIGEST_DOMAIN = "noble-linked-callee-binding/v1",
    LINKED_ADMISSION_DIGEST_DOMAIN = "noble-linked-admission-graph/v1",
    LINKED_ADMISSION_BUNDLE_DIGEST_DOMAIN = "noble-linked-admission-bundle/v1",
);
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
const E_TR: &str = E_LINKED_TRANSITIVE_INCOMPATIBLE;
const E_PM: &str = E_LINKED_PLACEMENT_MISMATCH;
const E_LP: &str = E_LINKED_LEAKAGE_POLICY_WEAKENED;
const E_CM: &str = E_LINKED_CONTRACT_MISMATCH;
const E_SB: &str = E_LINKED_STACK_BUDGET_EXCEEDED;
const E_SUB: &str = E_LINKED_CALLEE_SUBSTITUTION;
const E_ID: &str = E_LINKED_INVALID_IDENTIFIER;
define_coded_error!(LinkedAdmissionError, fn lerr);
use LinkedAdmissionError as LAE;
macro_rules! lchk {
    ($cond:expr, $c:expr, $m:expr) => {
        ensure!($cond, lerr($c, $m))
    };
}
macro_rules! impl_from_err {
    ($($t:ty),+ $(,)?) => {
        $(impl From<$t> for LAE {
            fn from(e: $t) -> Self { Self { code: e.code, message: e.message } }
        })+
    };
}
impl_from_err!(ResourceBoundError, AdmissionPolicyError);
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
use BuiltinCalleeKind as BK;
pub const ALL_BUILTIN_CALLEE_KINDS: [BK; 7] = [
    BK::Fnv1aHashU8,
    BK::Rfc1071CksumU8,
    BK::BytesEqAvx512,
    BK::MemEqU8,
    BK::RespIndexLfAvx512,
    BK::RespCtrlScanAvx2,
    BK::StoreWorldCallee,
];
macro_rules! kind_meta_fns {
    ($($m:ident : $t:ty = $i:tt),+ $(,)?) => {
        $(pub const fn $m(self) -> $t { Self::META[(self as usize) - 1].$i })+
    };
}
impl BuiltinCalleeKind {
    const META: [(&'static str, &'static str, u32); 7] = [
        (
            "fnv1a_hash_u8",
            "X86_64CallLinkSem.fnv1aHashU8Contract",
            ISA_MASK_BASELINE_X86_64,
        ),
        (
            "rfc1071_cksum_u8",
            "X86_64CallLinkSem.rfc1071CksumU8Contract",
            ISA_MASK_BASELINE_X86_64,
        ),
        (
            "bytes_eq_avx512",
            "X86_64CallLinkSem.bytesEqAvx512Contract",
            ISA_MASK_BASELINE_X86_64 | ISA_MASK_AVX512F | ISA_MASK_AVX512BW,
        ),
        (
            "mem_eq_u8",
            "X86_64MemEqSem.memEqU8Contract",
            ISA_MASK_BASELINE_X86_64,
        ),
        (
            "resp_index_lf_avx512",
            "X86_64CallLinkSem.respIndexLfAvx512Contract",
            ISA_PROFILE_AVX512,
        ),
        (
            "resp_ctrl_scan_avx2",
            "X86_64ContractSwapSem.byteClassScannerContract",
            ISA_PROFILE_AVX2,
        ),
        (
            "store_world_callee",
            "X86_64StoreWorldSem.storeWorldToCalleeContract",
            ISA_MASK_BASELINE_X86_64,
        ),
    ];
    pub const fn canonical_tag(self) -> u8 {
        self as u8
    }
    kind_meta_fns!(
        canonical_name: &'static str = 0,
        lean_contract_ident: &'static str = 1,
        default_required_isa_mask: u32 = 2,
    );
}
macro_rules! tagged_u8_enum {
    ($(pub enum $ty:ident { $($v:ident = $n:literal),+ $(,)? })+) => {
        $(
            #[repr(u8)]
            #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
            pub enum $ty { $($v = $n),+ }
            impl $ty {
                pub const fn canonical_tag(self) -> u8 {
                    self as u8
                }
            }
        )+
    };
}
tagged_u8_enum! {
    pub enum LinkedMemoryEffect {
        ReadOnly = 1,
        WritesOutOffsetsU64 = 2,
        WritesOutStatsU64 = 3,
        WritesStoreWorldMemory = 4,
    }
    pub enum SecrecyLabel {
        Public = 0,
        Secret = 1,
    }
    pub enum ObserverModel {
        PublicOnly = 0,
        ControlFlowAndAddress = 1,
        FullMicroarchFence = 2,
    }
}
impl_str_enum!(ObserverModel, as_str {
    PublicOnly => "public_only",
    ControlFlowAndAddress => "control_flow_and_address",
    FullMicroarchFence => "full_microarch_fence",
});
const fn rank(p: LeakagePolicyKind) -> u8 {
    p.observer_and_rank().1
}
pub_structs! {
    pub struct CallerLeakageContext {
        observer_model: ObserverModel,
        required_policy: LeakagePolicyKind,
        allow_callee_declassification: bool,
    }
    pub struct CalleeLeakageContract {
        arg_labels: Vec<SecrecyLabel>,
        output_label: SecrecyLabel,
        permitted_declassification: bool,
        observer_model: ObserverModel,
        policy_kind: LeakagePolicyKind,
        non_evasion_theorem: TheoremRef,
    }
    pub struct EntryPreconditionBinding {
        lean_def_name: String,
        nonvacuous_theorem: TheoremRef,
        pre_digest_blake3: [u8; 32],
    }
    pub struct ExecFnBinding {
        fn_name: String,
        soundness_theorem: TheoremRef,
    }
    pub struct DeclaredCallSite {
        call_insn_offset: u64,
        callee_import_id: [u8; 32],
        expected_contract_id: [u8; 32],
        expected_abi_id: [u8; 32],
        expected_target_offset: u64,
        caller_arg_labels: Option<Vec<SecrecyLabel>>,
        invocation_count: BoundExpr,
    }
    pub struct NestedCalleeLayout {
        caller_code_len: usize,
        local_frame_bytes: u64,
        local_non_call_insns: BoundExpr,
        call_sites: Vec<DeclaredCallSite>,
        leakage_context: Option<CallerLeakageContext>,
    }
    pub struct CallerLinkedSpec {
        caller_name: String,
        caller_ssa_blake3: [u8; 32],
        caller_contract_id: [u8; 32],
        caller_abi_id: [u8; 32],
        caller_spec_id: Option<[u8; 32]>,
        execution_model: ExecutionModel,
        checker_digest: [u8; 32],
        caller_frame_bytes: u64,
        max_stack_bytes: u64,
        caller_non_call_insns: BoundExpr,
        input_domain: InputDomain,
        bound_theorem_ref: String,
        caller_isa_mask: u32,
        target_isa_mask: u32,
        caller_code_len: usize,
        linked_image_bytes: Vec<u8>,
        call_sites: Vec<DeclaredCallSite>,
        leakage_context: Option<CallerLeakageContext>,
        statement_authority: ConsumerAuthorityToken,
    }
    pub struct VerifiedCallEdge {
        depth: usize,
        call_insn_offset: u64,
        resolved_global_target: u64,
        callee_import_id: [u8; 32],
        callee_contract_id: [u8; 32],
        callee_binding_blake3: [u8; 32],
        callee_kind: BK,
    }
}
macro_rules! def_spec_and_delegates {
    ($($k:ident $f:ident : $t:ty $(=> $r:ty)?),+ $(,)?) => {
        #[derive(Clone, Debug, PartialEq, Eq)]
        pub struct LinkedCalleeBindingSpec { $(pub $f: $t,)+ }
        impl ResolvedLinkedCallee {
            $(def_spec_and_delegates!(@g $k $f : $t $(=> $r)?);)+
        }
    };
    (@g copy $f:ident : $t:ty) => { pub const fn $f(&self) -> $t { self.spec.$f } };
    (@g ref $f:ident : $t:ty) => { pub fn $f(&self) -> &$t { &self.spec.$f } };
    (@g ref $f:ident : $t:ty => $r:ty) => { pub fn $f(&self) -> &$r { &self.spec.$f } };
    (@g opt $f:ident : $t:ty => $r:ty) => { pub fn $f(&self) -> Option<&$r> { self.spec.$f.as_ref() } };
}
def_spec_and_delegates!(
    copy kind: BK,
    copy arity: usize,
    ref lean_contract_ident: String => str,
    ref lean_linked_callee_ident: String => str,
    ref entry_precondition: EntryPreconditionBinding,
    copy target_offset: u64,
    ref placed_bytes: Vec<u8> => [u8],
    copy placed_bytes_blake3: [u8; 32],
    copy contract_id: [u8; 32],
    copy sw_import_id: [u8; 32],
    copy ssa_blake3: [u8; 32],
    copy memory_effect: LinkedMemoryEffect,
    copy abi_id: [u8; 32],
    ref exec_fn: ExecFnBinding,
    ref peak_stack_fn: PeakStackFnBinding,
    copy required_isa_mask: u32,
    opt leakage_contract: Option<CalleeLeakageContract> => CalleeLeakageContract,
    opt nested_layout: Option<NestedCalleeLayout> => NestedCalleeLayout,
);
impl CalleeLeakageContract {
    fn hash_into(&self, h: &mut H) {
        let Self {
            arg_labels,
            output_label,
            permitted_declassification,
            observer_model,
            policy_kind,
            non_evasion_theorem,
        } = self;
        h.list(arg_labels, |h, l| {
            h.b(l.canonical_tag());
        })
        .u(&[
            output_label.canonical_tag(),
            u8::from(*permitted_declassification),
            observer_model.canonical_tag(),
        ]);
        non_evasion_theorem.hash_labeled(h, policy_kind.as_str());
    }
}
pub fn check_call_site_leakage_compatibility(
    caller_ctx: &CallerLeakageContext,
    caller_args: &[SecrecyLabel],
    contract: &CalleeLeakageContract,
    proven: Option<&LeakagePolicyEvidence>,
) -> Result<SecrecyLabel, LAE> {
    use SecrecyLabel as SL;
    let (
        CallerLeakageContext {
            observer_model: co,
            required_policy: rp,
            allow_callee_declassification: ad,
        },
        CalleeLeakageContract {
            arg_labels: ea,
            output_label: out,
            permitted_declassification: pd,
            observer_model: eo,
            policy_kind: pk,
            non_evasion_theorem: _,
        },
    ) = (caller_ctx, contract);
    lchk!(eo == co, E_LINKED_LEAKAGE_OBSERVER_MISMATCH, "observer");
    lchk!(caller_args.len() == ea.len(), E_LP, "arity");
    for (i, (c, e)) in caller_args.iter().zip(ea).enumerate() {
        lchk!(
            !(matches!(c, SL::Secret) && matches!(e, SL::Public)),
            E_LINKED_LEAKAGE_SECRET_TO_PUBLIC,
            format!("arg {i}")
        );
    }
    let any_s = caller_args.contains(&SL::Secret) || ea.contains(&SL::Secret);
    lchk!(
        !(matches!(eo, ObserverModel::PublicOnly) && any_s)
            && rank(*pk) >= rank(*rp)
            && !(*pd && !*ad)
            && !(any_s && matches!(out, SL::Public) && !*pd),
        E_LP,
        "incompatible"
    );
    match proven {
        Some(LeakagePolicyEvidence {
            policy,
            theorem_ref: _,
        }) => {
            lchk!(
                rank(*policy) >= rank(*pk) && rank(*policy) >= rank(*rp),
                E_LP,
                "weak"
            )
        }
        None if any_s || !matches!(eo, ObserverModel::PublicOnly) => {
            return Err(lerr(E_LP, "missing evidence"));
        }
        None => {}
    }
    Ok(*out)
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
    fn validate(&self, kind: BK, ws: u64) -> Result<u64, LAE> {
        let Self::Concrete {
            fn_name: n,
            soundness_theorem: _,
            static_peak_stack_bytes: s,
        } = self
        else {
            return Err(lerr(E_LINKED_ZERO_PEAK_STACK, "fake zero"));
        };
        lchk!(
            is_ascii_graphic_ident(n)
                && !["zero", "const_zero", "fake_zero"]
                    .iter()
                    .any(|&b| n.eq_ignore_ascii_case(b))
                && !(*s == 0 && (ws > 0 || matches!(kind, BK::StoreWorldCallee))),
            E_LINKED_ZERO_PEAK_STACK,
            "bad/zero peakStackFn"
        );
        lchk!(*s != u64::MAX, E_BOUND_OVERFLOW, "u64::MAX");
        lchk!(*s >= ws, E_SB, "peak < witness");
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
    fn hash_into(&self, h: &mut H) {
        match self {
            Self::FakeZeroStub => {
                h.b(0);
            }
            Self::Concrete {
                fn_name,
                soundness_theorem,
                static_peak_stack_bytes,
            } => {
                h.b(1);
                soundness_theorem.hash_labeled(h, fn_name);
                h.u64(*static_peak_stack_bytes);
            }
        }
    }
}
sealed_record! {
    pub struct ResolvedLinkedCallee {
        raw spec: LinkedCalleeBindingSpec,
        copy static_peak_stack_bytes: u64,
        ref inclusive_bound: ProvenBound,
        ref execution_model: ExecutionModel,
        copy checker_digest: [u8; 32],
        opt callee_proven_leakage: Option<LeakagePolicyEvidence> => LeakagePolicyEvidence,
        copy callee_witness_blake3: [u8; 32],
        copy binding_blake3: [u8; 32],
    }
}
impl ResolvedLinkedCallee {
    pub fn from_callee_witness(
        w: &CallableCalleeWitness,
        spec: LinkedCalleeBindingSpec,
    ) -> Result<Self, LAE> {
        let (ids, props, em) = (w.identities(), w.properties(), w.execution_model().clone());
        let cd = ids.checker_digest;
        lchk!(
            !em.is_model_only(),
            E_ADMISSION_MODEL_ONLY_NOT_ADMITTED,
            "model-only"
        );
        lchk!(nz32(&cd), E_LINKED_CHECKER_MISMATCH, "zero checker");
        lchk!(
            is_ascii_graphic_ident(&spec.lean_contract_ident)
                && is_ascii_graphic_ident(&spec.lean_linked_callee_ident)
                && is_ascii_graphic_ident(&spec.entry_precondition.lean_def_name)
                && is_ascii_graphic_ident(&spec.exec_fn.fn_name),
            E_ID,
            "idents"
        );
        lchk!(
            nz32(&spec.entry_precondition.pre_digest_blake3),
            E_CM,
            "zero pre"
        );
        lchk!(!spec.placed_bytes.is_empty(), E_SUB, "empty");
        spec.target_offset
            .checked_add(
                u64::try_from(spec.placed_bytes.len())
                    .map_err(|_| lerr(E_BOUND_OVERFLOW, "len"))?,
            )
            .ok_or_else(|| lerr(E_PM, "target ovf"))?;
        let b3 = blake3_bytes(&spec.placed_bytes);
        lchk!(
            b3 == spec.placed_bytes_blake3 && b3 == ids.artifact_blake3,
            E_SUB,
            "hash"
        );
        lchk!(
            nz32(&spec.contract_id)
                && nz32(&spec.sw_import_id)
                && nz32(&spec.abi_id)
                && spec.ssa_blake3 == ids.source_ssa_blake3,
            E_CM,
            "ids"
        );
        let PropertyStatus::Established(ref sb) = props.final_memory.stack_bound else {
            return Err(lerr(E_LINKED_ZERO_PEAK_STACK, "stack_bound"));
        };
        let ws = eval_u64(sb.expr(), sb.input_domain(), M::Max, E_SB)?;
        let (peak, ib, cpl) = (
            spec.peak_stack_fn.validate(spec.kind, ws)?,
            w.proven_bound().clone(),
            props.leakage.clone(),
        );
        lchk!(
            ib.unit() == ResourceUnit::InclusiveNativeInstructions
                && ib.accounting_rule() == AccountingRule::InclusiveNativeInsnCount,
            E_LINKED_BOUND_WRONG_UNIT,
            "unit"
        );
        let req_isa = spec.kind.default_required_isa_mask();
        lchk!(
            (spec.required_isa_mask & req_isa) == req_isa,
            E_LINKED_ISA_INELIGIBLE,
            "ISA"
        );
        if let Some(ref lc) = spec.leakage_contract {
            lchk!(
                lc.arg_labels.len() == spec.arity
                    && (!lc.arg_labels.contains(&SecrecyLabel::Secret) || cpl.is_some()),
                E_LP,
                "leakage_contract"
            );
        }
        if let Some(ref n) = spec.nested_layout {
            lchk!(matches!(spec.kind, BK::StoreWorldCallee), E_TR, "SW only");
            lchk!(
                n.caller_code_len != 0 && n.caller_code_len <= spec.placed_bytes.len(),
                E_PM,
                "len"
            );
            n.local_non_call_insns.validate_no_placeholder()?;
            n.call_sites
                .iter()
                .try_for_each(|c| c.invocation_count.validate_no_placeholder())?;
            if let Some(ref sub) = n.leakage_context {
                let ev_r = cpl.as_ref().map(|e| rank(e.policy));
                let lc_t = spec.leakage_contract.as_ref().map(|c| {
                    (
                        c.observer_model.canonical_tag(),
                        rank(c.policy_kind),
                        c.permitted_declassification,
                    )
                });
                let (lo, lr, ld) = lc_t.unwrap_or_default();
                check_witness_leakage_coherence(
                    sub.observer_model.canonical_tag(),
                    rank(sub.required_policy),
                    sub.allow_callee_declassification,
                    ev_r.is_some(),
                    ev_r.unwrap_or(0),
                    lc_t.is_some(),
                    lo,
                    lr,
                    ld,
                )
                .map_err(|e| map_leak(e, "nested"))?;
            }
        }
        let mut out = Self {
            spec,
            static_peak_stack_bytes: peak,
            inclusive_bound: ib,
            execution_model: em,
            checker_digest: cd,
            callee_proven_leakage: cpl,
            callee_witness_blake3: w.callee_witness_blake3(),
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
                    entry_precondition:
                        EntryPreconditionBinding {
                            lean_def_name,
                            nonvacuous_theorem,
                            pre_digest_blake3,
                        },
                    target_offset,
                    placed_bytes: _,
                    placed_bytes_blake3,
                    contract_id,
                    sw_import_id,
                    ssa_blake3,
                    memory_effect,
                    abi_id,
                    exec_fn:
                        ExecFnBinding {
                            fn_name,
                            soundness_theorem,
                        },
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
        let mut h = H::dom(LINKED_CALLEE_BINDING_DIGEST_DOMAIN);
        h.u(&[kind.canonical_tag(), memory_effect.canonical_tag()])
            .u64(*arity as u64)
            .ls(lean_contract_ident)
            .ls(lean_linked_callee_ident);
        nonvacuous_theorem.hash_labeled(&mut h, lean_def_name);
        h.u(pre_digest_blake3).u64(*target_offset).bs(&[
            placed_bytes_blake3,
            contract_id,
            sw_import_id,
            ssa_blake3,
            abi_id,
        ]);
        soundness_theorem.hash_labeled(&mut h, fn_name);
        peak_stack_fn.hash_into(&mut h);
        h.u64(*static_peak_stack_bytes)
            .bs(&[
                &inclusive_bound.digest_blake3(),
                &execution_model.digest_blake3(),
                checker_digest,
            ])
            .u32(*required_isa_mask)
            .opt(leakage_contract.as_ref(), |h, lc| lc.hash_into(h))
            .opt(
                callee_proven_leakage.as_ref(),
                |h,
                 LeakagePolicyEvidence {
                     policy,
                     theorem_ref,
                 }| {
                    theorem_ref.hash_labeled(h, policy.as_str());
                },
            )
            .u(callee_witness_blake3)
            .opt(
                nested_layout.as_ref(),
                |h,
                 NestedCalleeLayout {
                     caller_code_len,
                     local_frame_bytes,
                     local_non_call_insns,
                     call_sites,
                     leakage_context,
                 }| {
                    h.u64s(&[*caller_code_len as u64, *local_frame_bytes])
                        .ls(&local_non_call_insns.to_canonical_json())
                        .opt(
                            leakage_context.as_ref(),
                            |h,
                             CallerLeakageContext {
                                 observer_model,
                                 required_policy,
                                 allow_callee_declassification,
                             }| {
                                h.u(&[
                                    observer_model.canonical_tag(),
                                    u8::from(*allow_callee_declassification),
                                ])
                                .ls(required_policy.as_str());
                            },
                        )
                        .list(
                            call_sites,
                            |h,
                             DeclaredCallSite {
                                 call_insn_offset,
                                 callee_import_id,
                                 expected_contract_id,
                                 expected_abi_id,
                                 expected_target_offset,
                                 caller_arg_labels,
                                 invocation_count,
                             }| {
                                h.u64(*call_insn_offset)
                                    .bs(&[callee_import_id, expected_contract_id, expected_abi_id])
                                    .u64(*expected_target_offset)
                                    .opt(caller_arg_labels.as_ref(), |h, ls| {
                                        h.list(ls, |h, l| {
                                            h.b(l.canonical_tag());
                                        });
                                    })
                                    .ls(&invocation_count.to_canonical_json());
                            },
                        );
                },
            )
            .fin()
    }
}
sealed_record! {
    pub struct ValidatedLinkedGraph {
        ref caller_name: String => str,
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
        ref direct_callees: Vec<ResolvedLinkedCallee> => [ResolvedLinkedCallee],
        ref transitive_topo_order: Vec<[u8; 32]> => [[u8; 32]],
        ref verified_edges: Vec<VerifiedCallEdge> => [VerifiedCallEdge],
        copy effective_isa_mask: u32,
        copy target_isa_mask: u32,
        ref composed_inclusive_bound: ProvenBound,
        copy composed_stack_bytes: u64,
        ref composed_stack_bound: ProvenBound,
        copy max_stack_bytes: u64,
        copy leakage_checked: bool,
        copy graph_blake3: [u8; 32],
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
        H::dom(LINKED_ADMISSION_DIGEST_DOMAIN)
            .ls(caller_name)
            .bs(&[caller_ssa_blake3, caller_contract_id, caller_abi_id])
            .opt32(caller_spec_id.as_ref())
            .bs(&[&execution_model.digest_blake3(), checker_digest])
            .u64(*caller_code_len as u64)
            .u(caller_code_blake3)
            .u64(*linked_image_len as u64)
            .u(linked_image_blake3)
            .list(direct_callees, |h, c| {
                h.u(&c.binding_blake3);
            })
            .list(transitive_topo_order, |h, id| {
                h.u(id);
            })
            .list(
                verified_edges,
                |h,
                 VerifiedCallEdge {
                     depth,
                     call_insn_offset,
                     resolved_global_target,
                     callee_import_id,
                     callee_contract_id,
                     callee_binding_blake3,
                     callee_kind,
                 }| {
                    h.u64s(&[*depth as u64, *call_insn_offset, *resolved_global_target])
                        .bs(&[
                            callee_import_id,
                            callee_contract_id,
                            callee_binding_blake3,
                            &[callee_kind.canonical_tag()],
                        ]);
                },
            )
            .u32(*effective_isa_mask)
            .u32(*target_isa_mask)
            .u(&composed_inclusive_bound.digest_blake3())
            .u64(*composed_stack_bytes)
            .u(&composed_stack_bound.digest_blake3())
            .u64(*max_stack_bytes)
            .b(u8::from(*leakage_checked))
            .fin()
    }
}
fn sum_terms(mut ts: Vec<BoundExpr>) -> BoundExpr {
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
        catalog: &BTreeMap<[u8; 32], ResolvedLinkedCallee>,
    ) -> Result<ValidatedLinkedGraph, LAE> {
        let CallerLinkedSpec {
            caller_name,
            caller_ssa_blake3: ssa,
            caller_contract_id,
            caller_abi_id,
            caller_spec_id,
            execution_model: model,
            checker_digest: chk,
            caller_frame_bytes,
            max_stack_bytes,
            caller_non_call_insns: non_call,
            input_domain: dom,
            bound_theorem_ref: tref,
            caller_isa_mask,
            target_isa_mask,
            caller_code_len: clen,
            linked_image_bytes: img,
            call_sites,
            leakage_context: lctx,
            statement_authority: auth,
        } = caller;
        lchk!(
            is_ascii_graphic_ident(caller_name) && is_ascii_graphic_ident(tref),
            E_ID,
            "ident"
        );
        lchk!(
            !model.is_model_only(),
            E_ADMISSION_MODEL_ONLY_NOT_ADMITTED,
            "model-only"
        );
        lchk!(nz32(chk), E_LINKED_CHECKER_MISMATCH, "checker");
        lchk!(
            auth.is_consumer_owned() && nz32(&auth.statement_blake3()),
            E_CM,
            "auth"
        );
        lchk!(*clen != 0 && *clen <= img.len(), E_PM, "clen");
        dom.validate()?;
        non_call.validate_no_placeholder()?;
        non_call.validate_vars_declared(dom)?;
        let mut ctx = DfsCtx {
            root_ssa: *ssa,
            root_model: model,
            root_chk: *chk,
            root_dom: dom,
            img,
            catalog,
            visiting: BTreeSet::from([*ssa]),
            visited: BTreeSet::new(),
            topo: Vec::new(),
            edges: Vec::new(),
            isa: *caller_isa_mask,
            leak_ok: lctx.is_some(),
        };
        let (direct_callees, terms, max_s) = verify_batch(
            &mut ctx,
            Win(1, 0, *clen, img.len()),
            non_call,
            call_sites,
            lctx.as_ref(),
            None,
            E_SB,
        )?;
        lchk!(
            (*target_isa_mask & ctx.isa) == ctx.isa,
            E_LINKED_ISA_INELIGIBLE,
            "ISA"
        );
        let ib = ProvenBound::new(
            ResourceUnit::InclusiveNativeInstructions,
            dom.clone(),
            sum_terms(terms),
            model.clone(),
            AccountingRule::InclusiveNativeInsnCount,
            tref.clone(),
        )?;
        chk_no_u64_ovf(&ib)?;
        let sb_bytes = check_composed_stack_budget(*caller_frame_bytes, max_s, *max_stack_bytes)
            .map_err(|e| map_win(e, 1, "stack", E_SB))?;
        let sb = ProvenBound::new(
            ResourceUnit::StackBytes,
            InputDomain::new("static_linked_stack", BTreeMap::new())?,
            BoundExpr::Const(sb_bytes),
            model.clone(),
            AccountingRule::StaticPeakStackBytes,
            format!("{tref}_stack"),
        )?;
        let mut g = ValidatedLinkedGraph {
            caller_name: caller_name.clone(),
            caller_ssa_blake3: *ssa,
            caller_contract_id: *caller_contract_id,
            caller_abi_id: *caller_abi_id,
            caller_spec_id: *caller_spec_id,
            execution_model: model.clone(),
            checker_digest: *chk,
            caller_code_len: *clen,
            caller_code_blake3: blake3_bytes(&img[..*clen]),
            linked_image_len: img.len(),
            linked_image_blake3: blake3_bytes(img),
            direct_callees,
            transitive_topo_order: ctx.topo,
            verified_edges: ctx.edges,
            effective_isa_mask: ctx.isa,
            target_isa_mask: *target_isa_mask,
            composed_inclusive_bound: ib,
            composed_stack_bytes: sb_bytes,
            composed_stack_bound: sb,
            max_stack_bytes: *max_stack_bytes,
            leakage_checked: ctx.leak_ok,
            graph_blake3: [0u8; 32],
        };
        g.graph_blake3 = g.compute_graph_blake3();
        Ok(g)
    }
}
sealed_record! {
    pub struct ConsumerLinkedAdmissionBundle {
        ref capability: AdmissionCapability,
        ref linked_graph: ValidatedLinkedGraph,
        copy bundle_blake3: [u8; 32],
    }
}
impl ConsumerLinkedAdmissionBundle {
    pub fn bind(cap: &AdmissionCapability, g: ValidatedLinkedGraph) -> Result<Self, LAE> {
        let ids = cap.identities();
        lchk!(
            ids.source_ssa_blake3 == g.caller_ssa_blake3
                && g.caller_spec_id.is_none_or(|s| ids.spec_id == Some(s)),
            E_CM,
            "ssa/spec"
        );
        lchk!(
            ids.artifact_blake3 == g.linked_image_blake3,
            E_SUB,
            "artifact"
        );
        lchk!(
            ids.checker_digest == g.checker_digest,
            E_LINKED_CHECKER_MISMATCH,
            "chk"
        );
        lchk!(
            cap.execution_model().effective_admitted_model()
                == g.execution_model.effective_admitted_model(),
            E_LINKED_MODEL_MISMATCH,
            "model"
        );
        lchk!(
            cap.proven_bound().unit() == ResourceUnit::InclusiveNativeInstructions
                && cap.proven_bound().digest_blake3() == g.composed_inclusive_bound.digest_blake3(),
            E_LINKED_BOUND_WRONG_UNIT,
            "bound"
        );
        lchk!(
            !matches!(cap.profile(), ReleaseProfile::SecretHandlingExecution) || g.leakage_checked,
            E_LP,
            "leakage"
        );
        let bundle_blake3 = H::dom(LINKED_ADMISSION_BUNDLE_DIGEST_DOMAIN)
            .bs(&[&cap.capability_blake3(), &g.graph_blake3])
            .fin();
        Ok(Self {
            capability: cap.clone(),
            linked_graph: g,
            bundle_blake3,
        })
    }
    pub fn to_slot_binding(&self) -> Result<AdmissionSlotBinding, LAE> {
        Ok(AdmissionSlotBinding::from_capability(&self.capability)?)
    }
    pub fn to_callable_callee_witness(&self) -> Result<CallableCalleeWitness, LAE> {
        Ok(CallableCalleeWitness::from_capability(&self.capability)?)
    }
}
pub fn decode_call_rel32_at(code: &[u8], off_u64: u64) -> Result<u64, LAE> {
    let pm = |m: &str| lerr(E_PM, m);
    let off = usize::try_from(off_u64).map_err(|_| pm("off"))?;
    let s = off
        .checked_add(5)
        .and_then(|e| code.get(off..e))
        .ok_or_else(|| pm("OOB"))?;
    ensure!(s[0] == 0xe8, pm("0xE8"));
    let disp = i32::from_le_bytes([s[1], s[2], s[3], s[4]]);
    off_u64
        .checked_add(5)
        .and_then(|pc| pc.checked_add_signed(i64::from(disp)))
        .ok_or_else(|| pm("rel32"))
}
pub fn encode_call_rel32(off: u64, tgt: u64) -> Result<[u8; 5], LAE> {
    let pc = off.checked_add(5).ok_or_else(|| lerr(E_PM, "pc"))?;
    let le = i32::try_from(i128::from(tgt) - i128::from(pc))
        .map_err(|_| lerr(E_PM, "rel32"))?
        .to_le_bytes();
    Ok([0xe8, le[0], le[1], le[2], le[3]])
}
#[derive(Clone, Copy)]
struct Win(usize, u64, usize, usize);
struct DfsCtx<'a> {
    root_ssa: [u8; 32],
    root_model: &'a ExecutionModel,
    root_chk: [u8; 32],
    root_dom: &'a InputDomain,
    img: &'a [u8],
    catalog: &'a BTreeMap<[u8; 32], ResolvedLinkedCallee>,
    visiting: BTreeSet<[u8; 32]>,
    visited: BTreeSet<[u8; 32]>,
    topo: Vec<[u8; 32]>,
    edges: Vec<VerifiedCallEdge>,
    isa: u32,
    leak_ok: bool,
}
fn verify_batch<'a>(
    ctx: &mut DfsCtx<'a>,
    w: Win,
    local_non_call: &BoundExpr,
    sites: &[DeclaredCallSite],
    enc_lctx: Option<&CallerLeakageContext>,
    sub_lctx: Option<&CallerLeakageContext>,
    stack_err: &'static str,
) -> Result<(Vec<ResolvedLinkedCallee>, Vec<BoundExpr>, u64), LAE> {
    let (mut max_s, mut offs, mut seen, mut distinct, mut terms) = (
        0u64,
        BTreeSet::new(),
        BTreeMap::new(),
        Vec::new(),
        alloc::vec![local_non_call.clone()],
    );
    for site in sites {
        lchk!(offs.insert(site.call_insn_offset), E_PM, "dup");
        let lctx = match (enc_lctx, sub_lctx) {
            (Some(enc), Some(sub)) => {
                check_nested_leakage_monotonicity(
                    enc.observer_model.canonical_tag(),
                    rank(enc.required_policy),
                    enc.allow_callee_declassification,
                    sub.observer_model.canonical_tag(),
                    rank(sub.required_policy),
                    sub.allow_callee_declassification,
                )
                .map_err(|e| map_leak(e, "mono"))?;
                Some(sub)
            }
            (Some(enc), None) => Some(enc),
            (None, sub) => sub,
        };
        let c = verify_edge(ctx, w, site, lctx)?;
        if let Some(&prior) = seen.get(&c.spec.sw_import_id) {
            lchk!(w.0 == 1 || prior == c.spec.target_offset, E_PM, "sib");
        } else {
            seen.insert(c.spec.sw_import_id, c.spec.target_offset);
            distinct.push(c.clone());
        }
        for (p, cr) in &c.inclusive_bound().input_domain().params {
            let r = ctx
                .root_dom
                .params
                .get(p)
                .ok_or_else(|| lerr(E_TR, format!("undeclared `{p}`")))?;
            lchk!(
                r.min >= cr.min && cr.max.is_none_or(|cm| r.max.is_some_and(|m| m <= cm)),
                E_TR,
                "range"
            );
        }
        if w.0 == 1 {
            site.invocation_count.validate_no_placeholder()?;
            site.invocation_count.validate_vars_declared(ctx.root_dom)?;
        }
        let cp = BoundExpr::Add(
            Box::new(BoundExpr::Const(1)),
            Box::new(c.inclusive_bound().expr().clone()),
        );
        terms.push(match &site.invocation_count {
            BoundExpr::Const(1) => cp,
            o => BoundExpr::Mul(Box::new(o.clone()), Box::new(cp)),
        });
        max_s = max_s.max(
            check_inclusive_step_sum(8, c.static_peak_stack_bytes())
                .map_err(|e| map_win(e, w.0, "stack", stack_err))?,
        );
    }
    let offsets: Vec<u64> = distinct.iter().map(|c| c.spec.target_offset).collect();
    let lens: Vec<u64> = distinct
        .iter()
        .map(|c| {
            u64::try_from(c.spec.placed_bytes.len()).map_err(|_| lerr(E_BOUND_OVERFLOW, "len"))
        })
        .collect::<Result<_, _>>()?;
    prove_nested_siblings_non_overlapping(&offsets, &lens)
        .map_err(|e| lerr(E_PM, format!("overlap: {e:?}")))?;
    Ok((distinct, terms, max_s))
}
fn verify_edge<'a>(
    ctx: &mut DfsCtx<'a>,
    Win(depth, base, code_len, win_len): Win,
    site: &DeclaredCallSite,
    enc_lctx: Option<&CallerLeakageContext>,
) -> Result<&'a ResolvedLinkedCallee, LAE> {
    let DeclaredCallSite {
        call_insn_offset,
        callee_import_id,
        expected_contract_id,
        expected_abi_id,
        expected_target_offset,
        caller_arg_labels,
        invocation_count: _,
    } = site;
    lchk!(
        depth <= MAX_LINKED_GRAPH_DEPTH && !ctx.visiting.contains(callee_import_id),
        E_LINKED_DEPENDENCY_CYCLE,
        "cycle"
    );
    let callee = ctx
        .catalog
        .get(callee_import_id)
        .ok_or_else(|| lerr(E_LINKED_MISSING_CALLEE, "missing"))?;
    let sp = &callee.spec;
    lchk!(
        sp.ssa_blake3 != ctx.root_ssa && !ctx.visiting.contains(&sp.ssa_blake3),
        E_LINKED_DEPENDENCY_CYCLE,
        "ssa"
    );
    lchk!(
        sp.sw_import_id == *callee_import_id
            && sp.contract_id == *expected_contract_id
            && sp.abi_id == *expected_abi_id,
        E_CM,
        "contract"
    );
    lchk!(
        !callee.execution_model.is_model_only(),
        E_ADMISSION_MODEL_ONLY_NOT_ADMITTED,
        "model-only"
    );
    lchk!(
        callee.execution_model.effective_admitted_model()
            == ctx.root_model.effective_admitted_model(),
        if depth == 1 {
            E_LINKED_MODEL_MISMATCH
        } else {
            E_TR
        },
        "model"
    );
    lchk!(
        callee.checker_digest == ctx.root_chk,
        if depth == 1 {
            E_LINKED_CHECKER_MISMATCH
        } else {
            E_TR
        },
        "checker"
    );
    let pm = |m: &str| lerr(E_PM, m);
    let to_u64 = |v: usize| u64::try_from(v).map_err(|_| pm("u64"));
    let to_us = |v: u64| usize::try_from(v).map_err(|_| pm("usize"));
    lchk!(
        code_len != 0 && code_len <= win_len,
        if depth > 1 {
            E_LINKED_NESTED_PLACEMENT_OUT_OF_WINDOW
        } else {
            E_PM
        },
        "code_len"
    );
    let bu = to_us(base)?;
    let (we, ce) = (
        bu.checked_add(win_len).ok_or_else(|| pm("we"))?,
        bu.checked_add(code_len).ok_or_else(|| pm("ce"))?,
    );
    let dec = decode_call_rel32_at(
        ctx.img.get(bu..ce).ok_or_else(|| pm("code"))?,
        *call_insn_offset,
    )?;
    ensure!(
        dec == *expected_target_offset
            && (depth != 1 || dec == sp.target_offset)
            && dec >= to_u64(code_len)?,
        pm("rel32")
    );
    let (gt, ce64) = (base.checked_add(dec).ok_or_else(|| pm("gt"))?, to_u64(ce)?);
    let ge = validate_callee_placement_window(
        ce64,
        to_u64(ctx.img.len())?,
        gt,
        to_u64(sp.placed_bytes.len())?,
        ce64,
        to_u64(we)?,
    )
    .map_err(|e| map_win(e, depth, "win", E_SB))?;
    let sl = ctx
        .img
        .get(to_us(gt)?..to_us(ge)?)
        .ok_or_else(|| pm("range"))?;
    lchk!(
        sl == sp.placed_bytes.as_slice() && blake3_bytes(sl) == sp.placed_bytes_blake3,
        E_SUB,
        "bytes"
    );
    if let Some(lctx) = enc_lctx {
        let al = caller_arg_labels
            .as_ref()
            .ok_or_else(|| lerr(E_LINKED_LEAKAGE_MISSING_CALLER_ARG_LABELS, "args"))?;
        let lc = sp
            .leakage_contract
            .as_ref()
            .ok_or_else(|| lerr(E_LINKED_LEAKAGE_MISSING_CALLEE_CONTRACT, "contract"))?;
        let pv = callee
            .callee_proven_leakage
            .as_ref()
            .ok_or_else(|| lerr(E_LINKED_LEAKAGE_UNPROVEN, "evidence"))?;
        check_call_site_leakage_compatibility(lctx, al, lc, Some(pv))?;
        ctx.leak_ok = true;
    } else if caller_arg_labels
        .as_ref()
        .is_some_and(|ls| ls.contains(&SecrecyLabel::Secret))
    {
        return Err(lerr(
            if sp.leakage_contract.is_none() {
                E_LINKED_LEAKAGE_SECRET_TO_PUBLIC
            } else {
                E_LP
            },
            "Secret",
        ));
    }
    ctx.isa |= sp.required_isa_mask;
    ctx.edges.push(VerifiedCallEdge {
        depth,
        call_insn_offset: *call_insn_offset,
        resolved_global_target: gt,
        callee_import_id: sp.sw_import_id,
        callee_contract_id: sp.contract_id,
        callee_binding_blake3: callee.binding_blake3,
        callee_kind: sp.kind,
    });
    ctx.visiting.insert(sp.sw_import_id);
    let nested = match sp.nested_layout {
        Some(ref n) => {
            let (_, ts, ms) = verify_batch(
                ctx,
                Win(depth + 1, gt, n.caller_code_len, sp.placed_bytes.len()),
                &n.local_non_call_insns,
                &n.call_sites,
                enc_lctx,
                n.leakage_context.as_ref(),
                E_TR,
            )?;
            check_composed_stack_budget(n.local_frame_bytes, ms, callee.static_peak_stack_bytes)
                .map_err(|e| map_win(e, depth, "nested", E_TR))?;
            verify_nested_dom(ctx.root_dom, &callee.inclusive_bound, &sum_terms(ts))
        }
        None => Ok(()),
    };
    ctx.visiting.remove(&sp.sw_import_id);
    nested?;
    if ctx.visited.insert(sp.sw_import_id) {
        ctx.topo.push(sp.sw_import_id);
    }
    Ok(callee)
}
const MAX_DOM_DEPTH: usize = 64;
const MAX_POLY_TERMS: usize = 128;
const MAX_CORNER_VARS: usize = 8;
#[derive(Clone, Copy)]
enum MonoBound {
    Min,
    Max,
}
use MonoBound as M;
fn to_poly(e: &BoundExpr) -> Option<PolyU128> {
    try_to_poly_u128(e, 0, MAX_DOM_DEPTH, MAX_POLY_TERMS)
}
fn eval_u64(expr: &BoundExpr, dom: &InputDomain, b: M, code: &'static str) -> Result<u64, LAE> {
    let v = eval_u128(expr, dom, b, 0)?.ok_or_else(|| lerr(code, "unbounded"))?;
    u64::try_from(v).map_err(|_| lerr(code, "ovf"))
}
fn eval_u128(expr: &BoundExpr, dom: &InputDomain, b: M, d: usize) -> Result<Option<u128>, LAE> {
    use BoundExpr as B;
    lchk!(d <= MAX_DOM_DEPTH, E_TR, "depth");
    let ovf = || lerr(E_BOUND_OVERFLOW, "ovf");
    let vb = |v: &str| {
        dom.params
            .get(v)
            .map(|r| match b {
                M::Min => Some(u128::from(r.min)),
                M::Max => r.max.map(u128::from),
            })
            .ok_or_else(|| lerr(E_TR, format!("undeclared `{v}`")))
    };
    let mul = |x: Option<u128>, y: Option<u128>| match (x, y) {
        (Some(0), _) | (_, Some(0)) => Ok(Some(0)),
        (Some(a), Some(c)) => a.checked_mul(c).map(Some).ok_or_else(ovf),
        _ => Ok(None),
    };
    let add = |x: Option<u128>, y: Option<u128>| match (x, y) {
        (Some(a), Some(c)) => a.checked_add(c).map(Some).ok_or_else(ovf),
        _ => Ok(None),
    };
    let lin = |c: u64, v: &str| mul(Some(u128::from(c)), vb(v)?);
    let rec = |e| eval_u128(e, dom, b, d + 1);
    match expr {
        B::Const(c) => Ok(Some(u128::from(*c))),
        B::Var(v) => vb(v),
        B::Linear { coeff, var, offset } => add(lin(*coeff, var)?, Some(u128::from(*offset))),
        B::Affine2 {
            coeff_a,
            var_a,
            coeff_b,
            var_b,
            offset,
        } => add(
            add(lin(*coeff_a, var_a)?, lin(*coeff_b, var_b)?)?,
            Some(u128::from(*offset)),
        ),
        B::Add(x, y) => add(rec(x)?, rec(y)?),
        B::Sum(xs) => xs.iter().try_fold(Some(0), |a, x| add(a, rec(x)?)),
        B::Mul(x, y) => mul(rec(x)?, rec(y)?),
        B::Max(x, y) => Ok(rec(x)?.zip(rec(y)?).map(|(p, q)| p.max(q))),
    }
}
fn eval_mono(m: &Monomial, dom: &InputDomain, b: M) -> Option<u128> {
    m.iter().try_fold(1u128, |acc, (v, &deg)| {
        let r = dom.params.get(v)?;
        let val = u128::from(match b {
            M::Min => r.min,
            M::Max => r.max?,
        });
        acc.checked_mul(val.checked_pow(deg)?)
    })
}
fn extract_aff(poly: &PolyU128, dom: &InputDomain) -> Option<(u128, Vec<u128>)> {
    let (c0, map) = try_extract_affine_u128(poly)?;
    let mut cs = alloc::vec![0u128; dom.params.len()];
    for (v, c) in map {
        cs[dom.params.keys().position(|k| k == &v)?] = c;
    }
    Some((c0, cs))
}
fn box_slices(dom: &InputDomain) -> (Vec<u64>, Vec<u64>, Vec<bool>) {
    (
        dom.params.values().map(|r| r.min).collect(),
        dom.params.values().map(|r| r.max.unwrap_or(0)).collect(),
        dom.params.values().map(|r| r.max.is_some()).collect(),
    )
}
fn prove_dom(dom: &InputDomain, decl: &BoundExpr, rec: &BoundExpr, d: usize) -> Result<bool, LAE> {
    if d > MAX_DOM_DEPTH {
        return Ok(false);
    }
    if let BoundExpr::Max(r1, r2) = rec {
        return Ok(prove_dom(dom, decl, r1, d + 1)? && prove_dom(dom, decl, r2, d + 1)?);
    }
    if let BoundExpr::Max(d1, d2) = decl {
        if prove_dom(dom, d1, rec, d + 1)? || prove_dom(dom, d2, rec, d + 1)? {
            return Ok(true);
        }
    }
    if let (Some(pd), Some(pr)) = (to_poly(decl), to_poly(rec)) {
        if let (Some((dc, dco)), Some((rc, rco))) = (extract_aff(&pd, dom), extract_aff(&pr, dom)) {
            let (mins, maxs, has_max) = box_slices(dom);
            match prove_affine_dominates_domain(dc, &dco, rc, &rco, &mins, &maxs, &has_max) {
                Ok(()) => return Ok(true),
                Err(BoundDominanceError::InvalidDomainBounds) => return Err(lerr(E_TR, "domain")),
                Err(_) => {}
            }
        } else {
            let (mut sur, mut def, mut ok) = (0u128, 0u128, true);
            for m in pd.keys().chain(pr.keys()).collect::<BTreeSet<_>>() {
                let (dm, rm) = (
                    pd.get(m).copied().unwrap_or(0),
                    pr.get(m).copied().unwrap_or(0),
                );
                if dm >= rm {
                    if let Some(t) = (dm - rm).checked_mul(eval_mono(m, dom, M::Min).unwrap_or(0)) {
                        sur = sur.saturating_add(t);
                    }
                } else if let Some(nd) = eval_mono(m, dom, M::Max)
                    .and_then(|mx| (rm - dm).checked_mul(mx))
                    .and_then(|t| def.checked_add(t))
                {
                    def = nd;
                } else {
                    ok = false;
                    break;
                }
            }
            if ok && sur >= def {
                return Ok(true);
            }
        }
    }
    Ok(eval_u128(rec, dom, M::Max, 0)?.is_some_and(|rh| {
        eval_u128(decl, dom, M::Min, 0)
            .ok()
            .flatten()
            .is_some_and(|dl| dl >= rh)
    }))
}
fn chk_no_u64_ovf(b: &ProvenBound) -> Result<(), LAE> {
    let dom = b.input_domain();
    let lo = eval_u64(b.expr(), dom, M::Min, E_BOUND_OVERFLOW)?;
    check_inclusive_step_sum(lo, 0).map_err(|e| map_win(e, 1, "lo", E_SB))?;
    let hi = if let Some((c0, cs)) = to_poly(b.expr()).and_then(|p| extract_aff(&p, dom)) {
        let (_, maxs, has_max) = box_slices(dom);
        prove_affine_no_u64_overflow(c0, &cs, &maxs, &has_max)
            .map_err(|_| lerr(E_BOUND_OVERFLOW, "affine"))?
    } else {
        eval_u64(b.expr(), dom, M::Max, E_BOUND_OVERFLOW)?
    };
    check_inclusive_step_sum(hi, 0).map_err(|e| map_win(e, 1, "hi", E_SB))?;
    Ok(())
}
fn verify_nested_dom(dom: &InputDomain, decl: &ProvenBound, rec: &BoundExpr) -> Result<(), LAE> {
    decl.expr().validate_vars_declared(dom)?;
    rec.validate_vars_declared(dom)?;
    lchk!(prove_dom(dom, decl.expr(), rec, 0)?, E_TR, "not dom");
    let bnd: Vec<_> = dom
        .params
        .iter()
        .filter_map(|(k, r)| r.max.map(|hi| (k, r.min, hi)))
        .collect();
    if bnd.len() == dom.params.len() && bnd.len() <= MAX_CORNER_VARS {
        for mask in 0..(1usize << bnd.len()) {
            let pt: BTreeMap<_, _> = bnd
                .iter()
                .enumerate()
                .map(|(i, &(k, lo, hi))| (k.clone(), if ((mask >> i) & 1) == 0 { lo } else { hi }))
                .collect();
            lchk!(decl.eval_u64(&pt)? >= rec.eval_u64(&pt)?, E_TR, "corner");
        }
    }
    Ok(())
}
fn map_leak(err: AdmissionCoreError, detail: &'static str) -> LAE {
    lerr(
        if matches!(err, AdmissionCoreError::LeakageObserverMismatch) {
            E_LINKED_LEAKAGE_OBSERVER_MISMATCH
        } else {
            E_LP
        },
        detail,
    )
}
fn map_win(err: LinkedWindowError, d: usize, detail: &'static str, sc: &'static str) -> LAE {
    use LinkedWindowError as E;
    lerr(
        match err {
            E::OutsideParentWindow => {
                if d > 1 {
                    E_LINKED_NESTED_PLACEMENT_OUT_OF_WINDOW
                } else {
                    E_PM
                }
            }
            E::EmptyCallee
            | E::InvalidWindowBounds
            | E::TargetInsideCallerCode
            | E::TargetEndOverflow
            | E::TargetExceedsLinkedImage => E_PM,
            E::StackBudgetOverflow | E::StepSumOverflow | E::StepPlaceholderSentinel => {
                E_BOUND_OVERFLOW
            }
            E::StackBudgetExceeded => sc,
        },
        detail,
    )
}
