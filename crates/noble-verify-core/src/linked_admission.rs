#![forbid(unsafe_code)]
use crate::{evidence::*, recipe::*, resource_bound::*};
use alloc::{
    boxed::Box,
    collections::{BTreeMap as BMap, BTreeSet as BSet},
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
const ISA_B: u32 = ISA_MASK_BASELINE_X86_64;
pub const ISA_PROFILE_BASELINE_X86_64: u32 = ISA_B;
pub const ISA_PROFILE_AVX2: u32 = ISA_B | ISA_MASK_POPCNT | ISA_MASK_AVX2;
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
const E_CK: &str = E_LINKED_CHECKER_MISMATCH;
const E_OVF: &str = E_BOUND_OVERFLOW;
const E_ISA: &str = E_LINKED_ISA_INELIGIBLE;
const E_OBS: &str = E_LINKED_LEAKAGE_OBSERVER_MISMATCH;
const E_ZPS: &str = E_LINKED_ZERO_PEAK_STACK;
const E_CYC: &str = E_LINKED_DEPENDENCY_CYCLE;
const E_MON: &str = E_ADMISSION_MODEL_ONLY_NOT_ADMITTED;
const E_BWU: &str = E_LINKED_BOUND_WRONG_UNIT;
const E_S2P: &str = E_LINKED_LEAKAGE_SECRET_TO_PUBLIC;
const E_NPO: &str = E_LINKED_NESTED_PLACEMENT_OUT_OF_WINDOW;
define_coded_error!(LinkedAdmissionError, fn lerr);
type LAE = LinkedAdmissionError;
type B3 = [u8; 32];
type R<T> = Result<T, LAE>;
type Ctx = CallerLeakageContext;
type Clc = CalleeLeakageContract;
type Epb = EntryPreconditionBinding;
type Efb = ExecFnBinding;
type Dcs = DeclaredCallSite;
type Ncl = NestedCalleeLayout;
type Cls = CallerLinkedSpec;
type Vce = VerifiedCallEdge;
type Psf = PeakStackFnBinding;
type Rlc = ResolvedLinkedCallee;
type Vlg = ValidatedLinkedGraph;
type Lbs = LinkedCalleeBindingSpec;
type Lme = LinkedMemoryEffect;
type Sl = SecrecyLabel;
type Om = ObserverModel;
type Lpk = LeakagePolicyKind;
type Lpe = LeakagePolicyEvidence;
type Em = ExecutionModel;
type Pb = ProvenBound;
type Be = BoundExpr;
type Id = InputDomain;
type Ac = AdmissionCapability;
type Ccw = CallableCalleeWitness;
type Asb = AdmissionSlotBinding;
macro_rules! lchk {
    ($c:expr, $k:expr, $m:expr) => {
        ensure!($c, lerr($k, $m))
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
impl BK {
    const META: [(&'static str, &'static str, u32); 7] = [
        (
            "fnv1a_hash_u8",
            "X86_64CallLinkSem.fnv1aHashU8Contract",
            ISA_B,
        ),
        (
            "rfc1071_cksum_u8",
            "X86_64CallLinkSem.rfc1071CksumU8Contract",
            ISA_B,
        ),
        (
            "bytes_eq_avx512",
            "X86_64CallLinkSem.bytesEqAvx512Contract",
            ISA_B | ISA_MASK_AVX512F | ISA_MASK_AVX512BW,
        ),
        ("mem_eq_u8", "X86_64MemEqSem.memEqU8Contract", ISA_B),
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
            ISA_B,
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
                pub const fn canonical_tag(self) -> u8 { self as u8 }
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
const fn rank(p: Lpk) -> u8 {
    p.observer_and_rank().1
}
pub_structs! {
    pub struct CallerLeakageContext {
        observer_model: Om,
        required_policy: Lpk,
        allow_callee_declassification: bool,
    }
    pub struct CalleeLeakageContract {
        arg_labels: Vec<Sl>,
        output_label: Sl,
        permitted_declassification: bool,
        observer_model: Om,
        policy_kind: Lpk,
        non_evasion_theorem: TheoremRef,
    }
    pub struct EntryPreconditionBinding {
        lean_def_name: String,
        nonvacuous_theorem: TheoremRef,
        pre_digest_blake3: B3,
    }
    pub struct ExecFnBinding {
        fn_name: String,
        soundness_theorem: TheoremRef,
    }
    pub struct DeclaredCallSite {
        call_insn_offset: u64,
        callee_import_id: B3,
        expected_contract_id: B3,
        expected_abi_id: B3,
        expected_target_offset: u64,
        caller_arg_labels: Option<Vec<Sl>>,
        invocation_count: Be,
    }
    pub struct NestedCalleeLayout {
        caller_code_len: usize,
        local_frame_bytes: u64,
        local_non_call_insns: Be,
        call_sites: Vec<Dcs>,
        leakage_context: Option<Ctx>,
    }
    pub struct CallerLinkedSpec {
        caller_name: String,
        caller_ssa_blake3: B3,
        caller_contract_id: B3,
        caller_abi_id: B3,
        caller_spec_id: Option<B3>,
        execution_model: Em,
        checker_digest: B3,
        caller_frame_bytes: u64,
        max_stack_bytes: u64,
        caller_non_call_insns: Be,
        input_domain: Id,
        bound_theorem_ref: String,
        caller_isa_mask: u32,
        target_isa_mask: u32,
        caller_code_len: usize,
        linked_image_bytes: Vec<u8>,
        call_sites: Vec<Dcs>,
        leakage_context: Option<Ctx>,
        statement_authority: ConsumerAuthorityToken,
    }
    pub struct VerifiedCallEdge {
        depth: usize,
        call_insn_offset: u64,
        resolved_global_target: u64,
        callee_import_id: B3,
        callee_contract_id: B3,
        callee_binding_blake3: B3,
        callee_kind: BK,
    }
}
macro_rules! def_spec_and_delegates {
    ($($k:ident $f:ident : $t:ty $(=> $r:ty)?),+ $(,)?) => {
        #[derive(Clone, Debug, PartialEq, Eq)]
        pub struct LinkedCalleeBindingSpec { $(pub $f: $t,)+ }
        impl Rlc { $(def_spec_and_delegates!(@g $k $f : $t $(=> $r)?);)+ }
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
    ref entry_precondition: Epb,
    copy target_offset: u64,
    ref placed_bytes: Vec<u8> => [u8],
    copy placed_bytes_blake3: B3,
    copy contract_id: B3,
    copy sw_import_id: B3,
    copy ssa_blake3: B3,
    copy memory_effect: Lme,
    copy abi_id: B3,
    ref exec_fn: Efb,
    ref peak_stack_fn: Psf,
    copy required_isa_mask: u32,
    opt leakage_contract: Option<Clc> => Clc,
    opt nested_layout: Option<Ncl> => Ncl,
);
impl Clc {
    fn hash_into(&self, h: &mut H) {
        let Self {
            arg_labels: al,
            output_label: ol,
            permitted_declassification: pd,
            observer_model: om,
            policy_kind: pk,
            non_evasion_theorem: nt,
        } = self;
        h.list(al, |h, l| {
            h.b(*l as u8);
        })
        .u(&[*ol as u8, u8::from(*pd), *om as u8]);
        nt.hash_labeled(h, pk.as_str());
    }
}
pub fn check_call_site_leakage_compatibility(
    cctx: &Ctx,
    cargs: &[Sl],
    ct: &Clc,
    prov: Option<&Lpe>,
) -> R<Sl> {
    let (
        Ctx {
            observer_model: co,
            required_policy: rp,
            allow_callee_declassification: ad,
        },
        Clc {
            arg_labels: ea,
            output_label: out,
            permitted_declassification: pd,
            observer_model: eo,
            policy_kind: pk,
            non_evasion_theorem: _,
        },
    ) = (cctx, ct);
    lchk!(eo == co, E_OBS, "observer");
    lchk!(cargs.len() == ea.len(), E_LP, "arity");
    for (i, (c, e)) in cargs.iter().zip(ea).enumerate() {
        lchk!(
            !(matches!(c, Sl::Secret) && matches!(e, Sl::Public)),
            E_S2P,
            format!("arg {i}")
        );
    }
    let any_s = cargs.contains(&Sl::Secret) || ea.contains(&Sl::Secret);
    lchk!(
        !(matches!(eo, Om::PublicOnly) && any_s)
            && rank(*pk) >= rank(*rp)
            && !(*pd && !*ad)
            && !(any_s && matches!(out, Sl::Public) && !*pd),
        E_LP,
        "incompatible"
    );
    match prov {
        Some(Lpe {
            policy,
            theorem_ref: _,
        }) => {
            lchk!(
                rank(*policy) >= rank(*pk) && rank(*policy) >= rank(*rp),
                E_LP,
                "weak"
            );
        }
        None if any_s || !matches!(eo, Om::PublicOnly) => {
            return Err(lerr(E_LP, "missing evidence"))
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
impl Psf {
    fn validate(&self, k: BK, ws: u64) -> R<u64> {
        let Self::Concrete {
            fn_name: n,
            soundness_theorem: _,
            static_peak_stack_bytes: s,
        } = self
        else {
            return Err(lerr(E_ZPS, "fake zero"));
        };
        lchk!(
            is_ascii_graphic_ident(n)
                && !["zero", "const_zero", "fake_zero"]
                    .iter()
                    .any(|&b| n.eq_ignore_ascii_case(b))
                && !(*s == 0 && (ws > 0 || matches!(k, BK::StoreWorldCallee))),
            E_ZPS,
            "bad/zero peakStackFn"
        );
        lchk!(*s != u64::MAX, E_OVF, "u64::MAX");
        lchk!(*s >= ws, E_SB, "peak < witness");
        Ok(*s)
    }
    pub const fn static_peak_stack_bytes(&self) -> Option<u64> {
        match self {
            Self::Concrete {
                fn_name: _,
                soundness_theorem: _,
                static_peak_stack_bytes: s,
            } => Some(*s),
            Self::FakeZeroStub => None,
        }
    }
    fn hash_into(&self, h: &mut H) {
        match self {
            Self::FakeZeroStub => {
                h.b(0);
            }
            Self::Concrete {
                fn_name: n,
                soundness_theorem: t,
                static_peak_stack_bytes: s,
            } => {
                h.b(1);
                t.hash_labeled(h, n);
                h.u64(*s);
            }
        }
    }
}
sealed_record! {
    pub struct ResolvedLinkedCallee {
        raw spec: Lbs,
        copy static_peak_stack_bytes: u64,
        ref inclusive_bound: Pb,
        ref execution_model: Em,
        copy checker_digest: B3,
        opt callee_proven_leakage: Option<Lpe> => Lpe,
        copy callee_witness_blake3: B3,
        copy binding_blake3: B3,
    }
}
impl Rlc {
    pub fn from_callee_witness(w: &Ccw, spec: Lbs) -> R<Self> {
        let (ids, props, em) = (w.identities(), w.properties(), w.execution_model().clone());
        let cd = ids.checker_digest;
        lchk!(!em.is_model_only(), E_MON, "model-only");
        lchk!(nz32(&cd), E_CK, "zero checker");
        lchk!(
            [
                &spec.lean_contract_ident,
                &spec.lean_linked_callee_ident,
                &spec.entry_precondition.lean_def_name,
                &spec.exec_fn.fn_name,
            ]
            .iter()
            .all(|s| is_ascii_graphic_ident(s)),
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
            .checked_add(u64::try_from(spec.placed_bytes.len()).map_err(|_| lerr(E_OVF, "len"))?)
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
            return Err(lerr(E_ZPS, "stack_bound"));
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
            E_BWU,
            "unit"
        );
        let req_isa = spec.kind.default_required_isa_mask();
        lchk!((spec.required_isa_mask & req_isa) == req_isa, E_ISA, "ISA");
        if let Some(ref lc) = spec.leakage_contract {
            lchk!(
                lc.arg_labels.len() == spec.arity
                    && (!lc.arg_labels.contains(&Sl::Secret) || cpl.is_some()),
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
                        c.observer_model as u8,
                        rank(c.policy_kind),
                        c.permitted_declassification,
                    )
                });
                let (lo, lr, ld) = lc_t.unwrap_or_default();
                check_witness_leakage_coherence(
                    sub.observer_model as u8,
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
    fn compute_binding_blake3(&self) -> B3 {
        let Self {
            spec:
                Lbs {
                    kind: k,
                    arity: ar,
                    lean_contract_ident: lci,
                    lean_linked_callee_ident: lli,
                    entry_precondition:
                        Epb {
                            lean_def_name: ldn,
                            nonvacuous_theorem: nvt,
                            pre_digest_blake3: pdb,
                        },
                    target_offset: toff,
                    placed_bytes: _,
                    placed_bytes_blake3: pbb,
                    contract_id: cid,
                    sw_import_id: swi,
                    ssa_blake3: ssa,
                    memory_effect: me,
                    abi_id: abi,
                    exec_fn:
                        Efb {
                            fn_name: fnn,
                            soundness_theorem: sthm,
                        },
                    peak_stack_fn: psf,
                    required_isa_mask: rim,
                    leakage_contract: lc,
                    nested_layout: nl,
                },
            static_peak_stack_bytes: sps,
            inclusive_bound: ib,
            execution_model: em,
            checker_digest: cd,
            callee_proven_leakage: cpl,
            callee_witness_blake3: cwb,
            binding_blake3: _,
        } = self;
        let mut h = H::dom(LINKED_CALLEE_BINDING_DIGEST_DOMAIN);
        h.u(&[*k as u8, *me as u8]).u64(*ar as u64).ls(lci).ls(lli);
        nvt.hash_labeled(&mut h, ldn);
        h.u(pdb).u64(*toff).bs(&[pbb, cid, swi, ssa, abi]);
        sthm.hash_labeled(&mut h, fnn);
        psf.hash_into(&mut h);
        h.u64(*sps)
            .bs(&[&ib.digest_blake3(), &em.digest_blake3(), cd])
            .u32(*rim)
            .opt(lc.as_ref(), |h, x| x.hash_into(h))
            .opt(
                cpl.as_ref(),
                |h,
                 Lpe {
                     policy,
                     theorem_ref,
                 }| {
                    theorem_ref.hash_labeled(h, policy.as_str());
                },
            )
            .u(cwb)
            .opt(
                nl.as_ref(),
                |h,
                 Ncl {
                     caller_code_len: ccl,
                     local_frame_bytes: lfb,
                     local_non_call_insns: lnci,
                     call_sites: cs,
                     leakage_context: lctx,
                 }| {
                    h.u64s(&[*ccl as u64, *lfb])
                        .ls(&lnci.to_canonical_json())
                        .opt(
                            lctx.as_ref(),
                            |h,
                             Ctx {
                                 observer_model: om,
                                 required_policy: rp,
                                 allow_callee_declassification: ad,
                             }| {
                                h.u(&[*om as u8, u8::from(*ad)]).ls(rp.as_str());
                            },
                        )
                        .list(
                            cs,
                            |h,
                             Dcs {
                                 call_insn_offset: cio,
                                 callee_import_id: cii,
                                 expected_contract_id: eci,
                                 expected_abi_id: eai,
                                 expected_target_offset: eto,
                                 caller_arg_labels: cal,
                                 invocation_count: ic,
                             }| {
                                h.u64(*cio)
                                    .bs(&[cii, eci, eai])
                                    .u64(*eto)
                                    .opt(cal.as_ref(), |h, ls| {
                                        h.list(ls, |h, l| {
                                            h.b(*l as u8);
                                        });
                                    })
                                    .ls(&ic.to_canonical_json());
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
        copy caller_ssa_blake3: B3,
        copy caller_contract_id: B3,
        copy caller_abi_id: B3,
        copy caller_spec_id: Option<B3>,
        ref execution_model: Em,
        copy checker_digest: B3,
        copy caller_code_len: usize,
        copy caller_code_blake3: B3,
        copy linked_image_len: usize,
        copy linked_image_blake3: B3,
        ref direct_callees: Vec<Rlc> => [Rlc],
        ref transitive_topo_order: Vec<B3> => [B3],
        ref verified_edges: Vec<Vce> => [Vce],
        copy effective_isa_mask: u32,
        copy target_isa_mask: u32,
        ref composed_inclusive_bound: Pb,
        copy composed_stack_bytes: u64,
        ref composed_stack_bound: Pb,
        copy max_stack_bytes: u64,
        copy leakage_checked: bool,
        copy graph_blake3: B3,
    }
}
impl Vlg {
    fn compute_graph_blake3(&self) -> B3 {
        let Self {
            caller_name: cn,
            caller_ssa_blake3: ssa,
            caller_contract_id: cid,
            caller_abi_id: abi,
            caller_spec_id: sp,
            execution_model: em,
            checker_digest: cd,
            caller_code_len: ccl,
            caller_code_blake3: ccb,
            linked_image_len: lil,
            linked_image_blake3: lib,
            direct_callees: dc,
            transitive_topo_order: tto,
            verified_edges: ve,
            effective_isa_mask: eim,
            target_isa_mask: tim,
            composed_inclusive_bound: cib,
            composed_stack_bytes: csb,
            composed_stack_bound: cstb,
            max_stack_bytes: msb,
            leakage_checked: lc,
            graph_blake3: _,
        } = self;
        H::dom(LINKED_ADMISSION_DIGEST_DOMAIN)
            .ls(cn)
            .bs(&[ssa, cid, abi])
            .opt32(sp.as_ref())
            .bs(&[&em.digest_blake3(), cd])
            .u64(*ccl as u64)
            .u(ccb)
            .u64(*lil as u64)
            .u(lib)
            .list(dc, |h, c| {
                h.u(&c.binding_blake3);
            })
            .list(tto, |h, id| {
                h.u(id);
            })
            .list(
                ve,
                |h,
                 Vce {
                     depth: d,
                     call_insn_offset: cio,
                     resolved_global_target: rgt,
                     callee_import_id: cii,
                     callee_contract_id: cci,
                     callee_binding_blake3: cbb,
                     callee_kind: ck,
                 }| {
                    h.u64s(&[*d as u64, *cio, *rgt])
                        .bs(&[cii, cci, cbb, &[*ck as u8]]);
                },
            )
            .u32(*eim)
            .u32(*tim)
            .u(&cib.digest_blake3())
            .u64(*csb)
            .u(&cstb.digest_blake3())
            .u64(*msb)
            .b(u8::from(*lc))
            .fin()
    }
}
fn sum_terms(mut ts: Vec<Be>) -> Be {
    if ts.len() == 1 {
        ts.remove(0)
    } else {
        Be::Sum(ts)
    }
}
pub struct ConsumerLinkedGraph;
impl ConsumerLinkedGraph {
    pub fn derive_and_bind(caller: &Cls, catalog: &BMap<B3, Rlc>) -> R<Vlg> {
        let Cls {
            caller_name: cn,
            caller_ssa_blake3: ssa,
            caller_contract_id: cid,
            caller_abi_id: abi,
            caller_spec_id: sp,
            execution_model: model,
            checker_digest: chk,
            caller_frame_bytes: cfb,
            max_stack_bytes: msb,
            caller_non_call_insns: nc,
            input_domain: dom,
            bound_theorem_ref: tref,
            caller_isa_mask: cim,
            target_isa_mask: tim,
            caller_code_len: clen,
            linked_image_bytes: img,
            call_sites: cs,
            leakage_context: lctx,
            statement_authority: auth,
        } = caller;
        lchk!(
            is_ascii_graphic_ident(cn) && is_ascii_graphic_ident(tref),
            E_ID,
            "ident"
        );
        lchk!(!model.is_model_only(), E_MON, "model-only");
        lchk!(nz32(chk), E_CK, "checker");
        lchk!(
            auth.is_consumer_owned() && nz32(&auth.statement_blake3()),
            E_CM,
            "auth"
        );
        lchk!(*clen != 0 && *clen <= img.len(), E_PM, "clen");
        dom.validate()?;
        nc.validate_no_placeholder()?;
        nc.validate_vars_declared(dom)?;
        let mut ctx = DfsCtx {
            rssa: *ssa,
            rmod: model,
            rchk: *chk,
            rdom: dom,
            img,
            cat: catalog,
            ing: BSet::from([*ssa]),
            vis: BSet::new(),
            topo: Vec::new(),
            edges: Vec::new(),
            isa: *cim,
            lok: lctx.is_some(),
        };
        let (dc, ts, ms) = verify_batch(
            &mut ctx,
            Win(1, 0, *clen, img.len()),
            nc,
            cs,
            lctx.as_ref(),
            None,
            E_SB,
        )?;
        lchk!((*tim & ctx.isa) == ctx.isa, E_ISA, "ISA");
        let ib = Pb::new(
            ResourceUnit::InclusiveNativeInstructions,
            dom.clone(),
            sum_terms(ts),
            model.clone(),
            AccountingRule::InclusiveNativeInsnCount,
            tref.clone(),
        )?;
        chk_no_u64_ovf(&ib)?;
        let sbb = check_composed_stack_budget(*cfb, ms, *msb)
            .map_err(|e| map_win(e, 1, "stack", E_SB))?;
        let sb = Pb::new(
            ResourceUnit::StackBytes,
            Id::new("static_linked_stack", BMap::new())?,
            Be::Const(sbb),
            model.clone(),
            AccountingRule::StaticPeakStackBytes,
            format!("{tref}_stack"),
        )?;
        let mut g = Vlg {
            caller_name: cn.clone(),
            caller_ssa_blake3: *ssa,
            caller_contract_id: *cid,
            caller_abi_id: *abi,
            caller_spec_id: *sp,
            execution_model: model.clone(),
            checker_digest: *chk,
            caller_code_len: *clen,
            caller_code_blake3: blake3_bytes(&img[..*clen]),
            linked_image_len: img.len(),
            linked_image_blake3: blake3_bytes(img),
            direct_callees: dc,
            transitive_topo_order: ctx.topo,
            verified_edges: ctx.edges,
            effective_isa_mask: ctx.isa,
            target_isa_mask: *tim,
            composed_inclusive_bound: ib,
            composed_stack_bytes: sbb,
            composed_stack_bound: sb,
            max_stack_bytes: *msb,
            leakage_checked: ctx.lok,
            graph_blake3: [0u8; 32],
        };
        g.graph_blake3 = g.compute_graph_blake3();
        Ok(g)
    }
}
sealed_record! {
    pub struct ConsumerLinkedAdmissionBundle {
        ref capability: Ac,
        ref linked_graph: Vlg,
        copy bundle_blake3: B3,
    }
}
impl ConsumerLinkedAdmissionBundle {
    pub fn bind(cap: &Ac, g: Vlg) -> R<Self> {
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
        lchk!(ids.checker_digest == g.checker_digest, E_CK, "chk");
        lchk!(
            cap.execution_model().effective_admitted_model()
                == g.execution_model.effective_admitted_model(),
            E_LINKED_MODEL_MISMATCH,
            "model"
        );
        lchk!(
            cap.proven_bound().unit() == ResourceUnit::InclusiveNativeInstructions
                && cap.proven_bound().digest_blake3() == g.composed_inclusive_bound.digest_blake3(),
            E_BWU,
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
    pub fn to_slot_binding(&self) -> R<Asb> {
        Ok(Asb::from_capability(&self.capability)?)
    }
    pub fn to_callable_callee_witness(&self) -> R<Ccw> {
        Ok(Ccw::from_capability(&self.capability)?)
    }
}
pub fn decode_call_rel32_at(code: &[u8], o64: u64) -> R<u64> {
    let pm = |m: &str| lerr(E_PM, m);
    let o = usize::try_from(o64).map_err(|_| pm("off"))?;
    let s = o
        .checked_add(5)
        .and_then(|e| code.get(o..e))
        .ok_or_else(|| pm("OOB"))?;
    ensure!(s[0] == 0xe8, pm("0xE8"));
    let d = i32::from_le_bytes([s[1], s[2], s[3], s[4]]);
    o64.checked_add(5)
        .and_then(|pc| pc.checked_add_signed(i64::from(d)))
        .ok_or_else(|| pm("rel32"))
}
pub fn encode_call_rel32(off: u64, tgt: u64) -> R<[u8; 5]> {
    let pc = off.checked_add(5).ok_or_else(|| lerr(E_PM, "pc"))?;
    let l = i32::try_from(i128::from(tgt) - i128::from(pc))
        .map_err(|_| lerr(E_PM, "rel32"))?
        .to_le_bytes();
    Ok([0xe8, l[0], l[1], l[2], l[3]])
}
#[derive(Clone, Copy)]
struct Win(usize, u64, usize, usize);
struct DfsCtx<'a> {
    rssa: B3,
    rmod: &'a Em,
    rchk: B3,
    rdom: &'a Id,
    img: &'a [u8],
    cat: &'a BMap<B3, Rlc>,
    ing: BSet<B3>,
    vis: BSet<B3>,
    topo: Vec<B3>,
    edges: Vec<Vce>,
    isa: u32,
    lok: bool,
}
fn verify_batch<'a>(
    ctx: &mut DfsCtx<'a>,
    w: Win,
    lnc: &Be,
    sites: &[Dcs],
    el: Option<&Ctx>,
    sl: Option<&Ctx>,
    serr: &'static str,
) -> R<(Vec<Rlc>, Vec<Be>, u64)> {
    let (mut ms, mut offs, mut seen, mut dist, mut ts) = (
        0u64,
        BSet::new(),
        BMap::new(),
        Vec::new(),
        alloc::vec![lnc.clone()],
    );
    for site in sites {
        lchk!(offs.insert(site.call_insn_offset), E_PM, "dup");
        let lctx = match (el, sl) {
            (Some(e), Some(s)) => {
                check_nested_leakage_monotonicity(
                    e.observer_model as u8,
                    rank(e.required_policy),
                    e.allow_callee_declassification,
                    s.observer_model as u8,
                    rank(s.required_policy),
                    s.allow_callee_declassification,
                )
                .map_err(|e| map_leak(e, "mono"))?;
                Some(s)
            }
            (Some(e), None) => Some(e),
            (None, s) => s,
        };
        let c = verify_edge(ctx, w, site, lctx)?;
        if let Some(&prior) = seen.get(&c.spec.sw_import_id) {
            lchk!(w.0 == 1 || prior == c.spec.target_offset, E_PM, "sib");
        } else {
            seen.insert(c.spec.sw_import_id, c.spec.target_offset);
            dist.push(c.clone());
        }
        for (p, cr) in &c.inclusive_bound().input_domain().params {
            let r = ctx
                .rdom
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
            site.invocation_count.validate_vars_declared(ctx.rdom)?;
        }
        let cp = Be::Add(
            Box::new(Be::Const(1)),
            Box::new(c.inclusive_bound().expr().clone()),
        );
        ts.push(match &site.invocation_count {
            Be::Const(1) => cp,
            o => Be::Mul(Box::new(o.clone()), Box::new(cp)),
        });
        ms = ms.max(
            check_inclusive_step_sum(8, c.static_peak_stack_bytes())
                .map_err(|e| map_win(e, w.0, "stack", serr))?,
        );
    }
    let offs_v: Vec<u64> = dist.iter().map(|c| c.spec.target_offset).collect();
    let lens: Vec<u64> = dist
        .iter()
        .map(|c| u64::try_from(c.spec.placed_bytes.len()).map_err(|_| lerr(E_OVF, "len")))
        .collect::<R<_>>()?;
    prove_nested_siblings_non_overlapping(&offs_v, &lens)
        .map_err(|e| lerr(E_PM, format!("overlap: {e:?}")))?;
    Ok((dist, ts, ms))
}
fn verify_edge<'a>(
    ctx: &mut DfsCtx<'a>,
    Win(d, base, clen, wlen): Win,
    site: &Dcs,
    el: Option<&Ctx>,
) -> R<&'a Rlc> {
    let Dcs {
        call_insn_offset: cio,
        callee_import_id: cii,
        expected_contract_id: eci,
        expected_abi_id: eai,
        expected_target_offset: eto,
        caller_arg_labels: cal,
        invocation_count: _,
    } = site;
    lchk!(
        d <= MAX_LINKED_GRAPH_DEPTH && !ctx.ing.contains(cii),
        E_CYC,
        "cycle"
    );
    let c = ctx
        .cat
        .get(cii)
        .ok_or_else(|| lerr(E_LINKED_MISSING_CALLEE, "missing"))?;
    let sp = &c.spec;
    lchk!(
        sp.ssa_blake3 != ctx.rssa && !ctx.ing.contains(&sp.ssa_blake3),
        E_CYC,
        "ssa"
    );
    lchk!(
        sp.sw_import_id == *cii && sp.contract_id == *eci && sp.abi_id == *eai,
        E_CM,
        "contract"
    );
    lchk!(!c.execution_model.is_model_only(), E_MON, "model-only");
    lchk!(
        c.execution_model.effective_admitted_model() == ctx.rmod.effective_admitted_model(),
        if d == 1 {
            E_LINKED_MODEL_MISMATCH
        } else {
            E_TR
        },
        "model"
    );
    lchk!(
        c.checker_digest == ctx.rchk,
        if d == 1 { E_CK } else { E_TR },
        "checker"
    );
    let pm = |m: &str| lerr(E_PM, m);
    let u64v = |v: usize| u64::try_from(v).map_err(|_| pm("u64"));
    let usv = |v: u64| usize::try_from(v).map_err(|_| pm("usize"));
    lchk!(
        clen != 0 && clen <= wlen,
        if d > 1 { E_NPO } else { E_PM },
        "code_len"
    );
    let bu = usv(base)?;
    let (we, ce) = (
        bu.checked_add(wlen).ok_or_else(|| pm("we"))?,
        bu.checked_add(clen).ok_or_else(|| pm("ce"))?,
    );
    let dec = decode_call_rel32_at(ctx.img.get(bu..ce).ok_or_else(|| pm("code"))?, *cio)?;
    ensure!(
        dec == *eto && (d != 1 || dec == sp.target_offset) && dec >= u64v(clen)?,
        pm("rel32")
    );
    let (gt, ce64) = (base.checked_add(dec).ok_or_else(|| pm("gt"))?, u64v(ce)?);
    let ge = validate_callee_placement_window(
        ce64,
        u64v(ctx.img.len())?,
        gt,
        u64v(sp.placed_bytes.len())?,
        ce64,
        u64v(we)?,
    )
    .map_err(|e| map_win(e, d, "win", E_SB))?;
    let sl = ctx.img.get(usv(gt)?..usv(ge)?).ok_or_else(|| pm("range"))?;
    lchk!(
        sl == sp.placed_bytes.as_slice() && blake3_bytes(sl) == sp.placed_bytes_blake3,
        E_SUB,
        "bytes"
    );
    if let Some(lctx) = el {
        let al = cal
            .as_ref()
            .ok_or_else(|| lerr(E_LINKED_LEAKAGE_MISSING_CALLER_ARG_LABELS, "args"))?;
        let lc = sp
            .leakage_contract
            .as_ref()
            .ok_or_else(|| lerr(E_LINKED_LEAKAGE_MISSING_CALLEE_CONTRACT, "contract"))?;
        let pv = c
            .callee_proven_leakage
            .as_ref()
            .ok_or_else(|| lerr(E_LINKED_LEAKAGE_UNPROVEN, "evidence"))?;
        check_call_site_leakage_compatibility(lctx, al, lc, Some(pv))?;
        ctx.lok = true;
    } else if cal.as_ref().is_some_and(|ls| ls.contains(&Sl::Secret)) {
        return Err(lerr(
            if sp.leakage_contract.is_none() {
                E_S2P
            } else {
                E_LP
            },
            "Secret",
        ));
    }
    ctx.isa |= sp.required_isa_mask;
    ctx.edges.push(Vce {
        depth: d,
        call_insn_offset: *cio,
        resolved_global_target: gt,
        callee_import_id: sp.sw_import_id,
        callee_contract_id: sp.contract_id,
        callee_binding_blake3: c.binding_blake3,
        callee_kind: sp.kind,
    });
    ctx.ing.insert(sp.sw_import_id);
    let nested = match sp.nested_layout {
        Some(ref n) => {
            let (_, ts, ms) = verify_batch(
                ctx,
                Win(d + 1, gt, n.caller_code_len, sp.placed_bytes.len()),
                &n.local_non_call_insns,
                &n.call_sites,
                el,
                n.leakage_context.as_ref(),
                E_TR,
            )?;
            check_composed_stack_budget(n.local_frame_bytes, ms, c.static_peak_stack_bytes)
                .map_err(|e| map_win(e, d, "nested", E_TR))?;
            verify_nested_dom(ctx.rdom, &c.inclusive_bound, &sum_terms(ts))
        }
        None => Ok(()),
    };
    ctx.ing.remove(&sp.sw_import_id);
    nested?;
    if ctx.vis.insert(sp.sw_import_id) {
        ctx.topo.push(sp.sw_import_id);
    }
    Ok(c)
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
fn to_poly(e: &Be) -> Option<PolyU128> {
    try_to_poly_u128(e, 0, MAX_DOM_DEPTH, MAX_POLY_TERMS)
}
fn eval_u64(e: &Be, dom: &Id, b: M, code: &'static str) -> R<u64> {
    let v = eval_u128(e, dom, b, 0)?.ok_or_else(|| lerr(code, "unbounded"))?;
    u64::try_from(v).map_err(|_| lerr(code, "ovf"))
}
fn eval_u128(e: &Be, dom: &Id, b: M, d: usize) -> R<Option<u128>> {
    lchk!(d <= MAX_DOM_DEPTH, E_TR, "depth");
    let ovf = || lerr(E_OVF, "ovf");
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
    let rec = |x| eval_u128(x, dom, b, d + 1);
    match e {
        Be::Const(c) => Ok(Some(u128::from(*c))),
        Be::Var(v) => vb(v),
        Be::Linear { coeff, var, offset } => add(lin(*coeff, var)?, Some(u128::from(*offset))),
        Be::Affine2 {
            coeff_a: ca,
            var_a: va,
            coeff_b: cb,
            var_b: vb_,
            offset,
        } => add(
            add(lin(*ca, va)?, lin(*cb, vb_)?)?,
            Some(u128::from(*offset)),
        ),
        Be::Add(x, y) => add(rec(x)?, rec(y)?),
        Be::Sum(xs) => xs.iter().try_fold(Some(0), |a, x| add(a, rec(x)?)),
        Be::Mul(x, y) => mul(rec(x)?, rec(y)?),
        Be::Max(x, y) => Ok(rec(x)?.zip(rec(y)?).map(|(p, q)| p.max(q))),
    }
}
fn eval_mono(m: &Monomial, dom: &Id, b: M) -> Option<u128> {
    m.iter().try_fold(1u128, |acc, (v, &deg)| {
        let r = dom.params.get(v)?;
        let val = u128::from(match b {
            M::Min => r.min,
            M::Max => r.max?,
        });
        acc.checked_mul(val.checked_pow(deg)?)
    })
}
fn extract_aff(poly: &PolyU128, dom: &Id) -> Option<(u128, Vec<u128>)> {
    let (c0, map) = try_extract_affine_u128(poly)?;
    let mut cs = alloc::vec![0u128; dom.params.len()];
    for (v, c) in map {
        cs[dom.params.keys().position(|k| k == &v)?] = c;
    }
    Some((c0, cs))
}
fn box_slices(dom: &Id) -> (Vec<u64>, Vec<u64>, Vec<bool>) {
    (
        dom.params.values().map(|r| r.min).collect(),
        dom.params.values().map(|r| r.max.unwrap_or(0)).collect(),
        dom.params.values().map(|r| r.max.is_some()).collect(),
    )
}
fn prove_dom(dom: &Id, decl: &Be, rec: &Be, d: usize) -> R<bool> {
    if d > MAX_DOM_DEPTH {
        return Ok(false);
    }
    if let Be::Max(r1, r2) = rec {
        return Ok(prove_dom(dom, decl, r1, d + 1)? && prove_dom(dom, decl, r2, d + 1)?);
    }
    if let Be::Max(d1, d2) = decl {
        if prove_dom(dom, d1, rec, d + 1)? || prove_dom(dom, d2, rec, d + 1)? {
            return Ok(true);
        }
    }
    if let (Some(pd), Some(pr)) = (to_poly(decl), to_poly(rec)) {
        if let (Some((dc, dco)), Some((rc, rco))) = (extract_aff(&pd, dom), extract_aff(&pr, dom)) {
            let (mins, maxs, hmax) = box_slices(dom);
            match prove_affine_dominates_domain(dc, &dco, rc, &rco, &mins, &maxs, &hmax) {
                Ok(()) => return Ok(true),
                Err(BoundDominanceError::InvalidDomainBounds) => return Err(lerr(E_TR, "domain")),
                Err(_) => {}
            }
        } else {
            let (mut sur, mut def, mut ok) = (0u128, 0u128, true);
            for m in pd.keys().chain(pr.keys()).collect::<BSet<_>>() {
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
fn chk_no_u64_ovf(b: &Pb) -> R<()> {
    let dom = b.input_domain();
    let lo = eval_u64(b.expr(), dom, M::Min, E_OVF)?;
    check_inclusive_step_sum(lo, 0).map_err(|e| map_win(e, 1, "lo", E_SB))?;
    let hi = if let Some((c0, cs)) = to_poly(b.expr()).and_then(|p| extract_aff(&p, dom)) {
        let (_, maxs, hmax) = box_slices(dom);
        prove_affine_no_u64_overflow(c0, &cs, &maxs, &hmax).map_err(|_| lerr(E_OVF, "affine"))?
    } else {
        eval_u64(b.expr(), dom, M::Max, E_OVF)?
    };
    check_inclusive_step_sum(hi, 0).map_err(|e| map_win(e, 1, "hi", E_SB))?;
    Ok(())
}
fn verify_nested_dom(dom: &Id, decl: &Pb, rec: &Be) -> R<()> {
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
            let pt: BMap<_, _> = bnd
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
            E_OBS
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
                    E_NPO
                } else {
                    E_PM
                }
            }
            E::EmptyCallee
            | E::InvalidWindowBounds
            | E::TargetInsideCallerCode
            | E::TargetEndOverflow
            | E::TargetExceedsLinkedImage => E_PM,
            E::StackBudgetOverflow | E::StepSumOverflow | E::StepPlaceholderSentinel => E_OVF,
            E::StackBudgetExceeded => sc,
        },
        detail,
    )
}
