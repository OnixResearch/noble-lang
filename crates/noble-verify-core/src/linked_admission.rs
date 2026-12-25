#![forbid(unsafe_code)]
use crate::{evidence::*, recipe::*, resource_bound::*};
use alloc::{
    boxed::Box,
    collections::{BTreeMap as M, BTreeSet as S},
    format,
    string::String,
    vec,
    vec::Vec,
};
use noble_pcc_elf_core::{admission_core::*, bound_dominance_core::*, linked_window_core::*};
macro_rules! lstrs {
    ($($a:ident : $n:ident = $v:literal),* $(,)?) => {
        $(pub const $n: &str = $v; const $a: &str = $n;)*
    };
}
lstrs!(
    D_CB: LINKED_CALLEE_BINDING_DIGEST_DOMAIN = "noble-linked-callee-binding/v1",
    D_AG: LINKED_ADMISSION_DIGEST_DOMAIN = "noble-linked-admission-graph/v1",
    D_AB: LINKED_ADMISSION_BUNDLE_DIGEST_DOMAIN = "noble-linked-admission-bundle/v1",
);
pub const MAX_LINKED_GRAPH_DEPTH: usize = 64;
macro_rules! isa_bits {
    ($($n:ident = $v:expr),+ $(,)?) => { $(pub const $n: u32 = $v;)+ };
}
isa_bits!(
    ISA_MASK_BASELINE_X86_64 = 1,
    ISA_MASK_POPCNT = 2,
    ISA_MASK_AVX2 = 4,
    ISA_MASK_BMI1 = 8,
    ISA_MASK_BMI2 = 16,
    ISA_MASK_AVX512F = 32,
    ISA_MASK_AVX512BW = 64,
    ISA_PROFILE_BASELINE_X86_64 = 1,
    ISA_PROFILE_AVX2 = 7,
    ISA_PROFILE_AVX512 = 127,
);
const ISA_B: u32 = ISA_MASK_BASELINE_X86_64;
macro_rules! lcodes {
    ($($a:ident = $c:ident),* $(,)?) => {
        $(pub const $c: &str = stringify!($c); const $a: &str = $c;)*
    };
}
lcodes!(
    E_S2P = E_LINKED_LEAKAGE_SECRET_TO_PUBLIC,
    E_OBS = E_LINKED_LEAKAGE_OBSERVER_MISMATCH,
    E_LP = E_LINKED_LEAKAGE_POLICY_WEAKENED,
    E_MAL = E_LINKED_LEAKAGE_MISSING_CALLER_ARG_LABELS,
    E_MCC = E_LINKED_LEAKAGE_MISSING_CALLEE_CONTRACT,
    E_UNP = E_LINKED_LEAKAGE_UNPROVEN,
    E_NPO = E_LINKED_NESTED_PLACEMENT_OUT_OF_WINDOW,
    E_ZPS = E_LINKED_ZERO_PEAK_STACK,
    E_CYC = E_LINKED_DEPENDENCY_CYCLE,
    E_MC = E_LINKED_MISSING_CALLEE,
    E_PM = E_LINKED_PLACEMENT_MISMATCH,
    E_SUB = E_LINKED_CALLEE_SUBSTITUTION,
    E_CM = E_LINKED_CONTRACT_MISMATCH,
    E_MM = E_LINKED_MODEL_MISMATCH,
    E_CK = E_LINKED_CHECKER_MISMATCH,
    E_ISA = E_LINKED_ISA_INELIGIBLE,
    E_SB = E_LINKED_STACK_BUDGET_EXCEEDED,
    E_TR = E_LINKED_TRANSITIVE_INCOMPATIBLE,
    E_ID = E_LINKED_INVALID_IDENTIFIER,
    E_BWU = E_LINKED_BOUND_WRONG_UNIT,
);
const E_OVF: &str = E_BOUND_OVERFLOW;
const E_MON: &str = E_ADMISSION_MODEL_ONLY_NOT_ADMITTED;
define_coded_error!(LinkedAdmissionError, fn lerr);
type LAE = LinkedAdmissionError;
type B3 = [u8; 32];
type R<T> = Result<T, LAE>;
type O<T> = Option<T>;
type V<T> = Vec<T>;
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
type Tr = TheoremRef;
type Cat = ConsumerAuthorityToken;
type Rp = ReleaseProfile;
macro_rules! lc {
    ($c:expr, $k:expr) => {
        ensure!($c, lerr($k, ""))
    };
}
macro_rules! lo {
    ($v:expr, $c:expr) => {
        match $v {
            Some(x) => x,
            None => return Err(lerr($c, "")),
        }
    };
}
fn lr<T, E>(v: Result<T, E>, c: &'static str) -> R<T> {
    v.map_err(|_| LAE::new(c, ""))
}
fn pm<T>(v: O<T>) -> R<T> {
    Ok(lo!(v, E_PM))
}
fn u64v(v: usize, c: &'static str) -> R<u64> {
    lr(u64::try_from(v), c)
}
fn usv(v: u64) -> R<usize> {
    lr(usize::try_from(v), E_PM)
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
            97,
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
    pub enum SecrecyLabel { Public = 0, Secret = 1 }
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
        arg_labels: V<Sl>,
        output_label: Sl,
        permitted_declassification: bool,
        observer_model: Om,
        policy_kind: Lpk,
        non_evasion_theorem: Tr,
    }
    pub struct EntryPreconditionBinding {
        lean_def_name: String,
        nonvacuous_theorem: Tr,
        pre_digest_blake3: B3,
    }
    pub struct ExecFnBinding { fn_name: String, soundness_theorem: Tr }
    pub struct DeclaredCallSite {
        call_insn_offset: u64,
        callee_import_id: B3,
        expected_contract_id: B3,
        expected_abi_id: B3,
        expected_target_offset: u64,
        caller_arg_labels: O<V<Sl>>,
        invocation_count: Be,
    }
    pub struct NestedCalleeLayout {
        caller_code_len: usize,
        local_frame_bytes: u64,
        local_non_call_insns: Be,
        call_sites: V<Dcs>,
        leakage_context: O<Ctx>,
    }
    pub struct CallerLinkedSpec {
        caller_name: String,
        caller_ssa_blake3: B3,
        caller_contract_id: B3,
        caller_abi_id: B3,
        caller_spec_id: O<B3>,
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
        linked_image_bytes: V<u8>,
        call_sites: V<Dcs>,
        leakage_context: O<Ctx>,
        statement_authority: Cat,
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
    (@g opt $f:ident : $t:ty => $r:ty) => { pub fn $f(&self) -> O<&$r> { self.spec.$f.as_ref() } };
}
def_spec_and_delegates!(
    copy kind: BK,
    copy arity: usize,
    ref lean_contract_ident: String => str,
    ref lean_linked_callee_ident: String => str,
    ref entry_precondition: Epb,
    copy target_offset: u64,
    ref placed_bytes: V<u8> => [u8],
    copy placed_bytes_blake3: B3,
    copy contract_id: B3,
    copy sw_import_id: B3,
    copy ssa_blake3: B3,
    copy memory_effect: Lme,
    copy abi_id: B3,
    ref exec_fn: Efb,
    ref peak_stack_fn: Psf,
    copy required_isa_mask: u32,
    opt leakage_contract: O<Clc> => Clc,
    opt nested_layout: O<Ncl> => Ncl,
);
fn h_sl(h: &mut H, ls: &[Sl]) {
    h.list(ls, |h, l| {
        h.b(*l as u8);
    });
}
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
        h_sl(h, al);
        h.u(&[*ol as u8, u8::from(*pd), *om as u8]);
        nt.hash_labeled(h, pk.as_str());
    }
}
pub fn check_call_site_leakage_compatibility(
    cctx: &Ctx,
    cargs: &[Sl],
    ct: &Clc,
    prov: O<&Lpe>,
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
    lc!(eo == co, E_OBS);
    lc!(cargs.len() == ea.len(), E_LP);
    for (c, e) in cargs.iter().zip(ea) {
        lc!(!(matches!(c, Sl::Secret) && matches!(e, Sl::Public)), E_S2P);
    }
    let any_s = cargs.contains(&Sl::Secret) || ea.contains(&Sl::Secret);
    lc!(
        !(matches!(eo, Om::PublicOnly) && any_s)
            && rank(*pk) >= rank(*rp)
            && !(*pd && !*ad)
            && !(any_s && matches!(out, Sl::Public) && !*pd),
        E_LP
    );
    match prov {
        Some(Lpe {
            policy: p,
            theorem_ref: _,
        }) => lc!(rank(*p) >= rank(*pk) && rank(*p) >= rank(*rp), E_LP),
        None if any_s || !matches!(eo, Om::PublicOnly) => return Err(lerr(E_LP, "")),
        None => {}
    }
    Ok(*out)
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PeakStackFnBinding {
    Concrete {
        fn_name: String,
        soundness_theorem: Tr,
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
            return Err(lerr(E_ZPS, ""));
        };
        lc!(
            is_ascii_graphic_ident(n)
                && !["zero", "const_zero", "fake_zero"]
                    .iter()
                    .any(|&b| n.eq_ignore_ascii_case(b))
                && !(*s == 0 && (ws > 0 || matches!(k, BK::StoreWorldCallee))),
            E_ZPS
        );
        lc!(*s != u64::MAX, E_OVF);
        lc!(*s >= ws, E_SB);
        Ok(*s)
    }
    pub const fn static_peak_stack_bytes(&self) -> O<u64> {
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
        opt callee_proven_leakage: O<Lpe> => Lpe,
        copy callee_witness_blake3: B3,
        copy binding_blake3: B3,
    }
}
impl Rlc {
    pub fn from_callee_witness(w: &Ccw, spec: Lbs) -> R<Self> {
        let (ids, props, em, s) = (
            w.identities(),
            w.properties(),
            w.execution_model().clone(),
            &spec,
        );
        let cd = ids.checker_digest;
        lc!(!em.is_model_only(), E_MON);
        lc!(nz32(&cd), E_CK);
        lc!(
            [
                &s.lean_contract_ident,
                &s.lean_linked_callee_ident,
                &s.entry_precondition.lean_def_name,
                &s.exec_fn.fn_name,
            ]
            .iter()
            .all(|x| is_ascii_graphic_ident(x)),
            E_ID
        );
        lc!(
            [
                &s.entry_precondition.pre_digest_blake3,
                &s.contract_id,
                &s.sw_import_id,
                &s.abi_id,
            ]
            .iter()
            .all(|x| nz32(x))
                && s.ssa_blake3 == ids.source_ssa_blake3,
            E_CM
        );
        lc!(!s.placed_bytes.is_empty(), E_SUB);
        pm(s.target_offset
            .checked_add(u64v(s.placed_bytes.len(), E_OVF)?))?;
        let b3 = blake3_bytes(&s.placed_bytes);
        lc!(
            b3 == s.placed_bytes_blake3 && b3 == ids.artifact_blake3,
            E_SUB
        );
        let sb = lo!(props.final_memory.stack_bound.as_established(), E_ZPS);
        let ws = eval_u64(sb.expr(), sb.input_domain(), MB::Max, E_SB)?;
        let (peak, ib, cpl) = (
            s.peak_stack_fn.validate(s.kind, ws)?,
            w.proven_bound().clone(),
            props.leakage.clone(),
        );
        lc!(
            ib.unit() == ResourceUnit::InclusiveNativeInstructions
                && ib.accounting_rule() == AccountingRule::InclusiveNativeInsnCount,
            E_BWU
        );
        let rq = s.kind.default_required_isa_mask();
        lc!((s.required_isa_mask & rq) == rq, E_ISA);
        if let Some(ref c) = s.leakage_contract {
            lc!(
                c.arg_labels.len() == s.arity
                    && (!c.arg_labels.contains(&Sl::Secret) || cpl.is_some()),
                E_LP
            );
        }
        if let Some(ref n) = s.nested_layout {
            lc!(matches!(s.kind, BK::StoreWorldCallee), E_TR);
            lc!(
                n.caller_code_len != 0 && n.caller_code_len <= s.placed_bytes.len(),
                E_PM
            );
            n.local_non_call_insns.validate_no_placeholder()?;
            n.call_sites
                .iter()
                .try_for_each(|c| c.invocation_count.validate_no_placeholder())?;
            if let Some(ref sub) = n.leakage_context {
                let er = cpl.as_ref().map(|e| rank(e.policy));
                let lt = s.leakage_contract.as_ref().map(|c| {
                    (
                        c.observer_model as u8,
                        rank(c.policy_kind),
                        c.permitted_declassification,
                    )
                });
                let (lo_, lr_, ld) = lt.unwrap_or_default();
                check_witness_leakage_coherence(
                    sub.observer_model as u8,
                    rank(sub.required_policy),
                    sub.allow_callee_declassification,
                    er.is_some(),
                    er.unwrap_or(0),
                    lt.is_some(),
                    lo_,
                    lr_,
                    ld,
                )
                .map_err(map_leak)?;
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
                    arity: a,
                    lean_contract_ident: lc,
                    lean_linked_callee_ident: ll,
                    entry_precondition:
                        Epb {
                            lean_def_name: ld,
                            nonvacuous_theorem: nv,
                            pre_digest_blake3: pd,
                        },
                    target_offset: to,
                    placed_bytes: _,
                    placed_bytes_blake3: pb,
                    contract_id: ci,
                    sw_import_id: si,
                    ssa_blake3: ss,
                    memory_effect: me,
                    abi_id: ab,
                    exec_fn:
                        Efb {
                            fn_name: f,
                            soundness_theorem: st,
                        },
                    peak_stack_fn: ps,
                    required_isa_mask: ri,
                    leakage_contract: lkc,
                    nested_layout: nl,
                },
            static_peak_stack_bytes: sp,
            inclusive_bound: ib,
            execution_model: em,
            checker_digest: cd,
            callee_proven_leakage: cp,
            callee_witness_blake3: cw,
            binding_blake3: _,
        } = self;
        let mut h = H::dom(D_CB);
        h.u(&[*k as u8, *me as u8]).u64(*a as u64).ls(lc).ls(ll);
        nv.hash_labeled(&mut h, ld);
        h.u(pd).u64(*to).bs(&[pb, ci, si, ss, ab]);
        st.hash_labeled(&mut h, f);
        ps.hash_into(&mut h);
        h.u64(*sp)
            .bs(&[&ib.digest_blake3(), &em.digest_blake3(), cd])
            .u32(*ri)
            .opt(lkc.as_ref(), |h, x| x.hash_into(h))
            .opt(
                cp.as_ref(),
                |h,
                 Lpe {
                     policy: p,
                     theorem_ref: t,
                 }| t.hash_labeled(h, p.as_str()),
            )
            .u(cw)
            .opt(
                nl.as_ref(),
                |h,
                 Ncl {
                     caller_code_len: c,
                     local_frame_bytes: lf,
                     local_non_call_insns: ln,
                     call_sites: cs,
                     leakage_context: lx,
                 }| {
                    h.u64s(&[*c as u64, *lf])
                        .ls(&ln.to_canonical_json())
                        .opt(
                            lx.as_ref(),
                            |h,
                             Ctx {
                                 observer_model: o,
                                 required_policy: r,
                                 allow_callee_declassification: d,
                             }| {
                                h.u(&[*o as u8, u8::from(*d)]).ls(r.as_str());
                            },
                        )
                        .list(
                            cs,
                            |h,
                             Dcs {
                                 call_insn_offset: o,
                                 callee_import_id: i,
                                 expected_contract_id: c,
                                 expected_abi_id: a,
                                 expected_target_offset: t,
                                 caller_arg_labels: l,
                                 invocation_count: n,
                             }| {
                                h.u64(*o)
                                    .bs(&[i, c, a])
                                    .u64(*t)
                                    .opt(l.as_ref(), |h, ls| h_sl(h, ls))
                                    .ls(&n.to_canonical_json());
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
        copy caller_spec_id: O<B3>,
        ref execution_model: Em,
        copy checker_digest: B3,
        copy caller_code_len: usize,
        copy caller_code_blake3: B3,
        copy linked_image_len: usize,
        copy linked_image_blake3: B3,
        ref direct_callees: V<Rlc> => [Rlc],
        ref transitive_topo_order: V<B3> => [B3],
        ref verified_edges: V<Vce> => [Vce],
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
            caller_name: n,
            caller_ssa_blake3: s,
            caller_contract_id: c,
            caller_abi_id: a,
            caller_spec_id: p,
            execution_model: m,
            checker_digest: d,
            caller_code_len: l,
            caller_code_blake3: cb,
            linked_image_len: il,
            linked_image_blake3: ib,
            direct_callees: dc,
            transitive_topo_order: to,
            verified_edges: ve,
            effective_isa_mask: ei,
            target_isa_mask: ti,
            composed_inclusive_bound: ci,
            composed_stack_bytes: cs,
            composed_stack_bound: ct,
            max_stack_bytes: ms,
            leakage_checked: lc,
            graph_blake3: _,
        } = self;
        H::dom(D_AG)
            .ls(n)
            .bs(&[s, c, a])
            .opt32(p.as_ref())
            .bs(&[&m.digest_blake3(), d])
            .u64(*l as u64)
            .u(cb)
            .u64(*il as u64)
            .u(ib)
            .list(dc, |h, x| {
                h.u(&x.binding_blake3);
            })
            .list(to, |h, x| {
                h.u(x);
            })
            .list(
                ve,
                |h,
                 Vce {
                     depth: d,
                     call_insn_offset: o,
                     resolved_global_target: t,
                     callee_import_id: i,
                     callee_contract_id: c,
                     callee_binding_blake3: b,
                     callee_kind: k,
                 }| {
                    h.u64s(&[*d as u64, *o, *t]).bs(&[i, c, b, &[*k as u8]]);
                },
            )
            .u32(*ei)
            .u32(*ti)
            .u(&ci.digest_blake3())
            .u64(*cs)
            .u(&ct.digest_blake3())
            .u64(*ms)
            .b(u8::from(*lc))
            .fin()
    }
}
fn sum_terms(mut ts: V<Be>) -> Be {
    if ts.len() == 1 {
        ts.remove(0)
    } else {
        Be::Sum(ts)
    }
}
pub struct ConsumerLinkedGraph;
impl ConsumerLinkedGraph {
    pub fn derive_and_bind(caller: &Cls, catalog: &M<B3, Rlc>) -> R<Vlg> {
        let Cls {
            caller_name: cn,
            caller_ssa_blake3: ss,
            caller_contract_id: ci,
            caller_abi_id: ab,
            caller_spec_id: sp,
            execution_model: m,
            checker_digest: ck,
            caller_frame_bytes: fb,
            max_stack_bytes: ms,
            caller_non_call_insns: nc,
            input_domain: dm,
            bound_theorem_ref: tr,
            caller_isa_mask: im,
            target_isa_mask: tm,
            caller_code_len: cl,
            linked_image_bytes: ig,
            call_sites: cs,
            leakage_context: lx,
            statement_authority: au,
        } = caller;
        lc!(
            is_ascii_graphic_ident(cn) && is_ascii_graphic_ident(tr),
            E_ID
        );
        lc!(!m.is_model_only(), E_MON);
        lc!(nz32(ck), E_CK);
        lc!(au.is_consumer_owned() && nz32(&au.statement_blake3()), E_CM);
        lc!(*cl != 0 && *cl <= ig.len(), E_PM);
        dm.validate()?;
        nc.validate_no_placeholder()?;
        nc.validate_vars_declared(dm)?;
        let mut ctx = DfsCtx {
            rssa: *ss,
            rmod: m,
            rchk: *ck,
            rdom: dm,
            img: ig,
            cat: catalog,
            ing: S::from([*ss]),
            vis: S::new(),
            topo: V::new(),
            edges: V::new(),
            isa: *im,
            lok: lx.is_some(),
        };
        let (dc, ts, msk) = verify_batch(
            &mut ctx,
            Win(1, 0, *cl, ig.len()),
            nc,
            cs,
            lx.as_ref(),
            None,
            E_SB,
        )?;
        lc!((*tm & ctx.isa) == ctx.isa, E_ISA);
        let ib = Pb::new(
            ResourceUnit::InclusiveNativeInstructions,
            dm.clone(),
            sum_terms(ts),
            m.clone(),
            AccountingRule::InclusiveNativeInsnCount,
            tr.clone(),
        )?;
        chk_no_u64_ovf(&ib)?;
        let sbb = check_composed_stack_budget(*fb, msk, *ms).map_err(|e| map_win(e, 1, E_SB))?;
        let sb = Pb::new(
            ResourceUnit::StackBytes,
            Id::new("static_linked_stack", M::new())?,
            Be::Const(sbb),
            m.clone(),
            AccountingRule::StaticPeakStackBytes,
            format!("{tr}_stack"),
        )?;
        let mut g = Vlg {
            caller_name: cn.clone(),
            caller_ssa_blake3: *ss,
            caller_contract_id: *ci,
            caller_abi_id: *ab,
            caller_spec_id: *sp,
            execution_model: m.clone(),
            checker_digest: *ck,
            caller_code_len: *cl,
            caller_code_blake3: blake3_bytes(&ig[..*cl]),
            linked_image_len: ig.len(),
            linked_image_blake3: blake3_bytes(ig),
            direct_callees: dc,
            transitive_topo_order: ctx.topo,
            verified_edges: ctx.edges,
            effective_isa_mask: ctx.isa,
            target_isa_mask: *tm,
            composed_inclusive_bound: ib,
            composed_stack_bytes: sbb,
            composed_stack_bound: sb,
            max_stack_bytes: *ms,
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
        lc!(
            ids.source_ssa_blake3 == g.caller_ssa_blake3
                && g.caller_spec_id.is_none_or(|s| ids.spec_id == Some(s)),
            E_CM
        );
        lc!(ids.artifact_blake3 == g.linked_image_blake3, E_SUB);
        lc!(ids.checker_digest == g.checker_digest, E_CK);
        lc!(
            cap.execution_model().effective_admitted_model()
                == g.execution_model.effective_admitted_model(),
            E_MM
        );
        lc!(
            cap.proven_bound().unit() == ResourceUnit::InclusiveNativeInstructions
                && cap.proven_bound().digest_blake3() == g.composed_inclusive_bound.digest_blake3(),
            E_BWU
        );
        lc!(
            !matches!(cap.profile(), Rp::SecretHandlingExecution) || g.leakage_checked,
            E_LP
        );
        let bundle_blake3 = H::dom(D_AB)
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
    let o = usv(o64)?;
    let s = pm(o.checked_add(5).and_then(|e| code.get(o..e)))?;
    lc!(s[0] == 0xe8, E_PM);
    let d = i32::from_le_bytes([s[1], s[2], s[3], s[4]]);
    pm(o64
        .checked_add(5)
        .and_then(|pc| pc.checked_add_signed(i64::from(d))))
}
pub fn encode_call_rel32(off: u64, tgt: u64) -> R<[u8; 5]> {
    let pc = pm(off.checked_add(5))?;
    let l = lr(i32::try_from(i128::from(tgt) - i128::from(pc)), E_PM)?.to_le_bytes();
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
    cat: &'a M<B3, Rlc>,
    ing: S<B3>,
    vis: S<B3>,
    topo: V<B3>,
    edges: V<Vce>,
    isa: u32,
    lok: bool,
}
fn verify_batch<'a>(
    ctx: &mut DfsCtx<'a>,
    w: Win,
    lnc: &Be,
    sites: &[Dcs],
    el: O<&Ctx>,
    sl: O<&Ctx>,
    serr: &'static str,
) -> R<(V<Rlc>, V<Be>, u64)> {
    let (mut ms, mut offs, mut seen, mut dist, mut ts) =
        (0u64, S::new(), M::new(), V::new(), vec![lnc.clone()]);
    for site in sites {
        lc!(offs.insert(site.call_insn_offset), E_PM);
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
                .map_err(map_leak)?;
                Some(s)
            }
            (Some(e), None) => Some(e),
            (None, s) => s,
        };
        let c = verify_edge(ctx, w, site, lctx)?;
        if let Some(&prior) = seen.get(&c.spec.sw_import_id) {
            lc!(w.0 == 1 || prior == c.spec.target_offset, E_PM);
        } else {
            seen.insert(c.spec.sw_import_id, c.spec.target_offset);
            dist.push(c.clone());
        }
        for (p, cr) in &c.inclusive_bound().input_domain().params {
            let r = lo!(ctx.rdom.params.get(p), E_TR);
            lc!(
                r.min >= cr.min && cr.max.is_none_or(|cm| r.max.is_some_and(|m| m <= cm)),
                E_TR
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
                .map_err(|e| map_win(e, w.0, serr))?,
        );
    }
    let (mut ov, mut lv) = (V::with_capacity(dist.len()), V::with_capacity(dist.len()));
    for c in &dist {
        ov.push(c.spec.target_offset);
        lv.push(u64v(c.spec.placed_bytes.len(), E_OVF)?);
    }
    lr(prove_nested_siblings_non_overlapping(&ov, &lv), E_PM)?;
    Ok((dist, ts, ms))
}
fn verify_edge<'a>(
    ctx: &mut DfsCtx<'a>,
    Win(d, base, cl, wl): Win,
    site: &Dcs,
    el: O<&Ctx>,
) -> R<&'a Rlc> {
    let Dcs {
        call_insn_offset: o,
        callee_import_id: i,
        expected_contract_id: ec,
        expected_abi_id: ea,
        expected_target_offset: et,
        caller_arg_labels: al,
        invocation_count: _,
    } = site;
    lc!(d <= MAX_LINKED_GRAPH_DEPTH && !ctx.ing.contains(i), E_CYC);
    let c = lo!(ctx.cat.get(i), E_MC);
    let sp = &c.spec;
    lc!(
        sp.ssa_blake3 != ctx.rssa && !ctx.ing.contains(&sp.ssa_blake3),
        E_CYC
    );
    lc!(
        sp.sw_import_id == *i && sp.contract_id == *ec && sp.abi_id == *ea,
        E_CM
    );
    lc!(!c.execution_model.is_model_only(), E_MON);
    lc!(
        c.execution_model.effective_admitted_model() == ctx.rmod.effective_admitted_model(),
        if d == 1 { E_MM } else { E_TR }
    );
    lc!(
        c.checker_digest == ctx.rchk,
        if d == 1 { E_CK } else { E_TR }
    );
    lc!(cl != 0 && cl <= wl, if d > 1 { E_NPO } else { E_PM });
    let (bu, u) = (usv(base)?, |v| u64v(v, E_PM));
    let (we, ce) = (pm(bu.checked_add(wl))?, pm(bu.checked_add(cl))?);
    let dec = decode_call_rel32_at(pm(ctx.img.get(bu..ce))?, *o)?;
    lc!(
        dec == *et && (d != 1 || dec == sp.target_offset) && dec >= u(cl)?,
        E_PM
    );
    let (gt, ce64) = (pm(base.checked_add(dec))?, u(ce)?);
    let ge = validate_callee_placement_window(
        ce64,
        u(ctx.img.len())?,
        gt,
        u(sp.placed_bytes.len())?,
        ce64,
        u(we)?,
    )
    .map_err(|e| map_win(e, d, E_SB))?;
    let sl = pm(ctx.img.get(usv(gt)?..usv(ge)?))?;
    lc!(
        sl == sp.placed_bytes.as_slice() && blake3_bytes(sl) == sp.placed_bytes_blake3,
        E_SUB
    );
    if let Some(lctx) = el {
        check_call_site_leakage_compatibility(
            lctx,
            lo!(al.as_ref(), E_MAL),
            lo!(sp.leakage_contract.as_ref(), E_MCC),
            Some(lo!(c.callee_proven_leakage.as_ref(), E_UNP)),
        )?;
        ctx.lok = true;
    } else if al.as_ref().is_some_and(|ls| ls.contains(&Sl::Secret)) {
        return Err(lerr(
            if sp.leakage_contract.is_none() {
                E_S2P
            } else {
                E_LP
            },
            "",
        ));
    }
    ctx.isa |= sp.required_isa_mask;
    ctx.edges.push(Vce {
        depth: d,
        call_insn_offset: *o,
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
                .map_err(|e| map_win(e, d, E_TR))?;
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
enum MB {
    Min,
    Max,
}
fn to_poly(e: &Be) -> O<PolyU128> {
    try_to_poly_u128(e, 0, MAX_DOM_DEPTH, MAX_POLY_TERMS)
}
fn eval_u64(e: &Be, dom: &Id, b: MB, c: &'static str) -> R<u64> {
    lr(u64::try_from(lo!(eval_u128(e, dom, b, 0)?, c)), c)
}
fn eval_u128(e: &Be, dom: &Id, b: MB, d: usize) -> R<O<u128>> {
    lc!(d <= MAX_DOM_DEPTH, E_TR);
    let vb = |v: &str| {
        Ok(lo!(
            dom.params.get(v).map(|r| match b {
                MB::Min => Some(u128::from(r.min)),
                MB::Max => r.max.map(u128::from),
            }),
            E_TR
        ))
    };
    let op = |x: O<u128>, y: O<u128>, f: fn(u128, u128) -> O<u128>| {
        x.zip(y)
            .map(|(a, c)| lr(f(a, c).ok_or(()), E_OVF))
            .transpose()
    };
    let mul = |x, y| match (x, y) {
        (Some(0), _) | (_, Some(0)) => Ok(Some(0)),
        _ => op(x, y, u128::checked_mul),
    };
    let add = |x, y| op(x, y, u128::checked_add);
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
fn eval_mono(m: &Monomial, dom: &Id, b: MB) -> O<u128> {
    m.iter().try_fold(1u128, |acc, (v, &deg)| {
        let r = dom.params.get(v)?;
        let val = u128::from(match b {
            MB::Min => r.min,
            MB::Max => r.max?,
        });
        acc.checked_mul(val.checked_pow(deg)?)
    })
}
fn extract_aff(poly: &PolyU128, dom: &Id) -> O<(u128, V<u128>)> {
    let (c0, map) = try_extract_affine_u128(poly)?;
    let mut cs = vec![0u128; dom.params.len()];
    for (v, c) in map {
        cs[dom.params.keys().position(|k| k == &v)?] = c;
    }
    Some((c0, cs))
}
fn box_slices(dom: &Id) -> (V<u64>, V<u64>, V<bool>) {
    let n = dom.params.len();
    let (mut mn, mut mx, mut hm) = (
        V::with_capacity(n),
        V::with_capacity(n),
        V::with_capacity(n),
    );
    for r in dom.params.values() {
        mn.push(r.min);
        mx.push(r.max.unwrap_or(0));
        hm.push(r.max.is_some());
    }
    (mn, mx, hm)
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
                Err(BoundDominanceError::InvalidDomainBounds) => return Err(lerr(E_TR, "")),
                Err(_) => {}
            }
        } else {
            let (mut sur, mut def, mut ok) = (0u128, 0u128, true);
            for m in pd.keys().chain(pr.keys()).collect::<S<_>>() {
                let (dm, rm) = (
                    pd.get(m).copied().unwrap_or(0),
                    pr.get(m).copied().unwrap_or(0),
                );
                if dm >= rm {
                    if let Some(t) = (dm - rm).checked_mul(eval_mono(m, dom, MB::Min).unwrap_or(0))
                    {
                        sur = sur.saturating_add(t);
                    }
                } else if let Some(nd) = eval_mono(m, dom, MB::Max)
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
    Ok(eval_u128(rec, dom, MB::Max, 0)?.is_some_and(|rh| {
        eval_u128(decl, dom, MB::Min, 0)
            .ok()
            .flatten()
            .is_some_and(|dl| dl >= rh)
    }))
}
fn chk_no_u64_ovf(b: &Pb) -> R<()> {
    let dom = b.input_domain();
    let lo_ = eval_u64(b.expr(), dom, MB::Min, E_OVF)?;
    check_inclusive_step_sum(lo_, 0).map_err(|e| map_win(e, 1, E_SB))?;
    let hi = if let Some((c0, cs)) = to_poly(b.expr()).and_then(|p| extract_aff(&p, dom)) {
        let (_, maxs, hmax) = box_slices(dom);
        lr(prove_affine_no_u64_overflow(c0, &cs, &maxs, &hmax), E_OVF)?
    } else {
        eval_u64(b.expr(), dom, MB::Max, E_OVF)?
    };
    check_inclusive_step_sum(hi, 0).map_err(|e| map_win(e, 1, E_SB))?;
    Ok(())
}
fn verify_nested_dom(dom: &Id, decl: &Pb, rec: &Be) -> R<()> {
    decl.expr().validate_vars_declared(dom)?;
    rec.validate_vars_declared(dom)?;
    lc!(prove_dom(dom, decl.expr(), rec, 0)?, E_TR);
    let bnd: V<_> = dom
        .params
        .iter()
        .filter_map(|(k, r)| r.max.map(|hi| (k, r.min, hi)))
        .collect();
    if bnd.len() == dom.params.len() && bnd.len() <= MAX_CORNER_VARS {
        for mask in 0..(1usize << bnd.len()) {
            let pt: M<_, _> = bnd
                .iter()
                .enumerate()
                .map(|(i, &(k, lo_, hi))| {
                    (k.clone(), if ((mask >> i) & 1) == 0 { lo_ } else { hi })
                })
                .collect();
            lc!(decl.eval_u64(&pt)? >= rec.eval_u64(&pt)?, E_TR);
        }
    }
    Ok(())
}
fn map_leak(err: AdmissionCoreError) -> LAE {
    lerr(
        if matches!(err, AdmissionCoreError::LeakageObserverMismatch) {
            E_OBS
        } else {
            E_LP
        },
        "",
    )
}
fn map_win(err: LinkedWindowError, d: usize, sc: &'static str) -> LAE {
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
        "",
    )
}
