#![forbid(unsafe_code)]
use crate::{evidence::*, npkg_core::pub_consts, option_b_dag::t::*, recipe::*, resource_bound::*};
use alloc::{boxed::Box, format};
use noble_pcc_elf_core::{
    admission_core::*, bound_dominance_core::*, linked_window_core::*,
    tcb_parsers::linked_admission_core::verify_linked_callee_window_policy,
};
pub_strs!(
    LINKED_CALLEE_BINDING_DIGEST_DOMAIN => D_CB = "noble-linked-callee-binding/v1",
    LINKED_ADMISSION_DIGEST_DOMAIN => D_AG = "noble-linked-admission-graph/v1",
    LINKED_ADMISSION_BUNDLE_DIGEST_DOMAIN => D_AB = "noble-linked-admission-bundle/v1",
);
pub const MAX_LINKED_GRAPH_DEPTH: U = 64;
pub_consts! {
    u32:
        ISA_MASK_BASELINE_X86_64 = 1,
        ISA_MASK_POPCNT = 2,
        ISA_MASK_AVX2 = 4,
        ISA_MASK_BMI1 = 8,
        ISA_MASK_BMI2 = 16,
        ISA_MASK_AVX512F = 32,
        ISA_MASK_AVX512BW = 64,
        ISA_PROFILE_BASELINE_X86_64 = 1,
        ISA_PROFILE_AVX2 = 7,
        ISA_PROFILE_AVX512 = 127;
}
const IB: u32 = 1;
const MON: &str = E_ADMISSION_MODEL_ONLY_NOT_ADMITTED;
const OVF: &str = E_BOUND_OVERFLOW;
pub_codes!(
    E_LINKED_LEAKAGE_SECRET_TO_PUBLIC => S2P,
    E_LINKED_LEAKAGE_OBSERVER_MISMATCH => OBS,
    E_LINKED_LEAKAGE_POLICY_WEAKENED => LP,
    E_LINKED_LEAKAGE_MISSING_CALLER_ARG_LABELS => MAL,
    E_LINKED_LEAKAGE_MISSING_CALLEE_CONTRACT => MCC,
    E_LINKED_LEAKAGE_UNPROVEN => UNP,
    E_LINKED_NESTED_PLACEMENT_OUT_OF_WINDOW => NPO,
    E_LINKED_ZERO_PEAK_STACK => ZPS,
    E_LINKED_DEPENDENCY_CYCLE => CYC,
    E_LINKED_MISSING_CALLEE => MC,
    E_LINKED_PLACEMENT_MISMATCH => PM,
    E_LINKED_CALLEE_SUBSTITUTION => SUB,
    E_LINKED_CONTRACT_MISMATCH => CM,
    E_LINKED_MODEL_MISMATCH => MM,
    E_LINKED_CHECKER_MISMATCH => CK,
    E_LINKED_ISA_INELIGIBLE => ISA,
    E_LINKED_STACK_BUDGET_EXCEEDED => SB,
    E_LINKED_TRANSITIVE_INCOMPATIBLE => TR,
    E_LINKED_INVALID_IDENTIFIER => ID,
    E_LINKED_BOUND_WRONG_UNIT => BWU,
);
define_coded_error!(LinkedAdmissionError);
use {
    BoundExpr as Be, BuiltinCalleeKind as BK, CallableCalleeWitness as Ccw,
    CalleeLeakageContract as Clc, CallerLeakageContext as Ctx, DeclaredCallSite as Dcs,
    ExecutionModel as Em, InputDomain as Id, LeakagePolicyEvidence as Lpe,
    LeakagePolicyKind as Lpk, LinkedAdmissionError as E, LinkedCalleeBindingSpec as Lbs,
    NestedCalleeLayout as Ncl, ObserverModel as Om, PeakStackFnBinding as Psf, ProvenBound as Pb,
    ResolvedLinkedCallee as Rlc, SecrecyLabel as Sl, TheoremRef as Tr, ValidatedLinkedGraph as Vlg,
    VerifiedCallEdge as Vce,
};
type R<T = ()> = Result<T, E>;
fn k<T, I: ToEk<T>>(v: I, c: &'static str) -> R<T> {
    v.ek(c)
}
fn u64v(v: U, c: &'static str) -> R<u64> {
    k(u64::try_from(v), c)
}
fn usv(v: u64) -> R<U> {
    k(U::try_from(v), PM)
}
fn ok_id(s: &str) -> B {
    is_ascii_graphic_ident(s)
}
fn vnp(e: &Be) -> R {
    Ok(e.validate_no_placeholder()?)
}
fn vvd(e: &Be, d: &Id) -> R {
    Ok(e.validate_vars_declared(d)?)
}
fn mw(d: U, sc: &'static str) -> impl FnOnce(LinkedWindowError) -> E {
    move |e| map_win(e, d, sc)
}
macro_rules! impl_from_err {
    ($($t:ty),+) => {
        $(impl From<$t> for E {
            fn from(e: $t) -> Self { Self { code: e.code, message: e.message } }
        })+
    };
}
impl_from_err!(ResourceBoundError, AdmissionPolicyError);
macro_rules! def_bk {
    ($($v:ident = $n:literal => ($cn:literal, $lc:literal, $isa:expr)),+ $(,)?) => {
        der_c! {
            #[repr(u8)]
            #[derive(PartialOrd, Ord, Hash)]
            pub enum BuiltinCalleeKind { $($v = $n),+ }
        }
        pub const ALL_BUILTIN_CALLEE_KINDS: [BK; 7] = [$(BK::$v),+];
        impl BK {
            const META: [(&'static str, &'static str, u32); 7] =
                [$(($cn, concat!("X86_64", $lc, "Contract"), $isa)),+];
            cim! {
                val s;
                pub canonical_tag() -> u8 => s as u8;
                pub canonical_name() -> &'static str => Self::META[(s as U) - 1].0;
                pub lean_contract_ident() -> &'static str => Self::META[(s as U) - 1].1;
                pub default_required_isa_mask() -> u32 => Self::META[(s as U) - 1].2;
            }
        }
    };
}
def_bk!(
    Fnv1aHashU8 = 1 => ("fnv1a_hash_u8", "CallLinkSem.fnv1aHashU8", IB),
    Rfc1071CksumU8 = 2 => ("rfc1071_cksum_u8", "CallLinkSem.rfc1071CksumU8", IB),
    BytesEqAvx512 = 3 => ("bytes_eq_avx512", "CallLinkSem.bytesEqAvx512", 97),
    MemEqU8 = 4 => ("mem_eq_u8", "MemEqSem.memEqU8", IB),
    RespIndexLfAvx512 = 5 => ("resp_index_lf_avx512", "CallLinkSem.respIndexLfAvx512", 127),
    RespCtrlScanAvx2 = 6 => ("resp_ctrl_scan_avx2", "ContractSwapSem.byteClassScanner", 7),
    StoreWorldCallee = 7 => ("store_world_callee", "StoreWorldSem.storeWorldToCallee", IB),
);
macro_rules! tagged_u8_enum {
    ($(pub enum $ty:ident { $($v:ident = $n:literal),+ $(,)? })+) => {
        $(
            der_c! {
                #[repr(u8)]
                #[derive(PartialOrd, Ord, Hash)]
                pub enum $ty { $($v = $n),+ }
            }
            impl $ty {
                cim!(val s; pub canonical_tag() -> u8 => s as u8);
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
pub_tup! {
    pub struct CallerLeakageContext {
        observer_model: Om,
        required_policy: Lpk,
        allow_callee_declassification: B,
    }
    pub struct CalleeLeakageContract {
        arg_labels: V<Sl>,
        output_label: Sl,
        permitted_declassification: B,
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
        caller_code_len: U,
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
        caller_code_len: U,
        linked_image_bytes: V<u8>,
        call_sites: V<Dcs>,
        leakage_context: O<Ctx>,
        statement_authority: ConsumerAuthorityToken,
    }
    pub struct VerifiedCallEdge {
        depth: U,
        call_insn_offset: u64,
        resolved_global_target: u64,
        callee_import_id: B3,
        callee_contract_id: B3,
        callee_binding_blake3: B3,
        callee_kind: BK,
    }
}
macro_rules! def_spec_and_delegates {
    ($($k:tt $f:ident : $t:ty $(=> $r:ty)?),+ $(,)?) => {
        pub_tup! { pub struct LinkedCalleeBindingSpec { $($f: $t,)+ } }
        impl Rlc { $(def_spec_and_delegates!(@g $k $f : $t $(=> $r)?);)+ }
    };
    (@g c $f:ident : $t:ty) => { pub const fn $f(&self) -> $t { self.0.$f } };
    (@g r $f:ident : $t:ty) => { pub fn $f(&self) -> &$t { &self.0.$f } };
    (@g r $f:ident : $t:ty => $r:ty) => { pub fn $f(&self) -> &$r { &self.0.$f } };
    (@g o $f:ident : $t:ty => $r:ty) => { pub fn $f(&self) -> O<&$r> { self.0.$f.as_ref() } };
}
def_spec_and_delegates!(
    c kind: BK,
    c arity: U,
    r lean_contract_ident: String => str,
    r lean_linked_callee_ident: String => str,
    r entry_precondition: EntryPreconditionBinding,
    c target_offset: u64,
    r placed_bytes: V<u8> => [u8],
    c placed_bytes_blake3: B3,
    c contract_id: B3,
    c sw_import_id: B3,
    c ssa_blake3: B3,
    c memory_effect: LinkedMemoryEffect,
    c abi_id: B3,
    r exec_fn: ExecFnBinding,
    r peak_stack_fn: Psf,
    c required_isa_mask: u32,
    o leakage_contract: O<Clc> => Clc,
    o nested_layout: O<Ncl> => Ncl,
);
fn h_sl(h: &mut H, ls: &[Sl]) {
    h.list(ls, |h, l| {
        h.b(*l as u8);
    });
}
impl Hi for Clc {
    fn hi(&self, h: &mut H) {
        let (a, o, d, m, k, t) = self.tup();
        h_sl(h, a);
        h.u(&[*o as u8, u8::from(*d), *m as u8]).hl(k.as_str(), t);
    }
}
pub fn check_call_site_leakage_compatibility(
    cctx: &Ctx,
    cargs: &[Sl],
    ct: &Clc,
    prov: O<&Lpe>,
) -> R<Sl> {
    use Sl::*;
    let ((co, rp, ad), (ea, out, pd, eo, pk, _)) = (cctx.tup(), ct.tup());
    ck!(eo == co, OBS);
    ck!(cargs.len() == ea.len(), LP);
    ck!(!cargs.iter().zip(ea).any(|x| x == (&Secret, &Public)), S2P);
    let any_s = cargs.contains(&Secret) || ea.contains(&Secret);
    ck!(
        !(*eo == Om::PublicOnly && any_s)
            && rank(*pk) >= rank(*rp)
            && !(*pd && !*ad)
            && !(any_s && *out == Public && !*pd),
        LP
    );
    if let Some(l) = prov {
        ck!(rank(l.policy) >= rank(*pk).max(rank(*rp)), LP);
    } else {
        ck!(!any_s && *eo == Om::PublicOnly, LP);
    }
    Ok(*out)
}
der_eq! {
    pub enum PeakStackFnBinding {
        Concrete {
            fn_name: String,
            soundness_theorem: Tr,
            static_peak_stack_bytes: u64,
        },
        FakeZeroStub,
    }
}
impl Hi for Psf {
    fn hi(&self, h: &mut H) {
        match self {
            Self::FakeZeroStub => {
                h.b(0);
            }
            Self::Concrete {
                fn_name: n,
                soundness_theorem: t,
                static_peak_stack_bytes: x,
            } => {
                h.b(1).hl(n, t).u64(*x);
            }
        }
    }
}
impl Psf {
    cim!(s; pub static_peak_stack_bytes() -> O<u64> => match s {
        Self::Concrete { fn_name: _, soundness_theorem: _, static_peak_stack_bytes: x } => Some(*x),
        Self::FakeZeroStub => None,
    });
    im!(s; validate(k: BK, ws: u64) -> R<u64> => {
        let Self::Concrete { fn_name: n, soundness_theorem: _, static_peak_stack_bytes: x } = s else {
            return Err(E::ke(ZPS));
        };
        ck!(ok_id(n)
            && !["zero", "const_zero", "fake_zero"].iter().any(|&b| n.eq_ignore_ascii_case(b))
            && !(*x == 0 && (ws > 0 || k == BK::StoreWorldCallee)), ZPS);
        ck!(*x != u64::MAX, OVF);
        ck!(*x >= ws, SB);
        Ok(*x)
    });
}
sealed_record! {
    pub struct ResolvedLinkedCallee(
        0 raw spec: Lbs,
        1 copy static_peak_stack_bytes: u64,
        2 ref inclusive_bound: Pb,
        3 ref execution_model: Em,
        4 copy checker_digest: B3,
        5 opt callee_proven_leakage: O<Lpe> => Lpe,
        6 copy callee_witness_blake3: B3,
        7 copy binding_blake3: B3,
    )
}
impl Rlc {
    pub fn from_callee_witness(w: &Ccw, spec: Lbs) -> R<Self> {
        use {AccountingRule::*, ResourceUnit::*};
        let (ids, props, em) = (w.identities(), w.properties(), w.execution_model().clone());
        let (kk, ar, lc, ll, ep, to, pbs, pb3, ci, si, ss, _me, ab, ef, ps, ri, lkc, nl) =
            spec.tup();
        let ((ld, _, pd), cd) = (ep.tup(), ids.checker_digest);
        ck!(!em.is_model_only(), MON);
        ck!(nz32(&cd), CK);
        ck!([lc, ll, ld, &ef.fn_name].iter().all(|x| ok_id(x)), ID);
        ck!(
            [pd, ci, si, ab].into_iter().all(nz32) && *ss == ids.source_ssa_blake3,
            CM
        );
        ck!(!pbs.is_empty(), SUB);
        k(to.checked_add(u64v(pbs.len(), OVF)?), PM)?;
        let b3 = blake3_bytes(pbs);
        ck!(b3 == *pb3 && b3 == ids.artifact_blake3, SUB);
        let sb = k(props.final_memory.stack_bound.as_established(), ZPS)?;
        let ws = eval_u64(sb.expr(), sb.input_domain(), true, SB)?;
        let (peak, ib, cpl) = (
            ps.validate(*kk, ws)?,
            w.proven_bound().clone(),
            props.leakage.clone(),
        );
        ck!(
            ib.unit() == InclusiveNativeInstructions
                && ib.accounting_rule() == InclusiveNativeInsnCount,
            BWU
        );
        let rq = kk.default_required_isa_mask();
        ck!((*ri & rq) == rq, ISA);
        if let Some(c) = lkc {
            ck!(
                c.arg_labels.len() == *ar && (!c.arg_labels.contains(&Sl::Secret) || cpl.is_some()),
                LP
            );
        }
        if let Some(n) = nl {
            let (ccl, _, lnc, cs, lctx) = n.tup();
            ck!(*kk == BK::StoreWorldCallee, TR);
            ck!(*ccl != 0 && *ccl <= pbs.len(), PM);
            vnp(lnc)?;
            cs.iter().try_for_each(|c| vnp(&c.invocation_count))?;
            if let Some(sub) = lctx {
                let ((so, sr, sd), er) = (sub.tup(), cpl.as_ref().map(|e| rank(e.policy)));
                let (lo, lr, ld_) = lkc.as_ref().map_or((0, 0, false), |c| {
                    (
                        c.observer_model as u8,
                        rank(c.policy_kind),
                        c.permitted_declassification,
                    )
                });
                check_witness_leakage_coherence(
                    *so as u8,
                    rank(*sr),
                    *sd,
                    er.is_some(),
                    er.unwrap_or(0),
                    lkc.is_some(),
                    lo,
                    lr,
                    ld_,
                )
                .map_err(map_leak)?;
            }
        }
        let mut out = Self(
            spec,
            peak,
            ib,
            em,
            cd,
            cpl,
            w.callee_witness_blake3(),
            [0; 32],
        );
        out.7 = out.compute_binding_blake3();
        Ok(out)
    }
    im!(s; compute_binding_blake3() -> B3 => {
        let Self(sp, spk, ib, em, cd, cp, cw, _) = s;
        let (kk, a, lc, ll, ep, to, _, pb, ci, si, ss, me, ab, ef, ps, ri, lkc, nl) = sp.tup();
        let ((ld, nv, pd), (f, st)) = (ep.tup(), ef.tup());
        H::dom(D_CB)
            .u(&[*kk as u8, *me as u8]).u64(*a as u64).ls(lc).ls(ll).hl(ld, nv)
            .u(pd).u64(*to).bs(&[pb, ci, si, ss, ab]).hl(f, st).hi(ps)
            .u64(*spk).bs(&[&ib.digest_blake3(), &em.digest_blake3(), cd]).u32(*ri)
            .oh(lkc.as_ref()).oh(cp.as_ref()).u(cw)
            .opt(nl.as_ref(), |h, n| {
                let (c, lf, ln, cs, lx) = n.tup();
                h.u64s(&[*c as u64, *lf]).ls(&ln.to_canonical_json())
                    .opt(lx.as_ref(), |h, x| { let (o, r, d) = x.tup(); h.u(&[*o as u8, u8::from(*d)]).ls(r.as_str()); })
                    .list(cs, |h, d| {
                        let (o, i, c, a, t, l, n) = d.tup();
                        h.u64(*o).bs(&[i, c, a]).u64(*t).opt(l.as_ref(), |h, ls| h_sl(h, ls)).ls(&n.to_canonical_json());
                    });
            })
            .fin()
    });
}
sealed_record! {
    pub struct ValidatedLinkedGraph(
        0 ref caller_name: String => str,
        1 copy caller_ssa_blake3: B3,
        2 copy caller_contract_id: B3,
        3 copy caller_abi_id: B3,
        4 copy caller_spec_id: O<B3>,
        5 ref execution_model: Em,
        6 copy checker_digest: B3,
        7 copy caller_code_len: U,
        8 copy caller_code_blake3: B3,
        9 copy linked_image_len: U,
        10 copy linked_image_blake3: B3,
        11 ref direct_callees: V<Rlc> => [Rlc],
        12 ref transitive_topo_order: V<B3> => [B3],
        13 ref verified_edges: V<Vce> => [Vce],
        14 copy effective_isa_mask: u32,
        15 copy target_isa_mask: u32,
        16 ref composed_inclusive_bound: Pb,
        17 copy composed_stack_bytes: u64,
        18 ref composed_stack_bound: Pb,
        19 copy max_stack_bytes: u64,
        20 copy leakage_checked: B,
        21 copy graph_blake3: B3,
    )
}
impl Vlg {
    im!(s; compute_graph_blake3() -> B3 => {
        let Self(n, ss, c, a, p, m, d, l, cb, il, ib, dc, to, ve, ei, ti, ci, cs, ct, ms, lc, _) = s;
        H::dom(D_AG).ls(n).bs(&[ss, c, a]).oh(p.as_ref()).bs(&[&m.digest_blake3(), d])
            .u64(*l as u64).u(cb).u64(*il as u64).u(ib)
            .list(dc, |h, x| { h.u(&x.7); })
            .list(to, |h, x| { h.u(x); })
            .list(ve, |h, e| {
                let (d, o, t, i, c, b, kk) = e.tup();
                h.u64s(&[*d as u64, *o, *t]).bs(&[i, c, b, &[*kk as u8]]);
            })
            .u32(*ei).u32(*ti).u(&ci.digest_blake3()).u64(*cs).u(&ct.digest_blake3()).u64(*ms).fl(*lc).fin()
    });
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
    pub fn derive_and_bind(caller: &CallerLinkedSpec, catalog: &M<B3, Rlc>) -> R<Vlg> {
        use {AccountingRule::*, ResourceUnit::*};
        let (cn, ss, ci, ab, sp, m, chk, fb, ms, nc, dm, tr, im_, tm, cl, ig, cs, lx, au) =
            caller.tup();
        ck!(ok_id(cn) && ok_id(tr), ID);
        ck!(!m.is_model_only(), MON);
        ck!(nz32(chk), CK);
        ck!(au.is_consumer_owned() && nz32(&au.statement_blake3()), CM);
        ck!(*cl != 0 && *cl <= ig.len(), PM);
        dm.validate()?;
        vnp(nc)?;
        vvd(nc, dm)?;
        let mut ctx = DfsCtx(
            *ss,
            m,
            *chk,
            dm,
            ig,
            catalog,
            S::from([*ss]),
            S::new(),
            V::new(),
            V::new(),
            *im_,
            lx.is_some(),
        );
        let (dc, ts, msk) = verify_batch(
            &mut ctx,
            Win(1, 0, *cl, ig.len()),
            nc,
            cs,
            lx.as_ref(),
            None,
            SB,
        )?;
        ck!((*tm & ctx.10) == ctx.10, ISA);
        let ib = Pb::new(
            InclusiveNativeInstructions,
            dm.clone(),
            sum_terms(ts),
            m.clone(),
            InclusiveNativeInsnCount,
            tr.clone(),
        )?;
        chk_no_u64_ovf(&ib)?;
        let sbb = check_composed_stack_budget(*fb, msk, *ms).map_err(mw(1, SB))?;
        let sb = Pb::new(
            StackBytes,
            Id::new("static_linked_stack", M::new())?,
            Be::Const(sbb),
            m.clone(),
            StaticPeakStackBytes,
            format!("{tr}_stack"),
        )?;
        let mut g = Vlg(
            cn.clone(),
            *ss,
            *ci,
            *ab,
            *sp,
            m.clone(),
            *chk,
            *cl,
            blake3_bytes(&ig[..*cl]),
            ig.len(),
            blake3_bytes(ig),
            dc,
            ctx.8,
            ctx.9,
            ctx.10,
            *tm,
            ib,
            sbb,
            sb,
            *ms,
            ctx.11,
            [0; 32],
        );
        g.21 = g.compute_graph_blake3();
        Ok(g)
    }
}
sealed_record! {
    pub struct ConsumerLinkedAdmissionBundle(
        0 ref capability: AdmissionCapability,
        1 ref linked_graph: Vlg,
        2 copy bundle_blake3: B3,
    )
}
impl ConsumerLinkedAdmissionBundle {
    pub fn bind(cap: &AdmissionCapability, g: Vlg) -> R<Self> {
        let (ids, pb) = (cap.identities(), cap.proven_bound());
        ck!(
            ids.source_ssa_blake3 == g.1 && g.4.is_none_or(|s| ids.spec_id == Some(s)),
            CM
        );
        ck!(ids.artifact_blake3 == g.10, SUB);
        ck!(ids.checker_digest == g.6, CK);
        ck!(cap.execution_model().eam() == g.5.eam(), MM);
        ck!(
            pb.unit() == ResourceUnit::InclusiveNativeInstructions
                && pb.digest_blake3() == g.16.digest_blake3(),
            BWU
        );
        ck!(
            cap.profile() != ReleaseProfile::SecretHandlingExecution || g.20,
            LP
        );
        let b3 = H::dom(D_AB).bs(&[&cap.capability_blake3(), &g.21]).fin();
        Ok(Self(cap.clone(), g, b3))
    }
    im! {
        s;
        pub to_slot_binding() -> R<AdmissionSlotBinding> => Ok(AdmissionSlotBinding::from_capability(&s.0)?);
        pub to_callable_callee_witness() -> R<Ccw> => Ok(Ccw::from_capability(&s.0)?);
    }
}
pub fn decode_call_rel32_at(code: &[u8], o64: u64) -> R<u64> {
    let o = usv(o64)?;
    let s = k(o.checked_add(5).and_then(|e| code.get(o..e)), PM)?;
    ck!(s[0] == 0xe8, PM);
    let d = i32::from_le_bytes([s[1], s[2], s[3], s[4]]);
    k(
        o64.checked_add(5)
            .and_then(|pc| pc.checked_add_signed(i64::from(d))),
        PM,
    )
}
pub fn encode_call_rel32(off: u64, tgt: u64) -> R<[u8; 5]> {
    let pc = k(off.checked_add(5), PM)?;
    let [a, b, c, d] = k(i32::try_from(i128::from(tgt) - i128::from(pc)), PM)?.to_le_bytes();
    Ok([0xe8, a, b, c, d])
}
#[derive(Clone, Copy)]
struct Win(U, u64, U, U);
struct DfsCtx<'a>(
    B3,
    &'a Em,
    B3,
    &'a Id,
    &'a [u8],
    &'a M<B3, Rlc>,
    S<B3>,
    S<B3>,
    V<B3>,
    V<Vce>,
    u32,
    B,
);
fn verify_batch<'a>(
    ctx: &mut DfsCtx<'a>,
    w: Win,
    lnc: &Be,
    sites: &[Dcs],
    el: O<&Ctx>,
    sl: O<&Ctx>,
    serr: &'static str,
) -> R<(V<Rlc>, V<Be>, u64)> {
    let (mut ms, mut offs, mut seen, mut dist, mut ts, bx) = (
        0u64,
        S::new(),
        M::new(),
        V::new(),
        vec![lnc.clone()],
        Box::new,
    );
    for site in sites {
        ck!(offs.insert(site.call_insn_offset), PM);
        if let (Some(e), Some(s)) = (el, sl) {
            let ((eo, er, ed), (so, sr, sd)) = (e.tup(), s.tup());
            check_nested_leakage_monotonicity(*eo as u8, rank(*er), *ed, *so as u8, rank(*sr), *sd)
                .map_err(map_leak)?;
        }
        let c = verify_edge(ctx, w, site, sl.or(el))?;
        let (si, to) = (c.0.sw_import_id, c.0.target_offset);
        if let Some(&prior) = seen.get(&si) {
            ck!(w.0 == 1 || prior == to, PM);
        } else {
            seen.insert(si, to);
            dist.push(c.clone());
        }
        for (p, cr) in &c.2.input_domain().params {
            let r = k(ctx.3.params.get(p), TR)?;
            ck!(
                r.min >= cr.min && cr.max.is_none_or(|cm| r.max.is_some_and(|m| m <= cm)),
                TR
            );
        }
        if w.0 == 1 {
            vnp(&site.invocation_count)?;
            vvd(&site.invocation_count, ctx.3)?;
        }
        let cp = Be::Add(bx(Be::Const(1)), bx(c.2.expr().clone()));
        ts.push(match &site.invocation_count {
            Be::Const(1) => cp,
            o => Be::Mul(bx(o.clone()), bx(cp)),
        });
        ms = ms.max(check_inclusive_step_sum(8, c.1).map_err(mw(w.0, serr))?);
    }
    let (mut ov, mut lv) = (vec![], vec![]);
    for c in &dist {
        ov.push(c.0.target_offset);
        lv.push(u64v(c.0.placed_bytes.len(), OVF)?);
    }
    k(prove_nested_siblings_non_overlapping(&ov, &lv), PM)?;
    Ok((dist, ts, ms))
}
fn verify_edge<'a>(
    ctx: &mut DfsCtx<'a>,
    Win(d, base, cl, wl): Win,
    site: &Dcs,
    el: O<&Ctx>,
) -> R<&'a Rlc> {
    let ((o, i, ec, ea, et, al, _), d1) = (site.tup(), d == 1);
    let e1 = |x| if d1 { x } else { TR };
    ck!(d <= MAX_LINKED_GRAPH_DEPTH && !ctx.6.contains(i), CYC);
    let c = k(ctx.5.get(i), MC)?;
    let (kk, _, _, _, _, to, pbs, pb3, ci, si, ss, _, ab, _, _, ri, lkc, nl) = c.0.tup();
    ck!(*ss != ctx.0 && !ctx.6.contains(ss), CYC);
    ck!(si == i && ci == ec && ab == ea, CM);
    ck!(!c.3.is_model_only(), MON);
    ck!(c.3.eam() == ctx.1.eam(), e1(MM));
    ck!(c.4 == ctx.2, e1(CK));
    ck!(cl != 0 && cl <= wl, if d1 { PM } else { NPO });
    let (bu, u, add) = (
        usv(base)?,
        |v| u64v(v, PM),
        |a: U, b| k(a.checked_add(b), PM),
    );
    let (we, ce) = (add(bu, wl)?, add(bu, cl)?);
    let dec = decode_call_rel32_at(k(ctx.4.get(bu..ce), PM)?, *o)?;
    ck!(dec == *et && (!d1 || dec == *to) && dec >= u(cl)?, PM);
    let (gt, ce64) = (k(base.checked_add(dec), PM)?, u(ce)?);
    let ge =
        validate_callee_placement_window(ce64, u(ctx.4.len())?, gt, u(pbs.len())?, ce64, u(we)?)
            .map_err(mw(d, SB))?;
    let _cw = verify_linked_callee_window_policy(
        u(pbs.len())?,
        *pb3 != [0; 32],
        0,
        0,
        0,
        d.saturating_sub(1) as u32,
        MAX_LINKED_GRAPH_DEPTH as u32,
    )
    .map_err(|_| E::ke(PM))?;
    let sl = k(ctx.4.get(usv(gt)?..usv(ge)?), PM)?;
    ck!(sl == pbs.as_slice() && blake3_bytes(sl) == *pb3, SUB);
    if let Some(lctx) = el {
        check_call_site_leakage_compatibility(
            lctx,
            k(al.as_ref(), MAL)?,
            k(lkc.as_ref(), MCC)?,
            Some(k(c.5.as_ref(), UNP)?),
        )?;
        ctx.11 = true;
    } else if al.as_ref().is_some_and(|ls| ls.contains(&Sl::Secret)) {
        return Err(E::ke(if lkc.is_none() { S2P } else { LP }));
    }
    ctx.10 |= *ri;
    ctx.9.push(Vce {
        depth: d,
        call_insn_offset: *o,
        resolved_global_target: gt,
        callee_import_id: *si,
        callee_contract_id: *ci,
        callee_binding_blake3: c.7,
        callee_kind: *kk,
    });
    ctx.6.insert(*si);
    let nested = match nl {
        Some(n) => {
            let (ccl, lfb, lnc, cs, lctx) = n.tup();
            let (_, ts, ms) = verify_batch(
                ctx,
                Win(d + 1, gt, *ccl, pbs.len()),
                lnc,
                cs,
                el,
                lctx.as_ref(),
                TR,
            )?;
            check_composed_stack_budget(*lfb, ms, c.1).map_err(mw(d, TR))?;
            verify_nested_dom(ctx.3, &c.2, &sum_terms(ts))
        }
        None => Ok(()),
    };
    ctx.6.remove(si);
    nested?;
    if ctx.7.insert(*si) {
        ctx.8.push(*si);
    }
    Ok(c)
}
fn to_poly(e: &Be) -> O<PolyU128> {
    try_to_poly_u128(e, 0, 64, 128)
}
fn eval_u64(e: &Be, dom: &Id, max: B, c: &'static str) -> R<u64> {
    k(u64::try_from(k(eval_u128(e, dom, max, 0)?, c)?), c)
}
fn eval_u128(e: &Be, dom: &Id, max: B, d: U) -> R<O<u128>> {
    use Be::*;
    ck!(d <= 64, TR);
    let f = |x: u64| Some(u128::from(x));
    let vb = |v: &str| {
        k(dom.params.get(v), TR).map(|r| if max { r.max } else { Some(r.min) }.map(u128::from))
    };
    let op = |x: O<u128>, y: O<u128>, g: fn(u128, u128) -> O<u128>| {
        x.zip(y).map(|(a, b)| k(g(a, b), OVF)).transpose()
    };
    let mul = |x, y| match (x, y) {
        (Some(0), _) | (_, Some(0)) => Ok(Some(0)),
        _ => op(x, y, u128::checked_mul),
    };
    let add = |x, y| op(x, y, u128::checked_add);
    let lin = |c: u64, v: &str| mul(f(c), vb(v)?);
    let rec = |x| eval_u128(x, dom, max, d + 1);
    match e {
        Const(c) => Ok(f(*c)),
        Var(v) => vb(v),
        Linear {
            coeff: c,
            var: v,
            offset: o,
        } => add(lin(*c, v)?, f(*o)),
        Affine2 {
            coeff_a: a,
            var_a: va,
            coeff_b: b,
            var_b: vb_,
            offset: o,
        } => add(add(lin(*a, va)?, lin(*b, vb_)?)?, f(*o)),
        Add(x, y) => add(rec(x)?, rec(y)?),
        Sum(xs) => xs.iter().try_fold(Some(0), |a, x| add(a, rec(x)?)),
        Mul(x, y) => mul(rec(x)?, rec(y)?),
        Max(x, y) => Ok(rec(x)?.zip(rec(y)?).map(|(p, q)| p.max(q))),
    }
}
fn eval_mono(m: &Monomial, dom: &Id, max: B) -> O<u128> {
    m.iter().try_fold(1u128, |a, (v, &d)| {
        let r = dom.params.get(v)?;
        a.checked_mul(u128::from(if max { r.max? } else { r.min }).checked_pow(d)?)
    })
}
fn extract_aff(poly: &PolyU128, dom: &Id) -> O<(u128, V<u128>)> {
    let (c0, map) = try_extract_affine_u128(poly)?;
    let mut cs = vec![0; dom.params.len()];
    for (v, c) in map {
        cs[dom.params.keys().position(|k| k == &v)?] = c;
    }
    Some((c0, cs))
}
fn box_slices(dom: &Id) -> (V<u64>, V<u64>, V<B>) {
    let (mut a, mut b, mut c) = (vec![], vec![], vec![]);
    for r in dom.params.values() {
        a.push(r.min);
        b.push(r.max.unwrap_or(0));
        c.push(r.max.is_some());
    }
    (a, b, c)
}
fn prove_dom(dom: &Id, decl: &Be, rec: &Be, d: U) -> R<B> {
    if d > 64 {
        return Ok(false);
    }
    let pd_ = |x, y| prove_dom(dom, x, y, d + 1);
    if let Be::Max(r1, r2) = rec {
        return Ok(pd_(decl, r1)? && pd_(decl, r2)?);
    }
    if let Be::Max(d1, d2) = decl {
        if pd_(d1, rec)? || pd_(d2, rec)? {
            return Ok(true);
        }
    }
    if let (Some(pd), Some(pr)) = (to_poly(decl), to_poly(rec)) {
        if let (Some((dc, dco)), Some((rc, rco))) = (extract_aff(&pd, dom), extract_aff(&pr, dom)) {
            let (mins, maxs, hmax) = box_slices(dom);
            match prove_affine_dominates_domain(dc, &dco, rc, &rco, &mins, &maxs, &hmax) {
                Ok(()) => return Ok(true),
                Err(BoundDominanceError::InvalidDomainBounds) => return Err(E::ke(TR)),
                Err(_) => {}
            }
        } else {
            let (mut sur, mut def, mut ok, g, em) = (
                0u128,
                0u128,
                true,
                |p: &PolyU128, m| p.get(m).copied().unwrap_or(0),
                |m, b| eval_mono(m, dom, b),
            );
            for m in pd.keys().chain(pr.keys()).collect::<S<_>>() {
                let (dm, rm) = (g(&pd, m), g(&pr, m));
                if dm >= rm {
                    sur = sur.saturating_add(
                        (dm - rm)
                            .checked_mul(em(m, false).unwrap_or(0))
                            .unwrap_or(0),
                    );
                } else if let Some(nd) = em(m, true)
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
    Ok(eval_u128(rec, dom, true, 0)?
        .zip(eval_u128(decl, dom, false, 0).ok().flatten())
        .is_some_and(|(r, l)| l >= r))
}
fn chk_no_u64_ovf(b: &Pb) -> R {
    let dom = b.input_domain();
    let lo = eval_u64(b.expr(), dom, false, OVF)?;
    check_inclusive_step_sum(lo, 0).map_err(mw(1, SB))?;
    let hi = if let Some((c0, cs)) = to_poly(b.expr()).and_then(|p| extract_aff(&p, dom)) {
        let (_, maxs, hmax) = box_slices(dom);
        k(prove_affine_no_u64_overflow(c0, &cs, &maxs, &hmax), OVF)?
    } else {
        eval_u64(b.expr(), dom, true, OVF)?
    };
    check_inclusive_step_sum(hi, 0).map_err(mw(1, SB))?;
    Ok(())
}
fn verify_nested_dom(dom: &Id, decl: &Pb, rec: &Be) -> R {
    vvd(decl.expr(), dom)?;
    vvd(rec, dom)?;
    ck!(prove_dom(dom, decl.expr(), rec, 0)?, TR);
    let bnd: V<_> = dom
        .params
        .iter()
        .filter_map(|(k, r)| r.max.map(|hi| (k, r.min, hi)))
        .collect();
    if bnd.len() == dom.params.len() && bnd.len() <= 8 {
        for m in 0..(1usize << bnd.len()) {
            let pt = bnd
                .iter()
                .enumerate()
                .map(|(i, &(k, lo, hi))| (k.clone(), if (m >> i) & 1 == 0 { lo } else { hi }))
                .collect();
            ck!(decl.eval_u64(&pt)? >= rec.eval_u64(&pt)?, TR);
        }
    }
    Ok(())
}
fn map_leak(err: AdmissionCoreError) -> E {
    E::ke(if err == AdmissionCoreError::LeakageObserverMismatch {
        OBS
    } else {
        LP
    })
}
fn map_win(err: LinkedWindowError, d: U, sc: &'static str) -> E {
    use LinkedWindowError::*;
    E::ke(match err {
        OutsideParentWindow => {
            if d > 1 {
                NPO
            } else {
                PM
            }
        }
        EmptyCallee
        | InvalidWindowBounds
        | TargetInsideCallerCode
        | TargetEndOverflow
        | TargetExceedsLinkedImage => PM,
        StackBudgetOverflow | StepSumOverflow | StepPlaceholderSentinel => OVF,
        StackBudgetExceeded => sc,
    })
}
