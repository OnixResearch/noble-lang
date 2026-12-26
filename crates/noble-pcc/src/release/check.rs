use super::{
    custody::*, de, dn, option_b_sandbox::*, option_b_stmt_builder::*, receipt::*,
    spec_manifest::*, RRes,
};
use crate::pqc_lms::LmsPublicKey;
pub use noble_pcc_elf_core::tcb_parsers::pcc_receipt_ledger_core::RELEASE_CLAIM_ID_DOMAIN;
use noble_pcc_elf_core::tcb_parsers::{
    pcc_receipt_ledger_core::*, release_checker_core::check_no_olean_cache_configured,
};
use noble_ssa_ast::SwImportId;
use noble_verify_core::{
    evidence::ExecutionModel as Em, linked_admission::ValidatedLinkedGraph as Lg, resource_bound::*,
};
use std::path::{Path, PathBuf};
type O<T> = Option<T>;
type Bo<'a> = BoundObligation<'a>;
type Csw<'a> = ConsumerStoreWorldSpec<'a>;
ta!(
    S = String, SS = &'static str, B3 = [u8; 32], U = usize, RR = ReleaseReceipt, Res = RRes<RR>,
    SA = OptionBStatementAuthority, VD = VerificationDepth, Ve = VerifiedOptionBExport,
    Rv = OptionBReplayVerdict, Vm = VerifiedSpecProfileManifest, Pt = PinnedToolchain,
    Sp = OptionBSandboxPolicy, Bc = OptionBPinnedBaseClosure, Um = UntrustedSpecProfileManifest,
    Pk = LmsPublicKey, Imp = SwImportId, Rc = ReleaseChecker, Re = ReleaseEvidence, Pb = ProvenBound
);
fn rce(e: PccReceiptLedgerError) -> ReleaseDenial {
    de(e.error_code())
}
pub fn decode_hex_32(h: &str, f: &str) -> RRes<B3> {
    decode_trimmed_hex32_nostd(h.as_bytes()).map_err(|e| dn(e.error_code(), f))
}
pub(crate) fn decode_strict_lower_hex_32(h: &str, f: &str, c: SS) -> RRes<B3> {
    decode_strict_lower_hex32_nostd(h.as_bytes()).map_err(|_| dn(c, f))
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Subject {
    StoreWorld {
        fn_name: S,
        ssa_blake3: B3,
        elf_text_blake3: B3,
        stmt_blake3: B3,
    },
    StoreWorldRegalloc {
        fn_name: S,
        ssa_blake3: B3,
        alloc_map_blake3: B3,
        elf_text_blake3: B3,
        stmt_blake3: B3,
    },
    OptionBVerifiedExport {
        spec_id: B3,
        contract_id: B3,
        abi_id: B3,
        candidate_ssa_blake3: B3,
        artifact_blake3: B3,
        theorem_name: S,
        target_theorem_ast_blake3: B3,
    },
}
impl Subject {
    fn eval(&self, src: O<&B3>) -> (SS, B3) {
        match self {
            Self::StoreWorld {
                fn_name: n,
                ssa_blake3: a,
                elf_text_blake3: e,
                stmt_blake3: s,
            } => (
                "store_world",
                src.map_or(*e, |c| {
                    compute_store_world_claim_id(c, n.as_bytes(), a, e, s)
                }),
            ),
            Self::StoreWorldRegalloc {
                fn_name: n,
                ssa_blake3: a,
                alloc_map_blake3: m,
                elf_text_blake3: e,
                stmt_blake3: s,
            } => (
                "store_world_regalloc",
                src.map_or(*e, |c| {
                    compute_store_world_regalloc_claim_id(c, n.as_bytes(), a, m, e, s)
                }),
            ),
            Self::OptionBVerifiedExport {
                spec_id: s,
                contract_id: c,
                abi_id: a,
                candidate_ssa_blake3: k,
                artifact_blake3: r,
                theorem_name: t,
                target_theorem_ast_blake3: g,
            } => (
                "option_b_verified_export",
                src.map_or(*r, |x| {
                    compute_option_b_export_claim_id(x, s, c, a, k, r, t.as_bytes(), g)
                }),
            ),
        }
    }
    pub fn kind_tag(&self) -> SS {
        self.eval(None).0
    }
    pub fn artifact_blake3(&self) -> B3 {
        self.eval(None).1
    }
    pub fn claim_id(&self, src: &B3) -> B3 {
        self.eval(Some(src)).1
    }
}
fn admit_optb(
    e: &Ve,
    v: &Rv,
    m: &Vm,
    st: u64,
    art: B3,
    warm: O<bool>,
) -> RRes<VerifiedReleaseCheckWitness> {
    let (b, ax) = (e.binding(), e.axioms());
    let ap = ax.iter().all(|a| {
        is_release_permitted_axiom_bytes(a.as_bytes())
            && RELEASE_PERMITTED_AXIOMS.contains(&a.as_str())
    });
    let f = [
        v.export_blake3() == e.export_blake3(),
        v.binding() == b,
        v.verification_depth() == e.verification_depth(),
        v.statement_authority() == e.statement_authority(),
        v.trust_model() == RELEASE_TRUST_MODEL,
        v.leanchecker_paranoid_passed(),
        v.axioms() == ax,
        ap,
        m.spec_id() == &b.spec_id,
        m.contract_id() == &b.contract_id,
        m.abi_id() == &b.abi_id,
        m.semantics_closure_blake3() == &e.base_closure_blake3(),
        m.target_theorem_ast_blake3() == &e.target_theorem_ast_blake3(),
    ];
    let u = [v.nanoda_stack_size_bytes(), st];
    let n = [
        v.nanoda_declarations_checked(),
        e.dag_decl_count(),
        v.con_ron_declarations_checked(),
        e.dag_top_level_decl_count(),
    ];
    let d = [art, e.export_blake3(), e.base_closure_blake3()];
    let res = match warm {
        Some(wm) => {
            let g = [
                wm,
                e.statement_authority() == SA::ConsumerGenerated,
                e.verification_depth() == VD::StatementChecked,
                true,
            ];
            verify_release_check_args(f, g, u, n, ax.len(), d)
        }
        None => verify_bound_cutover_args(f, u, n, d),
    };
    res.map_err(rce)
}
#[derive(Debug)]
pub struct BoundObligation<'a>(Subject, &'a Ve, &'a Rv, &'a Vm);
impl<'a> Bo<'a> {
    pub fn for_option_b_export(ve: &'a Ve, rv: &'a Rv, m: &'a Vm) -> RRes<Self> {
        let b = ve.binding();
        let w = admit_optb(
            ve,
            rv,
            m,
            RELEASE_NANODA_STACK_BYTES,
            b.artifact_blake3,
            None,
        )?;
        let sub = Subject::OptionBVerifiedExport {
            spec_id: b.spec_id,
            contract_id: b.contract_id,
            abi_id: b.abi_id,
            candidate_ssa_blake3: b.candidate_ssa_blake3,
            artifact_blake3: w.artifact_blake3(),
            theorem_name: b.theorem_name.clone(),
            target_theorem_ast_blake3: ve.target_theorem_ast_blake3(),
        };
        Ok(Self(sub, ve, rv, m))
    }
    getters!(ref [subject => 0]: Subject;);
}
#[doc = "```compile_fail,E0451\nuse noble_pcc::release::ReleaseEvidence as E; fn f() -> E { E { s: todo!(), a: todo!(), c: todo!(), bc: todo!(), export_blake3: todo!(), tc: todo!(), ns: todo!(), nd: todo!(), cd: todo!(), ax: todo!(), vt: todo!(), ms: todo!(), vd: todo!(), sa: todo!() } }\n```"]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReleaseEvidence {
    s: Subject,
    a: B3,
    c: B3,
    bc: B3,
    export_blake3: [u8; 32],
    tc: Pt,
    ns: u64,
    nd: U,
    cd: U,
    ax: Vec<S>,
    vt: Vec<S>,
    ms: O<u64>,
    vd: VD,
    sa: O<SA>,
}
impl Re {
    getters!(
        cref [subject => s]: Subject;
        cref [artifact_blake3 => a, claim_id => c, base_closure_blake3 => bc, source_closure_blake3 => bc, export_blake3]: B3;
        cref [tc]: Pt;
        copy [nanoda_stack_size_bytes => ns]: u64;
        copy [nanoda_declarations_checked => nd, con_ron_declarations_checked => cd]: U;
        copy [certified_max_stack_bytes => ms]: O<u64>;
        copy [verification_depth => vd]: VD;
        copy [statement_authority => sa]: O<SA>;
        slice [axioms => ax, verified_theorems => vt]: S;
    );
    pub const fn trust_model(&self) -> SS {
        RELEASE_TRUST_MODEL
    }
    pub(super) fn mint_args(&self) -> (u64, [U; 3], [u8; 2], [B3; 4]) {
        (
            self.ns,
            [self.nd, self.cd, self.ax.len()],
            [self.vd as u8, self.sa.map_or(0, |x| x as u8)],
            [self.a, self.c, self.export_blake3, self.bc],
        )
    }
    pub(super) fn bound_args(&self, thm: &str) -> ([bool; 4], [B3; 2], O<u64>) {
        (
            [
                true,
                self.sa == Some(SA::ConsumerGenerated),
                self.vd != VD::StatementChecked,
                self.vt.iter().any(|t| t == thm),
            ],
            [self.c, self.a],
            self.ms,
        )
    }
}
type Ctx<'a> = (&'a Bc, &'a Um, &'a Pk, &'a [Imp]);
enum Src<'a> {
    Sb(&'a Sp, &'a str, &'a str, &'a [&'a str], O<&'a Path>),
    Raw(&'a [u8]),
}
macro_rules! api {
    (@req $n:ident $v:ident [$($a:ident : $at:ty;)+] [$($(#[$m:meta])* $f:ident : $t:ty;)+]) => {
        #[derive(Clone, Debug)]
        pub struct $n<'a> {
            $(pub $a: $at,)+ $($(#[$m])* pub $f: $t,)+
            pub pinned_base: &'a Bc, pub untrusted_manifest: &'a Um,
            pub pinned_lms_pubkey: &'a Pk, pub admitted_sw_imports: &'a [Imp],
        }
        impl<'a> $n<'a> {
            fn ps(&self) -> (Src<'a>, Ctx<'a>) {
                (Src::$v($(self.$a),+), (self.pinned_base, self.untrusted_manifest, self.pinned_lms_pubkey, self.admitted_sw_imports))
            }
        }
    };
    (@mk $n:ident, sb, $b:tt) => {
        api!(@req $n Sb [
            sandbox_policy: &'a Sp; module_name: &'a str; untrusted_lean_source: &'a str;
            export_roots: &'a [&'a str]; staged_base_olean_dir: O<&'a Path>;
        ] $b);
    };
    (@mk $n:ident, raw, $b:tt) => { api!(@req $n Raw [raw_ndjson: &'a [u8];] $b); };
    ({ $($f:ident => $r:ident ($k:ident));+; } { $($p:ident, $l:ident => $sr:ident ($sk:ident));+; }) => {
        $(
            api!(@mk $r, $k, [binding: &'a OptionBTargetBinding; #[doc(hidden)] expected_theorem_ast: &'a OptionBExprAst;]);
            pub fn $f(t: Pt, m: u64, r: $r<'_>) -> Res { Rc::new(t, m, None).$f(r) }
        )+
        $(
            api!(@mk $sr, $sk, [consumer_spec: Csw<'a>;]);
            pub fn $p(t: Pt, m: u64, r: $sr<'_>) -> Res { Rc::new(t, m, None).$p(r) }
            pub fn $l(t: Pt, m: u64, r: $sr<'_>, c: &str, g: &Lg) -> Res { Rc::new(t, m, None).$l(r, c, g) }
        )+
        impl Rc {
            $(pub fn $f(&self, r: $r<'_>) -> Res { self.pipe(r.ps(), Statement::External(r.binding, r.expected_theorem_ast)) })+
            $(
                pub fn $p(&self, r: $sr<'_>) -> Res { self.ssa(r.ps(), &r.consumer_spec, None) }
                pub fn $l(&self, r: $sr<'_>, c: &str, g: &Lg) -> Res { self.ssa(r.ps(), &r.consumer_spec, Some((c, g))) }
            )+
        }
    };
}
api!(
    {
        certify_option_b_export => OptionBExportCertifyRequest (raw);
    }
    {
        certify_option_b_from_ssa, certify_linked_option_b_from_ssa => OptionBConsumerSsaCertifyRequest (sb);
        certify_option_b_export_from_ssa, certify_linked_option_b_export_from_ssa => OptionBExportConsumerSsaCertifyRequest (raw);
    }
);
api!(
    @mk OptionBCertifyRequest,
    sb,
    [binding: &'a OptionBTargetBinding; #[doc(hidden)] expected_theorem_ast: &'a OptionBExprAst;]
);
pub fn certify_option_b(t: Pt, m: u64, r: OptionBCertifyRequest<'_>) -> Res {
    Rc::new(t, m, None).certify_option_b(r)
}
impl Rc {
    pub fn certify_option_b(&self, r: OptionBCertifyRequest<'_>) -> Res {
        self.pipe(
            r.ps(),
            Statement::External(r.binding, r.expected_theorem_ast),
        )
    }
}
#[derive(Clone, Debug)]
pub struct ReleaseChecker {
    tc: Pt,
    ms: u64,
    warm: O<PathBuf>,
}
impl Rc {
    pub fn new(tc: Pt, ms: u64, warm: O<PathBuf>) -> Self {
        Self { tc, ms, warm }
    }
    fn nc(&self) -> RRes<()> {
        check_no_olean_cache_configured(self.warm.is_some())
            .map_err(|e| rce(map_release_checker_core_err(e)))
    }
    fn pipe(&self, (src, (pb, um, pk, imps)): (Src<'_>, Ctx<'_>), stmt: Statement<'_>) -> Res {
        self.nc()?;
        let b = match stmt {
            Statement::External(b, _) => b,
            Statement::Consumer(b) => b.binding(),
        };
        let m = verify_spec_profile_manifest(um, pk, imps)?;
        let pc = pb.closure_blake3();
        verify_pipeline_manifest_arr(
            [
                m.spec_id(),
                m.contract_id(),
                m.abi_id(),
                m.semantics_closure_blake3(),
            ],
            [&b.spec_id, &b.contract_id, &b.abi_id, &pc],
        )
        .map_err(rce)?;
        let buf;
        let nd = match src {
            Src::Sb(pol, mn, s, roots, base) => {
                buf = elaborate_and_export_in_sandbox(pol, &self.tc, mn, s, roots, base)?;
                buf.raw_ndjson()
            }
            Src::Raw(raw) => raw,
        };
        if let Statement::Consumer(built) = &stmt {
            verify_release_consumer_stack_match(built.max_stack(), m.max_stack_bytes())
                .map_err(rce)?;
        }
        let ve = verify_statement(nd, stmt, pb)?;
        let (ea, ec) = (ve.target_theorem_ast_blake3(), ve.base_closure_blake3());
        verify_export_manifest_arr(
            [m.target_theorem_ast_blake3(), m.semantics_closure_blake3()],
            [&ea, &ec],
        )
        .map_err(rce)?;
        let rv = replay_option_b_export_triple_kernel(&ve, &self.tc, self.ms)?;
        self.certify_verified_option_b(&ve, &rv, &m)
    }
    fn ssa(&self, sc: (Src<'_>, Ctx<'_>), spec: &Csw<'_>, linked: O<(&str, &Lg)>) -> Res {
        let b = match linked {
            Some((c, g)) => build_consumer_linked_store_world_obligation(spec, c, g)?,
            None => build_consumer_store_world_obligation(spec)?,
        };
        self.pipe(sc, Statement::Consumer(&b))
    }
    pub fn certify_verified_option_b(&self, e: &Ve, v: &Rv, m: &Vm) -> Res {
        self.certify_verified_option_b_with_bound(e, v, m, None)
    }
    pub fn certify_verified_option_b_with_bound(&self, e: &Ve, v: &Rv, m: &Vm, b: O<&Pb>) -> Res {
        self.nc()?;
        let ev = self.certify(Bo::for_option_b_export(e, v, m)?)?;
        let fb = |x| RR::from_evidence_with_proven_bound(&ev, x);
        if let Some(x) = b {
            return fb(x);
        }
        if let (Some(SA::ConsumerGenerated), true, Some(ms), Some(thm)) =
            (ev.sa, ev.vd != VD::StatementChecked, ev.ms, ev.vt.first())
        {
            verify_release_stack_bound_mint_gate(true, false, true, true).map_err(rce)?;
            let x = InputDomain::new("store_world_entry", Default::default())
                .and_then(|d| {
                    Pb::new(
                        ResourceUnit::StackBytes,
                        d,
                        BoundExpr::Const(ms),
                        Em::X86_64StoreWorld,
                        AccountingRule::StaticPeakStackBytes,
                        thm,
                    )
                })
                .map_err(|e| dn(e.code, e.message))?;
            return fb(&x);
        }
        RR::from_evidence(&ev)
    }
    pub fn certify(&self, BoundObligation(s, ve, rv, m): Bo<'_>) -> RRes<Re> {
        let (sa, vd) = (ve.statement_authority(), ve.verification_depth());
        let w = admit_optb(
            ve,
            rv,
            m,
            self.tc.nanoda_stack_bytes(),
            s.artifact_blake3(),
            Some(self.warm.is_some()),
        )?;
        let bc = w.base_closure_blake3();
        Ok(Re {
            a: w.artifact_blake3(),
            c: s.claim_id(&bc),
            s,
            bc,
            export_blake3: w.export_blake3(),
            tc: self.tc.clone(),
            ns: w.nanoda_stack_bytes(),
            nd: w.nanoda_decls_checked(),
            cd: w.con_ron_decls_checked(),
            ax: ve.axioms().to_vec(),
            vt: vec![ve.binding().theorem_name.clone()],
            ms: (sa == SA::ConsumerGenerated).then(|| m.max_stack_bytes()),
            vd,
            sa: Some(sa),
        })
    }
}
