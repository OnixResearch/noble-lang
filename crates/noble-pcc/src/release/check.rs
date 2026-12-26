use super::{
    custody::*, dn, option_b_sandbox::*, option_b_stmt_builder::*, receipt::*, spec_manifest::*,
    RRes,
};
use crate::pqc_lms::LmsPublicKey;
use noble_pcc_elf_core::tcb_parsers::{
    export_dag_parse_core::decode_hex32_nostd,
    release_checker_core::{ReleaseCheckerCoreError as Rce, *},
};
use noble_ssa_ast::SwImportId;
use noble_verify_core::{
    evidence::ExecutionModel as Em, linked_admission::ValidatedLinkedGraph as Lg, resource_bound::*,
};
use std::path::{Path, PathBuf};
pub const RELEASE_CLAIM_ID_DOMAIN: &str = "noble-pcc-release-claim-id/v1";
macro_rules! re {
    ($s:literal) => {
        concat!("E_RELEASE_", $s)
    };
}
const E_MM: &str = re!("OPTB_MANIFEST_MISMATCH");
macro_rules! ta { ($($a:ident = $t:ty),+) => { $(type $a = $t;)+ }; }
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
fn de(c: SS) -> ReleaseDenial {
    dn(c, c)
}
fn mm(ok: bool) -> RRes<()> {
    ensure_err!(ok, de(E_MM));
    Ok(())
}
pub fn decode_hex_32(h: &str, f: &str) -> RRes<B3> {
    decode_hex32_nostd(h.trim().as_bytes()).map_err(|_| dn(re!("INVALID_HEX_DIGEST"), f))
}
pub(crate) fn decode_strict_lower_hex_32(h: &str, f: &str, c: SS) -> RRes<B3> {
    ensure_err!(
        h.len() == 64 && h.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')),
        dn(c, f)
    );
    decode_hex32_nostd(h.as_bytes()).map_err(|_| dn(c, f))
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
    fn mt(&self, h: O<&mut crate::HashBuf>) -> (SS, B3) {
        let (tag, art, pre, bs, suf) = match self {
            Self::StoreWorld {
                fn_name: n,
                ssa_blake3: a,
                elf_text_blake3: e,
                stmt_blake3: s,
            } => ("store_world", *e, Some(n.as_str()), &[a, e, s][..], None),
            Self::StoreWorldRegalloc {
                fn_name: n,
                ssa_blake3: a,
                alloc_map_blake3: m,
                elf_text_blake3: e,
                stmt_blake3: s,
            } => (
                "store_world_regalloc",
                *e,
                Some(n.as_str()),
                &[a, m, e, s][..],
                None,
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
                *r,
                None,
                &[s, c, a, k, r][..],
                Some((t.as_str(), g)),
            ),
        };
        if let Some(h) = h {
            h.cstr(tag);
            if let Some(n) = pre {
                h.cstr(n);
            }
            for &b in bs {
                h.raw(b);
            }
            if let Some((t, g)) = suf {
                h.cstr(t);
                h.raw(g);
            }
        }
        (tag, art)
    }
    pub fn kind_tag(&self) -> SS {
        self.mt(None).0
    }
    pub fn artifact_blake3(&self) -> B3 {
        self.mt(None).1
    }
    pub fn claim_id(&self, src: &B3) -> B3 {
        let mut h = crate::HashBuf::new(RELEASE_CLAIM_ID_DOMAIN);
        h.raw(src);
        self.mt(Some(&mut h));
        h.bytes()
    }
}
#[derive(Debug)]
pub struct BoundObligation<'a> {
    subject: Subject,
    ve: &'a Ve,
    rv: &'a Rv,
    m: &'a Vm,
}
impl<'a> Bo<'a> {
    pub fn for_option_b_export(ve: &'a Ve, rv: &'a Rv, m: &'a Vm) -> RRes<Self> {
        cutover(ve, rv, m, RELEASE_NANODA_STACK_BYTES)?;
        let b = ve.binding();
        Ok(Self {
            subject: Subject::OptionBVerifiedExport {
                spec_id: b.spec_id,
                contract_id: b.contract_id,
                abi_id: b.abi_id,
                candidate_ssa_blake3: b.candidate_ssa_blake3,
                artifact_blake3: b.artifact_blake3,
                theorem_name: b.theorem_name.clone(),
                target_theorem_ast_blake3: ve.target_theorem_ast_blake3(),
            },
            ve,
            rv,
            m,
        })
    }
    pub fn subject(&self) -> &Subject {
        &self.subject
    }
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
macro_rules! eg {
    (r [$($($n:ident => $f:ident),+ : $t:ty);+] c [$($($cn:ident => $cf:ident),+ : $ct:ty);+] s [$($sn:ident => $sf:ident),+]) => {
        $($(pub const fn $n(&self) -> &$t { &self.$f })+)+
        $($(pub const fn $cn(&self) -> $ct { self.$cf })+)+
        $(pub fn $sn(&self) -> &[S] { &self.$sf })+
    };
}
impl Re {
    eg!(
        r [subject => s: Subject; artifact_blake3 => a, claim_id => c, base_closure_blake3 => bc,
           source_closure_blake3 => bc, export_blake3 => export_blake3: B3; tc => tc: Pt]
        c [nanoda_stack_size_bytes => ns: u64; nanoda_declarations_checked => nd,
           con_ron_declarations_checked => cd: U; certified_max_stack_bytes => ms: O<u64>;
           verification_depth => vd: VD; statement_authority => sa: O<SA>]
        s [axioms => ax, verified_theorems => vt]
    );
    pub const fn trust_model(&self) -> SS {
        RELEASE_TRUST_MODEL
    }
}
type Ctx<'a> = (&'a Bc, &'a Um, &'a Pk, &'a [Imp]);
enum Src<'a> {
    Sb(&'a Sp, &'a str, &'a str, &'a [&'a str], O<&'a Path>),
    Raw(&'a [u8]),
}
macro_rules! api {
    (@req $n:ident $v:ident [$($a:ident : $at:ty;)+] [$($(#[$m:meta])* $f:ident : $t:ty;)+] [$($c:ident : $ct:ty;)+]) => {
        #[derive(Clone, Debug)]
        pub struct $n<'a> { $(pub $a: $at,)+ $($(#[$m])* pub $f: $t,)+ $(pub $c: $ct,)+ }
        impl<'a> $n<'a> {
            fn ps(&self) -> (Src<'a>, Ctx<'a>) { (Src::$v($(self.$a),+), ($(self.$c),+)) }
        }
    };
    (@go $n:ident $v:ident $a:tt $b:tt) => {
        api!(@req $n $v $a $b [
            pinned_base: &'a Bc; untrusted_manifest: &'a Um;
            pinned_lms_pubkey: &'a Pk; admitted_sw_imports: &'a [Imp];
        ]);
    };
    (@mk $n:ident, sb, $b:tt) => {
        api!(@go $n Sb [
            sandbox_policy: &'a Sp; module_name: &'a str; untrusted_lean_source: &'a str;
            export_roots: &'a [&'a str]; staged_base_olean_dir: O<&'a Path>;
        ] $b);
    };
    (@mk $n:ident, raw, $b:tt) => {
        api!(@go $n Raw [raw_ndjson: &'a [u8];] $b);
    };
    ({ $($f:ident => $r:ident ($k:ident));+; } { $($p:ident, $l:ident => $sr:ident ($sk:ident));+; }) => {
        $(api!(@mk $r, $k, [binding: &'a OptionBTargetBinding; #[doc(hidden)] expected_theorem_ast: &'a OptionBExprAst;]);)+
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
        certify_option_b => OptionBCertifyRequest (sb);
        certify_option_b_export => OptionBExportCertifyRequest (raw);
    }
    {
        certify_option_b_from_ssa, certify_linked_option_b_from_ssa => OptionBConsumerSsaCertifyRequest (sb);
        certify_option_b_export_from_ssa, certify_linked_option_b_export_from_ssa => OptionBExportConsumerSsaCertifyRequest (raw);
    }
);
pub fn certify_option_b(t: Pt, m: u64, r: OptionBCertifyRequest<'_>) -> Res {
    Rc::new(t, m, None).certify_option_b(r)
}
pub fn certify_option_b_export(t: Pt, m: u64, r: OptionBExportCertifyRequest<'_>) -> Res {
    Rc::new(t, m, None).certify_option_b_export(r)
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
            .map_err(|_| dn(re!("OPTB_OLEAN_CACHE_FORBIDDEN"), "warm"))
    }
    fn pipe(&self, (src, (pb, um, pk, imps)): (Src<'_>, Ctx<'_>), stmt: Statement<'_>) -> Res {
        self.nc()?;
        let b = match stmt {
            Statement::External(b, _) => b,
            Statement::Consumer(b) => b.binding(),
        };
        let m = verify_spec_profile_manifest(um, pk, imps)?;
        let sc = m.semantics_closure_blake3();
        mm((m.spec_id(), m.contract_id(), m.abi_id(), sc)
            == (&b.spec_id, &b.contract_id, &b.abi_id, &pb.closure_blake3()))?;
        let buf;
        let nd = match src {
            Src::Sb(pol, mn, s, roots, base) => {
                buf = elaborate_and_export_in_sandbox(pol, &self.tc, mn, s, roots, base)?;
                buf.raw_ndjson()
            }
            Src::Raw(raw) => raw,
        };
        if let Statement::Consumer(built) = &stmt {
            mm(built.max_stack_bytes == m.max_stack_bytes())?;
        }
        let ve = verify_statement(nd, stmt, pb)?;
        mm((m.target_theorem_ast_blake3(), sc)
            == (&ve.target_theorem_ast_blake3(), &ve.base_closure_blake3()))?;
        self.certify_verified_option_b(
            &ve,
            &replay_option_b_export_triple_kernel(&ve, &self.tc, self.ms)?,
            &m,
        )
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
            validate_verified_stack_bound_mint(true, false, true, true)
                .map_err(|_| dn(re!("RECEIPT_BOUND_UNPROVED"), "mint"))?;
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
    pub fn certify(&self, i: Bo<'_>) -> RRes<Re> {
        self.nc()?;
        let Bo {
            subject: s,
            ve,
            rv,
            m,
        } = i;
        cutover(ve, rv, m, self.tc.nanoda_stack_bytes())?;
        let (cb, nd, cd, sa) = (
            ve.base_closure_blake3(),
            rv.nanoda_declarations_checked(),
            rv.con_ron_declarations_checked(),
            ve.statement_authority(),
        );
        let w = vrw(
            rv.nanoda_stack_size_bytes(),
            [nd, cd, ve.axioms().len()],
            rv.leanchecker_paranoid_passed(),
            [s.artifact_blake3(), ve.export_blake3(), cb],
        )?;
        Ok(Re {
            a: w.artifact_blake3(),
            c: s.claim_id(&cb),
            s,
            bc: w.base_closure_blake3(),
            export_blake3: w.export_blake3(),
            tc: self.tc.clone(),
            ns: w.nanoda_stack_bytes(),
            nd,
            cd,
            ax: ve.axioms().to_vec(),
            vt: vec![ve.binding().theorem_name.clone()],
            ms: (sa == SA::ConsumerGenerated).then(|| m.max_stack_bytes()),
            vd: ve.verification_depth(),
            sa: Some(sa),
        })
    }
}
fn cutover(e: &Ve, v: &Rv, m: &Vm, stack: u64) -> RRes<()> {
    let (b, ax) = (e.binding(), e.axioms());
    validate_option_b_cutover_admission(&OptionBCutoverAdmissionInput {
        export_blake3_matches: v.export_blake3() == e.export_blake3(),
        binding_matches: v.binding() == b,
        verification_depth_matches: v.verification_depth() == e.verification_depth(),
        statement_authority_matches: v.statement_authority() == e.statement_authority(),
        trust_model_matches: v.trust_model() == RELEASE_TRUST_MODEL,
        replay_nanoda_stack_bytes: v.nanoda_stack_size_bytes(),
        toolchain_nanoda_stack_bytes: stack,
        paranoid_passed: v.leanchecker_paranoid_passed(),
        nanoda_decls_checked: v.nanoda_declarations_checked(),
        dag_decl_count: e.dag_decl_count(),
        con_ron_decls_checked: v.con_ron_declarations_checked(),
        dag_top_level_decl_count: e.dag_top_level_decl_count(),
        axioms_match_export: v.axioms() == ax,
        all_axioms_permitted: ax.iter().all(|a| {
            is_permitted_axiom_bytes(a.as_bytes()) && RELEASE_PERMITTED_AXIOMS.contains(&a.as_str())
        }),
        manifest_spec_id_matches: m.spec_id() == &b.spec_id,
        manifest_contract_id_matches: m.contract_id() == &b.contract_id,
        manifest_abi_id_matches: m.abi_id() == &b.abi_id,
        manifest_closure_matches: m.semantics_closure_blake3() == &e.base_closure_blake3(),
        manifest_theorem_ast_matches: m.target_theorem_ast_blake3()
            == &e.target_theorem_ast_blake3(),
    })
    .map(|_| ())
    .map_err(|err| {
        de(match err {
            Rce::ReplayExportHashMismatch => re!("OPTB_REPLAY_MISMATCH"),
            Rce::ReplayBindingMismatch => re!("OPTB_BINDING_MISMATCH"),
            Rce::TrustModelMismatch => re!("TRUST_MODEL"),
            Rce::NanodaStackLimitInvalid => re!("STACK_LIMIT_INVALID"),
            Rce::ReplayIncomplete => re!("OPTB_REPLAY_INCOMPLETE"),
            Rce::ForbiddenAxiom => re!("FORBIDDEN_AXIOM"),
            _ => E_MM,
        })
    })
}
