use super::{
    custody::*,
    dn,
    option_b_sandbox::*,
    option_b_stmt_builder::*,
    receipt::{verify_receipt_witness, ReleaseReceipt, VerificationDepth},
    spec_manifest::{
        verify_spec_profile_manifest, UntrustedSpecProfileManifest, VerifiedSpecProfileManifest,
    },
    RRes,
};
use crate::pqc_lms::LmsPublicKey;
use noble_pcc_elf_core::tcb_parsers::release_checker_core::*;
use noble_ssa_ast::SwImportId;
use noble_verify_core::{
    evidence::ExecutionModel,
    linked_admission::ValidatedLinkedGraph,
    resource_bound::{AccountingRule, BoundExpr, InputDomain, ProvenBound, ResourceUnit},
};
use std::{
    collections::BTreeMap,
    path::{Path, PathBuf},
};
pub const RELEASE_CLAIM_ID_DOMAIN: &str = "noble-pcc-release-claim-id/v1";
macro_rules! re {
    ($s:literal) => {
        concat!("E_RELEASE_", $s)
    };
}
const E_MM: &str = re!("OPTB_MANIFEST_MISMATCH");
type S = String;
type B3 = [u8; 32];
type RR = ReleaseReceipt;
type SA = OptionBStatementAuthority;
type VD = VerificationDepth;
type Ve = VerifiedOptionBExport;
type Rv = OptionBReplayVerdict;
type Vm = VerifiedSpecProfileManifest;
pub fn decode_hex_32(hex: &str, field: &str) -> RRes<B3> {
    noble_pcc_elf_core::tcb_parsers::export_dag_parse_core::decode_hex32_nostd(
        hex.trim().as_bytes(),
    )
    .map_err(|_| dn(re!("INVALID_HEX_DIGEST"), format!("`{field}` hex")))
}
pub(crate) fn decode_strict_lower_hex_32(hex: &str, field: &str, code: &'static str) -> RRes<B3> {
    ensure_dn!(
        hex.len() == 64 && hex.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')),
        code,
        "`{field}` lower hex"
    );
    decode_hex_32(hex, field).map_err(|e| dn(code, e.message))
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
    fn meta(&self, h: Option<&mut crate::HashBuf>) -> (&'static str, B3) {
        let put = |n: Option<&str>, bs: &[&B3], t: Option<(&str, &B3)>| {
            if let Some(h) = h {
                if let Some(n) = n {
                    h.cstr(n);
                }
                for &b in bs {
                    h.raw(b);
                }
                if let Some((t, g)) = t {
                    h.cstr(t);
                    h.raw(g);
                }
            }
        };
        match self {
            Self::StoreWorld {
                fn_name: n,
                ssa_blake3: a,
                elf_text_blake3: e,
                stmt_blake3: s,
            } => {
                put(Some(n), &[a, e, s], None);
                ("store_world", *e)
            }
            Self::StoreWorldRegalloc {
                fn_name: n,
                ssa_blake3: a,
                alloc_map_blake3: m,
                elf_text_blake3: e,
                stmt_blake3: s,
            } => {
                put(Some(n), &[a, m, e, s], None);
                ("store_world_regalloc", *e)
            }
            Self::OptionBVerifiedExport {
                spec_id: s,
                contract_id: c,
                abi_id: a,
                candidate_ssa_blake3: k,
                artifact_blake3: r,
                theorem_name: t,
                target_theorem_ast_blake3: g,
            } => {
                put(None, &[s, c, a, k, r], Some((t, g)));
                ("option_b_verified_export", *r)
            }
        }
    }
    pub fn kind_tag(&self) -> &'static str {
        self.meta(None).0
    }
    pub fn artifact_blake3(&self) -> B3 {
        self.meta(None).1
    }
    pub fn claim_id(&self, src: &B3) -> B3 {
        let mut h = crate::HashBuf::new(RELEASE_CLAIM_ID_DOMAIN);
        h.raw(src);
        h.cstr(self.kind_tag());
        self.meta(Some(&mut h));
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
impl<'a> BoundObligation<'a> {
    pub fn for_option_b_export(e: &'a Ve, v: &'a Rv, m: &'a Vm) -> RRes<Self> {
        check_cutover(e, v, m, RELEASE_NANODA_STACK_BYTES)?;
        let b = e.binding();
        Ok(Self {
            subject: Subject::OptionBVerifiedExport {
                spec_id: b.spec_id,
                contract_id: b.contract_id,
                abi_id: b.abi_id,
                candidate_ssa_blake3: b.candidate_ssa_blake3,
                artifact_blake3: b.artifact_blake3,
                theorem_name: b.theorem_name.clone(),
                target_theorem_ast_blake3: e.target_theorem_ast_blake3(),
            },
            ve: e,
            rv: v,
            m,
        })
    }
    pub fn subject(&self) -> &Subject {
        &self.subject
    }
}
#[doc = "```compile_fail,E0451\nuse noble_pcc::release::ReleaseEvidence as E; fn f() -> E { E { subject: todo!(), artifact_blake3: todo!(), claim_id: todo!(), base_closure_blake3: todo!(), export_blake3: todo!(), tc: todo!(), nanoda_stack_size_bytes: todo!(), nanoda_declarations_checked: todo!(), con_ron_declarations_checked: todo!(), axioms: todo!(), verified_theorems: todo!(), certified_max_stack_bytes: todo!(), verification_depth: todo!(), statement_authority: todo!() } }\n```"]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReleaseEvidence {
    subject: Subject,
    artifact_blake3: B3,
    claim_id: B3,
    base_closure_blake3: B3,
    export_blake3: [u8; 32],
    tc: PinnedToolchain,
    nanoda_stack_size_bytes: u64,
    nanoda_declarations_checked: usize,
    con_ron_declarations_checked: usize,
    axioms: Vec<S>,
    verified_theorems: Vec<S>,
    certified_max_stack_bytes: Option<u64>,
    verification_depth: VD,
    statement_authority: Option<SA>,
}
macro_rules! ev_get {
    (r [$($n:ident),+]: $t:ty; $($r:tt)*) => { $(pub fn $n(&self) -> &$t { &self.$n })+ ev_get!($($r)*); };
    (c [$($n:ident),+]: $t:ty; $($r:tt)*) => { $(pub const fn $n(&self) -> $t { self.$n })+ ev_get!($($r)*); };
    () => {};
}
impl ReleaseEvidence {
    ev_get!(
        r [subject]: Subject;
        r [artifact_blake3, claim_id, base_closure_blake3, export_blake3]: B3;
        r [tc]: PinnedToolchain;
        c [nanoda_stack_size_bytes]: u64;
        c [nanoda_declarations_checked, con_ron_declarations_checked]: usize;
        r [axioms, verified_theorems]: [S];
        c [certified_max_stack_bytes]: Option<u64>;
        c [verification_depth]: VD;
        c [statement_authority]: Option<SA>;
    );
    pub fn source_closure_blake3(&self) -> &B3 {
        &self.base_closure_blake3
    }
    pub const fn trust_model(&self) -> &'static str {
        RELEASE_TRUST_MODEL
    }
}
type CertCtx<'a> = (
    &'a OptionBPinnedBaseClosure,
    &'a UntrustedSpecProfileManifest,
    &'a LmsPublicKey,
    &'a [SwImportId],
);
macro_rules! optb_api {
    (@st $n:ident, { $($sf:ident : $st:ty),+ }, { $($(#[$m:meta])* $f:ident : $t:ty),+ }, |$s:ident| $src:expr) => {
        #[derive(Clone, Debug)]
        pub struct $n<'a> {
            $(pub $sf: $st,)+
            $($(#[$m])* pub $f: $t,)+
            pub pinned_base: &'a OptionBPinnedBaseClosure,
            pub untrusted_manifest: &'a UntrustedSpecProfileManifest,
            pub pinned_lms_pubkey: &'a LmsPublicKey,
            pub admitted_sw_imports: &'a [SwImportId],
        }
        impl<'a> $n<'a> {
            fn ctx(&self) -> CertCtx<'a> {
                (self.pinned_base, self.untrusted_manifest, self.pinned_lms_pubkey, self.admitted_sw_imports)
            }
            fn src(&self) -> ExportSrc<'a> {
                let $s = self;
                $src
            }
        }
    };
    (@mk $n:ident, sb, { $($t:tt)+ }) => {
        optb_api!(
            @st $n,
            {
                sandbox_policy: &'a OptionBSandboxPolicy,
                module_name: &'a str,
                untrusted_lean_source: &'a str,
                export_roots: &'a [&'a str],
                staged_base_olean_dir: Option<&'a Path>
            },
            { $($t)+ },
            |s| ExportSrc::Sb(s.sandbox_policy, s.module_name, s.untrusted_lean_source, s.export_roots, s.staged_base_olean_dir)
        );
    };
    (@mk $n:ident, raw, { $($t:tt)+ }) => {
        optb_api!(@st $n, { raw_ndjson: &'a [u8] }, { $($t)+ }, |s| ExportSrc::Raw(s.raw_ndjson));
    };
    ({ $($f:ident => $r:ident ($k:ident));+; } { $($p:ident, $l:ident => $sr:ident ($sk:ident));+; }) => {
        $( optb_api!(@mk $r, $k, { binding: &'a OptionBTargetBinding, #[doc(hidden)] expected_theorem_ast: &'a OptionBExprAst }); )+
        $(
            optb_api!(@mk $sr, $sk, { consumer_spec: ConsumerStoreWorldSpec<'a> });
            pub fn $p(tc: PinnedToolchain, ms: u64, r: $sr<'_>) -> RRes<RR> {
                mkc(tc, ms).$p(r)
            }
            pub fn $l(tc: PinnedToolchain, ms: u64, r: $sr<'_>, c: &str, g: &ValidatedLinkedGraph) -> RRes<RR> {
                mkc(tc, ms).$l(r, c, g)
            }
        )+
        impl ReleaseChecker {
            $(
                pub fn $f(&self, r: $r<'_>) -> RRes<RR> {
                    self.run_pipe(r.src(), Statement::External(r.binding, r.expected_theorem_ast), r.ctx())
                }
            )+
            $(
                pub fn $p(&self, r: $sr<'_>) -> RRes<RR> {
                    self.run_ssa(r.src(), &r.consumer_spec, None, r.ctx())
                }
                pub fn $l(&self, r: $sr<'_>, c: &str, g: &ValidatedLinkedGraph) -> RRes<RR> {
                    self.run_ssa(r.src(), &r.consumer_spec, Some((c, g)), r.ctx())
                }
            )+
        }
    };
}
fn mkc(tc: PinnedToolchain, ms: u64) -> ReleaseChecker {
    ReleaseChecker::new(tc, ms, None)
}
optb_api!(
    {
        certify_option_b => OptionBCertifyRequest (sb);
        certify_option_b_export => OptionBExportCertifyRequest (raw);
    }
    {
        certify_option_b_from_ssa, certify_linked_option_b_from_ssa => OptionBConsumerSsaCertifyRequest (sb);
        certify_option_b_export_from_ssa, certify_linked_option_b_export_from_ssa => OptionBExportConsumerSsaCertifyRequest (raw);
    }
);
pub fn certify_option_b(tc: PinnedToolchain, ms: u64, r: OptionBCertifyRequest<'_>) -> RRes<RR> {
    mkc(tc, ms).certify_option_b(r)
}
pub fn certify_option_b_export(
    tc: PinnedToolchain,
    ms: u64,
    r: OptionBExportCertifyRequest<'_>,
) -> RRes<RR> {
    mkc(tc, ms).certify_option_b_export(r)
}
enum ExportSrc<'a> {
    Sb(
        &'a OptionBSandboxPolicy,
        &'a str,
        &'a str,
        &'a [&'a str],
        Option<&'a Path>,
    ),
    Raw(&'a [u8]),
}
#[derive(Clone, Debug)]
pub struct ReleaseChecker {
    tc: PinnedToolchain,
    ms: u64,
    warm: Option<PathBuf>,
}
impl ReleaseChecker {
    pub fn new(tc: PinnedToolchain, ms: u64, warm: Option<PathBuf>) -> Self {
        Self { tc, ms, warm }
    }
    fn no_cache(&self) -> RRes<()> {
        check_no_olean_cache_configured(self.warm.is_some())
            .map_err(|_| dn(re!("OPTB_OLEAN_CACHE_FORBIDDEN"), "warm cache"))
    }
    fn run_pipe(
        &self,
        src: ExportSrc<'_>,
        stmt: Statement<'_>,
        (pb, um, pk, imps): CertCtx<'_>,
    ) -> RRes<RR> {
        self.no_cache()?;
        let (b, m) = (
            match stmt {
                Statement::External(b, _) => b,
                Statement::Consumer(b) => b.binding(),
            },
            verify_spec_profile_manifest(um, pk, imps)?,
        );
        ensure_err!(
            m.spec_id() == &b.spec_id
                && m.contract_id() == &b.contract_id
                && m.abi_id() == &b.abi_id
                && m.semantics_closure_blake3() == &pb.closure_blake3(),
            dn(E_MM, "m")
        );
        let buf;
        let nd = match src {
            ExportSrc::Sb(pol, mn, s, roots, base) => {
                buf = elaborate_and_export_in_sandbox(pol, &self.tc, mn, s, roots, base)?;
                buf.raw_ndjson()
            }
            ExportSrc::Raw(raw) => raw,
        };
        if let Statement::Consumer(built) = &stmt {
            ensure_err!(built.max_stack_bytes == m.max_stack_bytes(), dn(E_MM, "s"));
        }
        let ve = verify_statement(nd, stmt, pb)?;
        ensure_err!(
            m.target_theorem_ast_blake3() == &ve.target_theorem_ast_blake3()
                && m.semantics_closure_blake3() == &ve.base_closure_blake3(),
            dn(E_MM, "ast")
        );
        self.certify_verified_option_b(
            &ve,
            &replay_option_b_export_triple_kernel(&ve, &self.tc, self.ms)?,
            &m,
        )
    }
    fn run_ssa(
        &self,
        src: ExportSrc<'_>,
        spec: &ConsumerStoreWorldSpec<'_>,
        linked: Option<(&str, &ValidatedLinkedGraph)>,
        ctx: CertCtx<'_>,
    ) -> RRes<RR> {
        let b = match linked {
            Some((c, g)) => build_consumer_linked_store_world_obligation(spec, c, g)?,
            None => build_consumer_store_world_obligation(spec)?,
        };
        self.run_pipe(src, Statement::Consumer(&b), ctx)
    }
    pub fn certify_verified_option_b(&self, e: &Ve, v: &Rv, m: &Vm) -> RRes<RR> {
        self.certify_verified_option_b_with_bound(e, v, m, None)
    }
    pub fn certify_verified_option_b_with_bound(
        &self,
        e: &Ve,
        v: &Rv,
        m: &Vm,
        bound: Option<&ProvenBound>,
    ) -> RRes<RR> {
        self.no_cache()?;
        let ev = self.certify(BoundObligation::for_option_b_export(e, v, m)?)?;
        if let Some(b) = bound {
            return RR::from_evidence_with_proven_bound(&ev, b);
        }
        if let (Some(SA::ConsumerGenerated), Some(ms), Some(thm)) = (
            ev.statement_authority,
            ev.certified_max_stack_bytes,
            ev.verified_theorems.first(),
        ) {
            if ev.verification_depth != VD::StatementChecked {
                validate_verified_stack_bound_mint(true, false, true, true)
                    .map_err(|e| dn(re!("RECEIPT_BOUND_UNPROVED"), format!("mint: {e:?}")))?;
                let b = ProvenBound::new(
                    ResourceUnit::StackBytes,
                    InputDomain::new("store_world_entry", BTreeMap::new())
                        .map_err(|e| dn(e.code, e.message))?,
                    BoundExpr::Const(ms),
                    ExecutionModel::X86_64StoreWorld,
                    AccountingRule::StaticPeakStackBytes,
                    thm.as_str(),
                )
                .map_err(|e| dn(e.code, e.message))?;
                return RR::from_evidence_with_proven_bound(&ev, &b);
            }
        }
        RR::from_evidence(&ev)
    }
    pub fn certify(&self, input: BoundObligation<'_>) -> RRes<ReleaseEvidence> {
        self.no_cache()?;
        let BoundObligation { subject, ve, rv, m } = input;
        check_cutover(ve, rv, m, self.tc.nanoda_stack_bytes())?;
        let cb = ve.base_closure_blake3();
        let w = verify_receipt_witness(
            rv.nanoda_stack_size_bytes(),
            rv.nanoda_declarations_checked(),
            rv.con_ron_declarations_checked(),
            rv.leanchecker_paranoid_passed(),
            ve.axioms().len(),
            subject.artifact_blake3(),
            ve.export_blake3(),
            cb,
        )?;
        Ok(ReleaseEvidence {
            artifact_blake3: w.artifact_blake3(),
            claim_id: subject.claim_id(&cb),
            subject,
            base_closure_blake3: w.base_closure_blake3(),
            export_blake3: w.export_blake3(),
            tc: self.tc.clone(),
            nanoda_stack_size_bytes: w.nanoda_stack_bytes(),
            nanoda_declarations_checked: rv.nanoda_declarations_checked(),
            con_ron_declarations_checked: rv.con_ron_declarations_checked(),
            axioms: ve.axioms().to_vec(),
            verified_theorems: vec![ve.binding().theorem_name.clone()],
            certified_max_stack_bytes: (ve.statement_authority() == SA::ConsumerGenerated)
                .then(|| m.max_stack_bytes()),
            verification_depth: ve.verification_depth(),
            statement_authority: Some(ve.statement_authority()),
        })
    }
}
fn check_cutover(e: &Ve, v: &Rv, m: &Vm, stack: u64) -> RRes<()> {
    let b = e.binding();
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
        axioms_match_export: v.axioms() == e.axioms(),
        all_axioms_permitted: e.axioms().iter().all(|a| {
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
        use ReleaseCheckerCoreError as E;
        dn(
            match err {
                E::ReplayExportHashMismatch => re!("OPTB_REPLAY_MISMATCH"),
                E::ReplayBindingMismatch => re!("OPTB_BINDING_MISMATCH"),
                E::TrustModelMismatch => re!("TRUST_MODEL"),
                E::NanodaStackLimitInvalid => re!("STACK_LIMIT_INVALID"),
                E::ReplayIncomplete => re!("OPTB_REPLAY_INCOMPLETE"),
                E::ForbiddenAxiom => re!("FORBIDDEN_AXIOM"),
                _ => E_MM,
            },
            format!("cutover: {err:?}"),
        )
    })
}
