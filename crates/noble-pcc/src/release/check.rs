use super::{
    custody::{
        PinnedToolchain, ReleaseDenial, RELEASE_NANODA_STACK_BYTES, RELEASE_PERMITTED_AXIOMS,
        RELEASE_TRUST_MODEL,
    },
    dn, hex32,
    option_b_sandbox::{
        elaborate_and_export_in_sandbox, replay_option_b_export_triple_kernel, verify_statement,
        OptionBExprAst, OptionBPinnedBaseClosure, OptionBReplayVerdict, OptionBSandboxPolicy,
        OptionBStatementAuthority, OptionBTargetBinding, Statement, VerifiedOptionBExport,
    },
    option_b_stmt_builder::{
        build_consumer_linked_store_world_obligation, build_consumer_store_world_obligation,
        ConsumerStoreWorldSpec,
    },
    receipt::{verify_receipt_witness, ReleaseReceipt, VerificationDepth},
    spec_manifest::{
        verify_spec_profile_manifest, UntrustedSpecProfileManifest, VerifiedSpecProfileManifest,
    },
    RRes,
};
use crate::pqc_lms::LmsPublicKey;
use noble_pcc_elf_core::tcb_parsers::release_checker_core::{
    check_no_olean_cache_configured, is_permitted_axiom_bytes, validate_option_b_cutover_admission,
    validate_verified_stack_bound_mint, OptionBCutoverAdmissionInput, ReleaseCheckerCoreError,
};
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
const PCC_OPTB_STMT_DOMAIN: &str = "noble-pcc-option-b-export-stmt/v1";
const E_MM: &str = "E_RELEASE_OPTB_MANIFEST_MISMATCH";
type SA = OptionBStatementAuthority;
type VD = VerificationDepth;
type Ve = VerifiedOptionBExport;
type Rv = OptionBReplayVerdict;
type Vm = VerifiedSpecProfileManifest;
pub fn decode_hex_32(hex: &str, field: &str) -> RRes<[u8; 32]> {
    noble_pcc_elf_core::tcb_parsers::export_dag_parse_core::decode_hex32_nostd(
        hex.trim().as_bytes(),
    )
    .map_err(|_| {
        dn(
            "E_RELEASE_INVALID_HEX_DIGEST",
            format!("field `{field}` must be 64 hex chars"),
        )
    })
}
pub(crate) fn decode_strict_lower_hex_32(
    hex: &str,
    field: &str,
    code: &'static str,
) -> RRes<[u8; 32]> {
    ensure_dn!(
        hex.len() == 64 && hex.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')),
        code,
        "field `{field}` must be 64 lowercase hex chars"
    );
    decode_hex_32(hex, field).map_err(|e| dn(code, e.message))
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Subject {
    StoreWorld {
        fn_name: String,
        ssa_blake3: [u8; 32],
        elf_text_blake3: [u8; 32],
        stmt_blake3: [u8; 32],
    },
    StoreWorldRegalloc {
        fn_name: String,
        ssa_blake3: [u8; 32],
        alloc_map_blake3: [u8; 32],
        elf_text_blake3: [u8; 32],
        stmt_blake3: [u8; 32],
    },
    OptionBVerifiedExport {
        spec_id: [u8; 32],
        contract_id: [u8; 32],
        abi_id: [u8; 32],
        candidate_ssa_blake3: [u8; 32],
        artifact_blake3: [u8; 32],
        theorem_name: String,
        target_theorem_ast_blake3: [u8; 32],
    },
}
impl Subject {
    pub const fn kind_tag(&self) -> &'static str {
        match self {
            Self::StoreWorld {
                fn_name: _,
                ssa_blake3: _,
                elf_text_blake3: _,
                stmt_blake3: _,
            } => "store_world",
            Self::StoreWorldRegalloc {
                fn_name: _,
                ssa_blake3: _,
                alloc_map_blake3: _,
                elf_text_blake3: _,
                stmt_blake3: _,
            } => "store_world_regalloc",
            Self::OptionBVerifiedExport {
                spec_id: _,
                contract_id: _,
                abi_id: _,
                candidate_ssa_blake3: _,
                artifact_blake3: _,
                theorem_name: _,
                target_theorem_ast_blake3: _,
            } => "option_b_verified_export",
        }
    }
    pub fn artifact_blake3(&self) -> [u8; 32] {
        match self {
            Self::StoreWorld {
                fn_name: _,
                ssa_blake3: _,
                elf_text_blake3,
                stmt_blake3: _,
            }
            | Self::StoreWorldRegalloc {
                fn_name: _,
                ssa_blake3: _,
                alloc_map_blake3: _,
                elf_text_blake3,
                stmt_blake3: _,
            } => *elf_text_blake3,
            Self::OptionBVerifiedExport {
                spec_id: _,
                contract_id: _,
                abi_id: _,
                candidate_ssa_blake3: _,
                artifact_blake3,
                theorem_name: _,
                target_theorem_ast_blake3: _,
            } => *artifact_blake3,
        }
    }
    pub fn claim_id(&self, source_closure_blake3: &[u8; 32]) -> [u8; 32] {
        let mut h = crate::HashBuf::new(RELEASE_CLAIM_ID_DOMAIN);
        h.raw(source_closure_blake3);
        h.cstr(self.kind_tag());
        match self {
            Self::StoreWorld {
                fn_name,
                ssa_blake3,
                elf_text_blake3,
                stmt_blake3,
            } => {
                h.cstr(fn_name);
                for b in [ssa_blake3, elf_text_blake3, stmt_blake3] {
                    h.raw(b);
                }
            }
            Self::StoreWorldRegalloc {
                fn_name,
                ssa_blake3,
                alloc_map_blake3,
                elf_text_blake3,
                stmt_blake3,
            } => {
                h.cstr(fn_name);
                for b in [ssa_blake3, alloc_map_blake3, elf_text_blake3, stmt_blake3] {
                    h.raw(b);
                }
            }
            Self::OptionBVerifiedExport {
                spec_id,
                contract_id,
                abi_id,
                candidate_ssa_blake3,
                artifact_blake3,
                theorem_name,
                target_theorem_ast_blake3,
            } => {
                for b in [
                    spec_id,
                    contract_id,
                    abi_id,
                    candidate_ssa_blake3,
                    artifact_blake3,
                ] {
                    h.raw(b);
                }
                h.cstr(theorem_name);
                h.raw(target_theorem_ast_blake3);
            }
        }
        h.bytes()
    }
}
#[derive(Debug)]
pub struct BoundObligation<'a> {
    subject: Subject,
    mod_name: String,
    stmt_blake3: String,
    verified_export: &'a VerifiedOptionBExport,
    replay_verdict: &'a OptionBReplayVerdict,
    manifest: &'a VerifiedSpecProfileManifest,
}
impl<'a> BoundObligation<'a> {
    pub fn for_option_b_export(exp: &'a Ve, verdict: &'a Rv, manifest: &'a Vm) -> RRes<Self> {
        check_cutover(exp, verdict, manifest, RELEASE_NANODA_STACK_BYTES)?;
        let OptionBTargetBinding {
            spec_id,
            contract_id,
            abi_id,
            candidate_ssa_blake3,
            artifact_blake3,
            ref theorem_name,
            expected_defs: _,
        } = *exp.binding();
        let (target_theorem_ast_blake3, mut h) = (
            exp.target_theorem_ast_blake3(),
            crate::HashBuf::new(PCC_OPTB_STMT_DOMAIN),
        );
        for p in [
            &spec_id,
            &contract_id,
            &abi_id,
            &candidate_ssa_blake3,
            &artifact_blake3,
            &target_theorem_ast_blake3,
            &exp.export_blake3(),
        ] {
            h.raw(p);
        }
        Ok(Self {
            subject: Subject::OptionBVerifiedExport {
                spec_id,
                contract_id,
                abi_id,
                candidate_ssa_blake3,
                artifact_blake3,
                theorem_name: theorem_name.clone(),
                target_theorem_ast_blake3,
            },
            mod_name: format!("OptionBExport_{}", hex32(&artifact_blake3)),
            stmt_blake3: h.hex(),
            verified_export: exp,
            replay_verdict: verdict,
            manifest,
        })
    }
    pub fn subject(&self) -> &Subject {
        &self.subject
    }
}
#[doc = "```compile_fail,E0451\nuse noble_pcc::release::{OptionBStatementAuthority, ReleaseEvidence, Subject, VerificationDepth}; fn forge(subject: Subject) -> ReleaseEvidence { ReleaseEvidence { subject, artifact_blake3: [0u8; 32], claim_id: [0u8; 32], source_closure_blake3: [0u8; 32], base_closure_blake3: [0u8; 32], semantics_blake3: String::new(), stmt_blake3: String::new(), lean_module: String::new(), lean_binary_sha256: String::new(), libleanshared_sha256: String::new(), leanexport_sha256: String::new(), nanoda_sha256: String::new(), nanoda_stack_size_bytes: 0, nanoda_declarations_checked: 0, con_ron_sha256: String::new(), con_ron_passed: true, con_ron_ms: 0, con_ron_declarations_checked: 0, leanchecker_paranoid_sha256: String::new(), export_blake3: [0u8; 32], export_format_version: String::new(), exported_bytes: 0, axioms: Vec::new(), verified_theorems: Vec::new(), certified_max_stack_bytes: None, trust_model: \"\", verification_depth: VerificationDepth::SpecVerified, statement_authority: Some(OptionBStatementAuthority::ConsumerGenerated) } }\n```"]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReleaseEvidence {
    subject: Subject,
    artifact_blake3: [u8; 32],
    claim_id: [u8; 32],
    source_closure_blake3: [u8; 32],
    base_closure_blake3: [u8; 32],
    semantics_blake3: String,
    stmt_blake3: String,
    lean_module: String,
    lean_binary_sha256: String,
    libleanshared_sha256: String,
    leanexport_sha256: String,
    nanoda_sha256: String,
    nanoda_stack_size_bytes: u64,
    nanoda_declarations_checked: usize,
    con_ron_sha256: String,
    con_ron_passed: bool,
    con_ron_ms: u64,
    con_ron_declarations_checked: usize,
    leanchecker_paranoid_sha256: String,
    export_blake3: [u8; 32],
    export_format_version: String,
    exported_bytes: usize,
    axioms: Vec<String>,
    verified_theorems: Vec<String>,
    certified_max_stack_bytes: Option<u64>,
    trust_model: &'static str,
    verification_depth: VerificationDepth,
    statement_authority: Option<OptionBStatementAuthority>,
}
impl ReleaseEvidence {
    getters!(
        ref subject: Subject;
        ref artifact_blake3: [u8; 32];
        ref claim_id: [u8; 32];
        ref source_closure_blake3: [u8; 32];
        ref base_closure_blake3: [u8; 32];
        str semantics_blake3: &str;
        str stmt_blake3: &str;
        str lean_module: &str;
        str lean_binary_sha256: &str;
        str libleanshared_sha256: &str;
        str leanexport_sha256: &str;
        str nanoda_sha256: &str;
        copy nanoda_stack_size_bytes: u64;
        copy nanoda_declarations_checked: usize;
        str con_ron_sha256: &str;
        copy con_ron_passed: bool;
        copy con_ron_ms: u64;
        copy con_ron_declarations_checked: usize;
        str leanchecker_paranoid_sha256: &str;
        ref export_blake3: [u8; 32];
        str export_format_version: &str;
        copy exported_bytes: usize;
        ref axioms: [String];
        ref verified_theorems: [String];
        copy certified_max_stack_bytes: Option<u64>;
        copy trust_model: &'static str;
        copy verification_depth: VerificationDepth;
        copy statement_authority: Option<OptionBStatementAuthority>;
    );
    pub fn export_blake3_hex(&self) -> String {
        hex32(&self.export_blake3)
    }
}
type CertCtx<'a> = (
    &'a OptionBPinnedBaseClosure,
    &'a UntrustedSpecProfileManifest,
    &'a LmsPublicKey,
    &'a [SwImportId],
);
macro_rules! optb_req {
    ($( $name:ident ($src:ident) { $($(#[$m:meta])* $f:ident : $t:ty),+ $(,)? } );+ $(;)?) => {
        $(
            #[derive(Clone, Debug)]
            pub struct $name<'a> {
                $( $(#[$m])* pub $f: $t, )+
                pub pinned_base: &'a OptionBPinnedBaseClosure,
                pub untrusted_manifest: &'a UntrustedSpecProfileManifest,
                pub pinned_lms_pubkey: &'a LmsPublicKey,
                pub admitted_sw_imports: &'a [SwImportId],
            }
            impl<'a> $name<'a> {
                fn ctx(&self) -> CertCtx<'a> {
                    (self.pinned_base, self.untrusted_manifest, self.pinned_lms_pubkey, self.admitted_sw_imports)
                }
                optb_req!(@src $src);
            }
        )+
    };
    (@src sb) => {
        fn src(&self) -> ExportSrc<'a> {
            ExportSrc::Sandbox(self.sandbox_policy, self.module_name, self.untrusted_lean_source, self.export_roots, self.staged_base_olean_dir)
        }
    };
    (@src raw) => {
        fn src(&self) -> ExportSrc<'a> { ExportSrc::Raw(self.raw_ndjson) }
    };
}
optb_req!(
    OptionBCertifyRequest (sb) {
        sandbox_policy: &'a OptionBSandboxPolicy,
        module_name: &'a str,
        untrusted_lean_source: &'a str,
        export_roots: &'a [&'a str],
        staged_base_olean_dir: Option<&'a Path>,
        binding: &'a OptionBTargetBinding,
        #[doc(hidden)]
        expected_theorem_ast: &'a OptionBExprAst,
    };
    OptionBExportCertifyRequest (raw) {
        raw_ndjson: &'a [u8],
        binding: &'a OptionBTargetBinding,
        #[doc(hidden)]
        expected_theorem_ast: &'a OptionBExprAst,
    };
    OptionBConsumerSsaCertifyRequest (sb) {
        sandbox_policy: &'a OptionBSandboxPolicy,
        module_name: &'a str,
        untrusted_lean_source: &'a str,
        export_roots: &'a [&'a str],
        staged_base_olean_dir: Option<&'a Path>,
        consumer_spec: ConsumerStoreWorldSpec<'a>,
    };
    OptionBExportConsumerSsaCertifyRequest (raw) {
        raw_ndjson: &'a [u8],
        consumer_spec: ConsumerStoreWorldSpec<'a>,
    };
);
macro_rules! certify_fns {
    ($( $f:ident ($($a:ident : $t:ty),+) );+ $(;)?) => {
        $(
            pub fn $f(tc: PinnedToolchain, ms: u64, $($a: $t),+) -> RRes<ReleaseReceipt> {
                ReleaseChecker::new(tc, ms, None).$f($($a),+)
            }
        )+
    };
}
certify_fns!(
    certify_option_b(r: OptionBCertifyRequest<'_>);
    certify_option_b_export(r: OptionBExportCertifyRequest<'_>);
    certify_option_b_from_ssa(r: OptionBConsumerSsaCertifyRequest<'_>);
    certify_option_b_export_from_ssa(r: OptionBExportConsumerSsaCertifyRequest<'_>);
    certify_linked_option_b_from_ssa(r: OptionBConsumerSsaCertifyRequest<'_>, c: &str, g: &ValidatedLinkedGraph);
    certify_linked_option_b_export_from_ssa(r: OptionBExportConsumerSsaCertifyRequest<'_>, c: &str, g: &ValidatedLinkedGraph);
);
macro_rules! ssa_certify_methods {
    ($( $plain:ident, $linked:ident, $req:ident );+ $(;)?) => {
        $(
            pub fn $plain(&self, r: $req<'_>) -> RRes<ReleaseReceipt> {
                self.run_ssa(r.src(), &r.consumer_spec, None, r.ctx())
            }
            pub fn $linked(&self, r: $req<'_>, c: &str, g: &ValidatedLinkedGraph) -> RRes<ReleaseReceipt> {
                self.run_ssa(r.src(), &r.consumer_spec, Some((c, g)), r.ctx())
            }
        )+
    };
}
enum ExportSrc<'a> {
    Sandbox(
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
    toolchain: PinnedToolchain,
    timeout_ms: u64,
    rejected_warm_cache_dir: Option<PathBuf>,
}
impl ReleaseChecker {
    pub fn new(
        toolchain: PinnedToolchain,
        timeout_ms: u64,
        warm_cache_dir: Option<PathBuf>,
    ) -> Self {
        Self {
            toolchain,
            timeout_ms,
            rejected_warm_cache_dir: warm_cache_dir,
        }
    }
    fn ensure_no_olean_cache(&self) -> RRes<()> {
        check_no_olean_cache_configured(self.rejected_warm_cache_dir.is_some()).map_err(|_| {
            dn(
                "E_RELEASE_OPTB_OLEAN_CACHE_FORBIDDEN",
                "forbids .olean warm_cache_dir",
            )
        })
    }
    fn run_pipeline(
        &self,
        src: ExportSrc<'_>,
        stmt: Statement<'_>,
        (pb, um, pk, imps): CertCtx<'_>,
    ) -> RRes<ReleaseReceipt> {
        self.ensure_no_olean_cache()?;
        let (binding, m) = (
            match stmt {
                Statement::External(b, _) => b,
                Statement::Consumer(b) => b.binding(),
            },
            verify_spec_profile_manifest(um, pk, imps)?,
        );
        let OptionBTargetBinding {
            spec_id,
            contract_id,
            abi_id,
            candidate_ssa_blake3: _,
            artifact_blake3: _,
            theorem_name: _,
            expected_defs: _,
        } = *binding;
        ensure_dn!(
            m.spec_id() == &spec_id
                && m.contract_id() == &contract_id
                && m.abi_id() == &abi_id
                && m.semantics_closure_blake3() == &pb.closure_blake3(),
            E_MM,
            "manifest disagrees with binding/closure"
        );
        let buf;
        let ndjson = match src {
            ExportSrc::Sandbox(pol, mn, s, roots, base) => {
                buf = elaborate_and_export_in_sandbox(pol, &self.toolchain, mn, s, roots, base)?;
                buf.raw_ndjson()
            }
            ExportSrc::Raw(raw) => raw,
        };
        if let Statement::Consumer(built) = &stmt {
            ensure_dn!(
                built.max_stack_bytes == m.max_stack_bytes(),
                E_MM,
                "stack bound mismatch"
            );
        }
        let ve = verify_statement(ndjson, stmt, pb)?;
        ensure_dn!(
            m.target_theorem_ast_blake3() == &ve.target_theorem_ast_blake3()
                && m.semantics_closure_blake3() == &ve.base_closure_blake3(),
            E_MM,
            "manifest target_theorem_ast mismatch"
        );
        self.certify_verified_option_b(
            &ve,
            &replay_option_b_export_triple_kernel(&ve, &self.toolchain, self.timeout_ms)?,
            &m,
        )
    }
    fn run_ssa(
        &self,
        src: ExportSrc<'_>,
        spec: &ConsumerStoreWorldSpec<'_>,
        linked: Option<(&str, &ValidatedLinkedGraph)>,
        ctx: CertCtx<'_>,
    ) -> RRes<ReleaseReceipt> {
        let b = match linked {
            Some((c, g)) => build_consumer_linked_store_world_obligation(spec, c, g)?,
            None => build_consumer_store_world_obligation(spec)?,
        };
        self.run_pipeline(src, Statement::Consumer(&b), ctx)
    }
    pub fn certify_option_b(&self, r: OptionBCertifyRequest<'_>) -> RRes<ReleaseReceipt> {
        self.run_pipeline(
            r.src(),
            Statement::External(r.binding, r.expected_theorem_ast),
            r.ctx(),
        )
    }
    pub fn certify_option_b_export(
        &self,
        r: OptionBExportCertifyRequest<'_>,
    ) -> RRes<ReleaseReceipt> {
        self.run_pipeline(
            r.src(),
            Statement::External(r.binding, r.expected_theorem_ast),
            r.ctx(),
        )
    }
    ssa_certify_methods!(
        certify_option_b_from_ssa,
        certify_linked_option_b_from_ssa,
        OptionBConsumerSsaCertifyRequest;
        certify_option_b_export_from_ssa,
        certify_linked_option_b_export_from_ssa,
        OptionBExportConsumerSsaCertifyRequest;
    );
    pub fn certify_verified_option_b(&self, e: &Ve, v: &Rv, m: &Vm) -> RRes<ReleaseReceipt> {
        self.certify_verified_option_b_with_bound(e, v, m, None)
    }
    pub fn certify_verified_option_b_with_bound(
        &self,
        e: &Ve,
        v: &Rv,
        m: &Vm,
        bound: Option<&ProvenBound>,
    ) -> RRes<ReleaseReceipt> {
        self.ensure_no_olean_cache()?;
        let ev = self.certify(BoundObligation::for_option_b_export(e, v, m)?)?;
        if let Some(b) = bound {
            return ReleaseReceipt::from_evidence_with_proven_bound(&ev, b);
        }
        if let (Some(SA::ConsumerGenerated), Some(max_stack), Some(thm)) = (
            ev.statement_authority(),
            ev.certified_max_stack_bytes(),
            ev.verified_theorems().first(),
        ) {
            if ev.verification_depth() != VD::StatementChecked {
                validate_verified_stack_bound_mint(true, false, true, true).map_err(|e| {
                    dn(
                        "E_RELEASE_RECEIPT_BOUND_UNPROVED",
                        format!("stack bound mint denied: {e:?}"),
                    )
                })?;
                let b = ProvenBound::new(
                    ResourceUnit::StackBytes,
                    InputDomain::new("store_world_entry", BTreeMap::new())
                        .map_err(|e| dn(e.code, e.message))?,
                    BoundExpr::Const(max_stack),
                    ExecutionModel::X86_64StoreWorld,
                    AccountingRule::StaticPeakStackBytes,
                    thm.as_str(),
                )
                .map_err(|e| dn(e.code, e.message))?;
                return ReleaseReceipt::from_evidence_with_proven_bound(&ev, &b);
            }
        }
        ReleaseReceipt::from_evidence(&ev)
    }
    pub fn certify(&self, input: BoundObligation<'_>) -> RRes<ReleaseEvidence> {
        self.ensure_no_olean_cache()?;
        let BoundObligation {
            subject,
            mod_name,
            stmt_blake3,
            verified_export: ve,
            replay_verdict: rv,
            manifest: m,
        } = input;
        check_cutover(ve, rv, m, self.toolchain.nanoda_stack_bytes())?;
        let (cb, tc) = (ve.base_closure_blake3(), &self.toolchain);
        let w = verify_receipt_witness(
            rv.nanoda_stack_size_bytes(),
            rv.nanoda_declarations_checked(),
            true,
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
            source_closure_blake3: w.base_closure_blake3(),
            base_closure_blake3: w.base_closure_blake3(),
            semantics_blake3: hex32(&cb),
            stmt_blake3,
            lean_module: mod_name,
            lean_binary_sha256: tc.lean_binary_sha256().into(),
            libleanshared_sha256: tc.libleanshared_sha256().into(),
            leanexport_sha256: tc.leanexport_sha256().into(),
            nanoda_sha256: tc.nanoda_sha256().into(),
            nanoda_stack_size_bytes: w.nanoda_stack_bytes(),
            nanoda_declarations_checked: rv.nanoda_declarations_checked(),
            con_ron_sha256: tc.con_ron_sha256().into(),
            con_ron_passed: true,
            con_ron_ms: 0,
            con_ron_declarations_checked: rv.con_ron_declarations_checked(),
            leanchecker_paranoid_sha256: tc.leanchecker_paranoid_sha256().into(),
            export_blake3: w.export_blake3(),
            export_format_version: ve.format_version().into(),
            exported_bytes: ve.export_byte_len() as usize,
            axioms: ve.axioms().to_vec(),
            verified_theorems: vec![ve.binding().theorem_name.clone()],
            certified_max_stack_bytes: (ve.statement_authority() == SA::ConsumerGenerated)
                .then(|| m.max_stack_bytes()),
            trust_model: RELEASE_TRUST_MODEL,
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
    .map_err(map_cutover_err)
}
fn map_cutover_err(e: ReleaseCheckerCoreError) -> ReleaseDenial {
    use ReleaseCheckerCoreError as E;
    let code = match e {
        E::ReplayExportHashMismatch => "E_RELEASE_OPTB_REPLAY_MISMATCH",
        E::ReplayBindingMismatch => "E_RELEASE_OPTB_BINDING_MISMATCH",
        E::TrustModelMismatch => "E_RELEASE_TRUST_MODEL",
        E::NanodaStackLimitInvalid => "E_RELEASE_STACK_LIMIT_INVALID",
        E::ReplayIncomplete => "E_RELEASE_OPTB_REPLAY_INCOMPLETE",
        E::ForbiddenAxiom => "E_RELEASE_FORBIDDEN_AXIOM",
        _ => E_MM,
    };
    dn(code, format!("cutover admission failed: {e:?}"))
}
