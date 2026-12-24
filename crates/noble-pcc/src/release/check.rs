#![forbid(unsafe_code)]
//! Option-B-Only PCC Release Verification Authority (`crates/noble-pcc/src/release/check.rs`).

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use noble_pcc_elf_core::tcb_parsers::release_checker_core::{
    check_no_olean_cache_configured, is_permitted_axiom_bytes, validate_option_b_cutover_admission,
    validate_verified_stack_bound_mint, OptionBCutoverAdmissionInput, ReleaseCheckerCoreError,
};
use noble_ssa_ast::SwImportId;
use noble_verify_core::evidence::ExecutionModel;
use noble_verify_core::linked_admission::ValidatedLinkedGraph;
use noble_verify_core::resource_bound::{AccountingRule, BoundExpr, InputDomain, ProvenBound, ResourceUnit};

use crate::pqc_lms::LmsPublicKey;
use super::custody::{PinnedToolchain, ReleaseDenial, RELEASE_NANODA_STACK_BYTES, RELEASE_PERMITTED_AXIOMS, RELEASE_TRUST_MODEL};
use super::option_b_sandbox::{
    elaborate_and_export_in_sandbox, replay_option_b_export_triple_kernel, verify_statement,
    OptionBExprAst, OptionBPinnedBaseClosure, OptionBReplayVerdict, OptionBSandboxPolicy,
    OptionBStatementAuthority, OptionBTargetBinding, Statement, VerifiedOptionBExport,
};
use super::option_b_stmt_builder::{build_consumer_linked_store_world_obligation, build_consumer_store_world_obligation, ConsumerStoreWorldSpec};
use super::receipt::{hex32, ReleaseReceipt, VerificationDepth};
use super::spec_manifest::{verify_spec_profile_manifest, UntrustedSpecProfileManifest, VerifiedSpecProfileManifest};

pub const RELEASE_CLAIM_ID_DOMAIN: &str = "noble-pcc-release-claim-id/v1";
const PCC_OPTB_STMT_DOMAIN: &str = "noble-pcc-option-b-export-stmt/v1";

pub fn decode_hex_32(hex: &str, field: &str) -> Result<[u8; 32], ReleaseDenial> {
    let t = hex.trim();
    noble_pcc_elf_core::tcb_parsers::export_dag_parse_core::decode_hex32_nostd(t.as_bytes())
        .map_err(|_| ReleaseDenial::new("E_RELEASE_INVALID_HEX_DIGEST", format!("field `{field}` must be 64 hex chars (len={})", t.len())))
}
pub(crate) fn decode_strict_lower_hex_32(hex: &str, field: &str, code: &'static str) -> Result<[u8; 32], ReleaseDenial> {
    if hex.len() != 64 || !hex.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')) {
        return Err(ReleaseDenial::new(code, format!("field `{field}` must be 64 lowercase hex chars")));
    }
    decode_hex_32(hex, field).map_err(|e| ReleaseDenial::new(code, e.message))
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Subject {
    StoreWorld { fn_name: String, ssa_blake3: [u8; 32], elf_text_blake3: [u8; 32], stmt_blake3: [u8; 32] },
    StoreWorldRegalloc { fn_name: String, ssa_blake3: [u8; 32], alloc_map_blake3: [u8; 32], elf_text_blake3: [u8; 32], stmt_blake3: [u8; 32] },
    OptionBVerifiedExport { spec_id: [u8; 32], contract_id: [u8; 32], abi_id: [u8; 32], candidate_ssa_blake3: [u8; 32], artifact_blake3: [u8; 32], theorem_name: String, target_theorem_ast_blake3: [u8; 32] },
}
impl Subject {
    pub const fn kind_tag(&self) -> &'static str {
        match self {
            Self::StoreWorld { fn_name: _, ssa_blake3: _, elf_text_blake3: _, stmt_blake3: _ } => "store_world",
            Self::StoreWorldRegalloc { fn_name: _, ssa_blake3: _, alloc_map_blake3: _, elf_text_blake3: _, stmt_blake3: _ } => "store_world_regalloc",
            Self::OptionBVerifiedExport { spec_id: _, contract_id: _, abi_id: _, candidate_ssa_blake3: _, artifact_blake3: _, theorem_name: _, target_theorem_ast_blake3: _ } => "option_b_verified_export",
        }
    }
    pub fn artifact_blake3(&self) -> [u8; 32] {
        match self {
            Self::StoreWorld { fn_name: _, ssa_blake3: _, elf_text_blake3, stmt_blake3: _ }
            | Self::StoreWorldRegalloc { fn_name: _, ssa_blake3: _, alloc_map_blake3: _, elf_text_blake3, stmt_blake3: _ } => *elf_text_blake3,
            Self::OptionBVerifiedExport { spec_id: _, contract_id: _, abi_id: _, candidate_ssa_blake3: _, artifact_blake3, theorem_name: _, target_theorem_ast_blake3: _ } => *artifact_blake3,
        }
    }
    pub fn claim_id(&self, source_closure_blake3: &[u8; 32]) -> [u8; 32] {
        let mut h = blake3::Hasher::new();
        let cstr = |h: &mut blake3::Hasher, s: &str| { h.update(s.as_bytes()); h.update(&[0u8]); };
        cstr(&mut h, RELEASE_CLAIM_ID_DOMAIN); h.update(source_closure_blake3); cstr(&mut h, self.kind_tag());
        match self {
            Self::StoreWorld { fn_name, ssa_blake3, elf_text_blake3, stmt_blake3 } => { cstr(&mut h, fn_name); for b in [ssa_blake3, elf_text_blake3, stmt_blake3] { h.update(b); } }
            Self::StoreWorldRegalloc { fn_name, ssa_blake3, alloc_map_blake3, elf_text_blake3, stmt_blake3 } => { cstr(&mut h, fn_name); for b in [ssa_blake3, alloc_map_blake3, elf_text_blake3, stmt_blake3] { h.update(b); } }
            Self::OptionBVerifiedExport { spec_id, contract_id, abi_id, candidate_ssa_blake3, artifact_blake3, theorem_name, target_theorem_ast_blake3 } => {
                for b in [spec_id, contract_id, abi_id, candidate_ssa_blake3, artifact_blake3] { h.update(b); }
                cstr(&mut h, theorem_name); h.update(target_theorem_ast_blake3);
            }
        }
        *h.finalize().as_bytes()
    }
}

#[derive(Debug)]
pub struct BoundObligation<'a> { subject: Subject, mod_name: String, stmt_blake3: String, verified_export: &'a VerifiedOptionBExport, replay_verdict: &'a OptionBReplayVerdict, manifest: &'a VerifiedSpecProfileManifest }
impl<'a> BoundObligation<'a> {
    pub fn for_option_b_export(verified_export: &'a VerifiedOptionBExport, replay_verdict: &'a OptionBReplayVerdict, manifest: &'a VerifiedSpecProfileManifest) -> Result<Self, ReleaseDenial> {
        validate_option_b_cutover_invariants_with_stack(verified_export, replay_verdict, manifest, RELEASE_NANODA_STACK_BYTES)?;
        let OptionBTargetBinding { spec_id, contract_id, abi_id, candidate_ssa_blake3, artifact_blake3, ref theorem_name, expected_defs: _ } = *verified_export.binding();
        let target_theorem_ast_blake3 = verified_export.target_theorem_ast_blake3();
        let mut h = blake3::Hasher::new(); h.update(PCC_OPTB_STMT_DOMAIN.as_bytes()); h.update(&[0u8]);
        for p in [&spec_id, &contract_id, &abi_id, &candidate_ssa_blake3, &artifact_blake3, &target_theorem_ast_blake3, &verified_export.export_blake3()] { h.update(p); }
        let subject = Subject::OptionBVerifiedExport { spec_id, contract_id, abi_id, candidate_ssa_blake3, artifact_blake3, theorem_name: theorem_name.clone(), target_theorem_ast_blake3 };
        Ok(Self { subject, mod_name: format!("OptionBExport_{}", hex32(&artifact_blake3)), stmt_blake3: hex32(h.finalize().as_bytes()), verified_export, replay_verdict, manifest })
    }
    pub fn subject(&self) -> &Subject { &self.subject }
}

macro_rules! ev_getters {
    ($($k:ident $n:ident : $t:ty);* $(;)?) => { $( ev_getters!(@1 $k $n : $t); )* };
    (@1 str $n:ident : $t:ty) => { pub fn $n(&self) -> &str { &self.$n } };
    (@1 copy $n:ident : $t:ty) => { pub const fn $n(&self) -> $t { self.$n } };
    (@1 ref $n:ident : $t:ty) => { pub fn $n(&self) -> &$t { &self.$n } };
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReleaseEvidence {
    subject: Subject, artifact_blake3: [u8; 32], claim_id: [u8; 32], source_closure_blake3: [u8; 32], base_closure_blake3: [u8; 32],
    semantics_blake3: String, stmt_blake3: String, lean_module: String, lean_binary_sha256: String, libleanshared_sha256: String,
    leanexport_sha256: String, nanoda_sha256: String, nanoda_stack_size_bytes: u64, nanoda_declarations_checked: usize,
    con_ron_sha256: String, con_ron_passed: bool, con_ron_ms: u64, con_ron_declarations_checked: usize,
    leanchecker_paranoid_sha256: String, export_blake3: [u8; 32], export_format_version: String, exported_bytes: usize,
    axioms: Vec<String>, verified_theorems: Vec<String>, certified_max_stack_bytes: Option<u64>, trust_model: &'static str,
    verification_depth: VerificationDepth, statement_authority: Option<OptionBStatementAuthority>,
}
impl ReleaseEvidence {
    ev_getters!(
        ref subject: Subject; ref artifact_blake3: [u8; 32]; ref claim_id: [u8; 32]; ref source_closure_blake3: [u8; 32];
        ref base_closure_blake3: [u8; 32]; str semantics_blake3: &str; str stmt_blake3: &str; str lean_module: &str;
        str lean_binary_sha256: &str; str libleanshared_sha256: &str; str leanexport_sha256: &str; str nanoda_sha256: &str;
        copy nanoda_stack_size_bytes: u64; copy nanoda_declarations_checked: usize; str con_ron_sha256: &str; copy con_ron_passed: bool;
        copy con_ron_ms: u64; copy con_ron_declarations_checked: usize; str leanchecker_paranoid_sha256: &str; ref export_blake3: [u8; 32];
        str export_format_version: &str; copy exported_bytes: usize; ref axioms: [String]; ref verified_theorems: [String];
        copy certified_max_stack_bytes: Option<u64>; copy trust_model: &'static str; copy verification_depth: VerificationDepth;
        copy statement_authority: Option<OptionBStatementAuthority>;
    );
    pub fn export_blake3_hex(&self) -> String { hex32(&self.export_blake3) }
    pub fn verified_theorem_names(&self) -> &[String] { &self.verified_theorems }
    pub fn derive_verified_stack_bound(&self) -> Result<VerifiedProvenBound, ReleaseDenial> {
        validate_verified_stack_bound_mint(self.statement_authority == Some(OptionBStatementAuthority::ConsumerGenerated), self.verification_depth == VerificationDepth::StatementChecked, self.certified_max_stack_bytes.is_some(), !self.verified_theorems.is_empty()).map_err(|e| match e {
            ReleaseCheckerCoreError::LegacyStatementForbidden => ReleaseDenial::new("E_RELEASE_RECEIPT_LEGACY_STATEMENT_FORBIDDEN", "requires consumer_generated"),
            ReleaseCheckerCoreError::InvalidVerificationDepth => ReleaseDenial::new("E_RELEASE_RECEIPT_VERIFICATION_DEPTH", "forbids statement_checked"),
            _ => ReleaseDenial::new("E_RELEASE_RECEIPT_BOUND_UNPROVED", "lacks consumer-proved StaticPeakStackBytes bound"),
        })?;
        let (Some(max_stack), Some(thm)) = (self.certified_max_stack_bytes, self.verified_theorems.first()) else { return Err(ReleaseDenial::new("E_RELEASE_RECEIPT_BOUND_UNPROVED", "ReleaseEvidence lacks stack bound")); };
        let domain = InputDomain::new("store_world_entry", BTreeMap::new()).map_err(|e| ReleaseDenial::new(e.code, e.message))?;
        let bound = ProvenBound::new(ResourceUnit::StackBytes, domain, BoundExpr::Const(max_stack), ExecutionModel::X86_64StoreWorld, AccountingRule::StaticPeakStackBytes, thm.as_str()).map_err(|e| ReleaseDenial::new(e.code, e.message))?;
        let commitment_blake3 = super::receipt::compute_proven_bound_commitment(&self.claim_id, &self.artifact_blake3, &bound);
        Ok(VerifiedProvenBound { claim_id: self.claim_id, artifact_blake3: self.artifact_blake3, bound, commitment_blake3 })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedProvenBound { claim_id: [u8; 32], artifact_blake3: [u8; 32], bound: ProvenBound, commitment_blake3: [u8; 32] }
impl VerifiedProvenBound { ev_getters!(ref claim_id: [u8; 32]; ref artifact_blake3: [u8; 32]; ref bound: ProvenBound; ref commitment_blake3: [u8; 32];); }

#[derive(Clone, Debug)]
pub struct OptionBCertifyRequest<'a> {
    pub sandbox_policy: &'a OptionBSandboxPolicy, pub module_name: &'a str, pub untrusted_lean_source: &'a str,
    pub export_roots: &'a [&'a str], pub staged_base_olean_dir: Option<&'a Path>, pub binding: &'a OptionBTargetBinding,
    #[doc(hidden)] pub expected_theorem_ast: &'a OptionBExprAst, pub pinned_base: &'a OptionBPinnedBaseClosure,
    pub untrusted_manifest: &'a UntrustedSpecProfileManifest, pub pinned_lms_pubkey: &'a LmsPublicKey, pub admitted_sw_imports: &'a [SwImportId],
}
#[derive(Clone, Debug)]
pub struct OptionBExportCertifyRequest<'a> {
    pub raw_ndjson: &'a [u8], pub binding: &'a OptionBTargetBinding, #[doc(hidden)] pub expected_theorem_ast: &'a OptionBExprAst,
    pub pinned_base: &'a OptionBPinnedBaseClosure, pub untrusted_manifest: &'a UntrustedSpecProfileManifest,
    pub pinned_lms_pubkey: &'a LmsPublicKey, pub admitted_sw_imports: &'a [SwImportId],
}
#[derive(Clone, Debug)]
pub struct OptionBConsumerSsaCertifyRequest<'a> {
    pub sandbox_policy: &'a OptionBSandboxPolicy, pub module_name: &'a str, pub untrusted_lean_source: &'a str,
    pub export_roots: &'a [&'a str], pub staged_base_olean_dir: Option<&'a Path>, pub consumer_spec: ConsumerStoreWorldSpec<'a>,
    pub pinned_base: &'a OptionBPinnedBaseClosure, pub untrusted_manifest: &'a UntrustedSpecProfileManifest,
    pub pinned_lms_pubkey: &'a LmsPublicKey, pub admitted_sw_imports: &'a [SwImportId],
}
#[derive(Clone, Debug)]
pub struct OptionBExportConsumerSsaCertifyRequest<'a> {
    pub raw_ndjson: &'a [u8], pub consumer_spec: ConsumerStoreWorldSpec<'a>, pub pinned_base: &'a OptionBPinnedBaseClosure,
    pub untrusted_manifest: &'a UntrustedSpecProfileManifest, pub pinned_lms_pubkey: &'a LmsPublicKey, pub admitted_sw_imports: &'a [SwImportId],
}

pub fn certify_option_b(tc: PinnedToolchain, timeout_ms: u64, req: OptionBCertifyRequest<'_>) -> Result<ReleaseReceipt, ReleaseDenial> { ReleaseChecker::new(tc, timeout_ms, None).certify_option_b(req) }
pub fn certify_option_b_export(tc: PinnedToolchain, timeout_ms: u64, req: OptionBExportCertifyRequest<'_>) -> Result<ReleaseReceipt, ReleaseDenial> { ReleaseChecker::new(tc, timeout_ms, None).certify_option_b_export(req) }
pub fn certify_option_b_from_ssa(tc: PinnedToolchain, timeout_ms: u64, req: OptionBConsumerSsaCertifyRequest<'_>) -> Result<ReleaseReceipt, ReleaseDenial> { ReleaseChecker::new(tc, timeout_ms, None).certify_option_b_from_ssa(req) }
pub fn certify_option_b_export_from_ssa(tc: PinnedToolchain, timeout_ms: u64, req: OptionBExportConsumerSsaCertifyRequest<'_>) -> Result<ReleaseReceipt, ReleaseDenial> { ReleaseChecker::new(tc, timeout_ms, None).certify_option_b_export_from_ssa(req) }
pub fn certify_linked_option_b_from_ssa(tc: PinnedToolchain, timeout_ms: u64, req: OptionBConsumerSsaCertifyRequest<'_>, caller: &str, graph: &ValidatedLinkedGraph) -> Result<ReleaseReceipt, ReleaseDenial> { ReleaseChecker::new(tc, timeout_ms, None).certify_linked_option_b_from_ssa(req, caller, graph) }
pub fn certify_linked_option_b_export_from_ssa(tc: PinnedToolchain, timeout_ms: u64, req: OptionBExportConsumerSsaCertifyRequest<'_>, caller: &str, graph: &ValidatedLinkedGraph) -> Result<ReleaseReceipt, ReleaseDenial> { ReleaseChecker::new(tc, timeout_ms, None).certify_linked_option_b_export_from_ssa(req, caller, graph) }

#[derive(Clone, Debug)]
pub struct ReleaseChecker { toolchain: PinnedToolchain, timeout_ms: u64, rejected_warm_cache_dir: Option<PathBuf> }
impl ReleaseChecker {
    pub fn new(toolchain: PinnedToolchain, timeout_ms: u64, warm_cache_dir: Option<PathBuf>) -> Self { Self { toolchain, timeout_ms, rejected_warm_cache_dir: warm_cache_dir } }
    fn ensure_no_olean_cache(&self) -> Result<(), ReleaseDenial> {
        check_no_olean_cache_configured(self.rejected_warm_cache_dir.is_some()).map_err(|_| ReleaseDenial::new("E_RELEASE_OPTB_OLEAN_CACHE_FORBIDDEN", "Option-B-only ReleaseChecker forbids .olean warm_cache_dir"))
    }
    fn run_certify_pipeline(&self, sandbox: Option<(&OptionBSandboxPolicy, &str, &str, &[&str], Option<&Path>)>, raw_ndjson: Option<&[u8]>, stmt: Statement<'_>, pinned_base: &OptionBPinnedBaseClosure, untrusted_manifest: &UntrustedSpecProfileManifest, pubkey: &LmsPublicKey, imports: &[SwImportId]) -> Result<ReleaseReceipt, ReleaseDenial> {
        self.ensure_no_olean_cache()?;
        let binding = match stmt { Statement::External(b, _) => b, Statement::Consumer(b) => b.binding() };
        let manifest = verify_spec_profile_manifest(untrusted_manifest, pubkey, imports)?;
        let OptionBTargetBinding { spec_id, contract_id, abi_id, candidate_ssa_blake3: _, artifact_blake3: _, theorem_name: _, expected_defs: _ } = *binding;
        if manifest.spec_id() != &spec_id || manifest.contract_id() != &contract_id || manifest.abi_id() != &abi_id || manifest.semantics_closure_blake3() != &pinned_base.closure_blake3() {
            return Err(ReleaseDenial::new("E_RELEASE_OPTB_MANIFEST_MISMATCH", "manifest 4-layer or closure disagrees with binding"));
        }
        let exported_buf;
        let ndjson = match (sandbox, raw_ndjson) {
            (Some((pol, mod_n, src, roots, base)), _) => { exported_buf = elaborate_and_export_in_sandbox(pol, &self.toolchain, mod_n, src, roots, base)?; exported_buf.raw_ndjson() }
            (None, Some(raw)) => raw, (None, None) => return Err(ReleaseDenial::new("E_OPTB_EXPORT_INVALID", "missing export input")),
        };
        if let Statement::Consumer(built) = &stmt { if built.max_stack_bytes != manifest.max_stack_bytes() { return Err(ReleaseDenial::new("E_RELEASE_OPTB_MANIFEST_MISMATCH", "stack bound disagrees with signed profile")); } }
        let verified_export = verify_statement(ndjson, stmt, pinned_base)?;
        if manifest.target_theorem_ast_blake3() != &verified_export.target_theorem_ast_blake3() || manifest.semantics_closure_blake3() != &verified_export.base_closure_blake3() {
            return Err(ReleaseDenial::new("E_RELEASE_OPTB_MANIFEST_MISMATCH", "manifest target_theorem_ast or semantics_closure disagrees with export"));
        }
        let verdict = replay_option_b_export_triple_kernel(&verified_export, &self.toolchain, self.timeout_ms)?;
        self.certify_verified_option_b(&verified_export, &verdict, &manifest)
    }
    fn run_ssa_sandbox(&self, req: OptionBConsumerSsaCertifyRequest<'_>, built: &super::option_b_stmt_builder::ConsumerBuiltObligation) -> Result<ReleaseReceipt, ReleaseDenial> {
        let OptionBConsumerSsaCertifyRequest { sandbox_policy, module_name, untrusted_lean_source, export_roots, staged_base_olean_dir, consumer_spec: _, pinned_base, untrusted_manifest, pinned_lms_pubkey, admitted_sw_imports } = req;
        self.run_certify_pipeline(Some((sandbox_policy, module_name, untrusted_lean_source, export_roots, staged_base_olean_dir)), None, Statement::Consumer(built), pinned_base, untrusted_manifest, pinned_lms_pubkey, admitted_sw_imports)
    }
    fn run_ssa_export(&self, req: OptionBExportConsumerSsaCertifyRequest<'_>, built: &super::option_b_stmt_builder::ConsumerBuiltObligation) -> Result<ReleaseReceipt, ReleaseDenial> {
        let OptionBExportConsumerSsaCertifyRequest { raw_ndjson, consumer_spec: _, pinned_base, untrusted_manifest, pinned_lms_pubkey, admitted_sw_imports } = req;
        self.run_certify_pipeline(None, Some(raw_ndjson), Statement::Consumer(built), pinned_base, untrusted_manifest, pinned_lms_pubkey, admitted_sw_imports)
    }
    pub fn certify_option_b(&self, req: OptionBCertifyRequest<'_>) -> Result<ReleaseReceipt, ReleaseDenial> {
        let OptionBCertifyRequest { sandbox_policy, module_name, untrusted_lean_source, export_roots, staged_base_olean_dir, binding, expected_theorem_ast, pinned_base, untrusted_manifest, pinned_lms_pubkey, admitted_sw_imports } = req;
        self.run_certify_pipeline(Some((sandbox_policy, module_name, untrusted_lean_source, export_roots, staged_base_olean_dir)), None, Statement::External(binding, expected_theorem_ast), pinned_base, untrusted_manifest, pinned_lms_pubkey, admitted_sw_imports)
    }
    pub fn certify_option_b_from_ssa(&self, req: OptionBConsumerSsaCertifyRequest<'_>) -> Result<ReleaseReceipt, ReleaseDenial> { let built = build_consumer_store_world_obligation(&req.consumer_spec)?; self.run_ssa_sandbox(req, &built) }
    pub fn certify_linked_option_b_from_ssa(&self, req: OptionBConsumerSsaCertifyRequest<'_>, caller: &str, graph: &ValidatedLinkedGraph) -> Result<ReleaseReceipt, ReleaseDenial> { let built = build_consumer_linked_store_world_obligation(&req.consumer_spec, caller, graph)?; self.run_ssa_sandbox(req, &built) }
    pub fn certify_option_b_export(&self, req: OptionBExportCertifyRequest<'_>) -> Result<ReleaseReceipt, ReleaseDenial> {
        let OptionBExportCertifyRequest { raw_ndjson, binding, expected_theorem_ast, pinned_base, untrusted_manifest, pinned_lms_pubkey, admitted_sw_imports } = req;
        self.run_certify_pipeline(None, Some(raw_ndjson), Statement::External(binding, expected_theorem_ast), pinned_base, untrusted_manifest, pinned_lms_pubkey, admitted_sw_imports)
    }
    pub fn certify_option_b_export_from_ssa(&self, req: OptionBExportConsumerSsaCertifyRequest<'_>) -> Result<ReleaseReceipt, ReleaseDenial> { let built = build_consumer_store_world_obligation(&req.consumer_spec)?; self.run_ssa_export(req, &built) }
    pub fn certify_linked_option_b_export_from_ssa(&self, req: OptionBExportConsumerSsaCertifyRequest<'_>, caller: &str, graph: &ValidatedLinkedGraph) -> Result<ReleaseReceipt, ReleaseDenial> { let built = build_consumer_linked_store_world_obligation(&req.consumer_spec, caller, graph)?; self.run_ssa_export(req, &built) }
    pub fn certify_verified_option_b(&self, exp: &VerifiedOptionBExport, verdict: &OptionBReplayVerdict, manifest: &VerifiedSpecProfileManifest) -> Result<ReleaseReceipt, ReleaseDenial> { self.certify_verified_option_b_with_bound(exp, verdict, manifest, None) }
    pub fn certify_verified_option_b_with_bound(&self, exp: &VerifiedOptionBExport, verdict: &OptionBReplayVerdict, manifest: &VerifiedSpecProfileManifest, proven_bound: Option<&ProvenBound>) -> Result<ReleaseReceipt, ReleaseDenial> {
        self.ensure_no_olean_cache()?;
        let ev = self.certify(BoundObligation::for_option_b_export(exp, verdict, manifest)?)?;
        if let Some(b) = proven_bound { return ReleaseReceipt::from_evidence_with_proven_bound(&ev, b); }
        if ev.statement_authority() == Some(OptionBStatementAuthority::ConsumerGenerated) && ev.verification_depth() != VerificationDepth::StatementChecked && ev.certified_max_stack_bytes().is_some() && !ev.verified_theorems().is_empty() {
            return ReleaseReceipt::from_evidence_with_verified_bound(&ev, &ev.derive_verified_stack_bound()?);
        }
        Ok(ReleaseReceipt::from_evidence(&ev))
    }
    pub fn certify(&self, input: BoundObligation<'_>) -> Result<ReleaseEvidence, ReleaseDenial> {
        self.ensure_no_olean_cache()?;
        let BoundObligation { subject, mod_name, stmt_blake3, verified_export, replay_verdict, manifest } = input;
        validate_option_b_cutover_invariants_with_stack(verified_export, replay_verdict, manifest, self.toolchain.nanoda_stack_bytes())?;
        let (closure_b3, tc) = (verified_export.base_closure_blake3(), &self.toolchain);
        let (artifact_blake3, claim_id) = (subject.artifact_blake3(), subject.claim_id(&closure_b3));
        Ok(ReleaseEvidence {
            subject, artifact_blake3, claim_id, source_closure_blake3: closure_b3, base_closure_blake3: closure_b3, semantics_blake3: hex32(&closure_b3), stmt_blake3, lean_module: mod_name,
            lean_binary_sha256: tc.lean_binary_sha256().into(), libleanshared_sha256: tc.libleanshared_sha256().into(), leanexport_sha256: tc.leanexport_sha256().into(), nanoda_sha256: tc.nanoda_sha256().into(),
            nanoda_stack_size_bytes: replay_verdict.nanoda_stack_size_bytes(), nanoda_declarations_checked: replay_verdict.nanoda_declarations_checked(),
            con_ron_sha256: tc.con_ron_sha256().into(), con_ron_passed: true, con_ron_ms: 0, con_ron_declarations_checked: replay_verdict.con_ron_declarations_checked(),
            leanchecker_paranoid_sha256: tc.leanchecker_paranoid_sha256().into(), export_blake3: verified_export.export_blake3(),
            export_format_version: verified_export.format_version().into(), exported_bytes: verified_export.export_byte_len() as usize,
            axioms: verified_export.axioms().to_vec(), verified_theorems: vec![verified_export.binding().theorem_name.clone()],
            certified_max_stack_bytes: (verified_export.statement_authority() == OptionBStatementAuthority::ConsumerGenerated).then(|| manifest.max_stack_bytes()),
            trust_model: RELEASE_TRUST_MODEL, verification_depth: verified_export.verification_depth(), statement_authority: Some(verified_export.statement_authority()),
        })
    }
}

fn validate_option_b_cutover_invariants_with_stack(exp: &VerifiedOptionBExport, verdict: &OptionBReplayVerdict, manifest: &VerifiedSpecProfileManifest, toolchain_nanoda_stack_bytes: u64) -> Result<(), ReleaseDenial> {
    let b = exp.binding();
    let all_axioms_permitted = exp.axioms().iter().all(|a| is_permitted_axiom_bytes(a.as_bytes()) && RELEASE_PERMITTED_AXIOMS.contains(&a.as_str()));
    validate_option_b_cutover_admission(&OptionBCutoverAdmissionInput {
        export_blake3_matches: verdict.export_blake3() == exp.export_blake3(), binding_matches: verdict.binding() == b,
        verification_depth_matches: verdict.verification_depth() == exp.verification_depth(), statement_authority_matches: verdict.statement_authority() == exp.statement_authority(),
        trust_model_matches: verdict.trust_model() == RELEASE_TRUST_MODEL, replay_nanoda_stack_bytes: verdict.nanoda_stack_size_bytes(), toolchain_nanoda_stack_bytes,
        paranoid_passed: verdict.leanchecker_paranoid_passed(), nanoda_decls_checked: verdict.nanoda_declarations_checked(), dag_decl_count: exp.dag_decl_count(),
        con_ron_decls_checked: verdict.con_ron_declarations_checked(), dag_top_level_decl_count: exp.dag_top_level_decl_count(),
        axioms_match_export: verdict.axioms() == exp.axioms(), all_axioms_permitted, manifest_spec_id_matches: manifest.spec_id() == &b.spec_id,
        manifest_contract_id_matches: manifest.contract_id() == &b.contract_id, manifest_abi_id_matches: manifest.abi_id() == &b.abi_id,
        manifest_closure_matches: manifest.semantics_closure_blake3() == &exp.base_closure_blake3(), manifest_theorem_ast_matches: manifest.target_theorem_ast_blake3() == &exp.target_theorem_ast_blake3(),
    }).map(|_| ()).map_err(|e| match e {
        ReleaseCheckerCoreError::ReplayExportHashMismatch => ReleaseDenial::new("E_RELEASE_OPTB_REPLAY_MISMATCH", "replay export_blake3 mismatch"),
        ReleaseCheckerCoreError::ReplayBindingMismatch => ReleaseDenial::new("E_RELEASE_OPTB_BINDING_MISMATCH", "replay binding/depth/authority mismatch"),
        ReleaseCheckerCoreError::TrustModelMismatch => ReleaseDenial::new("E_RELEASE_TRUST_MODEL", format!("trust_model `{}` != `{RELEASE_TRUST_MODEL}`", verdict.trust_model())),
        ReleaseCheckerCoreError::NanodaStackLimitInvalid => ReleaseDenial::new("E_RELEASE_STACK_LIMIT_INVALID", "nanoda stack must equal 8 MiB"),
        ReleaseCheckerCoreError::ReplayIncomplete => ReleaseDenial::new("E_RELEASE_OPTB_REPLAY_INCOMPLETE", "triple-kernel replay incomplete"),
        ReleaseCheckerCoreError::ForbiddenAxiom => ReleaseDenial::new("E_RELEASE_FORBIDDEN_AXIOM", "forbidden or mismatched axioms"),
        _ => ReleaseDenial::new("E_RELEASE_OPTB_MANIFEST_MISMATCH", "manifest hash disagrees with VerifiedOptionBExport"),
    })
}
