#![forbid(unsafe_code)]
//! Option-B-Only PCC Release Verification Authority (`crates/noble-pcc/src/release/check.rs`).
//! Zero Option A `.olean` compilation; `BoundObligation`, `ReleaseEvidence`, `ReleaseChecker` have zero `Deserialize`/`Default`.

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
use super::option_b_stmt_builder::{
    build_consumer_linked_store_world_obligation, build_consumer_store_world_obligation,
    ConsumerStoreWorldSpec,
};
use super::receipt::{hex32, ReleaseReceipt, VerificationDepth};
use super::spec_manifest::{verify_spec_profile_manifest, UntrustedSpecProfileManifest, VerifiedSpecProfileManifest};

pub const RELEASE_CLAIM_ID_DOMAIN: &str = "noble-pcc-release-claim-id/v1";
const PCC_OPTB_STMT_DOMAIN: &str = "noble-pcc-option-b-export-stmt/v1";

pub fn decode_hex_32(hex: &str, field: &str) -> Result<[u8; 32], ReleaseDenial> {
    let trimmed = hex.trim();
    if trimmed.len() != 64 {
        return Err(ReleaseDenial::new("E_RELEASE_INVALID_HEX_DIGEST", format!("field `{field}` must be 64 hex chars, got {}", trimmed.len())));
    }
    let raw = crate::pqc_lms::decode_hex(trimmed)
        .map_err(|_| ReleaseDenial::new("E_RELEASE_INVALID_HEX_DIGEST", format!("field `{field}` invalid hex")))?;
    raw.try_into().map_err(|_| ReleaseDenial::new("E_RELEASE_INVALID_HEX_DIGEST", format!("field `{field}` decoded length mismatch")))
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Subject {
    StoreWorld { fn_name: String, ssa_blake3: [u8; 32], elf_text_blake3: [u8; 32], stmt_blake3: [u8; 32] },
    StoreWorldRegalloc { fn_name: String, ssa_blake3: [u8; 32], alloc_map_blake3: [u8; 32], elf_text_blake3: [u8; 32], stmt_blake3: [u8; 32] },
    OptionBVerifiedExport {
        spec_id: [u8; 32], contract_id: [u8; 32], abi_id: [u8; 32], candidate_ssa_blake3: [u8; 32],
        artifact_blake3: [u8; 32], theorem_name: String, target_theorem_ast_blake3: [u8; 32],
    },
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
        cstr(&mut h, RELEASE_CLAIM_ID_DOMAIN);
        h.update(source_closure_blake3);
        match self {
            Self::StoreWorld { fn_name, ssa_blake3, elf_text_blake3, stmt_blake3 } => {
                cstr(&mut h, "store_world"); cstr(&mut h, fn_name);
                for b in [ssa_blake3, elf_text_blake3, stmt_blake3] { h.update(b); }
            }
            Self::StoreWorldRegalloc { fn_name, ssa_blake3, alloc_map_blake3, elf_text_blake3, stmt_blake3 } => {
                cstr(&mut h, "store_world_regalloc"); cstr(&mut h, fn_name);
                for b in [ssa_blake3, alloc_map_blake3, elf_text_blake3, stmt_blake3] { h.update(b); }
            }
            Self::OptionBVerifiedExport { spec_id, contract_id, abi_id, candidate_ssa_blake3, artifact_blake3, theorem_name, target_theorem_ast_blake3 } => {
                cstr(&mut h, "option_b_verified_export");
                for b in [spec_id, contract_id, abi_id, candidate_ssa_blake3, artifact_blake3] { h.update(b); }
                cstr(&mut h, theorem_name);
                h.update(target_theorem_ast_blake3);
            }
        }
        *h.finalize().as_bytes()
    }
}

#[derive(Debug)]
pub struct BoundObligation<'a> {
    subject: Subject, mod_name: String, stmt_blake3: String,
    verified_export: &'a VerifiedOptionBExport, replay_verdict: &'a OptionBReplayVerdict, manifest: &'a VerifiedSpecProfileManifest,
}

impl<'a> BoundObligation<'a> {
    pub fn for_option_b_export(
        verified_export: &'a VerifiedOptionBExport, replay_verdict: &'a OptionBReplayVerdict, manifest: &'a VerifiedSpecProfileManifest,
    ) -> Result<Self, ReleaseDenial> {
        validate_option_b_cutover_invariants_with_stack(verified_export, replay_verdict, manifest, RELEASE_NANODA_STACK_BYTES)?;
        let OptionBTargetBinding { spec_id, contract_id, abi_id, candidate_ssa_blake3, artifact_blake3, ref theorem_name, expected_defs: _ } = *verified_export.binding();
        let target_theorem_ast_blake3 = verified_export.target_theorem_ast_blake3();
        let mut h = blake3::Hasher::new();
        h.update(PCC_OPTB_STMT_DOMAIN.as_bytes()); h.update(&[0u8]);
        for part in [&spec_id, &contract_id, &abi_id, &candidate_ssa_blake3, &artifact_blake3, &target_theorem_ast_blake3, &verified_export.export_blake3()] { h.update(part); }
        let stmt_blake3 = hex32(h.finalize().as_bytes());
        let subject = Subject::OptionBVerifiedExport {
            spec_id, contract_id, abi_id, candidate_ssa_blake3, artifact_blake3, theorem_name: theorem_name.clone(), target_theorem_ast_blake3,
        };
        Ok(Self { subject, mod_name: format!("OptionBExport_{}", hex32(&artifact_blake3)), stmt_blake3, verified_export, replay_verdict, manifest })
    }
    pub fn subject(&self) -> &Subject { &self.subject }
}

/// Private-constructor Option B proof witness (NO `Deserialize`, NO `Default`, ZERO `.olean` fields).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReleaseEvidence {
    subject: Subject, artifact_blake3: [u8; 32], claim_id: [u8; 32], source_closure_blake3: [u8; 32],
    base_closure_blake3: [u8; 32], semantics_blake3: String, stmt_blake3: String, lean_module: String,
    lean_binary_sha256: String, libleanshared_sha256: String, leanexport_sha256: String, nanoda_sha256: String,
    nanoda_stack_size_bytes: u64, nanoda_declarations_checked: usize, con_ron_sha256: String, con_ron_passed: bool,
    con_ron_ms: u64, con_ron_declarations_checked: usize, leanchecker_paranoid_sha256: String,
    export_blake3: [u8; 32], export_format_version: String, exported_bytes: usize, axioms: Vec<String>,
    verified_theorems: Vec<String>, certified_max_stack_bytes: Option<u64>, trust_model: &'static str,
    verification_depth: VerificationDepth, statement_authority: Option<OptionBStatementAuthority>,
}

impl ReleaseEvidence {
    pub fn subject(&self) -> &Subject { &self.subject }
    pub fn artifact_blake3(&self) -> &[u8; 32] { &self.artifact_blake3 }
    pub fn claim_id(&self) -> &[u8; 32] { &self.claim_id }
    pub fn source_closure_blake3(&self) -> &[u8; 32] { &self.source_closure_blake3 }
    pub fn base_closure_blake3(&self) -> &[u8; 32] { &self.base_closure_blake3 }
    pub fn semantics_blake3(&self) -> &str { &self.semantics_blake3 }
    pub fn stmt_blake3(&self) -> &str { &self.stmt_blake3 }
    pub fn lean_module(&self) -> &str { &self.lean_module }
    pub fn lean_binary_sha256(&self) -> &str { &self.lean_binary_sha256 }
    pub fn libleanshared_sha256(&self) -> &str { &self.libleanshared_sha256 }
    pub fn leanexport_sha256(&self) -> &str { &self.leanexport_sha256 }
    pub fn nanoda_sha256(&self) -> &str { &self.nanoda_sha256 }
    pub fn nanoda_stack_size_bytes(&self) -> u64 { self.nanoda_stack_size_bytes }
    pub fn nanoda_declarations_checked(&self) -> usize { self.nanoda_declarations_checked }
    pub fn con_ron_sha256(&self) -> &str { &self.con_ron_sha256 }
    pub fn con_ron_passed(&self) -> bool { self.con_ron_passed }
    pub fn con_ron_ms(&self) -> u64 { self.con_ron_ms }
    pub fn con_ron_declarations_checked(&self) -> usize { self.con_ron_declarations_checked }
    pub fn leanchecker_paranoid_sha256(&self) -> &str { &self.leanchecker_paranoid_sha256 }
    pub fn export_blake3(&self) -> &[u8; 32] { &self.export_blake3 }
    pub fn export_blake3_hex(&self) -> String { hex32(&self.export_blake3) }
    pub fn export_format_version(&self) -> &str { &self.export_format_version }
    pub fn exported_bytes(&self) -> usize { self.exported_bytes }
    pub fn axioms(&self) -> &[String] { &self.axioms }
    pub fn verified_theorems(&self) -> &[String] { &self.verified_theorems }
    pub fn verified_theorem_names(&self) -> &[String] { &self.verified_theorems }
    pub fn certified_max_stack_bytes(&self) -> Option<u64> { self.certified_max_stack_bytes }
    pub const fn trust_model(&self) -> &'static str { self.trust_model }
    pub const fn verification_depth(&self) -> VerificationDepth { self.verification_depth }
    pub const fn statement_authority(&self) -> Option<OptionBStatementAuthority> { self.statement_authority }

    pub fn derive_verified_stack_bound(&self) -> Result<VerifiedProvenBound, ReleaseDenial> {
        validate_verified_stack_bound_mint(
            self.statement_authority == Some(OptionBStatementAuthority::ConsumerGenerated),
            self.verification_depth == VerificationDepth::StatementChecked,
            self.certified_max_stack_bytes.is_some(), !self.verified_theorems.is_empty(),
        ).map_err(|e| match e {
            ReleaseCheckerCoreError::LegacyStatementForbidden => ReleaseDenial::new("E_RELEASE_RECEIPT_LEGACY_STATEMENT_FORBIDDEN", "VerifiedProvenBound requires consumer_generated"),
            ReleaseCheckerCoreError::InvalidVerificationDepth => ReleaseDenial::new("E_RELEASE_RECEIPT_VERIFICATION_DEPTH", "VerifiedProvenBound forbids statement_checked"),
            _ => ReleaseDenial::new("E_RELEASE_RECEIPT_BOUND_UNPROVED", "ReleaseEvidence lacks consumer-proved StaticPeakStackBytes bound"),
        })?;
        let (Some(max_stack), Some(thm)) = (self.certified_max_stack_bytes, self.verified_theorems.first()) else {
            return Err(ReleaseDenial::new("E_RELEASE_RECEIPT_BOUND_UNPROVED", "ReleaseEvidence lacks stack bound"));
        };
        let domain = InputDomain::new("store_world_entry", BTreeMap::new()).map_err(|e| ReleaseDenial::new(e.code, e.message))?;
        let bound = ProvenBound::new(ResourceUnit::StackBytes, domain, BoundExpr::Const(max_stack), ExecutionModel::X86_64StoreWorld, AccountingRule::StaticPeakStackBytes, thm.as_str())
            .map_err(|e| ReleaseDenial::new(e.code, e.message))?;
        let commitment_blake3 = super::receipt::compute_proven_bound_commitment(&self.claim_id, &self.artifact_blake3, &bound);
        Ok(VerifiedProvenBound { claim_id: self.claim_id, artifact_blake3: self.artifact_blake3, bound, commitment_blake3 })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedProvenBound { claim_id: [u8; 32], artifact_blake3: [u8; 32], bound: ProvenBound, commitment_blake3: [u8; 32] }
impl VerifiedProvenBound {
    pub fn claim_id(&self) -> &[u8; 32] { &self.claim_id }
    pub fn artifact_blake3(&self) -> &[u8; 32] { &self.artifact_blake3 }
    pub fn bound(&self) -> &ProvenBound { &self.bound }
    pub fn commitment_blake3(&self) -> &[u8; 32] { &self.commitment_blake3 }
}

#[derive(Clone, Debug)]
pub struct OptionBCertifyRequest<'a> {
    pub sandbox_policy: &'a OptionBSandboxPolicy, pub module_name: &'a str, pub untrusted_lean_source: &'a str,
    pub export_roots: &'a [&'a str], pub staged_base_olean_dir: Option<&'a Path>, pub binding: &'a OptionBTargetBinding,
    #[doc(hidden)] pub expected_theorem_ast: &'a OptionBExprAst,
    pub pinned_base: &'a OptionBPinnedBaseClosure, pub untrusted_manifest: &'a UntrustedSpecProfileManifest,
    pub pinned_lms_pubkey: &'a LmsPublicKey, pub admitted_sw_imports: &'a [SwImportId],
}

#[derive(Clone, Debug)]
pub struct OptionBExportCertifyRequest<'a> {
    pub raw_ndjson: &'a [u8], pub binding: &'a OptionBTargetBinding,
    #[doc(hidden)] pub expected_theorem_ast: &'a OptionBExprAst,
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
    pub raw_ndjson: &'a [u8], pub consumer_spec: ConsumerStoreWorldSpec<'a>,
    pub pinned_base: &'a OptionBPinnedBaseClosure, pub untrusted_manifest: &'a UntrustedSpecProfileManifest,
    pub pinned_lms_pubkey: &'a LmsPublicKey, pub admitted_sw_imports: &'a [SwImportId],
}

pub fn certify_option_b(tc: PinnedToolchain, timeout_ms: u64, req: OptionBCertifyRequest<'_>) -> Result<ReleaseReceipt, ReleaseDenial> {
    ReleaseChecker::new(tc, timeout_ms, None).certify_option_b(req)
}
pub fn certify_option_b_export(tc: PinnedToolchain, timeout_ms: u64, req: OptionBExportCertifyRequest<'_>) -> Result<ReleaseReceipt, ReleaseDenial> {
    ReleaseChecker::new(tc, timeout_ms, None).certify_option_b_export(req)
}
pub fn certify_option_b_from_ssa(tc: PinnedToolchain, timeout_ms: u64, req: OptionBConsumerSsaCertifyRequest<'_>) -> Result<ReleaseReceipt, ReleaseDenial> {
    ReleaseChecker::new(tc, timeout_ms, None).certify_option_b_from_ssa(req)
}
pub fn certify_option_b_export_from_ssa(tc: PinnedToolchain, timeout_ms: u64, req: OptionBExportConsumerSsaCertifyRequest<'_>) -> Result<ReleaseReceipt, ReleaseDenial> {
    ReleaseChecker::new(tc, timeout_ms, None).certify_option_b_export_from_ssa(req)
}
pub fn certify_linked_option_b_from_ssa(tc: PinnedToolchain, timeout_ms: u64, req: OptionBConsumerSsaCertifyRequest<'_>, caller: &str, graph: &ValidatedLinkedGraph) -> Result<ReleaseReceipt, ReleaseDenial> {
    ReleaseChecker::new(tc, timeout_ms, None).certify_linked_option_b_from_ssa(req, caller, graph)
}
pub fn certify_linked_option_b_export_from_ssa(tc: PinnedToolchain, timeout_ms: u64, req: OptionBExportConsumerSsaCertifyRequest<'_>, caller: &str, graph: &ValidatedLinkedGraph) -> Result<ReleaseReceipt, ReleaseDenial> {
    ReleaseChecker::new(tc, timeout_ms, None).certify_linked_option_b_export_from_ssa(req, caller, graph)
}

#[derive(Clone, Debug)]
pub struct ReleaseChecker { toolchain: PinnedToolchain, timeout_ms: u64, rejected_warm_cache_dir: Option<PathBuf> }

impl ReleaseChecker {
    pub fn new(toolchain: PinnedToolchain, timeout_ms: u64, warm_cache_dir: Option<PathBuf>) -> Self {
        Self { toolchain, timeout_ms, rejected_warm_cache_dir: warm_cache_dir }
    }

    fn ensure_no_olean_cache(&self) -> Result<(), ReleaseDenial> {
        check_no_olean_cache_configured(self.rejected_warm_cache_dir.is_some())
            .map_err(|_| ReleaseDenial::new("E_RELEASE_OPTB_OLEAN_CACHE_FORBIDDEN", "Option-B-only ReleaseChecker forbids .olean warm_cache_dir"))
    }

    fn verify_manifest_for_stmt(
        &self, untrusted_manifest: &UntrustedSpecProfileManifest, pubkey: &LmsPublicKey,
        imports: &[SwImportId], binding: &OptionBTargetBinding, pinned_base: &OptionBPinnedBaseClosure,
    ) -> Result<VerifiedSpecProfileManifest, ReleaseDenial> {
        self.ensure_no_olean_cache()?;
        let manifest = verify_spec_profile_manifest(untrusted_manifest, pubkey, imports)?;
        let OptionBTargetBinding { spec_id, contract_id, abi_id, candidate_ssa_blake3: _, artifact_blake3: _, theorem_name: _, expected_defs: _ } = *binding;
        if manifest.spec_id() != &spec_id || manifest.contract_id() != &contract_id
            || manifest.abi_id() != &abi_id || manifest.semantics_closure_blake3() != &pinned_base.closure_blake3()
        {
            return Err(ReleaseDenial::new("E_RELEASE_OPTB_MANIFEST_MISMATCH", "VerifiedSpecProfileManifest 4-layer or closure disagrees with binding"));
        }
        Ok(manifest)
    }

    fn run_sandbox_certify(
        &self, policy: &OptionBSandboxPolicy, mod_name: &str, src: &str, roots: &[&str], staged_base: Option<&Path>,
        stmt: Statement<'_>, pinned_base: &OptionBPinnedBaseClosure,
        untrusted_manifest: &UntrustedSpecProfileManifest, pubkey: &LmsPublicKey, imports: &[SwImportId],
    ) -> Result<ReleaseReceipt, ReleaseDenial> {
        let binding = match stmt { Statement::External(b, _) => b, Statement::Consumer(b) => b.binding() };
        let manifest = self.verify_manifest_for_stmt(untrusted_manifest, pubkey, imports, binding, pinned_base)?;
        let exported = elaborate_and_export_in_sandbox(policy, &self.toolchain, mod_name, src, roots, staged_base)?;
        self.certify_export_with_manifest(exported.raw_ndjson(), stmt, pinned_base, &manifest)
    }

    fn run_export_certify(
        &self, raw_ndjson: &[u8], stmt: Statement<'_>, pinned_base: &OptionBPinnedBaseClosure,
        untrusted_manifest: &UntrustedSpecProfileManifest, pubkey: &LmsPublicKey, imports: &[SwImportId],
    ) -> Result<ReleaseReceipt, ReleaseDenial> {
        let binding = match stmt { Statement::External(b, _) => b, Statement::Consumer(b) => b.binding() };
        let manifest = self.verify_manifest_for_stmt(untrusted_manifest, pubkey, imports, binding, pinned_base)?;
        self.certify_export_with_manifest(raw_ndjson, stmt, pinned_base, &manifest)
    }

    pub fn certify_option_b(&self, req: OptionBCertifyRequest<'_>) -> Result<ReleaseReceipt, ReleaseDenial> {
        let OptionBCertifyRequest { sandbox_policy, module_name, untrusted_lean_source, export_roots, staged_base_olean_dir, binding, expected_theorem_ast, pinned_base, untrusted_manifest, pinned_lms_pubkey, admitted_sw_imports } = req;
        self.run_sandbox_certify(sandbox_policy, module_name, untrusted_lean_source, export_roots, staged_base_olean_dir, Statement::External(binding, expected_theorem_ast), pinned_base, untrusted_manifest, pinned_lms_pubkey, admitted_sw_imports)
    }

    pub fn certify_option_b_from_ssa(&self, req: OptionBConsumerSsaCertifyRequest<'_>) -> Result<ReleaseReceipt, ReleaseDenial> {
        let built = build_consumer_store_world_obligation(&req.consumer_spec)?;
        let OptionBConsumerSsaCertifyRequest { sandbox_policy, module_name, untrusted_lean_source, export_roots, staged_base_olean_dir, consumer_spec: _, pinned_base, untrusted_manifest, pinned_lms_pubkey, admitted_sw_imports } = req;
        self.run_sandbox_certify(sandbox_policy, module_name, untrusted_lean_source, export_roots, staged_base_olean_dir, Statement::Consumer(&built), pinned_base, untrusted_manifest, pinned_lms_pubkey, admitted_sw_imports)
    }

    pub fn certify_linked_option_b_from_ssa(&self, req: OptionBConsumerSsaCertifyRequest<'_>, caller: &str, graph: &ValidatedLinkedGraph) -> Result<ReleaseReceipt, ReleaseDenial> {
        let built = build_consumer_linked_store_world_obligation(&req.consumer_spec, caller, graph)?;
        let OptionBConsumerSsaCertifyRequest { sandbox_policy, module_name, untrusted_lean_source, export_roots, staged_base_olean_dir, consumer_spec: _, pinned_base, untrusted_manifest, pinned_lms_pubkey, admitted_sw_imports } = req;
        self.run_sandbox_certify(sandbox_policy, module_name, untrusted_lean_source, export_roots, staged_base_olean_dir, Statement::Consumer(&built), pinned_base, untrusted_manifest, pinned_lms_pubkey, admitted_sw_imports)
    }

    pub fn certify_option_b_export(&self, req: OptionBExportCertifyRequest<'_>) -> Result<ReleaseReceipt, ReleaseDenial> {
        let OptionBExportCertifyRequest { raw_ndjson, binding, expected_theorem_ast, pinned_base, untrusted_manifest, pinned_lms_pubkey, admitted_sw_imports } = req;
        self.run_export_certify(raw_ndjson, Statement::External(binding, expected_theorem_ast), pinned_base, untrusted_manifest, pinned_lms_pubkey, admitted_sw_imports)
    }

    pub fn certify_option_b_export_from_ssa(&self, req: OptionBExportConsumerSsaCertifyRequest<'_>) -> Result<ReleaseReceipt, ReleaseDenial> {
        let built = build_consumer_store_world_obligation(&req.consumer_spec)?;
        let OptionBExportConsumerSsaCertifyRequest { raw_ndjson, consumer_spec: _, pinned_base, untrusted_manifest, pinned_lms_pubkey, admitted_sw_imports } = req;
        self.run_export_certify(raw_ndjson, Statement::Consumer(&built), pinned_base, untrusted_manifest, pinned_lms_pubkey, admitted_sw_imports)
    }

    pub fn certify_linked_option_b_export_from_ssa(&self, req: OptionBExportConsumerSsaCertifyRequest<'_>, caller: &str, graph: &ValidatedLinkedGraph) -> Result<ReleaseReceipt, ReleaseDenial> {
        let built = build_consumer_linked_store_world_obligation(&req.consumer_spec, caller, graph)?;
        let OptionBExportConsumerSsaCertifyRequest { raw_ndjson, consumer_spec: _, pinned_base, untrusted_manifest, pinned_lms_pubkey, admitted_sw_imports } = req;
        self.run_export_certify(raw_ndjson, Statement::Consumer(&built), pinned_base, untrusted_manifest, pinned_lms_pubkey, admitted_sw_imports)
    }

    pub fn certify_verified_option_b(&self, exp: &VerifiedOptionBExport, verdict: &OptionBReplayVerdict, manifest: &VerifiedSpecProfileManifest) -> Result<ReleaseReceipt, ReleaseDenial> {
        self.certify_verified_option_b_with_bound(exp, verdict, manifest, None)
    }

    pub fn certify_verified_option_b_with_bound(
        &self, exp: &VerifiedOptionBExport, verdict: &OptionBReplayVerdict, manifest: &VerifiedSpecProfileManifest, proven_bound: Option<&ProvenBound>,
    ) -> Result<ReleaseReceipt, ReleaseDenial> {
        self.ensure_no_olean_cache()?;
        let evidence = self.certify(BoundObligation::for_option_b_export(exp, verdict, manifest)?)?;
        if let Some(b) = proven_bound { return ReleaseReceipt::from_evidence_with_proven_bound(&evidence, b); }
        if evidence.statement_authority() == Some(OptionBStatementAuthority::ConsumerGenerated)
            && evidence.verification_depth() != VerificationDepth::StatementChecked
            && evidence.certified_max_stack_bytes().is_some() && !evidence.verified_theorems().is_empty()
        {
            let vb = evidence.derive_verified_stack_bound()?;
            return ReleaseReceipt::from_evidence_with_verified_bound(&evidence, &vb);
        }
        Ok(ReleaseReceipt::from_evidence(&evidence))
    }

    pub fn certify(&self, input: BoundObligation<'_>) -> Result<ReleaseEvidence, ReleaseDenial> {
        self.ensure_no_olean_cache()?;
        let BoundObligation { subject, mod_name, stmt_blake3, verified_export, replay_verdict, manifest } = input;
        validate_option_b_cutover_invariants_with_stack(verified_export, replay_verdict, manifest, self.toolchain.nanoda_stack_bytes())?;
        let closure_b3 = verified_export.base_closure_blake3();
        let (artifact_blake3, claim_id) = (subject.artifact_blake3(), subject.claim_id(&closure_b3));
        let tc = &self.toolchain;
        Ok(ReleaseEvidence {
            subject, artifact_blake3, claim_id, source_closure_blake3: closure_b3, base_closure_blake3: closure_b3,
            semantics_blake3: hex32(&closure_b3), stmt_blake3, lean_module: mod_name,
            lean_binary_sha256: tc.lean_binary_sha256().to_string(), libleanshared_sha256: tc.libleanshared_sha256().to_string(),
            leanexport_sha256: tc.leanexport_sha256().to_string(), nanoda_sha256: tc.nanoda_sha256().to_string(),
            nanoda_stack_size_bytes: replay_verdict.nanoda_stack_size_bytes(), nanoda_declarations_checked: replay_verdict.nanoda_declarations_checked(),
            con_ron_sha256: tc.con_ron_sha256().to_string(), con_ron_passed: true, con_ron_ms: 0,
            con_ron_declarations_checked: replay_verdict.con_ron_declarations_checked(),
            leanchecker_paranoid_sha256: tc.leanchecker_paranoid_sha256().to_string(),
            export_blake3: verified_export.export_blake3(), export_format_version: verified_export.format_version().to_string(),
            exported_bytes: verified_export.export_byte_len() as usize, axioms: verified_export.axioms().to_vec(),
            verified_theorems: vec![verified_export.binding().theorem_name.clone()],
            certified_max_stack_bytes: (verified_export.statement_authority() == OptionBStatementAuthority::ConsumerGenerated).then(|| manifest.max_stack_bytes()),
            trust_model: RELEASE_TRUST_MODEL, verification_depth: verified_export.verification_depth(),
            statement_authority: Some(verified_export.statement_authority()),
        })
    }

    fn certify_export_with_manifest(
        &self, raw_ndjson: &[u8], statement: Statement<'_>, pinned_base: &OptionBPinnedBaseClosure, manifest: &VerifiedSpecProfileManifest,
    ) -> Result<ReleaseReceipt, ReleaseDenial> {
        if let Statement::Consumer(built) = &statement {
            if built.max_stack_bytes != manifest.max_stack_bytes() {
                return Err(ReleaseDenial::new("E_RELEASE_OPTB_MANIFEST_MISMATCH", "stack bound does not match signed profile"));
            }
        }
        let verified_export = verify_statement(raw_ndjson, statement, pinned_base)?;
        if manifest.target_theorem_ast_blake3() != &verified_export.target_theorem_ast_blake3()
            || manifest.semantics_closure_blake3() != &verified_export.base_closure_blake3()
        {
            return Err(ReleaseDenial::new("E_RELEASE_OPTB_MANIFEST_MISMATCH", "manifest target_theorem_ast or semantics_closure disagrees with export"));
        }
        let replay_verdict = replay_option_b_export_triple_kernel(&verified_export, &self.toolchain, self.timeout_ms)?;
        self.certify_verified_option_b(&verified_export, &replay_verdict, manifest)
    }
}

fn validate_option_b_cutover_invariants_with_stack(
    exp: &VerifiedOptionBExport, verdict: &OptionBReplayVerdict, manifest: &VerifiedSpecProfileManifest, toolchain_nanoda_stack_bytes: u64,
) -> Result<(), ReleaseDenial> {
    let b = exp.binding();
    let all_axioms_permitted = exp.axioms().iter().all(|a| is_permitted_axiom_bytes(a.as_bytes()) && RELEASE_PERMITTED_AXIOMS.contains(&a.as_str()));
    validate_option_b_cutover_admission(&OptionBCutoverAdmissionInput {
        export_blake3_matches: verdict.export_blake3() == exp.export_blake3(), binding_matches: verdict.binding() == b,
        verification_depth_matches: verdict.verification_depth() == exp.verification_depth(),
        statement_authority_matches: verdict.statement_authority() == exp.statement_authority(),
        trust_model_matches: verdict.trust_model() == RELEASE_TRUST_MODEL,
        replay_nanoda_stack_bytes: verdict.nanoda_stack_size_bytes(), toolchain_nanoda_stack_bytes,
        paranoid_passed: verdict.leanchecker_paranoid_passed(), nanoda_decls_checked: verdict.nanoda_declarations_checked(),
        dag_decl_count: exp.dag_decl_count(), con_ron_decls_checked: verdict.con_ron_declarations_checked(),
        dag_top_level_decl_count: exp.dag_top_level_decl_count(), axioms_match_export: verdict.axioms() == exp.axioms(),
        all_axioms_permitted, manifest_spec_id_matches: manifest.spec_id() == &b.spec_id,
        manifest_contract_id_matches: manifest.contract_id() == &b.contract_id,
        manifest_abi_id_matches: manifest.abi_id() == &b.abi_id,
        manifest_closure_matches: manifest.semantics_closure_blake3() == &exp.base_closure_blake3(),
        manifest_theorem_ast_matches: manifest.target_theorem_ast_blake3() == &exp.target_theorem_ast_blake3(),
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
