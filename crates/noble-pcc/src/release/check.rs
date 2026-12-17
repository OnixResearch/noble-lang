#![forbid(unsafe_code)]
//! Option-B-Only PCC Release Verification Authority (`crates/noble-pcc/src/release/check.rs`).
//!
//! Structural Anti-Regression Invariants:
//! - Zero Option A reflective Lean source generation, zero `.olean` compilation, zero `.olean`
//!   fields on `ReleaseEvidence` (Option A reflective custody lives strictly in
//!   `noble-pcc-legacy::release`).
//! - Single-input Option B certification: `BoundObligation::for_option_b_export` +
//!   `ReleaseChecker::{certify_option_b, certify_option_b_export, certify_verified_option_b}`.
//! - NONE of `BoundObligation`, `ReleaseEvidence`, `ReleaseChecker` derive `Deserialize` or
//!   `Default`, and ZERO `..` struct wildcards appear in digest or binding paths.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use noble_pcc_elf_core::tcb_parsers::release_checker_core::{
    check_no_olean_cache_configured, is_permitted_axiom_bytes, validate_option_b_cutover_admission,
    validate_verified_stack_bound_mint, OptionBCutoverAdmissionInput, ReleaseCheckerCoreError,
};
use noble_ssa_ast::SwImportId;
use noble_verify_core::evidence::ExecutionModel;
use noble_verify_core::resource_bound::{AccountingRule, BoundExpr, InputDomain, ProvenBound, ResourceUnit};

use crate::pqc_lms::LmsPublicKey;

use super::custody::{
    PinnedToolchain, ReleaseDenial, RELEASE_NANODA_STACK_BYTES, RELEASE_PERMITTED_AXIOMS,
    RELEASE_TRUST_MODEL,
};
use super::option_b_sandbox::{
    elaborate_and_export_in_sandbox, replay_option_b_export_triple_kernel,
    verify_statement, Statement, OptionBExprAst, OptionBPinnedBaseClosure,
    OptionBReplayVerdict, OptionBSandboxPolicy, OptionBStatementAuthority, OptionBTargetBinding,
    VerifiedOptionBExport,
};
use noble_verify_core::linked_admission::ValidatedLinkedGraph;

use super::option_b_stmt_builder::{
    build_consumer_linked_store_world_obligation, build_consumer_store_world_obligation,
    ConsumerBuiltObligation, ConsumerStoreWorldSpec,
};
use super::receipt::{ReleaseReceipt, VerificationDepth};
use super::spec_manifest::{
    verify_spec_profile_manifest, UntrustedSpecProfileManifest, VerifiedSpecProfileManifest,
};

/// Decode a canonical 64-character lowercase/uppercase hexadecimal BLAKE3 digest into raw 32 bytes.
pub fn decode_hex_32(hex: &str, field: &str) -> Result<[u8; 32], ReleaseDenial> {
    let trimmed = hex.trim();
    if trimmed.len() != 64 {
        return Err(ReleaseDenial::new(
            "E_RELEASE_INVALID_HEX_DIGEST",
            format!("field `{field}` must be a 64-char hex digest, got {} bytes", trimmed.len()),
        ));
    }
    let raw = crate::pqc_lms::decode_hex(trimmed).map_err(|_| {
        ReleaseDenial::new("E_RELEASE_INVALID_HEX_DIGEST", format!("field `{field}` contains non-hex character"))
    })?;
    raw.try_into().map_err(|_| {
        ReleaseDenial::new("E_RELEASE_INVALID_HEX_DIGEST", format!("field `{field}` decoded length mismatch"))
    })
}

/// Domain tag for canonical `Subject::claim_id`.
pub const RELEASE_CLAIM_ID_DOMAIN: &str = "noble-pcc-release-claim-id/v1";

const PCC_OPTB_STMT_DOMAIN: &str = "noble-pcc-option-b-export-stmt/v1";

/// Supported AVX2 StoreWorld superoptimizer kernel tags (used by `Subject::StoreWorldSuperopt`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SuperoptKernelKind {
    Avx2Xor32,
    Avx2Add32x8,
}

impl SuperoptKernelKind {
    pub const fn tag(self) -> &'static str {
        match self {
            Self::Avx2Xor32 => "avx2_xor32",
            Self::Avx2Add32x8 => "avx2_add32x8",
        }
    }

    pub const fn expected_bytes(self) -> &'static [u8] {
        match self {
            Self::Avx2Xor32 => &[
                0xc5, 0xfe, 0x6f, 0x06, 0xc5, 0xfe, 0x6f, 0x0a, 0xc5, 0xfd, 0xef, 0xc1, 0xc5, 0xfe,
                0x7f, 0x07, 0xc5, 0xf8, 0x77, 0xc3,
            ],
            Self::Avx2Add32x8 => &[
                0xc5, 0xfe, 0x6f, 0x06, 0xc5, 0xfe, 0x6f, 0x0a, 0xc5, 0xfd, 0xfe, 0xc1, 0xc5, 0xfe,
                0x7f, 0x07, 0xc5, 0xf8, 0x77, 0xc3,
            ],
        }
    }
}

/// Closed enum of PCC verification subjects carrying ONLY typed artifact digests & metadata.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Subject {
    Leaf {
        fn_name: String,
        ssa_blake3: [u8; 32],
        elf_text_blake3: [u8; 32],
        stmt_blake3: [u8; 32],
    },
    Linked {
        fn_name: String,
        ssa_blake3: [u8; 32],
        elf_text_blake3: [u8; 32],
        stmt_blake3: [u8; 32],
        callee_count: usize,
    },
    StoreWorld {
        fn_name: String,
        ssa_blake3: [u8; 32],
        elf_text_blake3: [u8; 32],
        stmt_blake3: [u8; 32],
    },
    StoreWorldConnectedNvme {
        fn_name: String,
        ssa_blake3: [u8; 32],
        elf_text_blake3: [u8; 32],
        stmt_blake3: [u8; 32],
        connected_theorem: String,
    },
    GpuConnectedE2E {
        fn_name: String,
        ssa_blake3: [u8; 32],
        elf_text_blake3: [u8; 32],
        stmt_blake3: [u8; 32],
        connected_theorem: String,
    },
    StoreWorldRegalloc {
        fn_name: String,
        ssa_blake3: [u8; 32],
        alloc_map_blake3: [u8; 32],
        elf_text_blake3: [u8; 32],
        stmt_blake3: [u8; 32],
    },
    StoreWorldRegallocLinked {
        fn_name: String,
        ssa_blake3: [u8; 32],
        alloc_map_blake3: [u8; 32],
        elf_text_blake3: [u8; 32],
        stmt_blake3: [u8; 32],
        callee_count: usize,
    },
    ComposedNvmeAuthE2E {
        fn_name: String,
        ssa_blake3: [u8; 32],
        elf_text_blake3: [u8; 32],
        stmt_blake3: [u8; 32],
        connected_theorem: String,
        callee_count: usize,
    },
    ComposedNvmeAuthParametric {
        fn_name: String,
        ssa_blake3: [u8; 32],
        elf_text_blake3: [u8; 32],
        stmt_blake3: [u8; 32],
        cand_nvme_ssa_blake3: [u8; 32],
        cand_nvme_import_id: [u8; 32],
        cand_nvme_bytes_blake3: [u8; 32],
        cand_nvme_stack_bytes: u64,
        root_peak_stack_bytes: u64,
        connected_theorem: String,
        callee_count: usize,
    },
    TransitionSpec {
        spec_name: String,
        spec_blake3: [u8; 32],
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
    StoreWorldSuperopt {
        fn_name: String,
        kernel: SuperoptKernelKind,
        elf_text_blake3: [u8; 32],
        stmt_blake3: [u8; 32],
    },
}

impl Subject {
    pub const fn kind_tag(&self) -> &'static str {
        match self {
            Self::Leaf { fn_name: _, ssa_blake3: _, elf_text_blake3: _, stmt_blake3: _ } => "leaf",
            Self::Linked { fn_name: _, ssa_blake3: _, elf_text_blake3: _, stmt_blake3: _, callee_count: _ } => "linked",
            Self::StoreWorld { fn_name: _, ssa_blake3: _, elf_text_blake3: _, stmt_blake3: _ } => "store_world",
            Self::StoreWorldConnectedNvme { fn_name: _, ssa_blake3: _, elf_text_blake3: _, stmt_blake3: _, connected_theorem: _ } => "store_world",
            Self::GpuConnectedE2E { fn_name: _, ssa_blake3: _, elf_text_blake3: _, stmt_blake3: _, connected_theorem: _ } => "store_world",
            Self::StoreWorldRegalloc { fn_name: _, ssa_blake3: _, alloc_map_blake3: _, elf_text_blake3: _, stmt_blake3: _ } => "store_world_regalloc",
            Self::StoreWorldRegallocLinked { fn_name: _, ssa_blake3: _, alloc_map_blake3: _, elf_text_blake3: _, stmt_blake3: _, callee_count: _ } => "store_world_regalloc_linked",
            Self::ComposedNvmeAuthE2E { fn_name: _, ssa_blake3: _, elf_text_blake3: _, stmt_blake3: _, connected_theorem: _, callee_count: _ } => "composed_nvme_auth_e2e",
            Self::ComposedNvmeAuthParametric { fn_name: _, ssa_blake3: _, elf_text_blake3: _, stmt_blake3: _, cand_nvme_ssa_blake3: _, cand_nvme_import_id: _, cand_nvme_bytes_blake3: _, cand_nvme_stack_bytes: _, root_peak_stack_bytes: _, connected_theorem: _, callee_count: _ } => "composed_nvme_auth_parametric",
            Self::TransitionSpec { spec_name: _, spec_blake3: _, stmt_blake3: _ } => "transition_spec",
            Self::OptionBVerifiedExport { spec_id: _, contract_id: _, abi_id: _, candidate_ssa_blake3: _, artifact_blake3: _, theorem_name: _, target_theorem_ast_blake3: _ } => "option_b_verified_export",
            Self::StoreWorldSuperopt { fn_name: _, kernel: _, elf_text_blake3: _, stmt_blake3: _ } => "store_world_superopt",
        }
    }

    /// Derive the canonical 32-byte artifact BLAKE3 digest directly from `Subject`
    /// with exhaustive field matching (ZERO `..` struct wildcards).
    pub fn artifact_blake3(&self) -> [u8; 32] {
        match self {
            Self::Leaf { fn_name: _, ssa_blake3: _, elf_text_blake3, stmt_blake3: _ }
            | Self::Linked { fn_name: _, ssa_blake3: _, elf_text_blake3, stmt_blake3: _, callee_count: _ }
            | Self::StoreWorld { fn_name: _, ssa_blake3: _, elf_text_blake3, stmt_blake3: _ }
            | Self::StoreWorldConnectedNvme { fn_name: _, ssa_blake3: _, elf_text_blake3, stmt_blake3: _, connected_theorem: _ }
            | Self::GpuConnectedE2E { fn_name: _, ssa_blake3: _, elf_text_blake3, stmt_blake3: _, connected_theorem: _ }
            | Self::StoreWorldRegalloc { fn_name: _, ssa_blake3: _, alloc_map_blake3: _, elf_text_blake3, stmt_blake3: _ }
            | Self::StoreWorldRegallocLinked { fn_name: _, ssa_blake3: _, alloc_map_blake3: _, elf_text_blake3, stmt_blake3: _, callee_count: _ }
            | Self::ComposedNvmeAuthE2E { fn_name: _, ssa_blake3: _, elf_text_blake3, stmt_blake3: _, connected_theorem: _, callee_count: _ }
            | Self::ComposedNvmeAuthParametric { fn_name: _, ssa_blake3: _, elf_text_blake3, stmt_blake3: _, cand_nvme_ssa_blake3: _, cand_nvme_import_id: _, cand_nvme_bytes_blake3: _, cand_nvme_stack_bytes: _, root_peak_stack_bytes: _, connected_theorem: _, callee_count: _ }
            | Self::StoreWorldSuperopt { fn_name: _, kernel: _, elf_text_blake3, stmt_blake3: _ } => *elf_text_blake3,
            Self::TransitionSpec { spec_name: _, spec_blake3, stmt_blake3: _ } => *spec_blake3,
            Self::OptionBVerifiedExport { spec_id: _, contract_id: _, abi_id: _, candidate_ssa_blake3: _, artifact_blake3, theorem_name: _, target_theorem_ast_blake3: _ } => *artifact_blake3,
        }
    }

    /// Deterministically compute the canonical `claim_id` over every field of `Subject`
    /// plus `source_closure_blake3` (ZERO `..` struct wildcards!).
    pub fn claim_id(&self, source_closure_blake3: &[u8; 32]) -> [u8; 32] {
        let mut h = blake3::Hasher::new();
        let hash_cstr = |h: &mut blake3::Hasher, s: &str| {
            h.update(s.as_bytes());
            h.update(&[0u8]);
        };
        hash_cstr(&mut h, RELEASE_CLAIM_ID_DOMAIN);
        h.update(source_closure_blake3);
        match self {
            Self::Leaf { fn_name, ssa_blake3, elf_text_blake3, stmt_blake3 } => {
                hash_cstr(&mut h, "leaf");
                hash_cstr(&mut h, fn_name);
                h.update(ssa_blake3);
                h.update(elf_text_blake3);
                h.update(stmt_blake3);
            }
            Self::Linked { fn_name, ssa_blake3, elf_text_blake3, stmt_blake3, callee_count } => {
                hash_cstr(&mut h, "linked");
                hash_cstr(&mut h, fn_name);
                h.update(ssa_blake3);
                h.update(elf_text_blake3);
                h.update(stmt_blake3);
                h.update(&(*callee_count as u64).to_le_bytes());
            }
            Self::StoreWorld { fn_name, ssa_blake3, elf_text_blake3, stmt_blake3 } => {
                hash_cstr(&mut h, "store_world");
                hash_cstr(&mut h, fn_name);
                h.update(ssa_blake3);
                h.update(elf_text_blake3);
                h.update(stmt_blake3);
            }
            Self::StoreWorldConnectedNvme { fn_name, ssa_blake3, elf_text_blake3, stmt_blake3, connected_theorem } => {
                hash_cstr(&mut h, "store_world_connected_nvme");
                hash_cstr(&mut h, fn_name);
                h.update(ssa_blake3);
                h.update(elf_text_blake3);
                h.update(stmt_blake3);
                hash_cstr(&mut h, connected_theorem);
            }
            Self::GpuConnectedE2E { fn_name, ssa_blake3, elf_text_blake3, stmt_blake3, connected_theorem } => {
                hash_cstr(&mut h, "gpu_connected_e2e");
                hash_cstr(&mut h, fn_name);
                h.update(ssa_blake3);
                h.update(elf_text_blake3);
                h.update(stmt_blake3);
                hash_cstr(&mut h, connected_theorem);
            }
            Self::StoreWorldRegalloc { fn_name, ssa_blake3, alloc_map_blake3, elf_text_blake3, stmt_blake3 } => {
                hash_cstr(&mut h, "store_world_regalloc");
                hash_cstr(&mut h, fn_name);
                h.update(ssa_blake3);
                h.update(alloc_map_blake3);
                h.update(elf_text_blake3);
                h.update(stmt_blake3);
            }
            Self::StoreWorldRegallocLinked { fn_name, ssa_blake3, alloc_map_blake3, elf_text_blake3, stmt_blake3, callee_count } => {
                hash_cstr(&mut h, "store_world_regalloc_linked");
                hash_cstr(&mut h, fn_name);
                h.update(ssa_blake3);
                h.update(alloc_map_blake3);
                h.update(elf_text_blake3);
                h.update(stmt_blake3);
                h.update(&(*callee_count as u64).to_le_bytes());
            }
            Self::ComposedNvmeAuthE2E { fn_name, ssa_blake3, elf_text_blake3, stmt_blake3, connected_theorem, callee_count } => {
                hash_cstr(&mut h, "composed_nvme_auth_e2e");
                hash_cstr(&mut h, fn_name);
                h.update(ssa_blake3);
                h.update(elf_text_blake3);
                h.update(stmt_blake3);
                hash_cstr(&mut h, connected_theorem);
                h.update(&(*callee_count as u64).to_le_bytes());
            }
            Self::ComposedNvmeAuthParametric {
                fn_name, ssa_blake3, elf_text_blake3, stmt_blake3,
                cand_nvme_ssa_blake3, cand_nvme_import_id, cand_nvme_bytes_blake3,
                cand_nvme_stack_bytes, root_peak_stack_bytes, connected_theorem, callee_count,
            } => {
                hash_cstr(&mut h, "composed_nvme_auth_parametric");
                hash_cstr(&mut h, fn_name);
                h.update(ssa_blake3);
                h.update(elf_text_blake3);
                h.update(stmt_blake3);
                h.update(cand_nvme_ssa_blake3);
                h.update(cand_nvme_import_id);
                h.update(cand_nvme_bytes_blake3);
                h.update(&cand_nvme_stack_bytes.to_le_bytes());
                h.update(&root_peak_stack_bytes.to_le_bytes());
                hash_cstr(&mut h, connected_theorem);
                h.update(&(*callee_count as u64).to_le_bytes());
            }
            Self::TransitionSpec { spec_name, spec_blake3, stmt_blake3 } => {
                hash_cstr(&mut h, "transition_spec");
                hash_cstr(&mut h, spec_name);
                h.update(spec_blake3);
                h.update(stmt_blake3);
            }
            Self::OptionBVerifiedExport {
                spec_id, contract_id, abi_id, candidate_ssa_blake3,
                artifact_blake3, theorem_name, target_theorem_ast_blake3,
            } => {
                hash_cstr(&mut h, "option_b_verified_export");
                h.update(spec_id);
                h.update(contract_id);
                h.update(abi_id);
                h.update(candidate_ssa_blake3);
                h.update(artifact_blake3);
                hash_cstr(&mut h, theorem_name);
                h.update(target_theorem_ast_blake3);
            }
            Self::StoreWorldSuperopt { fn_name, kernel, elf_text_blake3, stmt_blake3 } => {
                hash_cstr(&mut h, "store_world_superopt");
                hash_cstr(&mut h, fn_name);
                hash_cstr(&mut h, kernel.tag());
                h.update(elf_text_blake3);
                h.update(stmt_blake3);
            }
        }
        *h.finalize().as_bytes()
    }
}

/// Option-B bound obligation carrying three private-constructor witnesses (`VerifiedOptionBExport`,
/// `OptionBReplayVerdict`, `VerifiedSpecProfileManifest`) with ZERO untrusted `.olean`s.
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
    /// Bind an Option B verified export + live triple-kernel replay verdict + SP 800-208
    /// LMS-signed `VerifiedSpecProfileManifest` (ZERO untrusted `.olean`s!).
    pub fn for_option_b_export(
        verified_export: &'a VerifiedOptionBExport,
        replay_verdict: &'a OptionBReplayVerdict,
        manifest: &'a VerifiedSpecProfileManifest,
    ) -> Result<Self, ReleaseDenial> {
        validate_option_b_cutover_invariants(verified_export, replay_verdict, manifest)?;
        let OptionBTargetBinding {
            spec_id,
            contract_id,
            abi_id,
            candidate_ssa_blake3,
            artifact_blake3,
            ref theorem_name,
            expected_defs: _,
        } = *verified_export.binding();
        let target_theorem_ast_blake3 = verified_export.target_theorem_ast_blake3();
        let mut stmt_hasher = blake3::Hasher::new();
        stmt_hasher.update(PCC_OPTB_STMT_DOMAIN.as_bytes());
        stmt_hasher.update(&[0u8]);
        for part in [
            &spec_id,
            &contract_id,
            &abi_id,
            &candidate_ssa_blake3,
            &artifact_blake3,
            &target_theorem_ast_blake3,
            &verified_export.export_blake3(),
        ] {
            stmt_hasher.update(part);
        }
        let stmt_blake3 = *stmt_hasher.finalize().as_bytes();
        let subject = Subject::OptionBVerifiedExport {
            spec_id,
            contract_id,
            abi_id,
            candidate_ssa_blake3,
            artifact_blake3,
            theorem_name: theorem_name.clone(),
            target_theorem_ast_blake3,
        };
        Ok(Self {
            subject,
            mod_name: format!("OptionBExport_{}", blake3::Hash::from_bytes(artifact_blake3).to_hex()),
            stmt_blake3: blake3::Hash::from_bytes(stmt_blake3).to_hex().to_string(),
            verified_export,
            replay_verdict,
            manifest,
        })
    }

    pub fn subject(&self) -> &Subject {
        &self.subject
    }
}

/// Private-constructor Option B proof witness that ALL LMS manifest, `ExportDag`, and
/// triple-kernel replay gates passed inside `ReleaseChecker`.
///
/// - NO `Deserialize`
/// - NO `Default`
/// - NO public constructor
/// - ZERO `.olean` fields (Option B never imports or emits `.olean` files).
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
    pub fn export_blake3_hex(&self) -> String { blake3::Hash::from_bytes(self.export_blake3).to_hex().to_string() }
    pub fn export_format_version(&self) -> &str { &self.export_format_version }
    pub fn exported_bytes(&self) -> usize { self.exported_bytes }
    pub fn axioms(&self) -> &[String] { &self.axioms }
    pub fn verified_theorems(&self) -> &[String] { &self.verified_theorems }
    pub fn verified_theorem_names(&self) -> &[String] { &self.verified_theorems }
    pub fn certified_max_stack_bytes(&self) -> Option<u64> { self.certified_max_stack_bytes }
    pub const fn trust_model(&self) -> &'static str { self.trust_model }
    pub const fn verification_depth(&self) -> VerificationDepth { self.verification_depth }
    pub const fn statement_authority(&self) -> Option<OptionBStatementAuthority> { self.statement_authority }

    /// Mint a private-constructor [`VerifiedProvenBound`] directly from this live [`ReleaseEvidence`].
    ///
    /// Enforces `statement_authority == ConsumerGenerated`, `verification_depth != StatementChecked`,
    /// and presence of a consumer-proved `StaticPeakStackBytes` bound & verified theorem.
    pub fn derive_verified_stack_bound(&self) -> Result<VerifiedProvenBound, ReleaseDenial> {
        validate_verified_stack_bound_mint(
            self.statement_authority == Some(OptionBStatementAuthority::ConsumerGenerated),
            self.verification_depth == VerificationDepth::StatementChecked,
            self.certified_max_stack_bytes.is_some(),
            !self.verified_theorems.is_empty(),
        )
        .map_err(|e| match e {
            ReleaseCheckerCoreError::LegacyStatementForbidden => ReleaseDenial::new("E_RELEASE_RECEIPT_LEGACY_STATEMENT_FORBIDDEN", "VerifiedProvenBound requires statement_authority=consumer_generated"),
            ReleaseCheckerCoreError::InvalidVerificationDepth => ReleaseDenial::new("E_RELEASE_RECEIPT_VERIFICATION_DEPTH", "VerifiedProvenBound cannot be minted from diagnostic statement_checked depth"),
            _ => ReleaseDenial::new("E_RELEASE_RECEIPT_BOUND_UNPROVED", "ReleaseEvidence does not carry a consumer-proved StaticPeakStackBytes bound"),
        })?;
        let (Some(max_stack), Some(theorem_ref)) = (self.certified_max_stack_bytes, self.verified_theorems.first()) else {
            return Err(ReleaseDenial::new("E_RELEASE_RECEIPT_BOUND_UNPROVED", "ReleaseEvidence does not carry a consumer-proved StaticPeakStackBytes bound"));
        };
        let domain = InputDomain::new("store_world_entry", BTreeMap::new()).map_err(|e| ReleaseDenial::new(e.code, e.message))?;
        let bound = ProvenBound::new(
            ResourceUnit::StackBytes, domain, BoundExpr::Const(max_stack),
            ExecutionModel::X86_64StoreWorld, AccountingRule::StaticPeakStackBytes, theorem_ref.as_str(),
        ).map_err(|e| ReleaseDenial::new(e.code, e.message))?;
        let commitment_blake3 = super::receipt::compute_proven_bound_commitment(&self.claim_id, &self.artifact_blake3, &bound);
        Ok(VerifiedProvenBound { claim_id: self.claim_id, artifact_blake3: self.artifact_blake3, bound, commitment_blake3 })
    }
}

/// Private-constructor witness proving a [`ProvenBound`] was derived strictly from live
/// consumer-owned [`ReleaseEvidence`] (ZERO `Deserialize`, ZERO `Default`, ZERO public constructor).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedProvenBound {
    claim_id: [u8; 32],
    artifact_blake3: [u8; 32],
    bound: ProvenBound,
    commitment_blake3: [u8; 32],
}

impl VerifiedProvenBound {
    pub fn claim_id(&self) -> &[u8; 32] { &self.claim_id }
    pub fn artifact_blake3(&self) -> &[u8; 32] { &self.artifact_blake3 }
    pub fn bound(&self) -> &ProvenBound { &self.bound }
    pub fn commitment_blake3(&self) -> &[u8; 32] { &self.commitment_blake3 }
}

/// Public input for end-to-end Option B sandboxed certification (`ReleaseChecker::certify_option_b`).
///
/// For new callers, prefer [`OptionBConsumerSsaCertifyRequest`] +
/// [`ReleaseChecker::certify_option_b_from_ssa`], which generates `expected_theorem_ast` and
/// `expected_defs` strictly inside `noble-pcc` (Soundness Audit C2).
#[derive(Clone, Debug)]
pub struct OptionBCertifyRequest<'a> {
    pub sandbox_policy: &'a OptionBSandboxPolicy,
    pub module_name: &'a str,
    pub untrusted_lean_source: &'a str,
    pub export_roots: &'a [&'a str],
    pub staged_base_olean_dir: Option<&'a Path>,
    pub binding: &'a OptionBTargetBinding,
    #[doc(hidden)]
    pub expected_theorem_ast: &'a OptionBExprAst,
    pub pinned_base: &'a OptionBPinnedBaseClosure,
    pub untrusted_manifest: &'a UntrustedSpecProfileManifest,
    pub pinned_lms_pubkey: &'a LmsPublicKey,
    pub admitted_sw_imports: &'a [SwImportId],
}

/// Public input for certifying an already-exported Option B NDJSON `ExportDag` buffer
/// (`ReleaseChecker::certify_option_b_export`).
///
/// For new callers, prefer [`OptionBExportConsumerSsaCertifyRequest`] +
/// [`ReleaseChecker::certify_option_b_export_from_ssa`], which generates `expected_theorem_ast`
/// and `expected_defs` strictly inside `noble-pcc` (Soundness Audit C2).
#[derive(Clone, Debug)]
pub struct OptionBExportCertifyRequest<'a> {
    pub raw_ndjson: &'a [u8],
    pub binding: &'a OptionBTargetBinding,
    #[doc(hidden)]
    pub expected_theorem_ast: &'a OptionBExprAst,
    pub pinned_base: &'a OptionBPinnedBaseClosure,
    pub untrusted_manifest: &'a UntrustedSpecProfileManifest,
    pub pinned_lms_pubkey: &'a LmsPublicKey,
    pub admitted_sw_imports: &'a [SwImportId],
}

/// Consumer-owned Option B sandboxed certification request (`ReleaseChecker::certify_option_b_from_ssa`):
/// takes parsed `.nssa` + artifact + manifest and generates `expected_theorem_ast` AND `expected_defs`
/// strictly INSIDE `noble-pcc` (ZERO caller-authored statement ASTs — closes Soundness Audit C2!).
#[derive(Clone, Debug)]
pub struct OptionBConsumerSsaCertifyRequest<'a> {
    pub sandbox_policy: &'a OptionBSandboxPolicy,
    pub module_name: &'a str,
    pub untrusted_lean_source: &'a str,
    pub export_roots: &'a [&'a str],
    pub staged_base_olean_dir: Option<&'a Path>,
    pub consumer_spec: ConsumerStoreWorldSpec<'a>,
    pub pinned_base: &'a OptionBPinnedBaseClosure,
    pub untrusted_manifest: &'a UntrustedSpecProfileManifest,
    pub pinned_lms_pubkey: &'a LmsPublicKey,
    pub admitted_sw_imports: &'a [SwImportId],
}

/// Consumer-owned Option B NDJSON export certification request
/// (`ReleaseChecker::certify_option_b_export_from_ssa`): generates `expected_theorem_ast` AND
/// `expected_defs` strictly INSIDE `noble-pcc` (ZERO caller-authored statement ASTs!).
#[derive(Clone, Debug)]
pub struct OptionBExportConsumerSsaCertifyRequest<'a> {
    pub raw_ndjson: &'a [u8],
    pub consumer_spec: ConsumerStoreWorldSpec<'a>,
    pub pinned_base: &'a OptionBPinnedBaseClosure,
    pub untrusted_manifest: &'a UntrustedSpecProfileManifest,
    pub pinned_lms_pubkey: &'a LmsPublicKey,
    pub admitted_sw_imports: &'a [SwImportId],
}

fn check_manifest_pre_binding(
    manifest: &VerifiedSpecProfileManifest,
    binding: &OptionBTargetBinding,
    pinned_base: &OptionBPinnedBaseClosure,
) -> Result<(), ReleaseDenial> {
    let OptionBTargetBinding {
        spec_id,
        contract_id,
        abi_id,
        candidate_ssa_blake3: _,
        artifact_blake3: _,
        theorem_name: _,
        expected_defs: _,
    } = *binding;
    if manifest.spec_id() != &spec_id
        || manifest.contract_id() != &contract_id
        || manifest.abi_id() != &abi_id
        || manifest.semantics_closure_blake3() != &pinned_base.closure_blake3()
    {
        return Err(ReleaseDenial::new(
            "E_RELEASE_OPTB_MANIFEST_MISMATCH",
            "VerifiedSpecProfileManifest 4-layer or semantics_closure_blake3 disagrees with OptionBTargetBinding/OptionBPinnedBaseClosure",
        ));
    }
    Ok(())
}

/// Top-level public façade for end-to-end sandboxed Option B certification -> `ReleaseReceipt`.
pub fn certify_option_b(
    toolchain: PinnedToolchain,
    timeout_ms: u64,
    req: OptionBCertifyRequest<'_>,
) -> Result<ReleaseReceipt, ReleaseDenial> {
    ReleaseChecker::new(toolchain, timeout_ms, None).certify_option_b(req)
}

/// Top-level public façade for Option B NDJSON export verification + live triple-kernel replay ->
/// `ReleaseReceipt`.
pub fn certify_option_b_export(
    toolchain: PinnedToolchain,
    timeout_ms: u64,
    req: OptionBExportCertifyRequest<'_>,
) -> Result<ReleaseReceipt, ReleaseDenial> {
    ReleaseChecker::new(toolchain, timeout_ms, None).certify_option_b_export(req)
}

/// Top-level consumer-owned Option B sandboxed certification façade (generates statement AST &
/// value bindings strictly inside `noble-pcc` from parsed `.nssa`).
pub fn certify_option_b_from_ssa(toolchain: PinnedToolchain, timeout_ms: u64, req: OptionBConsumerSsaCertifyRequest<'_>) -> Result<ReleaseReceipt, ReleaseDenial> {
    ReleaseChecker::new(toolchain, timeout_ms, None).certify_option_b_from_ssa(req)
}

/// Top-level consumer-owned Option B NDJSON export certification façade (generates statement AST &
/// value bindings strictly inside `noble-pcc` from parsed `.nssa`).
pub fn certify_option_b_export_from_ssa(toolchain: PinnedToolchain, timeout_ms: u64, req: OptionBExportConsumerSsaCertifyRequest<'_>) -> Result<ReleaseReceipt, ReleaseDenial> {
    ReleaseChecker::new(toolchain, timeout_ms, None).certify_option_b_export_from_ssa(req)
}

/// Top-level consumer-owned linked Option B sandboxed certification façade binding `&ValidatedLinkedGraph`.
pub fn certify_linked_option_b_from_ssa(toolchain: PinnedToolchain, timeout_ms: u64, req: OptionBConsumerSsaCertifyRequest<'_>, caller_def_name: &str, linked_graph: &ValidatedLinkedGraph) -> Result<ReleaseReceipt, ReleaseDenial> {
    ReleaseChecker::new(toolchain, timeout_ms, None).certify_linked_option_b_from_ssa(req, caller_def_name, linked_graph)
}

/// Top-level consumer-owned linked Option B NDJSON export certification façade binding `&ValidatedLinkedGraph`.
pub fn certify_linked_option_b_export_from_ssa(toolchain: PinnedToolchain, timeout_ms: u64, req: OptionBExportConsumerSsaCertifyRequest<'_>, caller_def_name: &str, linked_graph: &ValidatedLinkedGraph) -> Result<ReleaseReceipt, ReleaseDenial> {
    ReleaseChecker::new(toolchain, timeout_ms, None).certify_linked_option_b_export_from_ssa(req, caller_def_name, linked_graph)
}

/// Option-B-only release-verification authority (`ReleaseChecker`).
///
/// Holds a cryptographically pinned `PinnedToolchain` and certifies Option B exports end-to-end
/// with ZERO untrusted `.olean` compilation or disk cache import.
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

    fn ensure_no_olean_cache_configured(&self) -> Result<(), ReleaseDenial> {
        check_no_olean_cache_configured(self.rejected_warm_cache_dir.is_some()).map_err(|_| {
            ReleaseDenial::new(
                "E_RELEASE_OPTB_OLEAN_CACHE_FORBIDDEN",
                "Option-B-only ReleaseChecker forbids .olean warm_cache_dir",
            )
        })
    }

    /// Public fail-closed Option B end-to-end certification façade.
    pub fn certify_option_b(
        &self,
        req: OptionBCertifyRequest<'_>,
    ) -> Result<ReleaseReceipt, ReleaseDenial> {
        self.ensure_no_olean_cache_configured()?;
        let OptionBCertifyRequest {
            sandbox_policy,
            module_name,
            untrusted_lean_source,
            export_roots,
            staged_base_olean_dir,
            binding,
            expected_theorem_ast,
            pinned_base,
            untrusted_manifest,
            pinned_lms_pubkey,
            admitted_sw_imports,
        } = req;

        let manifest = verify_spec_profile_manifest(
            untrusted_manifest,
            pinned_lms_pubkey,
            admitted_sw_imports,
        )?;
        check_manifest_pre_binding(&manifest, binding, pinned_base)?;

        let exported = elaborate_and_export_in_sandbox(
            sandbox_policy,
            &self.toolchain,
            module_name,
            untrusted_lean_source,
            export_roots,
            staged_base_olean_dir,
        )?;
        self.certify_option_b_export_with_verified_manifest(
            exported.raw_ndjson(),
            Statement::External(binding, expected_theorem_ast),
            pinned_base,
            &manifest,
        )
    }

    /// Consumer-owned fail-closed Option B sandboxed certification (generates `expected_theorem_ast`
    /// and `expected_defs` strictly INSIDE `noble-pcc` from parsed `.nssa` — closes Soundness Audit C2).
    pub fn certify_option_b_from_ssa(&self, req: OptionBConsumerSsaCertifyRequest<'_>) -> Result<ReleaseReceipt, ReleaseDenial> {
        let built = build_consumer_store_world_obligation(&req.consumer_spec)?;
        self.certify_consumer_sandbox_with_built(req, &built)
    }

    /// Consumer-owned fail-closed linked Option B sandboxed certification binding `&ValidatedLinkedGraph`.
    pub fn certify_linked_option_b_from_ssa(&self, req: OptionBConsumerSsaCertifyRequest<'_>, caller_def_name: &str, linked_graph: &ValidatedLinkedGraph) -> Result<ReleaseReceipt, ReleaseDenial> {
        let built = build_consumer_linked_store_world_obligation(&req.consumer_spec, caller_def_name, linked_graph)?;
        self.certify_consumer_sandbox_with_built(req, &built)
    }

    fn certify_consumer_sandbox_with_built(&self, req: OptionBConsumerSsaCertifyRequest<'_>, built: &ConsumerBuiltObligation) -> Result<ReleaseReceipt, ReleaseDenial> {
        self.ensure_no_olean_cache_configured()?;
        let OptionBConsumerSsaCertifyRequest {
            sandbox_policy, module_name, untrusted_lean_source, export_roots, staged_base_olean_dir,
            consumer_spec: _, pinned_base, untrusted_manifest, pinned_lms_pubkey, admitted_sw_imports,
        } = req;
        let manifest = verify_spec_profile_manifest(untrusted_manifest, pinned_lms_pubkey, admitted_sw_imports)?;
        check_manifest_pre_binding(&manifest, built.binding(), pinned_base)?;
        let exported = elaborate_and_export_in_sandbox(sandbox_policy, &self.toolchain, module_name, untrusted_lean_source, export_roots, staged_base_olean_dir)?;
        self.certify_option_b_export_with_verified_manifest(exported.raw_ndjson(), Statement::Consumer(built), pinned_base, &manifest)
    }

    /// Public fail-closed Option B certification façade for an untrusted NDJSON `ExportDag` buffer.
    pub fn certify_option_b_export(&self, req: OptionBExportCertifyRequest<'_>) -> Result<ReleaseReceipt, ReleaseDenial> {
        self.ensure_no_olean_cache_configured()?;
        let OptionBExportCertifyRequest { raw_ndjson, binding, expected_theorem_ast, pinned_base, untrusted_manifest, pinned_lms_pubkey, admitted_sw_imports } = req;
        let manifest = verify_spec_profile_manifest(untrusted_manifest, pinned_lms_pubkey, admitted_sw_imports)?;
        check_manifest_pre_binding(&manifest, binding, pinned_base)?;
        self.certify_option_b_export_with_verified_manifest(raw_ndjson, Statement::External(binding, expected_theorem_ast), pinned_base, &manifest)
    }

    /// Consumer-owned fail-closed Option B certification for an untrusted NDJSON `ExportDag` buffer.
    pub fn certify_option_b_export_from_ssa(&self, req: OptionBExportConsumerSsaCertifyRequest<'_>) -> Result<ReleaseReceipt, ReleaseDenial> {
        let built = build_consumer_store_world_obligation(&req.consumer_spec)?;
        self.certify_consumer_export_with_built(req, &built)
    }

    /// Consumer-owned fail-closed linked Option B NDJSON export certification binding `&ValidatedLinkedGraph`.
    pub fn certify_linked_option_b_export_from_ssa(&self, req: OptionBExportConsumerSsaCertifyRequest<'_>, caller_def_name: &str, linked_graph: &ValidatedLinkedGraph) -> Result<ReleaseReceipt, ReleaseDenial> {
        let built = build_consumer_linked_store_world_obligation(&req.consumer_spec, caller_def_name, linked_graph)?;
        self.certify_consumer_export_with_built(req, &built)
    }

    fn certify_consumer_export_with_built(&self, req: OptionBExportConsumerSsaCertifyRequest<'_>, built: &ConsumerBuiltObligation) -> Result<ReleaseReceipt, ReleaseDenial> {
        self.ensure_no_olean_cache_configured()?;
        let OptionBExportConsumerSsaCertifyRequest { raw_ndjson, consumer_spec: _, pinned_base, untrusted_manifest, pinned_lms_pubkey, admitted_sw_imports } = req;
        let manifest = verify_spec_profile_manifest(untrusted_manifest, pinned_lms_pubkey, admitted_sw_imports)?;
        check_manifest_pre_binding(&manifest, built.binding(), pinned_base)?;
        self.certify_option_b_export_with_verified_manifest(raw_ndjson, Statement::Consumer(built), pinned_base, &manifest)
    }

    /// Public fail-closed Option B receipt minter for callers already holding the three
    /// private-constructor Option B witnesses (`VerifiedOptionBExport`, `OptionBReplayVerdict`,
    /// `VerifiedSpecProfileManifest`). Automatically commits the consumer-proved `ProvenBound`
    /// into `certified_bound_blake3` when `ConsumerGenerated` + non-`StatementChecked`.
    pub fn certify_verified_option_b(
        &self,
        verified_export: &VerifiedOptionBExport,
        replay_verdict: &OptionBReplayVerdict,
        manifest: &VerifiedSpecProfileManifest,
    ) -> Result<ReleaseReceipt, ReleaseDenial> {
        self.certify_verified_option_b_with_bound(verified_export, replay_verdict, manifest, None)
    }

    /// Public fail-closed Option B receipt minter with optional explicit [`ProvenBound`]
    /// commitment (falls back to consumer-proved StoreWorld stack bound when `None`).
    pub fn certify_verified_option_b_with_bound(
        &self,
        verified_export: &VerifiedOptionBExport,
        replay_verdict: &OptionBReplayVerdict,
        manifest: &VerifiedSpecProfileManifest,
        proven_bound: Option<&ProvenBound>,
    ) -> Result<ReleaseReceipt, ReleaseDenial> {
        self.ensure_no_olean_cache_configured()?;
        let bound = BoundObligation::for_option_b_export(verified_export, replay_verdict, manifest)?;
        let evidence = self.certify(bound)?;
        if let Some(explicit_bound) = proven_bound {
            return ReleaseReceipt::from_evidence_with_proven_bound(&evidence, explicit_bound);
        }
        if evidence.statement_authority() == Some(OptionBStatementAuthority::ConsumerGenerated)
            && evidence.verification_depth() != VerificationDepth::StatementChecked
            && evidence.certified_max_stack_bytes().is_some()
            && !evidence.verified_theorems().is_empty()
        {
            let verified_bound = evidence.derive_verified_stack_bound()?;
            return ReleaseReceipt::from_evidence_with_verified_bound(&evidence, &verified_bound);
        }
        Ok(ReleaseReceipt::from_evidence(&evidence))
    }

    /// Single-input Option B certification authority: `BoundObligation<'_> -> ReleaseEvidence`.
    pub fn certify(
        &self,
        input: BoundObligation<'_>,
    ) -> Result<ReleaseEvidence, ReleaseDenial> {
        self.ensure_no_olean_cache_configured()?;
        let BoundObligation {
            subject,
            mod_name,
            stmt_blake3,
            verified_export,
            replay_verdict,
            manifest,
        } = input;
        mint_option_b_release_evidence(
            &self.toolchain,
            subject,
            mod_name,
            stmt_blake3,
            verified_export,
            replay_verdict,
            manifest,
        )
    }

    fn certify_option_b_export_with_verified_manifest(
        &self,
        raw_ndjson: &[u8],
        statement: Statement<'_>,
        pinned_base: &OptionBPinnedBaseClosure,
        manifest: &VerifiedSpecProfileManifest,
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
            return Err(ReleaseDenial::new(
                "E_RELEASE_OPTB_MANIFEST_MISMATCH",
                "VerifiedSpecProfileManifest target_theorem_ast_blake3 or semantics_closure_blake3 disagrees with VerifiedOptionBExport",
            ));
        }
        let replay_verdict = replay_option_b_export_triple_kernel(
            &verified_export,
            &self.toolchain,
            self.timeout_ms,
        )?;
        self.certify_verified_option_b(&verified_export, &replay_verdict, manifest)
    }
}

fn validate_option_b_cutover_invariants_with_stack(
    verified_export: &VerifiedOptionBExport,
    replay_verdict: &OptionBReplayVerdict,
    manifest: &VerifiedSpecProfileManifest,
    toolchain_nanoda_stack_bytes: u64,
) -> Result<(), ReleaseDenial> {
    let binding = verified_export.binding();
    let all_axioms_permitted = verified_export.axioms().iter().all(|a| {
        is_permitted_axiom_bytes(a.as_bytes()) && RELEASE_PERMITTED_AXIOMS.contains(&a.as_str())
    });
    validate_option_b_cutover_admission(&OptionBCutoverAdmissionInput {
        export_blake3_matches: replay_verdict.export_blake3() == verified_export.export_blake3(),
        binding_matches: replay_verdict.binding() == binding,
        verification_depth_matches: replay_verdict.verification_depth() == verified_export.verification_depth(),
        statement_authority_matches: replay_verdict.statement_authority() == verified_export.statement_authority(),
        trust_model_matches: replay_verdict.trust_model() == RELEASE_TRUST_MODEL,
        replay_nanoda_stack_bytes: replay_verdict.nanoda_stack_size_bytes(),
        toolchain_nanoda_stack_bytes,
        paranoid_passed: replay_verdict.leanchecker_paranoid_passed(),
        nanoda_decls_checked: replay_verdict.nanoda_declarations_checked(),
        dag_decl_count: verified_export.dag_decl_count(),
        con_ron_decls_checked: replay_verdict.con_ron_declarations_checked(),
        dag_top_level_decl_count: verified_export.dag_top_level_decl_count(),
        axioms_match_export: replay_verdict.axioms() == verified_export.axioms(),
        all_axioms_permitted,
        manifest_spec_id_matches: manifest.spec_id() == &binding.spec_id,
        manifest_contract_id_matches: manifest.contract_id() == &binding.contract_id,
        manifest_abi_id_matches: manifest.abi_id() == &binding.abi_id,
        manifest_closure_matches: manifest.semantics_closure_blake3() == &verified_export.base_closure_blake3(),
        manifest_theorem_ast_matches: manifest.target_theorem_ast_blake3() == &verified_export.target_theorem_ast_blake3(),
    })
    .map(|_| ())
    .map_err(|e| match e {
        ReleaseCheckerCoreError::ReplayExportHashMismatch => ReleaseDenial::new("E_RELEASE_OPTB_REPLAY_MISMATCH", "OptionBReplayVerdict export_blake3 disagrees with VerifiedOptionBExport"),
        ReleaseCheckerCoreError::ReplayBindingMismatch => ReleaseDenial::new("E_RELEASE_OPTB_BINDING_MISMATCH", "OptionBReplayVerdict binding, verification_depth, or statement_authority disagrees with VerifiedOptionBExport"),
        ReleaseCheckerCoreError::TrustModelMismatch => ReleaseDenial::new("E_RELEASE_TRUST_MODEL", format!("OptionBReplayVerdict trust_model `{}` != `{RELEASE_TRUST_MODEL}`", replay_verdict.trust_model())),
        ReleaseCheckerCoreError::NanodaStackLimitInvalid => ReleaseDenial::new("E_RELEASE_STACK_LIMIT_INVALID", "nanoda stack size must equal 8 MiB"),
        ReleaseCheckerCoreError::ReplayIncomplete => ReleaseDenial::new("E_RELEASE_OPTB_REPLAY_INCOMPLETE", "OptionBReplayVerdict triple-kernel declaration coverage or paranoid check incomplete"),
        ReleaseCheckerCoreError::ForbiddenAxiom => ReleaseDenial::new("E_RELEASE_FORBIDDEN_AXIOM", "Option B export/verdict axioms disagree or include forbidden axioms"),
        _ => ReleaseDenial::new("E_RELEASE_OPTB_MANIFEST_MISMATCH", "VerifiedSpecProfileManifest 4-layer/closure/theorem-AST hashes disagree with VerifiedOptionBExport"),
    })
}

fn validate_option_b_cutover_invariants(
    verified_export: &VerifiedOptionBExport,
    replay_verdict: &OptionBReplayVerdict,
    manifest: &VerifiedSpecProfileManifest,
) -> Result<(), ReleaseDenial> {
    validate_option_b_cutover_invariants_with_stack(verified_export, replay_verdict, manifest, RELEASE_NANODA_STACK_BYTES)
}

/// Strictly private zero-`.olean` Option B `ReleaseEvidence` minter.
fn mint_option_b_release_evidence(
    toolchain: &PinnedToolchain,
    subject: Subject,
    lean_module: String,
    stmt_blake3: String,
    verified_export: &VerifiedOptionBExport,
    replay_verdict: &OptionBReplayVerdict,
    manifest: &VerifiedSpecProfileManifest,
) -> Result<ReleaseEvidence, ReleaseDenial> {
    validate_option_b_cutover_invariants_with_stack(verified_export, replay_verdict, manifest, toolchain.nanoda_stack_bytes())?;
    let closure_b3 = verified_export.base_closure_blake3();
    let artifact_blake3 = subject.artifact_blake3();
    let claim_id = subject.claim_id(&closure_b3);
    Ok(ReleaseEvidence {
        subject,
        artifact_blake3,
        claim_id,
        source_closure_blake3: closure_b3,
        base_closure_blake3: closure_b3,
        semantics_blake3: blake3::Hash::from_bytes(closure_b3).to_hex().to_string(),
        stmt_blake3,
        lean_module,
        lean_binary_sha256: toolchain.lean_binary_sha256().to_string(),
        libleanshared_sha256: toolchain.libleanshared_sha256().to_string(),
        leanexport_sha256: toolchain.leanexport_sha256().to_string(),
        nanoda_sha256: toolchain.nanoda_sha256().to_string(),
        nanoda_stack_size_bytes: replay_verdict.nanoda_stack_size_bytes(),
        nanoda_declarations_checked: replay_verdict.nanoda_declarations_checked(),
        con_ron_sha256: toolchain.con_ron_sha256().to_string(),
        con_ron_passed: true,
        con_ron_ms: 0,
        con_ron_declarations_checked: replay_verdict.con_ron_declarations_checked(),
        leanchecker_paranoid_sha256: toolchain.leanchecker_paranoid_sha256().to_string(),
        export_blake3: verified_export.export_blake3(),
        export_format_version: verified_export.format_version().to_string(),
        exported_bytes: verified_export.export_byte_len() as usize,
        axioms: verified_export.axioms().to_vec(),
        verified_theorems: vec![verified_export.binding().theorem_name.clone()],
        certified_max_stack_bytes: (verified_export.statement_authority() == OptionBStatementAuthority::ConsumerGenerated)
            .then(|| manifest.max_stack_bytes()),
        trust_model: RELEASE_TRUST_MODEL,
        verification_depth: verified_export.verification_depth(),
        statement_authority: Some(verified_export.statement_authority()),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::release::runner::{classify_con_ron_outcome, parse_con_ron_verified_count, SubprocessOutcome};
    use crate::release::{ReleasePolicy, UntrustedReceipt, LEGACY_DUAL_KERNEL_TRUST_MODEL, RELEASE_RECEIPT_SCHEMA};

    #[test]
    fn p2_2_option_b_evidence_has_no_fake_empty_olean_sentinel() {
        let src = include_str!("check.rs")
            .split("#[cfg(test)]")
            .next()
            .expect("prod section");
        assert!(
            !src.contains("VerifiedOleanBytes") && !src.contains("compiled_module_olean"),
            "Option-B-only ReleaseEvidence MUST contain zero .olean fields or sentinels"
        );
        let tc = PinnedToolchain::pinned_for_test();
        let checker = ReleaseChecker::new(tc, 30_000, Some(PathBuf::from("/nonexistent")));
        let err = checker
            .ensure_no_olean_cache_configured()
            .expect_err("Option-B-only ReleaseChecker MUST fail closed if warm_cache_dir is Some");
        assert_eq!(err.code, "E_RELEASE_OPTB_OLEAN_CACHE_FORBIDDEN");
    }

    #[test]
    fn con_ron_parser_exit_codes_and_v2_receipt_revalidation_negative_controls() {
        assert_eq!(
            parse_con_ron_verified_count("con-ron: accepted 1234 declarations (--verified)\n", "")
                .expect("valid con-ron verdict"),
            1234
        );
        for (bad_out, bad_err) in [
            ("con-ron: accepted 0 declarations (--verified)\n", ""),
            ("con-ron: accepted 012 declarations (--verified)\n", ""),
            ("con-ron: accepted 12 declarations (--trusted)\n", ""),
            ("con-ron: accepted 12 declarations (--verified)\nextra\n", ""),
            ("con-ron: accepted 12 declarations (--verified)\n", "warning\n"),
        ] {
            assert_eq!(
                parse_con_ron_verified_count(bad_out, bad_err).unwrap_err().code,
                "E_RELEASE_CON_RON_FAILED"
            );
        }
        for (exit_code, expected_err) in [
            (Some(1), "E_RELEASE_CON_RON_REJECTED"),
            (Some(2), "E_RELEASE_CON_RON_DECLINED"),
            (Some(3), "E_RELEASE_CON_RON_FAILED"),
            (None, "E_RELEASE_CON_RON_FAILED"),
        ] {
            let out = SubprocessOutcome {
                success: false,
                exit_code,
                stdout: String::new(),
                stderr: "err".to_string(),
            };
            assert_eq!(classify_con_ron_outcome(&out, "Mod").unwrap_err().code, expected_err);
        }

        let policy = ReleasePolicy::pinned_435_legacy_compat();
        let subject = Subject::OptionBVerifiedExport {
            spec_id: [0x11u8; 32],
            contract_id: [0x22u8; 32],
            abi_id: [0x33u8; 32],
            candidate_ssa_blake3: [0x44u8; 32],
            artifact_blake3: [0x55u8; 32],
            theorem_name: "optb_thm".to_string(),
            target_theorem_ast_blake3: [0x66u8; 32],
        };
        let closure = [0x77u8; 32];
        let claim_id = subject.claim_id(&closure);
        let hex32 = |b: &[u8; 32]| blake3::Hash::from_bytes(*b).to_hex().to_string();
        let make_untrusted = |trust_model: &str| {
            let axioms = vec!["propext".to_string()];
            let art_hex = hex32(&subject.artifact_blake3());
            let claim_hex = hex32(&claim_id);
            let closure_hex = hex32(&closure);
            let exp_hex = hex32(&[0x88u8; 32]);
            let digest = crate::release::receipt::compute_receipt_blake3(
                crate::release::receipt::ReceiptDigestInput {
                    schema: RELEASE_RECEIPT_SCHEMA,
                    subject_kind: subject.kind_tag(),
                    trust_model,
                    artifact_blake3: &art_hex,
                    claim_id: &claim_hex,
                    source_closure_blake3: &closure_hex,
                    base_closure_blake3: &closure_hex,
                    export_blake3: &exp_hex,
                    lean_binary_sha256: &policy.expected_lean_binary_sha256,
                    libleanshared_sha256: &policy.expected_libleanshared_sha256,
                    leanexport_sha256: &policy.expected_leanexport_sha256,
                    nanoda_sha256: &policy.expected_nanoda_sha256,
                    nanoda_stack_size_bytes: RELEASE_NANODA_STACK_BYTES,
                    con_ron_sha256: &policy.expected_con_ron_sha256,
                    con_ron_declarations_checked: 42,
                    leanchecker_paranoid_sha256: &policy.expected_leanchecker_paranoid_sha256,
                    axioms: &axioms,
                },
            );
            UntrustedReceipt {
                schema: RELEASE_RECEIPT_SCHEMA.to_string(),
                subject_kind: subject.kind_tag().to_string(),
                trust_model: trust_model.to_string(),
                verification_depth: None,
                statement_authority: None,
                certified_bound_blake3: None,
                artifact_blake3: art_hex,
                claim_id: claim_hex,
                source_closure_blake3: closure_hex.clone(),
                base_closure_blake3: closure_hex,
                export_blake3: exp_hex,
                lean_binary_sha256: policy.expected_lean_binary_sha256.clone(),
                libleanshared_sha256: policy.expected_libleanshared_sha256.clone(),
                leanexport_sha256: policy.expected_leanexport_sha256.clone(),
                nanoda_sha256: policy.expected_nanoda_sha256.clone(),
                nanoda_stack_size_bytes: RELEASE_NANODA_STACK_BYTES,
                con_ron_sha256: policy.expected_con_ron_sha256.clone(),
                con_ron_declarations_checked: 42,
                leanchecker_paranoid_sha256: policy.expected_leanchecker_paranoid_sha256.clone(),
                axioms,
                receipt_blake3: digest,
            }
        };
        let valid = make_untrusted(RELEASE_TRUST_MODEL);
        let validated = valid
            .revalidate_against(&policy, subject.artifact_blake3(), claim_id)
            .expect("valid v2 receipt passes offline revalidation");
        assert!(!validated.is_live_replayed());
        let legacy = make_untrusted(LEGACY_DUAL_KERNEL_TRUST_MODEL);
        assert_eq!(
            legacy
                .revalidate_against(&policy, subject.artifact_blake3(), claim_id)
                .unwrap_err()
                .code,
            "E_RELEASE_RECEIPT_TRUST_MODEL"
        );
    }

    #[test]
    fn c2_consumer_owned_certify_from_ssa_rejects_weakened_statement_and_h1_receipt_depth() {
        use crate::pqc_lms::{
            canonical_spec_manifest_signing_message, encode_hex, LmsKeypair,
            LMS_DOSSIER_APPROVAL_SIGNATURE_KIND,
        };
        use crate::release::option_b_sandbox::E_OPTB_TARGET_THEOREM_AST_MISMATCH;
        use crate::release::option_b_stmt_builder::{
            ArtifactByteListLayout, OptionBProgBindingMode,
        };
        use crate::release::receipt::{compute_receipt_blake3_with_depth, VerificationDepth};
        use crate::release::spec_manifest::{
            compute_spec_profile_manifest_blake3, HardeningPolicy, SpecProfileIdentityInput,
            SPEC_PROFILE_MANIFEST_SCHEMA,
        };
        use noble_ssa_ast::{parse_store_world_ssa_with_resolver, BuiltinCalleeResolver};

        // 1. C2: `certify_option_b_export_from_ssa` generates `expected_theorem_ast` strictly inside
        //    `noble-pcc` and MUST reject a weakened target theorem (`True`) with
        //    `E_OPTB_TARGET_THEOREM_AST_MISMATCH`!
        let ssa_src = "@pre writable_const 0 64\nfn demo_c2(buf.u8 %dst, %a: i64, %b: i64, %c: i64) -> i64 {\n  %k = const 7\n  %r = i64.add %a, %k\n  ret %r\n}\n";
        let parsed = parse_store_world_ssa_with_resolver(
            ssa_src,
            &BuiltinCalleeResolver::with_builtin_proved_kernels(),
        )
        .expect("parse demo_c2");
        let spec_id = *blake3::hash(b"c2-test-spec").as_bytes();
        let contract_id = *blake3::hash(b"c2-test-contract").as_bytes();
        let abi_id = *blake3::hash(b"c2-test-abi").as_bytes();
        let artifact_blake3 = *blake3::hash(&[0x48, 0x31, 0xC0, 0xC3]).as_bytes();
        let pinned_base = OptionBPinnedBaseClosure::compiled_in_minimal();
        let id_in = SpecProfileIdentityInput {
            spec_id,
            contract_id,
            abi_id,
            semantics_closure_blake3: pinned_base.closure_blake3(),
            target_theorem_ast_blake3: [0x99u8; 32],
            allowed_sw_imports: Vec::new(),
            max_stack_bytes: 128,
            max_unverified_rx_bytes: 0,
            hardening_policy: HardeningPolicy::strict_all(),
        };
        let mb3 = compute_spec_profile_manifest_blake3(&id_in);
        let msg = canonical_spec_manifest_signing_message(&mb3, &spec_id, &contract_id, &abi_id);
        let mut kp = LmsKeypair::from_seed_deterministic([0x61u8; 16], [0x72u8; 32]);
        let pubkey = kp.public_key();
        let sig = kp
            .sign_lms_message_for_key(0, [0x10u8; 32], &msg)
            .expect("sign manifest");
        let manifest = UntrustedSpecProfileManifest {
            schema: SPEC_PROFILE_MANIFEST_SCHEMA.to_string(),
            spec_id: encode_hex(&spec_id),
            contract_id: encode_hex(&contract_id),
            abi_id: encode_hex(&abi_id),
            semantics_closure_blake3: encode_hex(&pinned_base.closure_blake3()),
            target_theorem_ast_blake3: encode_hex(&[0x99u8; 32]),
            allowed_sw_imports: Vec::new(),
            max_stack_bytes: 128,
            max_unverified_rx_bytes: 0,
            hardening_policy: HardeningPolicy::strict_all(),
            manifest_blake3: encode_hex(&mb3),
            signature_kind: LMS_DOSSIER_APPROVAL_SIGNATURE_KIND.to_string(),
            lms_signature_hex: sig.to_hex(),
            display_metadata: None,
        };
        let weakened_ndjson = concat!(
            "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"demo_sw_pcc_sound\"}}\n",
            "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"True\"}}\n",
            "{\"in\":3,\"str\":{\"pre\":2,\"str\":\"intro\"}}\n",
            "{\"ie\":1,\"const\":{\"name\":2,\"us\":[]}}\n",
            "{\"ie\":2,\"const\":{\"name\":3,\"us\":[]}}\n",
            "{\"thm\":{\"name\":1,\"levelParams\":[],\"type\":1,\"value\":2}}\n",
        );
        let checker = ReleaseChecker::new(PinnedToolchain::pinned_for_test(), 30_000, None);
        let err_weak = checker
            .certify_option_b_export_from_ssa(OptionBExportConsumerSsaCertifyRequest {
                raw_ndjson: weakened_ndjson.as_bytes(),
                consumer_spec: ConsumerStoreWorldSpec {
                    parsed_ssa: &parsed,
                    spec_id,
                    contract_id,
                    abi_id,
                    artifact_blake3,
                    artifact_len: 4,
                    artifact_layout: ArtifactByteListLayout::FlatListUInt8,
                    theorem_name: "demo_sw_pcc_sound",
                    artifact_def_name: "demoBytes",
                    prog_def_name: "demoProg",
                    entry_pre_def_name: "demoEntryPre",
                    max_stack_bytes: 128,
                    prog_binding_mode: OptionBProgBindingMode::DirectExactDef,
                    nonvacuous_theorem_name: "demo_entry_nonvacuous",
                    behavioral_spec: None,
                },
                pinned_base: &pinned_base,
                untrusted_manifest: &manifest,
                pinned_lms_pubkey: &pubkey,
                admitted_sw_imports: &[],
            })
            .expect_err("caller-weakened theorem statement MUST fail closed");
        assert_eq!(err_weak.code, E_OPTB_TARGET_THEOREM_AST_MISMATCH, "err={err_weak}");

        // 2. H1: `UntrustedReceipt` binds `verification_depth` into `receipt_blake3` and fails
        //    closed on tampered depth (`E_RELEASE_RECEIPT_TAMPERED`) or unknown values
        //    (`E_RELEASE_RECEIPT_VERIFICATION_DEPTH`).
        let policy = ReleasePolicy::pinned_435_legacy_compat();
        let art = [0x55u8; 32];
        let claim = [0x66u8; 32];
        let closure = [0x77u8; 32];
        let exp = [0x88u8; 32];
        let hex32 = |b: &[u8; 32]| blake3::Hash::from_bytes(*b).to_hex().to_string();
        let art_hex = hex32(&art);
        let claim_hex = hex32(&claim);
        let closure_hex = hex32(&closure);
        let exp_hex = hex32(&exp);
        let axioms = vec!["propext".to_string()];
        let make_depth_receipt = |depth: VerificationDepth| {
            let digest = compute_receipt_blake3_with_depth(
                crate::release::receipt::ReceiptDigestInput {
                    schema: RELEASE_RECEIPT_SCHEMA,
                    subject_kind: "option_b_verified_export",
                    trust_model: RELEASE_TRUST_MODEL,
                    artifact_blake3: &art_hex,
                    claim_id: &claim_hex,
                    source_closure_blake3: &closure_hex,
                    base_closure_blake3: &closure_hex,
                    export_blake3: &exp_hex,
                    lean_binary_sha256: &policy.expected_lean_binary_sha256,
                    libleanshared_sha256: &policy.expected_libleanshared_sha256,
                    leanexport_sha256: &policy.expected_leanexport_sha256,
                    nanoda_sha256: &policy.expected_nanoda_sha256,
                    nanoda_stack_size_bytes: RELEASE_NANODA_STACK_BYTES,
                    con_ron_sha256: &policy.expected_con_ron_sha256,
                    con_ron_declarations_checked: 42,
                    leanchecker_paranoid_sha256: &policy.expected_leanchecker_paranoid_sha256,
                    axioms: &axioms,
                },
                Some(depth),
            );
            UntrustedReceipt {
                schema: RELEASE_RECEIPT_SCHEMA.to_string(),
                subject_kind: "option_b_verified_export".to_string(),
                trust_model: RELEASE_TRUST_MODEL.to_string(),
                verification_depth: Some(depth.as_str().to_string()),
                statement_authority: None,
                certified_bound_blake3: None,
                artifact_blake3: art_hex.clone(),
                claim_id: claim_hex.clone(),
                source_closure_blake3: closure_hex.clone(),
                base_closure_blake3: closure_hex.clone(),
                export_blake3: exp_hex.clone(),
                lean_binary_sha256: policy.expected_lean_binary_sha256.clone(),
                libleanshared_sha256: policy.expected_libleanshared_sha256.clone(),
                leanexport_sha256: policy.expected_leanexport_sha256.clone(),
                nanoda_sha256: policy.expected_nanoda_sha256.clone(),
                nanoda_stack_size_bytes: RELEASE_NANODA_STACK_BYTES,
                con_ron_sha256: policy.expected_con_ron_sha256.clone(),
                con_ron_declarations_checked: 42,
                leanchecker_paranoid_sha256: policy.expected_leanchecker_paranoid_sha256.clone(),
                axioms: axioms.clone(),
                receipt_blake3: digest,
            }
        };

        let r_comp = make_depth_receipt(VerificationDepth::CompilationVerified);
        assert_eq!(
            r_comp
                .revalidate_against(&policy, art, claim)
                .expect("compilation_verified valid")
                .verification_depth(),
            VerificationDepth::CompilationVerified
        );
        let r_spec = make_depth_receipt(VerificationDepth::SpecVerified);
        assert_eq!(
            r_spec
                .revalidate_against(&policy, art, claim)
                .expect("spec_verified valid")
                .verification_depth(),
            VerificationDepth::SpecVerified
        );
        // Tampering compilation_verified -> spec_verified MUST fail closed!
        let mut tampered_depth = r_comp.clone();
        tampered_depth.verification_depth = Some("spec_verified".to_string());
        assert_eq!(
            tampered_depth.revalidate_against(&policy, art, claim).unwrap_err().code,
            "E_RELEASE_RECEIPT_TAMPERED"
        );
        // Invalid depth label MUST fail closed!
        let mut bogus_depth = r_comp;
        bogus_depth.verification_depth = Some("fully_verified_trust_me".to_string());
        assert_eq!(
            bogus_depth.revalidate_against(&policy, art, claim).unwrap_err().code,
            "E_RELEASE_RECEIPT_VERIFICATION_DEPTH"
        );
    }
}

#[cfg(test)]
impl ReleaseEvidence {
    pub(crate) fn for_bound_test(
        verified_theorems: Vec<String>,
        certified_max_stack_bytes: Option<u64>,
        verification_depth: VerificationDepth,
        statement_authority: Option<OptionBStatementAuthority>,
    ) -> Self {
        let tc = PinnedToolchain::pinned_for_test();
        let art = *blake3::hash(b"bound-test-art").as_bytes();
        let closure = *blake3::hash(b"bound-test-closure").as_bytes();
        let subject = Subject::OptionBVerifiedExport {
            spec_id: *blake3::hash(b"bound-test-spec").as_bytes(),
            contract_id: *blake3::hash(b"bound-test-contract").as_bytes(),
            abi_id: *blake3::hash(b"bound-test-abi").as_bytes(),
            candidate_ssa_blake3: *blake3::hash(b"bound-test-ssa").as_bytes(),
            artifact_blake3: art,
            theorem_name: verified_theorems.first().cloned().unwrap_or_default(),
            target_theorem_ast_blake3: *blake3::hash(b"bound-test-ast").as_bytes(),
        };
        let claim_id = subject.claim_id(&closure);
        Self {
            subject,
            artifact_blake3: art,
            claim_id,
            source_closure_blake3: closure,
            base_closure_blake3: closure,
            semantics_blake3: blake3::Hash::from_bytes(closure).to_hex().to_string(),
            stmt_blake3: blake3::hash(b"bound-test-stmt").to_hex().to_string(),
            lean_module: "BoundTestMod".to_string(),
            lean_binary_sha256: tc.lean_binary_sha256().to_string(),
            libleanshared_sha256: tc.libleanshared_sha256().to_string(),
            leanexport_sha256: tc.leanexport_sha256().to_string(),
            nanoda_sha256: tc.nanoda_sha256().to_string(),
            nanoda_stack_size_bytes: RELEASE_NANODA_STACK_BYTES,
            nanoda_declarations_checked: 100,
            con_ron_sha256: tc.con_ron_sha256().to_string(),
            con_ron_passed: true,
            con_ron_ms: 0,
            con_ron_declarations_checked: 100,
            leanchecker_paranoid_sha256: tc.leanchecker_paranoid_sha256().to_string(),
            export_blake3: *blake3::hash(b"bound-test-export").as_bytes(),
            export_format_version: "1".to_string(),
            exported_bytes: 1024,
            axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
            verified_theorems,
            certified_max_stack_bytes,
            trust_model: RELEASE_TRUST_MODEL,
            verification_depth,
            statement_authority,
        }
    }
}
