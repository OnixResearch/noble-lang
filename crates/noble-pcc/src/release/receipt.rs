#![forbid(unsafe_code)]
//! Release Receipt Authority: `Serialize`-only `ReleaseReceipt::from_evidence` and
//! fail-closed `UntrustedReceipt::revalidate_against -> Result<FormatValidatedUnreplayed, ReleaseDenial>`.

use std::collections::BTreeSet;

use noble_pcc_elf_core::admission_core::{
    validate_receipt_bound_authority_coupling, CoreStatementAuthority, CoreVerificationDepth,
    ReceiptBoundCoreError,
};
use noble_pcc_elf_core::receipt_admit_core::{
    classify_receipt_evidence, receipt_state_is_admitted, validate_proven_bound_non_forgery,
    CoreReceiptEvidenceKind, ProvenBoundNonForgeryError, ProvenBoundNonForgeryInput,
};
use noble_verify_core::evidence::ExecutionModel;
use noble_verify_core::release_receipt_wire as core_receipt_wire;
use noble_verify_core::resource_bound::{AccountingRule, BoundExpr, ProvenBound, ResourceUnit};
use serde::{Deserialize, Serialize};

use crate::pcc_elf::{
    PINNED_CON_RON_435_SHA256, PINNED_LEANCHECKER_PARANOID_435_SHA256, PINNED_LEANEXPORT_435_SHA256,
    PINNED_LEAN_435_BINARY_SHA256, PINNED_LIBLEANSHARED_435_SHA256, PINNED_NANODA_435_SHA256,
};
use crate::pqc_lms::{
    canonical_receipt_signing_message, verify_lms_signature, LmsPublicKey, LmsSignature,
    VerifiedLmsSignature, LMS_DOSSIER_APPROVAL_SIGNATURE_KIND,
};

use super::check::{decode_hex_32, ReleaseEvidence, VerifiedProvenBound};
use super::custody::{
    ReleaseDenial, RELEASE_NANODA_STACK_BYTES, RELEASE_PERMITTED_AXIOMS, RELEASE_TRUST_MODEL,
};

pub use noble_verify_core::release_receipt_wire::{
    compute_certified_bound_blake3, compute_proven_bound_commitment, ReceiptDigestInput,
    CERTIFIED_BOUND_COMMITMENT_DOMAIN, RELEASE_RECEIPT_DIGEST_DOMAIN, RELEASE_RECEIPT_SCHEMA,
};

/// Honest verification depth (`Serialize` ONLY — ZERO `Deserialize`, ZERO `Default`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum VerificationDepth { StatementChecked, CompilationVerified, SpecVerified }

impl VerificationDepth {
    pub const fn as_str(self) -> &'static str {
        match self { Self::StatementChecked => "statement_checked", Self::CompilationVerified => "compilation_verified", Self::SpecVerified => "spec_verified" }
    }
    pub fn parse_strict(raw: &str) -> Result<Self, ReleaseDenial> {
        match raw {
            "statement_checked" => Ok(Self::StatementChecked),
            "compilation_verified" => Ok(Self::CompilationVerified),
            "spec_verified" => Ok(Self::SpecVerified),
            other => Err(ReleaseDenial::new("E_RELEASE_RECEIPT_VERIFICATION_DEPTH", format!("invalid verification_depth `{other}`"))),
        }
    }
    const fn to_core(opt: Option<Self>) -> CoreVerificationDepth {
        match opt {
            None => CoreVerificationDepth::None, Some(Self::StatementChecked) => CoreVerificationDepth::StatementChecked,
            Some(Self::CompilationVerified) => CoreVerificationDepth::CompilationVerified, Some(Self::SpecVerified) => CoreVerificationDepth::SpecVerified,
        }
    }
}

/// Receipt-bound statement authority (`Serialize` ONLY — ZERO `Deserialize`, ZERO `Default`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum OptionBStatementAuthority {
    ConsumerGenerated,
    #[doc(hidden)]
    LegacyCallerSupplied,
}

impl OptionBStatementAuthority {
    pub const fn as_str(self) -> &'static str {
        match self { Self::ConsumerGenerated => "consumer_generated", Self::LegacyCallerSupplied => "legacy_caller_supplied" }
    }
    pub fn parse_strict(raw: &str) -> Result<Self, ReleaseDenial> {
        match raw {
            "consumer_generated" => Ok(Self::ConsumerGenerated),
            "legacy_caller_supplied" => Ok(Self::LegacyCallerSupplied),
            other => Err(ReleaseDenial::new("E_RELEASE_RECEIPT_STATEMENT_AUTHORITY", format!("invalid statement_authority `{other}`"))),
        }
    }
    const fn to_core(opt: Option<Self>) -> CoreStatementAuthority {
        match opt {
            None => CoreStatementAuthority::None, Some(Self::LegacyCallerSupplied) => CoreStatementAuthority::LegacyCallerSupplied,
            Some(Self::ConsumerGenerated) => CoreStatementAuthority::ConsumerGenerated,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StatementAuthorityPolicy { AllowLegacyAndConsumer, RequireConsumerGenerated }

pub(crate) const VALID_SUBJECT_KINDS: [&str; 10] = [
    "leaf", "linked", "store_world", "store_world_regalloc", "store_world_regalloc_linked",
    "composed_nvme_auth_e2e", "composed_nvme_auth_parametric", "transition_spec",
    "option_b_verified_export", "store_world_superopt",
];
const MAX_RECEIPT_AXIOMS: usize = 64;

pub(super) fn hex32(bytes: &[u8; 32]) -> String { blake3::Hash::from_bytes(*bytes).to_hex().to_string() }

fn decode_lower_hex_32(hex: &str, field: &str) -> Result<[u8; 32], ReleaseDenial> {
    let parsed = decode_hex_32(hex, field)?;
    if hex != hex32(&parsed) {
        return Err(ReleaseDenial::new("E_RELEASE_INVALID_HEX_DIGEST", format!("{field} must be 64 lowercase hex chars")));
    }
    Ok(parsed)
}

pub fn compute_receipt_blake3(input: ReceiptDigestInput<'_>) -> String { compute_receipt_blake3_with_bound(input, None, None, None) }
pub fn compute_receipt_blake3_with_depth(input: ReceiptDigestInput<'_>, depth: Option<VerificationDepth>) -> String { compute_receipt_blake3_with_bound(input, depth, None, None) }
pub fn compute_receipt_blake3_with_metadata(input: ReceiptDigestInput<'_>, depth: Option<VerificationDepth>, auth: Option<OptionBStatementAuthority>) -> String {
    compute_receipt_blake3_with_bound(input, depth, auth, None)
}
pub fn compute_receipt_blake3_with_bound(
    input: ReceiptDigestInput<'_>, depth: Option<VerificationDepth>, auth: Option<OptionBStatementAuthority>, certified_bound_blake3: Option<&str>,
) -> String {
    core_receipt_wire::compute_receipt_blake3_with_bound(
        input, depth.map(VerificationDepth::as_str), auth.map(OptionBStatementAuthority::as_str), certified_bound_blake3,
    )
}

/// Authenticated PCC v2 triple-kernel release receipt (`Serialize` ONLY, private fields).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ReleaseReceipt {
    schema: String, subject_kind: String, trust_model: String, verification_depth: VerificationDepth,
    #[serde(skip_serializing_if = "Option::is_none")]
    statement_authority: Option<OptionBStatementAuthority>,
    #[serde(skip_serializing_if = "Option::is_none")]
    certified_bound_blake3: Option<String>,
    artifact_blake3: String, claim_id: String, source_closure_blake3: String, base_closure_blake3: String,
    export_blake3: String, lean_binary_sha256: String, libleanshared_sha256: String, leanexport_sha256: String,
    nanoda_sha256: String, nanoda_stack_size_bytes: u64, con_ron_sha256: String,
    con_ron_declarations_checked: usize, leanchecker_paranoid_sha256: String, axioms: Vec<String>, receipt_blake3: String,
}

fn map_receipt_bound_err(err: ReceiptBoundCoreError, ctx: &str) -> ReleaseDenial {
    let code = match err {
        ReceiptBoundCoreError::BoundTheoremMismatch => "E_RELEASE_RECEIPT_BOUND_THEOREM_MISMATCH",
        ReceiptBoundCoreError::BoundUnproved => "E_RELEASE_RECEIPT_BOUND_UNPROVED",
        ReceiptBoundCoreError::ZeroBoundDigest => "E_RELEASE_RECEIPT_ZERO_BOUND_DIGEST",
        ReceiptBoundCoreError::LegacyStatementForbidden => "E_RELEASE_RECEIPT_LEGACY_STATEMENT_FORBIDDEN",
        ReceiptBoundCoreError::InvalidVerificationDepth => "E_RELEASE_RECEIPT_VERIFICATION_DEPTH",
    };
    ReleaseDenial::new(code, format!("{ctx}: {err:?}"))
}

fn map_proven_bound_nf_err(err: ProvenBoundNonForgeryError, ctx: &str) -> ReleaseDenial {
    let code = match err {
        ProvenBoundNonForgeryError::MissingLiveReplay => "E_RELEASE_RECEIPT_UNREPLAYED",
        ProvenBoundNonForgeryError::EvidenceMismatch => "E_RELEASE_RECEIPT_BOUND_EVIDENCE_MISMATCH",
        ProvenBoundNonForgeryError::ZeroDigest => "E_RELEASE_RECEIPT_ZERO_BOUND_DIGEST",
        ProvenBoundNonForgeryError::LegacyForbidden => "E_RELEASE_RECEIPT_LEGACY_STATEMENT_FORBIDDEN",
        ProvenBoundNonForgeryError::InvalidDepth => "E_RELEASE_RECEIPT_VERIFICATION_DEPTH",
        ProvenBoundNonForgeryError::TheoremMismatch => "E_RELEASE_RECEIPT_BOUND_THEOREM_MISMATCH",
        ProvenBoundNonForgeryError::Unproved => "E_RELEASE_RECEIPT_BOUND_UNPROVED",
    };
    ReleaseDenial::new(code, format!("{ctx}: {err:?}"))
}

impl ReleaseReceipt {
    pub fn from_evidence(evidence: &ReleaseEvidence) -> Self { Self::build_from_evidence(evidence, None) }

    fn verify_bound_non_forgery(
        evidence: &ReleaseEvidence, bound: &ProvenBound, bound_claim_id: [u8; 32],
        bound_artifact_blake3: [u8; 32], commitment_blake3: [u8; 32], ctx: &str,
    ) -> Result<Self, ReleaseDenial> {
        let (is_const_bound, declared_bound_bytes) = match bound.expr() {
            BoundExpr::Const(v) => (true, *v),
            BoundExpr::Var(_) | BoundExpr::Linear { coeff: _, var: _, offset: _ }
            | BoundExpr::Affine2 { coeff_a: _, var_a: _, coeff_b: _, var_b: _, offset: _ }
            | BoundExpr::Add(_, _) | BoundExpr::Sum(_) | BoundExpr::Mul(_, _) | BoundExpr::Max(_, _) => (false, 0u64),
        };
        let (has_proved_max_stack, proved_max_stack_bytes) = evidence.certified_max_stack_bytes().map_or((false, 0u64), |v| (true, v));
        validate_proven_bound_non_forgery(&ProvenBoundNonForgeryInput {
            live_triple_kernel_replayed: true,
            consumer_owned_statement: evidence.statement_authority() == Some(OptionBStatementAuthority::ConsumerGenerated),
            is_compilation_or_spec_depth: matches!(evidence.verification_depth(), VerificationDepth::CompilationVerified | VerificationDepth::SpecVerified),
            bound_claim_id, evidence_claim_id: *evidence.claim_id(),
            bound_artifact_blake3, evidence_artifact_blake3: *evidence.artifact_blake3(), commitment_blake3,
            theorem_verified: evidence.verified_theorems().iter().any(|t| t == bound.theorem_ref()),
            has_proved_max_stack, proved_max_stack_bytes,
            is_stack_bytes_unit: bound.unit() == ResourceUnit::StackBytes,
            is_static_peak_stack_rule: bound.accounting_rule() == AccountingRule::StaticPeakStackBytes,
            is_store_world_model: *bound.execution_model() == ExecutionModel::X86_64StoreWorld,
            input_domain_empty: bound.input_domain().params.is_empty(), is_const_bound, declared_bound_bytes,
        }).map_err(|e| map_proven_bound_nf_err(e, ctx))?;
        Ok(Self::build_from_evidence(evidence, Some(hex32(&commitment_blake3))))
    }

    pub fn from_evidence_with_verified_bound(evidence: &ReleaseEvidence, vb: &VerifiedProvenBound) -> Result<Self, ReleaseDenial> {
        Self::verify_bound_non_forgery(evidence, vb.bound(), *vb.claim_id(), *vb.artifact_blake3(), *vb.commitment_blake3(), "VerifiedProvenBound rejected")
    }

    pub fn from_evidence_with_proven_bound(evidence: &ReleaseEvidence, bound: &ProvenBound) -> Result<Self, ReleaseDenial> {
        let commitment = compute_proven_bound_commitment(evidence.claim_id(), evidence.artifact_blake3(), bound);
        Self::verify_bound_non_forgery(evidence, bound, *evidence.claim_id(), *evidence.artifact_blake3(), commitment, "ProvenBound rejected")
    }

    fn build_from_evidence(ev: &ReleaseEvidence, certified_bound_blake3: Option<String>) -> Self {
        let (schema, subject_kind, trust_model) = (RELEASE_RECEIPT_SCHEMA.to_string(), ev.subject().kind_tag().to_string(), ev.trust_model().to_string());
        let (verification_depth, statement_authority) = (ev.verification_depth(), ev.statement_authority());
        let (artifact_blake3, claim_id, source_closure_blake3, base_closure_blake3, export_blake3) = (
            hex32(ev.artifact_blake3()), hex32(ev.claim_id()), hex32(ev.source_closure_blake3()), hex32(ev.base_closure_blake3()), hex32(ev.export_blake3()),
        );
        let (lean_binary_sha256, libleanshared_sha256, leanexport_sha256, nanoda_sha256, con_ron_sha256, leanchecker_paranoid_sha256) = (
            ev.lean_binary_sha256().to_string(), ev.libleanshared_sha256().to_string(), ev.leanexport_sha256().to_string(),
            ev.nanoda_sha256().to_string(), ev.con_ron_sha256().to_string(), ev.leanchecker_paranoid_sha256().to_string(),
        );
        let (nanoda_stack_size_bytes, con_ron_declarations_checked, axioms) = (ev.nanoda_stack_size_bytes(), ev.con_ron_declarations_checked(), ev.axioms().to_vec());
        let receipt_blake3 = compute_receipt_blake3_with_bound(
            ReceiptDigestInput {
                schema: &schema, subject_kind: &subject_kind, trust_model: &trust_model, artifact_blake3: &artifact_blake3,
                claim_id: &claim_id, source_closure_blake3: &source_closure_blake3, base_closure_blake3: &base_closure_blake3,
                export_blake3: &export_blake3, lean_binary_sha256: &lean_binary_sha256, libleanshared_sha256: &libleanshared_sha256,
                leanexport_sha256: &leanexport_sha256, nanoda_sha256: &nanoda_sha256, nanoda_stack_size_bytes,
                con_ron_sha256: &con_ron_sha256, con_ron_declarations_checked, leanchecker_paranoid_sha256: &leanchecker_paranoid_sha256, axioms: &axioms,
            },
            Some(verification_depth), statement_authority, certified_bound_blake3.as_deref(),
        );
        Self {
            schema, subject_kind, trust_model, verification_depth, statement_authority, certified_bound_blake3,
            artifact_blake3, claim_id, source_closure_blake3, base_closure_blake3, export_blake3,
            lean_binary_sha256, libleanshared_sha256, leanexport_sha256, nanoda_sha256, nanoda_stack_size_bytes,
            con_ron_sha256, con_ron_declarations_checked, leanchecker_paranoid_sha256, axioms, receipt_blake3,
        }
    }

    pub const fn statement_authority(&self) -> Option<OptionBStatementAuthority> { self.statement_authority }
    pub fn certified_bound_blake3(&self) -> Option<&str> { self.certified_bound_blake3.as_deref() }
    pub fn schema(&self) -> &str { &self.schema }
    pub fn subject_kind(&self) -> &str { &self.subject_kind }
    pub fn trust_model(&self) -> &str { &self.trust_model }
    pub const fn verification_depth(&self) -> VerificationDepth { self.verification_depth }
    pub fn artifact_blake3(&self) -> &str { &self.artifact_blake3 }
    pub fn claim_id(&self) -> &str { &self.claim_id }
    pub fn source_closure_blake3(&self) -> &str { &self.source_closure_blake3 }
    pub fn base_closure_blake3(&self) -> &str { &self.base_closure_blake3 }
    pub fn export_blake3(&self) -> &str { &self.export_blake3 }
    pub fn lean_binary_sha256(&self) -> &str { &self.lean_binary_sha256 }
    pub fn nanoda_sha256(&self) -> &str { &self.nanoda_sha256 }
    pub fn nanoda_stack_size_bytes(&self) -> u64 { self.nanoda_stack_size_bytes }
    pub fn leanchecker_paranoid_sha256(&self) -> &str { &self.leanchecker_paranoid_sha256 }
    pub fn con_ron_sha256(&self) -> &str { &self.con_ron_sha256 }
    pub fn con_ron_declarations_checked(&self) -> usize { self.con_ron_declarations_checked }
    pub fn receipt_blake3(&self) -> &str { &self.receipt_blake3 }
    pub fn axioms(&self) -> &[String] { &self.axioms }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReleasePolicy {
    pub expected_trust_model: String, pub expected_lean_binary_sha256: String,
    pub expected_libleanshared_sha256: String, pub expected_leanexport_sha256: String,
    pub expected_nanoda_sha256: String, pub expected_con_ron_sha256: String,
    pub expected_leanchecker_paranoid_sha256: String, pub required_nanoda_stack_size_bytes: u64,
    pub permitted_axioms: Vec<String>, pub statement_authority_policy: StatementAuthorityPolicy,
}

impl ReleasePolicy {
    pub fn pinned_435() -> Self {
        Self {
            expected_trust_model: RELEASE_TRUST_MODEL.to_string(),
            expected_lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
            expected_libleanshared_sha256: PINNED_LIBLEANSHARED_435_SHA256.to_string(),
            expected_leanexport_sha256: PINNED_LEANEXPORT_435_SHA256.to_string(),
            expected_nanoda_sha256: PINNED_NANODA_435_SHA256.to_string(),
            expected_con_ron_sha256: PINNED_CON_RON_435_SHA256.to_string(),
            expected_leanchecker_paranoid_sha256: PINNED_LEANCHECKER_PARANOID_435_SHA256.to_string(),
            required_nanoda_stack_size_bytes: RELEASE_NANODA_STACK_BYTES,
            permitted_axioms: RELEASE_PERMITTED_AXIOMS.iter().map(|a| (*a).to_string()).collect(),
            statement_authority_policy: StatementAuthorityPolicy::RequireConsumerGenerated,
        }
    }
    pub fn pinned_435_consumer_only() -> Self { Self::pinned_435() }
    #[doc(hidden)]
    pub fn pinned_435_legacy_compat() -> Self {
        let mut p = Self::pinned_435();
        p.statement_authority_policy = StatementAuthorityPolicy::AllowLegacyAndConsumer;
        p
    }
}

/// Offline format-and-digest-validated receipt summary (explicitly UNREPLAYED; private fields).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FormatValidatedUnreplayed {
    subject_kind: String, trust_model: String, verification_depth: VerificationDepth,
    statement_authority: Option<OptionBStatementAuthority>, certified_bound_blake3: Option<String>,
    artifact_blake3: [u8; 32], claim_id: [u8; 32], source_closure_blake3: String,
    base_closure_blake3: String, con_ron_declarations_checked: usize, receipt_blake3: String,
}

impl FormatValidatedUnreplayed {
    pub fn subject_kind(&self) -> &str { &self.subject_kind }
    pub fn trust_model(&self) -> &str { &self.trust_model }
    pub const fn verification_depth(&self) -> VerificationDepth { self.verification_depth }
    pub const fn statement_authority(&self) -> Option<OptionBStatementAuthority> { self.statement_authority }
    pub fn certified_bound_blake3(&self) -> Option<&str> { self.certified_bound_blake3.as_deref() }
    pub fn artifact_blake3(&self) -> &[u8; 32] { &self.artifact_blake3 }
    pub fn artifact_blake3_hex(&self) -> String { hex32(&self.artifact_blake3) }
    pub fn claim_id(&self) -> &[u8; 32] { &self.claim_id }
    pub fn claim_id_hex(&self) -> String { hex32(&self.claim_id) }
    pub fn source_closure_blake3(&self) -> &str { &self.source_closure_blake3 }
    pub fn base_closure_blake3(&self) -> &str { &self.base_closure_blake3 }
    pub fn con_ron_declarations_checked(&self) -> usize { self.con_ron_declarations_checked }
    pub fn receipt_blake3(&self) -> &str { &self.receipt_blake3 }
    pub fn is_live_replayed(&self) -> bool {
        receipt_state_is_admitted(classify_receipt_evidence(CoreReceiptEvidenceKind::OfflineFormatRevalidated, false))
    }
}

/// Untrusted JSON wire representation for reading v2 receipts from disk (`deny_unknown_fields`).
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct UntrustedReceipt {
    pub schema: String, pub subject_kind: String, pub trust_model: String,
    pub verification_depth: Option<String>, pub statement_authority: Option<String>, pub certified_bound_blake3: Option<String>,
    pub artifact_blake3: String, pub claim_id: String, pub source_closure_blake3: String,
    pub base_closure_blake3: String, pub export_blake3: String, pub lean_binary_sha256: String,
    pub libleanshared_sha256: String, pub leanexport_sha256: String, pub nanoda_sha256: String,
    pub nanoda_stack_size_bytes: u64, pub con_ron_sha256: String, pub con_ron_declarations_checked: usize,
    pub leanchecker_paranoid_sha256: String, pub axioms: Vec<String>, pub receipt_blake3: String,
}

fn ensure_rcpt(cond: bool, code: &'static str, msg: impl Into<String>) -> Result<(), ReleaseDenial> {
    if cond { Ok(()) } else { Err(ReleaseDenial::new(code, msg)) }
}

impl UntrustedReceipt {
    pub fn revalidate_against(
        &self, policy: &ReleasePolicy, expected_artifact_blake3: [u8; 32], expected_claim_id: [u8; 32],
    ) -> Result<FormatValidatedUnreplayed, ReleaseDenial> {
        let UntrustedReceipt {
            ref schema, ref subject_kind, ref trust_model, ref verification_depth, ref statement_authority,
            ref certified_bound_blake3, ref artifact_blake3, ref claim_id, ref source_closure_blake3,
            ref base_closure_blake3, ref export_blake3, ref lean_binary_sha256, ref libleanshared_sha256,
            ref leanexport_sha256, ref nanoda_sha256, nanoda_stack_size_bytes, ref con_ron_sha256,
            con_ron_declarations_checked, ref leanchecker_paranoid_sha256, ref axioms, ref receipt_blake3,
        } = *self;
        let parsed_depth = verification_depth.as_deref().map(VerificationDepth::parse_strict).transpose()?;
        let parsed_auth = statement_authority.as_deref().map(OptionBStatementAuthority::parse_strict).transpose()?;
        let (has_bound, bound_nz) = match certified_bound_blake3 {
            Some(h) => (true, decode_lower_hex_32(h, "certified_bound_blake3")? != [0u8; 32]),
            None => (false, false),
        };
        validate_receipt_bound_authority_coupling(has_bound, bound_nz, OptionBStatementAuthority::to_core(parsed_auth), VerificationDepth::to_core(parsed_depth))
            .map_err(|e| map_receipt_bound_err(e, "certified_bound_blake3 coupling failed"))?;

        let ReleasePolicy {
            ref expected_trust_model, ref expected_lean_binary_sha256, ref expected_libleanshared_sha256,
            ref expected_leanexport_sha256, ref expected_nanoda_sha256, ref expected_con_ron_sha256,
            ref expected_leanchecker_paranoid_sha256, required_nanoda_stack_size_bytes,
            ref permitted_axioms, statement_authority_policy,
        } = *policy;

        if statement_authority_policy == StatementAuthorityPolicy::RequireConsumerGenerated {
            ensure_rcpt(parsed_auth != Some(OptionBStatementAuthority::LegacyCallerSupplied), "E_RELEASE_RECEIPT_LEGACY_STATEMENT_FORBIDDEN", "policy forbids legacy statement_authority")?;
            if subject_kind == "option_b_verified_export" {
                ensure_rcpt(parsed_auth == Some(OptionBStatementAuthority::ConsumerGenerated), "E_RELEASE_RECEIPT_LEGACY_STATEMENT_FORBIDDEN", "Option B receipt requires consumer_generated")?;
                ensure_rcpt(matches!(parsed_depth, Some(VerificationDepth::CompilationVerified | VerificationDepth::SpecVerified)), "E_RELEASE_RECEIPT_VERIFICATION_DEPTH", "Option B receipt requires compilation/spec depth")?;
            }
        }
        ensure_rcpt(schema == RELEASE_RECEIPT_SCHEMA, "E_RELEASE_RECEIPT_SCHEMA", format!("unexpected schema `{schema}`"))?;
        ensure_rcpt(VALID_SUBJECT_KINDS.contains(&subject_kind.as_str()), "E_RELEASE_RECEIPT_SUBJECT_KIND", format!("unknown subject_kind `{subject_kind}`"))?;
        ensure_rcpt(trust_model == expected_trust_model, "E_RELEASE_RECEIPT_TRUST_MODEL", format!("trust_model `{trust_model}` != `{expected_trust_model}`"))?;
        ensure_rcpt(nanoda_stack_size_bytes == required_nanoda_stack_size_bytes, "E_RELEASE_RECEIPT_STACK_LIMIT", "nanoda_stack_size_bytes mismatch")?;
        ensure_rcpt(con_ron_declarations_checked > 0, "E_RELEASE_RECEIPT_CON_RON_DECLS", "con_ron_declarations_checked must be > 0")?;
        let pins_ok = lean_binary_sha256 == expected_lean_binary_sha256 && libleanshared_sha256 == expected_libleanshared_sha256
            && leanexport_sha256 == expected_leanexport_sha256 && nanoda_sha256 == expected_nanoda_sha256
            && con_ron_sha256 == expected_con_ron_sha256 && leanchecker_paranoid_sha256 == expected_leanchecker_paranoid_sha256;
        ensure_rcpt(pins_ok, "E_RELEASE_RECEIPT_TOOLCHAIN_PIN", "receipt toolchain SHA-256 disagrees with policy")?;
        ensure_rcpt(axioms.len() <= MAX_RECEIPT_AXIOMS, "E_RELEASE_RECEIPT_FORBIDDEN_AXIOM", "too many axioms")?;
        let mut seen = BTreeSet::new();
        for ax in axioms {
            ensure_rcpt(permitted_axioms.contains(ax), "E_RELEASE_RECEIPT_FORBIDDEN_AXIOM", format!("unpermitted axiom `{ax}`"))?;
            ensure_rcpt(seen.insert(ax.as_str()), "E_RELEASE_RECEIPT_DUPLICATE_AXIOM", format!("duplicate axiom `{ax}`"))?;
        }
        let parsed_artifact = decode_lower_hex_32(artifact_blake3, "artifact_blake3")?;
        let parsed_claim = decode_lower_hex_32(claim_id, "claim_id")?;
        for (h, f) in [(source_closure_blake3, "source_closure_blake3"), (base_closure_blake3, "base_closure_blake3"), (export_blake3, "export_blake3"), (receipt_blake3, "receipt_blake3")] {
            let _ = decode_lower_hex_32(h, f)?;
        }
        let recomputed = compute_receipt_blake3_with_bound(
            ReceiptDigestInput {
                schema, subject_kind, trust_model, artifact_blake3, claim_id, source_closure_blake3,
                base_closure_blake3, export_blake3, lean_binary_sha256, libleanshared_sha256, leanexport_sha256,
                nanoda_sha256, nanoda_stack_size_bytes, con_ron_sha256, con_ron_declarations_checked,
                leanchecker_paranoid_sha256, axioms,
            },
            parsed_depth, parsed_auth, certified_bound_blake3.as_deref(),
        );
        ensure_rcpt(recomputed == *receipt_blake3, "E_RELEASE_RECEIPT_TAMPERED", format!("receipt_blake3 mismatch: stored `{receipt_blake3}`, recomputed `{recomputed}`"))?;
        ensure_rcpt(parsed_artifact == expected_artifact_blake3, "E_RELEASE_RECEIPT_ARTIFACT_MISMATCH", format!("artifact_blake3 `{artifact_blake3}` != `{}`", hex32(&expected_artifact_blake3)))?;
        ensure_rcpt(parsed_claim == expected_claim_id, "E_RELEASE_RECEIPT_CLAIM_MISMATCH", format!("claim_id `{claim_id}` != `{}`", hex32(&expected_claim_id)))?;

        Ok(FormatValidatedUnreplayed {
            subject_kind: subject_kind.clone(), trust_model: trust_model.clone(),
            verification_depth: parsed_depth.unwrap_or(VerificationDepth::StatementChecked),
            statement_authority: parsed_auth, certified_bound_blake3: certified_bound_blake3.clone(),
            artifact_blake3: parsed_artifact, claim_id: parsed_claim,
            source_closure_blake3: source_closure_blake3.clone(), base_closure_blake3: base_closure_blake3.clone(),
            con_ron_declarations_checked, receipt_blake3: receipt_blake3.clone(),
        })
    }
}

pub const LMS_SIGNED_RECEIPT_ENVELOPE_SCHEMA: &str = "noble-pcc-lms-signed-receipt-envelope/v1";

#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct UntrustedLmsSignedReceiptEnvelope {
    pub schema: String, pub signature_kind: String, pub receipt: UntrustedReceipt, pub lms_signature_hex: String,
}

pub type LmsSignedReleaseReceiptEnvelope = UntrustedLmsSignedReceiptEnvelope;

/// Sealed offline cryptographic signature witness over a format-validated release receipt (`Serialize` ONLY).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedLmsReceiptSignature {
    offline_non_live_authentication: bool, live_replayed: bool, subject_kind: String, trust_model: String,
    verification_depth: VerificationDepth, statement_authority: Option<OptionBStatementAuthority>,
    receipt_blake3: String, artifact_blake3: String, claim_id: String, signature_kind: String,
    lms_signature: VerifiedLmsSignature,
}

impl VerifiedLmsReceiptSignature {
    pub const fn is_live_replayed(&self) -> bool { self.live_replayed }
    pub const fn is_offline_non_live_authentication(&self) -> bool { self.offline_non_live_authentication }
    pub fn subject_kind(&self) -> &str { &self.subject_kind }
    pub fn trust_model(&self) -> &str { &self.trust_model }
    pub const fn verification_depth(&self) -> VerificationDepth { self.verification_depth }
    pub const fn statement_authority(&self) -> Option<OptionBStatementAuthority> { self.statement_authority }
    pub fn receipt_blake3(&self) -> &str { &self.receipt_blake3 }
    pub fn artifact_blake3(&self) -> &str { &self.artifact_blake3 }
    pub fn claim_id(&self) -> &str { &self.claim_id }
    pub fn signature_kind(&self) -> &str { &self.signature_kind }
    pub fn lms_signature(&self) -> &VerifiedLmsSignature { &self.lms_signature }
}

pub fn verify_lms_signed_release_receipt(
    envelope: &UntrustedLmsSignedReceiptEnvelope, pubkey: &LmsPublicKey, policy: &ReleasePolicy,
    expected_artifact_blake3: [u8; 32], expected_claim_id: [u8; 32],
) -> Result<VerifiedLmsReceiptSignature, ReleaseDenial> {
    let UntrustedLmsSignedReceiptEnvelope { ref schema, ref signature_kind, ref receipt, ref lms_signature_hex } = *envelope;
    ensure_rcpt(schema == LMS_SIGNED_RECEIPT_ENVELOPE_SCHEMA, "E_LMS_RECEIPT_ENVELOPE_SCHEMA", format!("unexpected LMS envelope schema `{schema}`"))?;
    ensure_rcpt(signature_kind == LMS_DOSSIER_APPROVAL_SIGNATURE_KIND, "E_LMS_RECEIPT_SIGNATURE_KIND", format!("unexpected LMS signature_kind `{signature_kind}`"))?;
    let validated = receipt.revalidate_against(policy, expected_artifact_blake3, expected_claim_id)?;
    let receipt_b3 = decode_hex_32(validated.receipt_blake3(), "receipt_blake3")?;
    let sig = LmsSignature::from_hex(lms_signature_hex).map_err(|e| ReleaseDenial::new(e.code, e.message))?;
    let msg = canonical_receipt_signing_message(&receipt_b3, validated.artifact_blake3(), validated.claim_id());
    let lms_signature = verify_lms_signature(pubkey, &sig, &msg).map_err(|e| ReleaseDenial::new(e.code, e.message))?;
    let offline_state = classify_receipt_evidence(CoreReceiptEvidenceKind::OfflineLmsAuthenticated, false);
    Ok(VerifiedLmsReceiptSignature {
        offline_non_live_authentication: !receipt_state_is_admitted(offline_state),
        live_replayed: receipt_state_is_admitted(offline_state),
        subject_kind: validated.subject_kind().to_string(), trust_model: validated.trust_model().to_string(),
        verification_depth: validated.verification_depth(), statement_authority: validated.statement_authority(),
        receipt_blake3: validated.receipt_blake3().to_string(), artifact_blake3: validated.artifact_blake3_hex(),
        claim_id: validated.claim_id_hex(), signature_kind: signature_kind.clone(), lms_signature,
    })
}
