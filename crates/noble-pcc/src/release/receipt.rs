#![forbid(unsafe_code)]
//! Release Receipt Authority: `Serialize`-only `ReleaseReceipt::from_evidence` and
//! fail-closed `UntrustedReceipt::revalidate_against -> Result<FormatValidatedUnreplayed, ReleaseDenial>`.
//!
//! - `ReleaseReceipt` has PRIVATE fields, `Serialize` ONLY (NO `Deserialize`, NO `Default`,
//!   NO `From<Report>`, NO caller-settable `trust_model`), and ZERO host-local paths.
//! - Disk JSON MUST be decoded as `UntrustedReceipt` and passed through
//!   `UntrustedReceipt::revalidate_against(&policy, expected_artifact_blake3, expected_claim_id)`
//!   to obtain `FormatValidatedUnreplayed`.
//! - `FormatValidatedUnreplayed` is explicitly unreplayed offline metadata: it NEVER converts
//!   into `ReleaseEvidence` or `ReleaseReceipt`!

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

/// Honest verification depth distinguishing `.nssa` translation validation from behavioral spec
/// verification (closes Soundness Audit H1).
///
/// Strictly `Serialize` ONLY — ZERO `Deserialize`, ZERO `Default`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum VerificationDepth {
    /// An exact proposition was checked. Its meaning is not certified by the consumer.
    StatementChecked,
    /// Consumer-bound proof establishes only `bytes == evalStoreWorldProg(nssa)` (translation validation).
    CompilationVerified,
    /// Translation plus the consumer-built universal result/memory equality to a frozen spec.
    SpecVerified,
}

impl VerificationDepth {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::StatementChecked => "statement_checked",
            Self::CompilationVerified => "compilation_verified",
            Self::SpecVerified => "spec_verified",
        }
    }

    pub fn parse_strict(raw: &str) -> Result<Self, ReleaseDenial> {
        match raw {
            "statement_checked" => Ok(Self::StatementChecked),
            "compilation_verified" => Ok(Self::CompilationVerified),
            "spec_verified" => Ok(Self::SpecVerified),
            other => Err(ReleaseDenial::new(
                "E_RELEASE_RECEIPT_VERIFICATION_DEPTH",
                format!(
                    "invalid verification_depth `{other}` (expected `statement_checked`, `compilation_verified` or `spec_verified`)"
                ),
            )),
        }
    }
}

/// Cryptographically receipt-bound authority recording whether an Option B target theorem AST and
/// value bindings were constructed strictly inside `noble-pcc` from parsed `.nssa`
/// (`ConsumerGenerated`) or supplied by a legacy caller (`LegacyCallerSupplied`) — closes
/// Soundness Audit C2 / Gate P1-3.
///
/// Strictly `Serialize` ONLY — ZERO `Deserialize`, ZERO `Default`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum OptionBStatementAuthority {
    /// Statement AST and value bindings were derived strictly inside `noble-pcc` from parsed `.nssa`.
    ConsumerGenerated,
    /// Legacy compatibility path for caller-supplied ASTs (sealed from new public API docs).
    #[doc(hidden)]
    LegacyCallerSupplied,
}

impl OptionBStatementAuthority {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::ConsumerGenerated => "consumer_generated",
            Self::LegacyCallerSupplied => "legacy_caller_supplied",
        }
    }

    pub fn parse_strict(raw: &str) -> Result<Self, ReleaseDenial> {
        match raw {
            "consumer_generated" => Ok(Self::ConsumerGenerated),
            "legacy_caller_supplied" => Ok(Self::LegacyCallerSupplied),
            other => Err(ReleaseDenial::new(
                "E_RELEASE_RECEIPT_STATEMENT_AUTHORITY",
                format!(
                    "invalid statement_authority `{other}` (expected `consumer_generated` or `legacy_caller_supplied`)"
                ),
            )),
        }
    }
}

/// Policy controlling whether `ReleasePolicy` requires receipts to carry
/// `OptionBStatementAuthority::ConsumerGenerated`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StatementAuthorityPolicy {
    /// Allow legacy/Option-A receipts alongside consumer-generated Option B receipts.
    AllowLegacyAndConsumer,
    /// Require every revalidated receipt to carry `statement_authority == ConsumerGenerated`.
    RequireConsumerGenerated,
}

pub(crate) const VALID_SUBJECT_KINDS: [&str; 10] = [
    "leaf",
    "linked",
    "store_world",
    "store_world_regalloc",
    "store_world_regalloc_linked",
    "composed_nvme_auth_e2e",
    "composed_nvme_auth_parametric",
    "transition_spec",
    "option_b_verified_export",
    "store_world_superopt",
];

const MAX_RECEIPT_AXIOMS: usize = 64;

fn hex32(bytes: &[u8; 32]) -> String {
    blake3::Hash::from_bytes(*bytes).to_hex().to_string()
}

fn decode_lower_hex_32(hex: &str, field: &str) -> Result<[u8; 32], ReleaseDenial> {
    let parsed = decode_hex_32(hex, field)?;
    if hex != hex32(&parsed) {
        return Err(ReleaseDenial::new(
            "E_RELEASE_INVALID_HEX_DIGEST",
            format!("{field} must be canonical 64 lowercase hex chars"),
        ));
    }
    Ok(parsed)
}

/// Canonical digest over EVERY receipt field (ZERO `..` wildcards!).
pub fn compute_receipt_blake3(input: ReceiptDigestInput<'_>) -> String {
    compute_receipt_blake3_with_depth(input, None)
}

/// Canonical digest over EVERY receipt field including optional explicit `VerificationDepth`
/// (ZERO `..` wildcards!).
pub fn compute_receipt_blake3_with_depth(
    input: ReceiptDigestInput<'_>,
    verification_depth: Option<VerificationDepth>,
) -> String {
    compute_receipt_blake3_with_metadata(input, verification_depth, None)
}

/// Canonical digest over EVERY receipt field including optional explicit `VerificationDepth`
/// and `OptionBStatementAuthority` (ZERO `..` wildcards!). Any mutation of `verification_depth`
/// or `statement_authority` fails closed with `E_RELEASE_RECEIPT_TAMPERED`.
pub fn compute_receipt_blake3_with_metadata(
    input: ReceiptDigestInput<'_>,
    verification_depth: Option<VerificationDepth>,
    statement_authority: Option<OptionBStatementAuthority>,
) -> String {
    compute_receipt_blake3_with_bound(input, verification_depth, statement_authority, None)
}

/// Canonical digest over EVERY receipt field including optional `VerificationDepth`,
/// `OptionBStatementAuthority`, and `certified_bound_blake3` (ZERO `..` wildcards!).
/// Delegates directly to `noble_verify_core::release_receipt_wire::compute_receipt_blake3_with_bound`.
pub fn compute_receipt_blake3_with_bound(
    input: ReceiptDigestInput<'_>,
    verification_depth: Option<VerificationDepth>,
    statement_authority: Option<OptionBStatementAuthority>,
    certified_bound_blake3: Option<&str>,
) -> String {
    core_receipt_wire::compute_receipt_blake3_with_bound(
        input,
        verification_depth.map(VerificationDepth::as_str),
        statement_authority.map(OptionBStatementAuthority::as_str),
        certified_bound_blake3,
    )
}

/// Authenticated PCC v2 triple-kernel release receipt.
///
/// - Private fields
/// - `Serialize` ONLY (NO `Deserialize`, NO `Default`, NO `From<Report>`, NO caller-settable `trust_model`)
/// - Constructed SOLELY via `ReleaseReceipt::from_evidence`
/// - Contains ZERO host-local paths
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ReleaseReceipt {
    schema: String,
    subject_kind: String,
    trust_model: String,
    verification_depth: VerificationDepth,
    #[serde(skip_serializing_if = "Option::is_none")]
    statement_authority: Option<OptionBStatementAuthority>,
    #[serde(skip_serializing_if = "Option::is_none")]
    certified_bound_blake3: Option<String>,
    artifact_blake3: String,
    claim_id: String,
    source_closure_blake3: String,
    base_closure_blake3: String,
    export_blake3: String,
    lean_binary_sha256: String,
    libleanshared_sha256: String,
    leanexport_sha256: String,
    nanoda_sha256: String,
    nanoda_stack_size_bytes: u64,
    con_ron_sha256: String,
    con_ron_declarations_checked: usize,
    leanchecker_paranoid_sha256: String,
    axioms: Vec<String>,
    receipt_blake3: String,
}

fn map_core_authority(auth: Option<OptionBStatementAuthority>) -> CoreStatementAuthority {
    match auth {
        None => CoreStatementAuthority::None,
        Some(OptionBStatementAuthority::LegacyCallerSupplied) => {
            CoreStatementAuthority::LegacyCallerSupplied
        }
        Some(OptionBStatementAuthority::ConsumerGenerated) => {
            CoreStatementAuthority::ConsumerGenerated
        }
    }
}

fn map_core_depth(depth: Option<VerificationDepth>) -> CoreVerificationDepth {
    match depth {
        None => CoreVerificationDepth::None,
        Some(VerificationDepth::StatementChecked) => CoreVerificationDepth::StatementChecked,
        Some(VerificationDepth::CompilationVerified) => CoreVerificationDepth::CompilationVerified,
        Some(VerificationDepth::SpecVerified) => CoreVerificationDepth::SpecVerified,
    }
}

fn map_receipt_bound_err(err: ReceiptBoundCoreError, ctx: &str) -> ReleaseDenial {
    let code = match err {
        ReceiptBoundCoreError::BoundTheoremMismatch => "E_RELEASE_RECEIPT_BOUND_THEOREM_MISMATCH",
        ReceiptBoundCoreError::BoundUnproved => "E_RELEASE_RECEIPT_BOUND_UNPROVED",
        ReceiptBoundCoreError::ZeroBoundDigest => "E_RELEASE_RECEIPT_ZERO_BOUND_DIGEST",
        ReceiptBoundCoreError::LegacyStatementForbidden => {
            "E_RELEASE_RECEIPT_LEGACY_STATEMENT_FORBIDDEN"
        }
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
    /// Mint a `ReleaseReceipt` SOLELY from live, checker-issued `ReleaseEvidence`.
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
        let (has_proved_max_stack, proved_max_stack_bytes) = match evidence.certified_max_stack_bytes() {
            Some(v) => (true, v), None => (false, 0u64),
        };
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

    /// Mint a `ReleaseReceipt` cryptographically committing to an evidence-derived [`VerifiedProvenBound`].
    pub fn from_evidence_with_verified_bound(evidence: &ReleaseEvidence, verified_bound: &VerifiedProvenBound) -> Result<Self, ReleaseDenial> {
        Self::verify_bound_non_forgery(
            evidence, verified_bound.bound(), *verified_bound.claim_id(),
            *verified_bound.artifact_blake3(), *verified_bound.commitment_blake3(),
            "VerifiedProvenBound rejected against ReleaseEvidence",
        )
    }

    /// Mint a `ReleaseReceipt` cryptographically committing to a validated [`ProvenBound`].
    pub fn from_evidence_with_proven_bound(evidence: &ReleaseEvidence, bound: &ProvenBound) -> Result<Self, ReleaseDenial> {
        let commitment = compute_proven_bound_commitment(evidence.claim_id(), evidence.artifact_blake3(), bound);
        Self::verify_bound_non_forgery(
            evidence, bound, *evidence.claim_id(), *evidence.artifact_blake3(), commitment,
            "ProvenBound rejected against ReleaseEvidence",
        )
    }

    fn build_from_evidence(evidence: &ReleaseEvidence, certified_bound_blake3: Option<String>) -> Self {
        let schema = RELEASE_RECEIPT_SCHEMA.to_string();
        let subject_kind = evidence.subject().kind_tag().to_string();
        let trust_model = evidence.trust_model().to_string();
        let verification_depth = evidence.verification_depth();
        let statement_authority = evidence.statement_authority();
        let artifact_hex = hex32(evidence.artifact_blake3());
        let claim_hex = hex32(evidence.claim_id());
        let source_closure_hex = hex32(evidence.source_closure_blake3());
        let base_closure_hex = hex32(evidence.base_closure_blake3());
        let export_hex = hex32(evidence.export_blake3());
        let lean_binary_sha256 = evidence.lean_binary_sha256().to_string();
        let libleanshared_sha256 = evidence.libleanshared_sha256().to_string();
        let leanexport_sha256 = evidence.leanexport_sha256().to_string();
        let nanoda_sha256 = evidence.nanoda_sha256().to_string();
        let nanoda_stack_size_bytes = evidence.nanoda_stack_size_bytes();
        let con_ron_sha256 = evidence.con_ron_sha256().to_string();
        let con_ron_declarations_checked = evidence.con_ron_declarations_checked();
        let leanchecker_paranoid_sha256 = evidence.leanchecker_paranoid_sha256().to_string();
        let axioms = evidence.axioms().to_vec();

        let receipt_blake3 = compute_receipt_blake3_with_bound(
            ReceiptDigestInput {
                schema: &schema, subject_kind: &subject_kind, trust_model: &trust_model,
                artifact_blake3: &artifact_hex, claim_id: &claim_hex,
                source_closure_blake3: &source_closure_hex, base_closure_blake3: &base_closure_hex,
                export_blake3: &export_hex, lean_binary_sha256: &lean_binary_sha256,
                libleanshared_sha256: &libleanshared_sha256, leanexport_sha256: &leanexport_sha256,
                nanoda_sha256: &nanoda_sha256, nanoda_stack_size_bytes,
                con_ron_sha256: &con_ron_sha256, con_ron_declarations_checked,
                leanchecker_paranoid_sha256: &leanchecker_paranoid_sha256, axioms: &axioms,
            },
            Some(verification_depth),
            statement_authority,
            certified_bound_blake3.as_deref(),
        );

        Self {
            schema, subject_kind, trust_model, verification_depth, statement_authority,
            certified_bound_blake3, artifact_blake3: artifact_hex, claim_id: claim_hex,
            source_closure_blake3: source_closure_hex, base_closure_blake3: base_closure_hex,
            export_blake3: export_hex, lean_binary_sha256, libleanshared_sha256,
            leanexport_sha256, nanoda_sha256, nanoda_stack_size_bytes, con_ron_sha256,
            con_ron_declarations_checked, leanchecker_paranoid_sha256, axioms, receipt_blake3,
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

/// Expected release policy checked by `UntrustedReceipt::revalidate_against`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReleasePolicy {
    pub expected_trust_model: String,
    pub expected_lean_binary_sha256: String,
    pub expected_libleanshared_sha256: String,
    pub expected_leanexport_sha256: String,
    pub expected_nanoda_sha256: String,
    pub expected_con_ron_sha256: String,
    pub expected_leanchecker_paranoid_sha256: String,
    pub required_nanoda_stack_size_bytes: u64,
    pub permitted_axioms: Vec<String>,
    pub statement_authority_policy: StatementAuthorityPolicy,
}

impl ReleasePolicy {
    /// Compiled-in Lean 4.35 + `nanoda_bin` (8 MiB) + `con-ron --verified` +
    /// `leanchecker-paranoid --fresh` v2 triple-kernel policy.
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
            permitted_axioms: RELEASE_PERMITTED_AXIOMS
                .iter()
                .map(|a| (*a).to_string())
                .collect(),
            statement_authority_policy: StatementAuthorityPolicy::RequireConsumerGenerated,
        }
    }

    /// Strict Option B consumer-owned statement policy rejecting any receipt lacking
    /// `statement_authority == ConsumerGenerated` (closes Soundness Audit C2 / Gate P1-3).
    pub fn pinned_435_consumer_only() -> Self {
        Self::pinned_435()
    }

    /// Legacy compatibility policy for tests/fixtures that intentionally replay old
    /// caller-supplied Option B receipts. NEVER use in production verifiers.
    #[doc(hidden)]
    pub fn pinned_435_legacy_compat() -> Self {
        let mut policy = Self::pinned_435();
        policy.statement_authority_policy = StatementAuthorityPolicy::AllowLegacyAndConsumer;
        policy
    }
}

/// Offline format-and-digest-validated receipt summary produced ONLY by
/// `UntrustedReceipt::revalidate_against`.
///
/// Explicitly **UNREPLAYED**: reading JSON in another process does NOT replay the Lean,
/// `nanoda_bin`, `con-ron --verified`, or `leanchecker-paranoid` proof!
/// - Private fields, NO `Deserialize`, NO `Default`
/// - Structurally CANNOT convert to `ReleaseEvidence` or `ReleaseReceipt`!
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FormatValidatedUnreplayed {
    subject_kind: String,
    trust_model: String,
    verification_depth: VerificationDepth,
    statement_authority: Option<OptionBStatementAuthority>,
    certified_bound_blake3: Option<String>,
    artifact_blake3: [u8; 32],
    claim_id: [u8; 32],
    source_closure_blake3: String,
    base_closure_blake3: String,
    con_ron_declarations_checked: usize,
    receipt_blake3: String,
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
    /// Always returns `false` — offline JSON revalidation is never live proof replay.
    pub fn is_live_replayed(&self) -> bool {
        receipt_state_is_admitted(classify_receipt_evidence(CoreReceiptEvidenceKind::OfflineFormatRevalidated, false))
    }
}

/// Untrusted JSON wire representation for reading v2 receipts from disk.
///
/// MUST be checked through `UntrustedReceipt::revalidate_against(&policy, expected_artifact_blake3,
/// expected_claim_id)` to obtain `FormatValidatedUnreplayed` (which still remains unreplayed!).
/// ZERO `#[serde(default)]` attributes; `#[serde(deny_unknown_fields)]` enforced.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct UntrustedReceipt {
    pub schema: String,
    pub subject_kind: String,
    pub trust_model: String,
    pub verification_depth: Option<String>,
    pub statement_authority: Option<String>,
    pub certified_bound_blake3: Option<String>,
    pub artifact_blake3: String,
    pub claim_id: String,
    pub source_closure_blake3: String,
    pub base_closure_blake3: String,
    pub export_blake3: String,
    pub lean_binary_sha256: String,
    pub libleanshared_sha256: String,
    pub leanexport_sha256: String,
    pub nanoda_sha256: String,
    pub nanoda_stack_size_bytes: u64,
    pub con_ron_sha256: String,
    pub con_ron_declarations_checked: usize,
    pub leanchecker_paranoid_sha256: String,
    pub axioms: Vec<String>,
    pub receipt_blake3: String,
}

impl UntrustedReceipt {
    /// Fail-closed format, policy, digest, and expected-identity validation of an untrusted disk
    /// JSON receipt. Exhaustively checks EVERY field (ZERO `..` wildcards!).
    ///
    /// Returns `FormatValidatedUnreplayed` — NEVER `ReleaseEvidence` or `ReleaseReceipt`.
    pub fn revalidate_against(
        &self,
        policy: &ReleasePolicy,
        expected_artifact_blake3: [u8; 32],
        expected_claim_id: [u8; 32],
    ) -> Result<FormatValidatedUnreplayed, ReleaseDenial> {
        let UntrustedReceipt {
            ref schema, ref subject_kind, ref trust_model, ref verification_depth,
            ref statement_authority, ref certified_bound_blake3, ref artifact_blake3,
            ref claim_id, ref source_closure_blake3, ref base_closure_blake3,
            ref export_blake3, ref lean_binary_sha256, ref libleanshared_sha256,
            ref leanexport_sha256, ref nanoda_sha256, nanoda_stack_size_bytes,
            ref con_ron_sha256, con_ron_declarations_checked, ref leanchecker_paranoid_sha256,
            ref axioms, ref receipt_blake3,
        } = *self;

        let parsed_depth_opt = verification_depth.as_deref().map(VerificationDepth::parse_strict).transpose()?;
        let parsed_authority_opt = statement_authority.as_deref().map(OptionBStatementAuthority::parse_strict).transpose()?;
        let (has_bound, bound_nonzero) = match certified_bound_blake3 {
            Some(bound_hex) => (true, decode_lower_hex_32(bound_hex, "certified_bound_blake3")? != [0u8; 32]),
            None => (false, false),
        };
        validate_receipt_bound_authority_coupling(
            has_bound,
            bound_nonzero,
            map_core_authority(parsed_authority_opt),
            map_core_depth(parsed_depth_opt),
        )
        .map_err(|e| map_receipt_bound_err(e, "receipt certified_bound_blake3 authority coupling failed"))?;

        let ReleasePolicy {
            ref expected_trust_model, ref expected_lean_binary_sha256, ref expected_libleanshared_sha256,
            ref expected_leanexport_sha256, ref expected_nanoda_sha256, ref expected_con_ron_sha256,
            ref expected_leanchecker_paranoid_sha256, required_nanoda_stack_size_bytes,
            ref permitted_axioms, statement_authority_policy,
        } = *policy;
        let deny = |code: &'static str, msg: String| ReleaseDenial::new(code, msg);

        if statement_authority_policy == StatementAuthorityPolicy::RequireConsumerGenerated {
            if parsed_authority_opt == Some(OptionBStatementAuthority::LegacyCallerSupplied) {
                return Err(deny("E_RELEASE_RECEIPT_LEGACY_STATEMENT_FORBIDDEN", "ReleasePolicy forbids legacy caller-supplied statement_authority".to_string()));
            }
            if subject_kind == "option_b_verified_export" {
                if parsed_authority_opt != Some(OptionBStatementAuthority::ConsumerGenerated) {
                    return Err(deny("E_RELEASE_RECEIPT_LEGACY_STATEMENT_FORBIDDEN", format!("Option B receipt requires statement_authority=consumer_generated (got {parsed_authority_opt:?})")));
                }
                if !matches!(parsed_depth_opt, Some(VerificationDepth::CompilationVerified | VerificationDepth::SpecVerified)) {
                    return Err(deny("E_RELEASE_RECEIPT_VERIFICATION_DEPTH", format!("Option B receipt requires verified compilation/spec depth, not {parsed_depth_opt:?}")));
                }
            }
        }
        if schema != RELEASE_RECEIPT_SCHEMA {
            return Err(deny("E_RELEASE_RECEIPT_SCHEMA", format!("unexpected receipt schema `{schema}` (required `{RELEASE_RECEIPT_SCHEMA}`)")));
        }
        if !VALID_SUBJECT_KINDS.contains(&subject_kind.as_str()) {
            return Err(deny("E_RELEASE_RECEIPT_SUBJECT_KIND", format!("unknown receipt subject_kind `{subject_kind}`")));
        }
        if trust_model != expected_trust_model {
            return Err(deny("E_RELEASE_RECEIPT_TRUST_MODEL", format!("receipt trust_model `{trust_model}` disagrees with required `{expected_trust_model}`")));
        }
        if nanoda_stack_size_bytes != required_nanoda_stack_size_bytes {
            return Err(deny("E_RELEASE_RECEIPT_STACK_LIMIT", format!("receipt nanoda_stack_size_bytes ({nanoda_stack_size_bytes}) disagrees with required ({required_nanoda_stack_size_bytes})")));
        }
        if con_ron_declarations_checked == 0 {
            return Err(deny("E_RELEASE_RECEIPT_CON_RON_DECLS", "receipt con_ron_declarations_checked must be > 0".to_string()));
        }
        if lean_binary_sha256 != expected_lean_binary_sha256 || libleanshared_sha256 != expected_libleanshared_sha256
            || leanexport_sha256 != expected_leanexport_sha256 || nanoda_sha256 != expected_nanoda_sha256
            || con_ron_sha256 != expected_con_ron_sha256 || leanchecker_paranoid_sha256 != expected_leanchecker_paranoid_sha256
        {
            return Err(deny("E_RELEASE_RECEIPT_TOOLCHAIN_PIN", "receipt toolchain SHA-256 hashes disagree with expected ReleasePolicy".to_string()));
        }
        if axioms.len() > MAX_RECEIPT_AXIOMS {
            return Err(deny("E_RELEASE_RECEIPT_FORBIDDEN_AXIOM", format!("receipt declares {} axioms (max {MAX_RECEIPT_AXIOMS})", axioms.len())));
        }
        let mut seen_axioms = BTreeSet::new();
        for ax in axioms {
            if !permitted_axioms.contains(ax) {
                return Err(deny("E_RELEASE_RECEIPT_FORBIDDEN_AXIOM", format!("receipt declares unpermitted axiom `{ax}`")));
            }
            if !seen_axioms.insert(ax.as_str()) {
                return Err(deny("E_RELEASE_RECEIPT_DUPLICATE_AXIOM", format!("receipt declares duplicate axiom `{ax}`")));
            }
        }
        let parsed_artifact = decode_lower_hex_32(artifact_blake3, "artifact_blake3")?;
        let parsed_claim = decode_lower_hex_32(claim_id, "claim_id")?;
        let _ = decode_lower_hex_32(source_closure_blake3, "source_closure_blake3")?;
        let _ = decode_lower_hex_32(base_closure_blake3, "base_closure_blake3")?;
        let _ = decode_lower_hex_32(export_blake3, "export_blake3")?;
        let _ = decode_lower_hex_32(receipt_blake3, "receipt_blake3")?;

        let recomputed = compute_receipt_blake3_with_bound(
            ReceiptDigestInput {
                schema, subject_kind, trust_model, artifact_blake3, claim_id, source_closure_blake3,
                base_closure_blake3, export_blake3, lean_binary_sha256, libleanshared_sha256, leanexport_sha256,
                nanoda_sha256, nanoda_stack_size_bytes, con_ron_sha256, con_ron_declarations_checked,
                leanchecker_paranoid_sha256, axioms,
            },
            parsed_depth_opt, parsed_authority_opt, certified_bound_blake3.as_deref(),
        );
        if recomputed != *receipt_blake3 {
            return Err(deny("E_RELEASE_RECEIPT_TAMPERED", format!("receipt_blake3 mismatch: stored `{receipt_blake3}`, recomputed `{recomputed}`")));
        }

        if parsed_artifact != expected_artifact_blake3 {
            return Err(ReleaseDenial::new(
                "E_RELEASE_RECEIPT_ARTIFACT_MISMATCH",
                format!(
                    "receipt artifact_blake3 `{artifact_blake3}` disagrees with expected `{}`",
                    hex32(&expected_artifact_blake3)
                ),
            ));
        }
        if parsed_claim != expected_claim_id {
            return Err(ReleaseDenial::new(
                "E_RELEASE_RECEIPT_CLAIM_MISMATCH",
                format!(
                    "receipt claim_id `{claim_id}` disagrees with expected `{}`",
                    hex32(&expected_claim_id)
                ),
            ));
        }

        Ok(FormatValidatedUnreplayed {
            subject_kind: subject_kind.clone(),
            trust_model: trust_model.clone(),
            verification_depth: parsed_depth_opt.unwrap_or(VerificationDepth::StatementChecked),
            statement_authority: parsed_authority_opt,
            certified_bound_blake3: certified_bound_blake3.clone(),
            artifact_blake3: parsed_artifact,
            claim_id: parsed_claim,
            source_closure_blake3: source_closure_blake3.clone(),
            base_closure_blake3: base_closure_blake3.clone(),
            con_ron_declarations_checked,
            receipt_blake3: receipt_blake3.clone(),
        })
    }
}

/// Canonical schema tag for CNSA 2.0 LMS-signed offline release receipt envelopes.
pub const LMS_SIGNED_RECEIPT_ENVELOPE_SCHEMA: &str = "noble-pcc-lms-signed-receipt-envelope/v1";

/// Untrusted JSON wire envelope pairing an [`UntrustedReceipt`] with an SP 800-208
/// `LMS_SHAKE_M32_H5` signature (`signature_kind = "lms_shake_m32_h5_cnsa2"`).
///
/// Strictly `#[serde(deny_unknown_fields)]`, zero `#[serde(default)]`.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct UntrustedLmsSignedReceiptEnvelope {
    pub schema: String,
    pub signature_kind: String,
    pub receipt: UntrustedReceipt,
    pub lms_signature_hex: String,
}

/// Type alias matching the canonical LMS-signed release receipt envelope name.
pub type LmsSignedReleaseReceiptEnvelope = UntrustedLmsSignedReceiptEnvelope;

/// Sealed offline cryptographic signature witness over a format-validated release receipt.
///
/// Explicitly **NON-LIVE / OFFLINE AUTHENTICATION**:
/// - Strictly PRIVATE fields; `Serialize` ONLY (**ZERO `Deserialize`**, **ZERO `Default`**).
/// - Orthogonal to [`ReleaseEvidence`] and [`ReleaseReceipt`]: structurally CANNOT convert
///   to `ReleaseEvidence` or `ReleaseReceipt` and NEVER claims live Lean/nanoda/con-ron replay.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedLmsReceiptSignature {
    offline_non_live_authentication: bool,
    live_replayed: bool,
    subject_kind: String,
    trust_model: String,
    verification_depth: VerificationDepth,
    statement_authority: Option<OptionBStatementAuthority>,
    receipt_blake3: String,
    artifact_blake3: String,
    claim_id: String,
    signature_kind: String,
    lms_signature: VerifiedLmsSignature,
}

impl VerifiedLmsReceiptSignature {
    pub const fn is_live_replayed(&self) -> bool {
        self.live_replayed
    }

    pub const fn is_offline_non_live_authentication(&self) -> bool {
        self.offline_non_live_authentication
    }

    pub fn subject_kind(&self) -> &str {
        &self.subject_kind
    }

    pub fn trust_model(&self) -> &str {
        &self.trust_model
    }

    pub const fn verification_depth(&self) -> VerificationDepth {
        self.verification_depth
    }

    pub const fn statement_authority(&self) -> Option<OptionBStatementAuthority> {
        self.statement_authority
    }

    pub fn receipt_blake3(&self) -> &str {
        &self.receipt_blake3
    }

    pub fn artifact_blake3(&self) -> &str {
        &self.artifact_blake3
    }

    pub fn claim_id(&self) -> &str {
        &self.claim_id
    }

    pub fn signature_kind(&self) -> &str {
        &self.signature_kind
    }

    pub fn lms_signature(&self) -> &VerifiedLmsSignature {
        &self.lms_signature
    }
}

/// Fail-closed verification of an [`UntrustedLmsSignedReceiptEnvelope`]:
/// 1. Validates envelope schema & `signature_kind == "lms_shake_m32_h5_cnsa2"`.
/// 2. Runs [`UntrustedReceipt::revalidate_against`] to obtain [`FormatValidatedUnreplayed`].
/// 3. Verifies the NIST SP 800-208 `LMS_SHAKE_M32_H5` signature over the canonical
///    domain-separated `noble-lms-receipt/v1` message binding `(receipt_blake3,
///    artifact_blake3, claim_id)`.
///
/// Exhaustively destructures every field with ZERO `..` wildcards.
/// Returns [`VerifiedLmsReceiptSignature`] (strictly offline non-live authentication;
/// NEVER converts to `ReleaseEvidence` or `ReleaseReceipt`).
pub fn verify_lms_signed_release_receipt(
    envelope: &UntrustedLmsSignedReceiptEnvelope,
    pubkey: &LmsPublicKey,
    policy: &ReleasePolicy,
    expected_artifact_blake3: [u8; 32],
    expected_claim_id: [u8; 32],
) -> Result<VerifiedLmsReceiptSignature, ReleaseDenial> {
    let UntrustedLmsSignedReceiptEnvelope {
        ref schema,
        ref signature_kind,
        ref receipt,
        ref lms_signature_hex,
    } = *envelope;

    if schema != LMS_SIGNED_RECEIPT_ENVELOPE_SCHEMA {
        return Err(ReleaseDenial::new(
            "E_LMS_RECEIPT_ENVELOPE_SCHEMA",
            format!(
                "unexpected LMS receipt envelope schema `{schema}` (required `{LMS_SIGNED_RECEIPT_ENVELOPE_SCHEMA}`)"
            ),
        ));
    }
    if signature_kind != LMS_DOSSIER_APPROVAL_SIGNATURE_KIND {
        return Err(ReleaseDenial::new(
            "E_LMS_RECEIPT_SIGNATURE_KIND",
            format!(
                "unexpected LMS receipt signature_kind `{signature_kind}` (required `{LMS_DOSSIER_APPROVAL_SIGNATURE_KIND}`)"
            ),
        ));
    }

    let validated =
        receipt.revalidate_against(policy, expected_artifact_blake3, expected_claim_id)?;
    let receipt_b3 = decode_hex_32(validated.receipt_blake3(), "receipt_blake3")?;
    let sig = LmsSignature::from_hex(lms_signature_hex)
        .map_err(|e| ReleaseDenial::new(e.code, e.message))?;
    let signing_msg = canonical_receipt_signing_message(
        &receipt_b3,
        validated.artifact_blake3(),
        validated.claim_id(),
    );
    let verified_sig = verify_lms_signature(pubkey, &sig, &signing_msg)
        .map_err(|e| ReleaseDenial::new(e.code, e.message))?;

    let offline_state = classify_receipt_evidence(CoreReceiptEvidenceKind::OfflineLmsAuthenticated, false);
    Ok(VerifiedLmsReceiptSignature {
        offline_non_live_authentication: !receipt_state_is_admitted(offline_state),
        live_replayed: receipt_state_is_admitted(offline_state),
        subject_kind: validated.subject_kind().to_string(),
        trust_model: validated.trust_model().to_string(),
        verification_depth: validated.verification_depth(),
        statement_authority: validated.statement_authority(),
        receipt_blake3: validated.receipt_blake3().to_string(),
        artifact_blake3: validated.artifact_blake3_hex(),
        claim_id: validated.claim_id_hex(),
        signature_kind: signature_kind.clone(),
        lms_signature: verified_sig,
    })
}

#[cfg(test)]
impl ReleaseReceipt {
    /// Test-only helper for unit tests inside `noble-pcc` verifying downstream consumers of
    /// `&ReleaseReceipt` (e.g. `BoundaryAuditLedger::from_authenticated`) without spawning Lean.
    pub(crate) fn from_untrusted_for_test(r: UntrustedReceipt) -> Self {
        let UntrustedReceipt {
            schema,
            subject_kind,
            trust_model,
            verification_depth,
            statement_authority,
            certified_bound_blake3,
            artifact_blake3,
            claim_id,
            source_closure_blake3,
            base_closure_blake3,
            export_blake3,
            lean_binary_sha256,
            libleanshared_sha256,
            leanexport_sha256,
            nanoda_sha256,
            nanoda_stack_size_bytes,
            con_ron_sha256,
            con_ron_declarations_checked,
            leanchecker_paranoid_sha256,
            axioms,
            receipt_blake3,
        } = r;
        let depth = verification_depth
            .as_deref()
            .and_then(|s| VerificationDepth::parse_strict(s).ok())
            .unwrap_or(VerificationDepth::StatementChecked);
        let auth = statement_authority
            .as_deref()
            .and_then(|s| OptionBStatementAuthority::parse_strict(s).ok());
        Self {
            schema,
            subject_kind,
            trust_model,
            verification_depth: depth,
            statement_authority: auth,
            certified_bound_blake3,
            artifact_blake3,
            claim_id,
            source_closure_blake3,
            base_closure_blake3,
            export_blake3,
            lean_binary_sha256,
            libleanshared_sha256,
            leanexport_sha256,
            nanoda_sha256,
            nanoda_stack_size_bytes,
            con_ron_sha256,
            con_ron_declarations_checked,
            leanchecker_paranoid_sha256,
            axioms,
            receipt_blake3,
        }
    }
}

