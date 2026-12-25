#![forbid(unsafe_code)]
//! Pure `#![no_std]` + `alloc` Reflective Store-Node Discovery, `$ why` Provenance,
//! and Dependency-Cut Ablation Receipts (`noble-store-core::reflective_ablation`).
//!
//! Structural guarantees:
//! - `#![forbid(unsafe_code)]`, `#![no_std]` + `alloc`, ZERO ambient I/O or wall-clock calls.
//! - Deterministic length-prefixed BLAKE3 digests over exhaustive field destructuring
//!   (ZERO `..` struct wildcards, so adding any field is an immediate compile error).
//! - Fail-closed integrity verification for persisted `ReflectiveWhyProvenance` records and
//!   `DependencyCutAblationReceipt` artifacts.
//! - Pure span-overlap classifier (`spans_overlap`) that eliminates same-file nested or
//!   overlapping AST blocks when ranking disjoint `.nssa` store promotion candidates.

use alloc::{
    format,
    string::{String, ToString},
    vec::Vec,
};
use core::fmt;

use noble_pcc_elf_core::tcb_parsers::reflective_promotion_core::{
    verify_dependency_cut_ablation, verify_reflective_promotion_gain, verify_why_provenance_record,
    CoreReflectiveError, VerifiedDepCutAblationWitness, VerifiedPromotionGainWitness,
    VerifiedWhyProvenanceWitness,
};
use serde::{Deserialize, Serialize};

/// Canonical schema identifier for reflective `$ why` provenance records.
pub const REFLECTIVE_WHY_PROVENANCE_SCHEMA_V1: &str = "noble-reflective-why/v1";

/// Canonical schema identifier for live dependency-cut ablation receipts.
pub const STORE_ABLATION_RECEIPT_SCHEMA_V1: &str = "noble-store-ablation-receipt/v1";

/// Canonical schema identifier for reflective store-node discovery reports.
pub const STORE_REFLECTION_REPORT_SCHEMA_V1: &str = "noble-store-reflection-report/v1";

/// Canonical schema identifier for verified reflective store-node promotion receipts.
pub const REFLECTIVE_PROMOTION_RECEIPT_SCHEMA_V1: &str = "noble-reflective-promotion-receipt/v1";

/// Recommended action: factor disjoint repeated `.nssa` block into a `call_sw` store callee.
pub const ACTION_PROMOTE_STORE_NODE: &str = "promote_store_node";

/// Recommended action: requires human `.nssa` waist review before promotion.
pub const ACTION_REVIEW_WAIST_CANDIDATE: &str = "review_waist_candidate";

const REFLECTIVE_WHY_DIGEST_DOMAIN: &[u8] = b"noble-reflective-why/v1/digest\0";
const ABLATION_RECEIPT_DIGEST_DOMAIN: &[u8] = b"noble-store-ablation-receipt/v1/digest\0";
const REFLECTION_REPORT_DIGEST_DOMAIN: &[u8] = b"noble-store-reflection-report/v1/digest\0";
const PROMOTION_RECEIPT_DIGEST_DOMAIN: &[u8] = b"noble-reflective-promotion-receipt/v1/digest\0";
const CANDIDATE_SPEC_ID_DOMAIN: &[u8] = b"noble-spec/v1/reflective-candidate\0";

/// Fail-closed error code: unexpected schema tag.
pub const E_WHY_PROVENANCE_SCHEMA_INVALID: &str = "E_WHY_PROVENANCE_SCHEMA_INVALID";
/// Fail-closed error code: BLAKE3 provenance digest disagrees with record contents.
pub const E_WHY_PROVENANCE_DIGEST_MISMATCH: &str = "E_WHY_PROVENANCE_DIGEST_MISMATCH";
/// Fail-closed error code: malformed 64-char lowercase hex digest field.
pub const E_WHY_PROVENANCE_HEX_INVALID: &str = "E_WHY_PROVENANCE_HEX_INVALID";
/// Fail-closed error code: required non-empty field was empty.
pub const E_WHY_PROVENANCE_EMPTY_FIELD: &str = "E_WHY_PROVENANCE_EMPTY_FIELD";
/// Fail-closed error code: invalid `recommended_action` enum value.
pub const E_WHY_PROVENANCE_ACTION_INVALID: &str = "E_WHY_PROVENANCE_ACTION_INVALID";
/// Fail-closed error code: ablation receipt schema or digest invalid.
pub const E_ABLATION_RECEIPT_INVALID: &str = "E_ABLATION_RECEIPT_INVALID";
/// Fail-closed error code: promotion receipt unexpected schema tag.
pub const E_PROMOTION_RECEIPT_SCHEMA_INVALID: &str = "E_PROMOTION_RECEIPT_SCHEMA_INVALID";
/// Fail-closed error code: promotion receipt BLAKE3 digest mismatch.
pub const E_PROMOTION_RECEIPT_DIGEST_MISMATCH: &str = "E_PROMOTION_RECEIPT_DIGEST_MISMATCH";
/// Fail-closed error code: promotion receipt malformed 64-char lowercase hex digest field.
pub const E_PROMOTION_RECEIPT_HEX_INVALID: &str = "E_PROMOTION_RECEIPT_HEX_INVALID";
/// Fail-closed error code: promotion receipt required field empty.
pub const E_PROMOTION_RECEIPT_EMPTY_FIELD: &str = "E_PROMOTION_RECEIPT_EMPTY_FIELD";
/// Fail-closed error code: promotion receipt subtractive savings arithmetic invalid.
pub const E_PROMOTION_RECEIPT_SAVINGS_INVALID: &str = "E_PROMOTION_RECEIPT_SAVINGS_INVALID";
/// Fail-closed error code: promotion receipt differential parity check not passed.
pub const E_PROMOTION_RECEIPT_PARITY_FAILED: &str = "E_PROMOTION_RECEIPT_PARITY_FAILED";

/// Structured fail-closed error returned by reflective provenance and ablation verifiers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReflectiveAblationError {
    pub code: &'static str,
    pub message: String,
}

impl ReflectiveAblationError {
    /// Construct a new structured error with a closed error code.
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

impl fmt::Display for ReflectiveAblationError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "[{}] {}", self.code, self.message)
    }
}

/// Persisted `$ why` provenance record explaining why a store node candidate exists,
/// what invariant it protects, and what breaks if it is removed or tampered.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReflectiveWhyProvenance {
    pub schema: String,
    pub spec_id: String,
    pub candidate_name: String,
    pub created_utc: String,
    pub motivating_friction: String,
    pub required_invariant: String,
    pub copies: u64,
    pub est_removable_lines: u64,
    pub est_removable_non_ws_bytes: u64,
    pub rejected_alternatives: Vec<String>,
    pub ablation_witness_blake3: String,
    pub counterexample_if_removed: String,
    pub recommended_action: String,
    pub provenance_blake3: String,
}

/// Live dependency-cut ablation receipt proving:
/// - `W_1|_{D(f)} = W_2|_{D(f)}` (irrelevant-input ablation hits warm CAS with Lean stripped
///   and produces bit-identical native hardware output), and
/// - mutating or deleting a required dependency `d in D(f)` fails closed before execution.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct DependencyCutAblationReceipt {
    pub schema: String,
    pub kernel_name: String,
    pub spec_id: String,
    pub dependency_closure: Vec<String>,
    pub cold_output_u64: u64,
    pub irrelevant_ablation_cache_hit: bool,
    pub irrelevant_ablation_lean_stripped: bool,
    pub irrelevant_ablation_output_eq: bool,
    pub required_dep_tamper_rejected: bool,
    pub required_dep_missing_rejected: bool,
    pub required_dep_error_codes: Vec<String>,
    pub invariant_holds: bool,
    pub receipt_blake3: String,
}

/// Source span for a disjoint `.nssa` candidate occurrence.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct StorePromotionCandidateSpan {
    pub file_path: String,
    pub symbol: String,
    pub start_line: u64,
    pub end_line: u64,
}

/// Ranked disjoint `.nssa` store-promotion candidate discovered by `noble store reflect`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct StorePromotionCandidateRecord {
    pub spec_id: String,
    pub candidate_name: String,
    pub copies: u64,
    pub est_removable_lines: u64,
    pub est_removable_non_ws_bytes: u64,
    pub match_kind: String,
    pub recommended_action: String,
    pub spans: Vec<StorePromotionCandidateSpan>,
    pub provenance_path: String,
    pub provenance_blake3: String,
}

/// Structured report emitted by `noble store reflect`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReflectiveDiscoveryReport {
    pub schema: String,
    pub kernels_scanned: u64,
    pub vein_used: bool,
    pub disjoint_candidates_found: u64,
    pub candidates: Vec<StorePromotionCandidateRecord>,
    pub provenance_written: u64,
    pub report_blake3: String,
}

/// Verified receipt emitted by `noble store promote` proving that a caller kernel was
/// subtractively refactored to call a content-addressed `.nssa` store node (`call_sw`)
/// with positive real non-whitespace byte savings and 100% differential parity.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReflectivePromotionReceipt {
    pub schema: String,
    pub spec_id: String,
    pub callee_name: String,
    pub callee_ssa_blake3: String,
    pub original_caller_path: String,
    pub promoted_caller_path: String,
    pub original_non_ws_bytes: u64,
    pub promoted_non_ws_bytes: u64,
    pub saved_non_ws_bytes: u64,
    pub original_lines: u64,
    pub promoted_lines: u64,
    pub saved_lines: u64,
    pub differential_vectors_checked: u64,
    pub differential_parity_passed: bool,
    pub receipt_blake3: String,
}

fn hash_len_prefixed_str(hasher: &mut blake3::Hasher, value: &str) {
    let bytes = value.as_bytes();
    let len_u64 = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
    hasher.update(&len_u64.to_le_bytes());
    hasher.update(bytes);
}

fn hash_len_prefixed_str_slice(hasher: &mut blake3::Hasher, items: &[String]) {
    let count_u64 = u64::try_from(items.len()).unwrap_or(u64::MAX);
    hasher.update(&count_u64.to_le_bytes());
    for item in items {
        hash_len_prefixed_str(hasher, item);
    }
}

fn hash_bool(hasher: &mut blake3::Hasher, value: bool) {
    hasher.update(&[u8::from(value)]);
}

fn is_valid_lower_hex64(value: &str) -> bool {
    value.len() == 64
        && value
            .bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

fn is_nonzero_lower_hex64(value: &str) -> bool {
    is_valid_lower_hex64(value) && value.bytes().any(|b| b != b'0')
}

fn constant_time_str_eq(a: &str, b: &str) -> bool {
    let ab = a.as_bytes();
    let bb = b.as_bytes();
    if ab.len() != bb.len() {
        return false;
    }
    let mut diff = 0u8;
    for (x, y) in ab.iter().zip(bb.iter()) {
        diff |= x ^ y;
    }
    diff == 0
}

/// Return `true` iff two inclusive line spans overlap or nest within the same file.
///
/// Cross-file spans are always disjoint (`false`). Inverted bounds `(end < start)` are
/// normalized before testing interval intersection.
///
/// ```
/// use noble_store_core::reflective_ablation::spans_overlap;
///
/// assert!(spans_overlap("a.nssa", 10, 40, "a.nssa", 15, 30));
/// assert!(spans_overlap("a.nssa", 10, 20, "a.nssa", 20, 25));
/// assert!(!spans_overlap("a.nssa", 10, 20, "a.nssa", 21, 30));
/// assert!(!spans_overlap("a.nssa", 10, 20, "b.nssa", 10, 20));
/// ```
pub fn spans_overlap(
    file_a: &str,
    start_a: u64,
    end_a: u64,
    file_b: &str,
    start_b: u64,
    end_b: u64,
) -> bool {
    if file_a != file_b {
        return false;
    }
    let (lo_a, hi_a) = if start_a <= end_a {
        (start_a, end_a)
    } else {
        (end_a, start_a)
    };
    let (lo_b, hi_b) = if start_b <= end_b {
        (start_b, end_b)
    } else {
        (end_b, start_b)
    };
    lo_a <= hi_b && lo_b <= hi_a
}

/// Deterministically derive a content-addressed 64-hex `spec_id` for a discovered candidate.
pub fn compute_candidate_spec_id(candidate_name: &str, canonical_body_blake3: &str) -> String {
    let mut hasher = blake3::Hasher::new();
    hasher.update(CANDIDATE_SPEC_ID_DOMAIN);
    hash_len_prefixed_str(&mut hasher, candidate_name);
    hash_len_prefixed_str(&mut hasher, canonical_body_blake3);
    hasher.finalize().to_hex().as_str().to_string()
}

/// Classify a disjoint repeated `.nssa` candidate into either `"promote_store_node"`
/// (directly factorable into a `call_sw` hashed store callee) or `"review_waist_candidate"`
/// (requires human `.nssa` waist review).
pub fn classify_store_promotion_action(
    copies: u64,
    est_removable_lines: u64,
    est_removable_non_ws_bytes: u64,
    match_kind: &str,
) -> &'static str {
    let exact_or_param = match_kind == "exact-normalized-ast"
        || match_kind == "literal-parameterized"
        || match_kind == "ast-block-clone"
        || match_kind == "vein-store-promotions/v1";
    if copies >= 2 && exact_or_param && est_removable_lines >= 2 && est_removable_non_ws_bytes >= 24
    {
        ACTION_PROMOTE_STORE_NODE
    } else {
        ACTION_REVIEW_WAIST_CANDIDATE
    }
}

/// Compute the canonical 64-char lowercase BLAKE3 digest for a [`ReflectiveWhyProvenance`].
///
/// Covers every field except `provenance_blake3` with explicit domain separation and
/// length-prefixed encoding (exhaustive destructuring, ZERO `..` wildcards).
///
/// ```
/// use noble_store_core::reflective_ablation::{
///     compute_why_provenance_blake3, verify_why_provenance_integrity,
///     ReflectiveWhyProvenance, ACTION_PROMOTE_STORE_NODE,
///     REFLECTIVE_WHY_PROVENANCE_SCHEMA_V1,
/// };
///
/// let mut rec = ReflectiveWhyProvenance {
///     schema: REFLECTIVE_WHY_PROVENANCE_SCHEMA_V1.to_string(),
///     spec_id: "a".repeat(64),
///     candidate_name: "mix_loop_core".to_string(),
///     created_utc: "2026-12-25T00:00:00Z".to_string(),
///     motivating_friction: "2 disjoint copies of mix loop".to_string(),
///     required_invariant: "Alpha-normalized StoreWorld parity".to_string(),
///     copies: 2,
///     est_removable_lines: 8,
///     est_removable_non_ws_bytes: 160,
///     rejected_alternatives: vec!["copy-paste".to_string()],
///     ablation_witness_blake3: "b".repeat(64),
///     counterexample_if_removed: "E_STORE_DEP_MISSING on removal".to_string(),
///     recommended_action: ACTION_PROMOTE_STORE_NODE.to_string(),
///     provenance_blake3: String::new(),
/// };
/// rec.provenance_blake3 = compute_why_provenance_blake3(&rec);
/// assert!(verify_why_provenance_integrity(&rec).is_ok());
/// rec.motivating_friction.push('!');
/// assert!(verify_why_provenance_integrity(&rec).is_err());
/// ```
pub fn compute_why_provenance_blake3(record: &ReflectiveWhyProvenance) -> String {
    let ReflectiveWhyProvenance {
        schema,
        spec_id,
        candidate_name,
        created_utc,
        motivating_friction,
        required_invariant,
        copies,
        est_removable_lines,
        est_removable_non_ws_bytes,
        rejected_alternatives,
        ablation_witness_blake3,
        counterexample_if_removed,
        recommended_action,
        provenance_blake3: _,
    } = record;

    let mut hasher = blake3::Hasher::new();
    hasher.update(REFLECTIVE_WHY_DIGEST_DOMAIN);
    hash_len_prefixed_str(&mut hasher, schema);
    hash_len_prefixed_str(&mut hasher, spec_id);
    hash_len_prefixed_str(&mut hasher, candidate_name);
    hash_len_prefixed_str(&mut hasher, created_utc);
    hash_len_prefixed_str(&mut hasher, motivating_friction);
    hash_len_prefixed_str(&mut hasher, required_invariant);
    hasher.update(&copies.to_le_bytes());
    hasher.update(&est_removable_lines.to_le_bytes());
    hasher.update(&est_removable_non_ws_bytes.to_le_bytes());
    hash_len_prefixed_str_slice(&mut hasher, rejected_alternatives);
    hash_len_prefixed_str(&mut hasher, ablation_witness_blake3);
    hash_len_prefixed_str(&mut hasher, counterexample_if_removed);
    hash_len_prefixed_str(&mut hasher, recommended_action);
    hasher.finalize().to_hex().as_str().to_string()
}

/// Fail-closed integrity check for a [`ReflectiveWhyProvenance`] record, minting a
/// Verus-verified [`VerifiedWhyProvenanceWitness`].
pub fn verify_why_provenance_integrity(
    record: &ReflectiveWhyProvenance,
) -> Result<VerifiedWhyProvenanceWitness, ReflectiveAblationError> {
    if record.schema != REFLECTIVE_WHY_PROVENANCE_SCHEMA_V1 {
        return Err(ReflectiveAblationError::new(
            E_WHY_PROVENANCE_SCHEMA_INVALID,
            format!(
                "expected schema `{REFLECTIVE_WHY_PROVENANCE_SCHEMA_V1}`, got `{}`",
                record.schema
            ),
        ));
    }
    if !is_valid_lower_hex64(&record.spec_id) {
        return Err(ReflectiveAblationError::new(
            E_WHY_PROVENANCE_HEX_INVALID,
            format!("spec_id `{}` is not 64-char lowercase hex", record.spec_id),
        ));
    }
    if record.candidate_name.trim().is_empty()
        || record.created_utc.trim().is_empty()
        || record.motivating_friction.trim().is_empty()
        || record.required_invariant.trim().is_empty()
        || record.counterexample_if_removed.trim().is_empty()
    {
        return Err(ReflectiveAblationError::new(
            E_WHY_PROVENANCE_EMPTY_FIELD,
            "reflective why provenance contains an empty required text field",
        ));
    }
    if record.recommended_action != ACTION_PROMOTE_STORE_NODE
        && record.recommended_action != ACTION_REVIEW_WAIST_CANDIDATE
    {
        return Err(ReflectiveAblationError::new(
            E_WHY_PROVENANCE_ACTION_INVALID,
            format!(
                "invalid recommended_action `{}`; expected `{ACTION_PROMOTE_STORE_NODE}` or `{ACTION_REVIEW_WAIST_CANDIDATE}`",
                record.recommended_action
            ),
        ));
    }
    if !is_valid_lower_hex64(&record.ablation_witness_blake3) {
        return Err(ReflectiveAblationError::new(
            E_WHY_PROVENANCE_HEX_INVALID,
            format!(
                "ablation_witness_blake3 `{}` is not 64-char lowercase hex",
                record.ablation_witness_blake3
            ),
        ));
    }
    if !is_valid_lower_hex64(&record.provenance_blake3) {
        return Err(ReflectiveAblationError::new(
            E_WHY_PROVENANCE_HEX_INVALID,
            format!(
                "provenance_blake3 `{}` is not 64-char lowercase hex",
                record.provenance_blake3
            ),
        ));
    }
    let expected = compute_why_provenance_blake3(record);
    if !constant_time_str_eq(&expected, &record.provenance_blake3) {
        return Err(ReflectiveAblationError::new(
            E_WHY_PROVENANCE_DIGEST_MISMATCH,
            format!(
                "provenance_blake3 mismatch (expected `{expected}`, found `{}`)",
                record.provenance_blake3
            ),
        ));
    }
    verify_why_provenance_record(
        is_nonzero_lower_hex64(&record.spec_id),
        is_nonzero_lower_hex64(&record.provenance_blake3),
        record.copies,
        record.est_removable_non_ws_bytes,
        !record.motivating_friction.trim().is_empty(),
        !record.counterexample_if_removed.trim().is_empty(),
    )
    .map_err(|err| {
        let code = match err {
            CoreReflectiveError::ZeroSpecDigest | CoreReflectiveError::ZeroReceiptDigest => {
                E_WHY_PROVENANCE_HEX_INVALID
            }
            CoreReflectiveError::InsufficientCopies
            | CoreReflectiveError::NotStrictlySubtractive
            | CoreReflectiveError::MissingWhyEvidence
            | CoreReflectiveError::ZeroCalleeDigest
            | CoreReflectiveError::IrrelevantAblationCacheMiss
            | CoreReflectiveError::IrrelevantAblationLeanNotStripped
            | CoreReflectiveError::IrrelevantAblationOutputDiverged
            | CoreReflectiveError::RequiredDepTamperNotRejected
            | CoreReflectiveError::RequiredDepMissingNotRejected
            | CoreReflectiveError::DifferentialParityFailed
            | CoreReflectiveError::CtLevelDowngraded
            | CoreReflectiveError::StackBoundExceeded => E_WHY_PROVENANCE_EMPTY_FIELD,
        };
        ReflectiveAblationError::new(
            code,
            format!("Verus reflective_promotion_core rejected $ why provenance: {err:?}"),
        )
    })
}

/// Compute the canonical 64-char lowercase BLAKE3 digest for a [`DependencyCutAblationReceipt`].
///
/// Covers every field except `receipt_blake3` with explicit domain separation and
/// length-prefixed encoding (exhaustive destructuring, ZERO `..` wildcards).
///
/// ```
/// use noble_store_core::reflective_ablation::{
///     compute_ablation_receipt_blake3, verify_ablation_receipt_integrity,
///     DependencyCutAblationReceipt, STORE_ABLATION_RECEIPT_SCHEMA_V1,
/// };
///
/// let mut receipt = DependencyCutAblationReceipt {
///     schema: STORE_ABLATION_RECEIPT_SCHEMA_V1.to_string(),
///     kernel_name: "demo".to_string(),
///     spec_id: "c".repeat(64),
///     dependency_closure: vec!["spec:".to_string()],
///     cold_output_u64: 42,
///     irrelevant_ablation_cache_hit: true,
///     irrelevant_ablation_lean_stripped: true,
///     irrelevant_ablation_output_eq: true,
///     required_dep_tamper_rejected: true,
///     required_dep_missing_rejected: true,
///     required_dep_error_codes: vec!["E_STORE_BLOB_TAMPERED".to_string()],
///     invariant_holds: true,
///     receipt_blake3: String::new(),
/// };
/// receipt.receipt_blake3 = compute_ablation_receipt_blake3(&receipt);
/// assert!(verify_ablation_receipt_integrity(&receipt).is_ok());
/// ```
pub fn compute_ablation_receipt_blake3(receipt: &DependencyCutAblationReceipt) -> String {
    let DependencyCutAblationReceipt {
        schema,
        kernel_name,
        spec_id,
        dependency_closure,
        cold_output_u64,
        irrelevant_ablation_cache_hit,
        irrelevant_ablation_lean_stripped,
        irrelevant_ablation_output_eq,
        required_dep_tamper_rejected,
        required_dep_missing_rejected,
        required_dep_error_codes,
        invariant_holds,
        receipt_blake3: _,
    } = receipt;

    let mut hasher = blake3::Hasher::new();
    hasher.update(ABLATION_RECEIPT_DIGEST_DOMAIN);
    hash_len_prefixed_str(&mut hasher, schema);
    hash_len_prefixed_str(&mut hasher, kernel_name);
    hash_len_prefixed_str(&mut hasher, spec_id);
    hash_len_prefixed_str_slice(&mut hasher, dependency_closure);
    hasher.update(&cold_output_u64.to_le_bytes());
    hash_bool(&mut hasher, *irrelevant_ablation_cache_hit);
    hash_bool(&mut hasher, *irrelevant_ablation_lean_stripped);
    hash_bool(&mut hasher, *irrelevant_ablation_output_eq);
    hash_bool(&mut hasher, *required_dep_tamper_rejected);
    hash_bool(&mut hasher, *required_dep_missing_rejected);
    hash_len_prefixed_str_slice(&mut hasher, required_dep_error_codes);
    hash_bool(&mut hasher, *invariant_holds);
    hasher.finalize().to_hex().as_str().to_string()
}

/// Fail-closed integrity check for a [`DependencyCutAblationReceipt`], minting a
/// Verus-verified [`VerifiedDepCutAblationWitness`].
pub fn verify_ablation_receipt_integrity(
    receipt: &DependencyCutAblationReceipt,
) -> Result<VerifiedDepCutAblationWitness, ReflectiveAblationError> {
    if receipt.schema != STORE_ABLATION_RECEIPT_SCHEMA_V1 {
        return Err(ReflectiveAblationError::new(
            E_ABLATION_RECEIPT_INVALID,
            format!(
                "expected schema `{STORE_ABLATION_RECEIPT_SCHEMA_V1}`, got `{}`",
                receipt.schema
            ),
        ));
    }
    if !is_valid_lower_hex64(&receipt.spec_id) || !is_valid_lower_hex64(&receipt.receipt_blake3) {
        return Err(ReflectiveAblationError::new(
            E_ABLATION_RECEIPT_INVALID,
            "ablation receipt spec_id or receipt_blake3 is not valid 64-char lowercase hex",
        ));
    }
    let expected = compute_ablation_receipt_blake3(receipt);
    if !constant_time_str_eq(&expected, &receipt.receipt_blake3) {
        return Err(ReflectiveAblationError::new(
            E_ABLATION_RECEIPT_INVALID,
            format!(
                "receipt_blake3 mismatch (expected `{expected}`, found `{}`)",
                receipt.receipt_blake3
            ),
        ));
    }
    if !receipt.invariant_holds {
        return Err(ReflectiveAblationError::new(
            E_ABLATION_RECEIPT_INVALID,
            "ablation receipt invariant_holds is false",
        ));
    }
    verify_dependency_cut_ablation(
        is_nonzero_lower_hex64(&receipt.spec_id),
        is_nonzero_lower_hex64(&receipt.receipt_blake3),
        receipt.irrelevant_ablation_cache_hit,
        receipt.irrelevant_ablation_lean_stripped,
        receipt.irrelevant_ablation_output_eq,
        receipt.required_dep_tamper_rejected,
        receipt.required_dep_missing_rejected,
    )
    .map_err(|err| {
        ReflectiveAblationError::new(
            E_ABLATION_RECEIPT_INVALID,
            format!("Verus reflective_promotion_core rejected ablation receipt: {err:?}"),
        )
    })
}

/// Compute the canonical 64-char lowercase BLAKE3 digest for a [`ReflectiveDiscoveryReport`].
///
/// Covers every field except `report_blake3` with explicit domain separation and
/// length-prefixed encoding (exhaustive destructuring, ZERO `..` wildcards).
pub fn compute_reflection_report_blake3(report: &ReflectiveDiscoveryReport) -> String {
    let ReflectiveDiscoveryReport {
        schema,
        kernels_scanned,
        vein_used,
        disjoint_candidates_found,
        candidates,
        provenance_written,
        report_blake3: _,
    } = report;

    let mut hasher = blake3::Hasher::new();
    hasher.update(REFLECTION_REPORT_DIGEST_DOMAIN);
    hash_len_prefixed_str(&mut hasher, schema);
    hasher.update(&kernels_scanned.to_le_bytes());
    hash_bool(&mut hasher, *vein_used);
    hasher.update(&disjoint_candidates_found.to_le_bytes());
    let cand_len = u64::try_from(candidates.len()).unwrap_or(u64::MAX);
    hasher.update(&cand_len.to_le_bytes());
    for candidate in candidates {
        let StorePromotionCandidateRecord {
            spec_id,
            candidate_name,
            copies,
            est_removable_lines,
            est_removable_non_ws_bytes,
            match_kind,
            recommended_action,
            spans,
            provenance_path,
            provenance_blake3,
        } = candidate;
        hash_len_prefixed_str(&mut hasher, spec_id);
        hash_len_prefixed_str(&mut hasher, candidate_name);
        hasher.update(&copies.to_le_bytes());
        hasher.update(&est_removable_lines.to_le_bytes());
        hasher.update(&est_removable_non_ws_bytes.to_le_bytes());
        hash_len_prefixed_str(&mut hasher, match_kind);
        hash_len_prefixed_str(&mut hasher, recommended_action);
        let span_len = u64::try_from(spans.len()).unwrap_or(u64::MAX);
        hasher.update(&span_len.to_le_bytes());
        for span in spans {
            let StorePromotionCandidateSpan {
                file_path,
                symbol,
                start_line,
                end_line,
            } = span;
            hash_len_prefixed_str(&mut hasher, file_path);
            hash_len_prefixed_str(&mut hasher, symbol);
            hasher.update(&start_line.to_le_bytes());
            hasher.update(&end_line.to_le_bytes());
        }
        hash_len_prefixed_str(&mut hasher, provenance_path);
        hash_len_prefixed_str(&mut hasher, provenance_blake3);
    }
    hasher.update(&provenance_written.to_le_bytes());
    hasher.finalize().to_hex().as_str().to_string()
}

/// Compute the canonical 64-char lowercase BLAKE3 digest for a [`ReflectivePromotionReceipt`].
///
/// Covers every field except `receipt_blake3` with explicit domain separation and
/// length-prefixed encoding (exhaustive destructuring, ZERO `..` wildcards).
///
/// ```
/// use noble_store_core::reflective_ablation::{
///     compute_promotion_receipt_blake3, verify_promotion_receipt_integrity,
///     ReflectivePromotionReceipt, REFLECTIVE_PROMOTION_RECEIPT_SCHEMA_V1,
/// };
///
/// let mut receipt = ReflectivePromotionReceipt {
///     schema: REFLECTIVE_PROMOTION_RECEIPT_SCHEMA_V1.to_string(),
///     spec_id: "a".repeat(64),
///     callee_name: "noble_blake3_compress".to_string(),
///     callee_ssa_blake3: "b".repeat(64),
///     original_caller_path: "kernels/crypto/blake3_streaming_tree.nssa".to_string(),
///     promoted_caller_path: "kernels/crypto/blake3_streaming_tree_store.nssa".to_string(),
///     original_non_ws_bytes: 21489,
///     promoted_non_ws_bytes: 12114,
///     saved_non_ws_bytes: 9375,
///     original_lines: 1152,
///     promoted_lines: 644,
///     saved_lines: 508,
///     differential_vectors_checked: 13,
///     differential_parity_passed: true,
///     receipt_blake3: String::new(),
/// };
/// receipt.receipt_blake3 = compute_promotion_receipt_blake3(&receipt);
/// assert!(verify_promotion_receipt_integrity(&receipt).is_ok());
/// receipt.saved_non_ws_bytes = 9374;
/// assert!(verify_promotion_receipt_integrity(&receipt).is_err());
/// ```
pub fn compute_promotion_receipt_blake3(receipt: &ReflectivePromotionReceipt) -> String {
    let ReflectivePromotionReceipt {
        schema,
        spec_id,
        callee_name,
        callee_ssa_blake3,
        original_caller_path,
        promoted_caller_path,
        original_non_ws_bytes,
        promoted_non_ws_bytes,
        saved_non_ws_bytes,
        original_lines,
        promoted_lines,
        saved_lines,
        differential_vectors_checked,
        differential_parity_passed,
        receipt_blake3: _,
    } = receipt;

    let mut hasher = blake3::Hasher::new();
    hasher.update(PROMOTION_RECEIPT_DIGEST_DOMAIN);
    hash_len_prefixed_str(&mut hasher, schema);
    hash_len_prefixed_str(&mut hasher, spec_id);
    hash_len_prefixed_str(&mut hasher, callee_name);
    hash_len_prefixed_str(&mut hasher, callee_ssa_blake3);
    hash_len_prefixed_str(&mut hasher, original_caller_path);
    hash_len_prefixed_str(&mut hasher, promoted_caller_path);
    hasher.update(&original_non_ws_bytes.to_le_bytes());
    hasher.update(&promoted_non_ws_bytes.to_le_bytes());
    hasher.update(&saved_non_ws_bytes.to_le_bytes());
    hasher.update(&original_lines.to_le_bytes());
    hasher.update(&promoted_lines.to_le_bytes());
    hasher.update(&saved_lines.to_le_bytes());
    hasher.update(&differential_vectors_checked.to_le_bytes());
    hash_bool(&mut hasher, *differential_parity_passed);
    hasher.finalize().to_hex().as_str().to_string()
}

/// Fail-closed integrity check for a [`ReflectivePromotionReceipt`], minting a
/// Verus-verified [`VerifiedPromotionGainWitness`].
pub fn verify_promotion_receipt_integrity(
    receipt: &ReflectivePromotionReceipt,
) -> Result<VerifiedPromotionGainWitness, ReflectiveAblationError> {
    if receipt.schema != REFLECTIVE_PROMOTION_RECEIPT_SCHEMA_V1 {
        return Err(ReflectiveAblationError::new(
            E_PROMOTION_RECEIPT_SCHEMA_INVALID,
            format!(
                "expected schema `{REFLECTIVE_PROMOTION_RECEIPT_SCHEMA_V1}`, got `{}`",
                receipt.schema
            ),
        ));
    }
    if !is_valid_lower_hex64(&receipt.spec_id)
        || !is_valid_lower_hex64(&receipt.callee_ssa_blake3)
        || !is_valid_lower_hex64(&receipt.receipt_blake3)
    {
        return Err(ReflectiveAblationError::new(
            E_PROMOTION_RECEIPT_HEX_INVALID,
            "promotion receipt spec_id, callee_ssa_blake3, or receipt_blake3 is not valid 64-char lowercase hex",
        ));
    }
    if receipt.callee_name.trim().is_empty()
        || receipt.original_caller_path.trim().is_empty()
        || receipt.promoted_caller_path.trim().is_empty()
    {
        return Err(ReflectiveAblationError::new(
            E_PROMOTION_RECEIPT_EMPTY_FIELD,
            "promotion receipt contains an empty required text field",
        ));
    }
    let witness = verify_reflective_promotion_gain(
        is_nonzero_lower_hex64(&receipt.spec_id),
        is_nonzero_lower_hex64(&receipt.callee_ssa_blake3),
        is_nonzero_lower_hex64(&receipt.receipt_blake3),
        receipt.original_non_ws_bytes,
        receipt.promoted_non_ws_bytes,
        receipt.differential_vectors_checked > 0 && receipt.differential_parity_passed,
        0,
        0,
        0,
    )
    .map_err(|err| {
        let code = match err {
            CoreReflectiveError::ZeroSpecDigest
            | CoreReflectiveError::ZeroCalleeDigest
            | CoreReflectiveError::ZeroReceiptDigest => E_PROMOTION_RECEIPT_HEX_INVALID,
            CoreReflectiveError::DifferentialParityFailed => E_PROMOTION_RECEIPT_PARITY_FAILED,
            CoreReflectiveError::NotStrictlySubtractive
            | CoreReflectiveError::CtLevelDowngraded
            | CoreReflectiveError::StackBoundExceeded
            | CoreReflectiveError::IrrelevantAblationCacheMiss
            | CoreReflectiveError::IrrelevantAblationLeanNotStripped
            | CoreReflectiveError::IrrelevantAblationOutputDiverged
            | CoreReflectiveError::RequiredDepTamperNotRejected
            | CoreReflectiveError::RequiredDepMissingNotRejected
            | CoreReflectiveError::InsufficientCopies
            | CoreReflectiveError::MissingWhyEvidence => E_PROMOTION_RECEIPT_SAVINGS_INVALID,
        };
        ReflectiveAblationError::new(
            code,
            format!("Verus reflective_promotion_core rejected promotion receipt: {err:?}"),
        )
    })?;
    if receipt.saved_non_ws_bytes != witness.saved_non_ws_bytes()
        || receipt.promoted_lines > receipt.original_lines
        || receipt.saved_lines
            != receipt
                .original_lines
                .saturating_sub(receipt.promoted_lines)
    {
        return Err(ReflectiveAblationError::new(
            E_PROMOTION_RECEIPT_SAVINGS_INVALID,
            format!(
                "promotion receipt subtractive metrics invalid: orig={}B/{}L promoted={}B/{}L saved={}B/{}L",
                receipt.original_non_ws_bytes,
                receipt.original_lines,
                receipt.promoted_non_ws_bytes,
                receipt.promoted_lines,
                receipt.saved_non_ws_bytes,
                receipt.saved_lines
            ),
        ));
    }
    let expected = compute_promotion_receipt_blake3(receipt);
    if !constant_time_str_eq(&expected, &receipt.receipt_blake3) {
        return Err(ReflectiveAblationError::new(
            E_PROMOTION_RECEIPT_DIGEST_MISMATCH,
            format!(
                "receipt_blake3 mismatch (expected `{expected}`, found `{}`)",
                receipt.receipt_blake3
            ),
        ));
    }
    Ok(witness)
}
