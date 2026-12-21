#![forbid(unsafe_code)]
//! Wave 47 Shift-Left `.nssa` Fast-Guard & Valence Proof-Cache Bridge (`valence_bridge`).
//!
//! Pure, zero-I/O functional core providing:
//! 1. [`guard_nssa_source`]: `<5ms` shift-left structural guard and canonical alpha-normalized
//!    BLAKE3 kernel fingerprinter backed by the real Noble SSA parsers (`noble-ssa-ast`
//!    `parse_store_world_ssa` and `noble-ssa` `nssa_merkle::hash_nssa_source`), emitting
//!    `noble.guard-nssa.v1`.
//! 2. [`build_valence_cache_entry`], [`build_valence_receipt_from_npkg`],
//!    [`build_valence_receipt_from_evidence_json`], and [`export_valence_cache_for_nssa`]:
//!    canonical `valence.verification-receipt.v1` and `valence.verification-cache.v1` emitters
//!    whose `key_hash` matches `valence-core::proof_cache` bit-for-bit.
//!
//! Strict TCB Trust Boundary:
//! - NEVER fabricates `verdict: "verified"` for unverified inputs (`.nssa`-only exports,
//!   `.unpkg` containers, legacy `.npkg` v1/v2 containers, or unverified evidence JSON all emit
//!   `"unknown"` or `"refuted"`).
//! - ZERO `unsafe`, ZERO `#[allow(...)]`, ZERO `.unwrap()`/`.expect()` outside tests,
//!   ZERO `..` struct wildcards, deterministic `BTreeMap`/`BTreeSet` serialization.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use noble_lower::nssa_call_ir::{BuiltinCalleeKind as LowerBuiltinCalleeKind, CalleeRegistry};
use noble_lower::nssa_merkle::{hash_nssa_source, MerkleFnMeta};
use noble_lower::vc_cert_solver::{solve_farkas_lia, FarkasLiaProblem, VcSolveOutcome};
use noble_lower::vcgen_synth::synthesize_and_prove_nssa_fastvc_bundle;
use noble_ssa_ast::{
    parse_store_world_ssa, parse_store_world_ssa_with_resolver, AstError, Blake3Hex,
    BuiltinCalleeKind as AstBuiltinCalleeKind, CalleeLookup, ResolvedBuiltinCallee,
    ResolvedSwTarget,
};
use noble_verify_core::binary_delta_export::decode_binary_delta_export;
use noble_verify_core::npkg_core::{verify_npkg_structural_bytes, NPKG_MAGIC, NPKG_MAGIC_V2};
use noble_verify_core::npkg_v3_core::verify_npkg_v3_structural_bytes;
use noble_verify_core::pqc_lms::encode_hex;
use noble_verify_core::recipe::validate_blake3_hex64;
use noble_verify_core::vcgen_refine_pipeline::AnnotatedNssaSpec;
use serde::{Deserialize, Serialize};
use serde_json::Value;

use crate::workflow_cli::{is_unpkg_magic, verify_unpkg_structural_bytes};

/// Schema identifier for `<5ms` `.nssa` shift-left guard reports.
pub const GUARD_NSSA_SCHEMA_V1: &str = "noble.guard-nssa.v1";

/// Schema identifier for multi-file batch `guard-nssa` reports.
pub const GUARD_NSSA_BATCH_SCHEMA_V1: &str = "noble.guard-nssa-batch.v1";

/// Honest trust-role label for FastVC shift-left pre-checks (never admits execution).
pub const FASTVC_TRUST_ROLE: &str = "fastvc_static_precheck_only";

/// Maximum accepted size for a Valence verification cache JSON file (8 MiB).
pub const MAX_VALENCE_CACHE_BYTES: u64 = 8 * 1024 * 1024;

/// Schema identifier for RSI Loop #4 Valence distilled synthesis hints (`valence.distilled-hints.v1`).
pub const DISTILLED_HINTS_SCHEMA_V1: &str = "valence.distilled-hints.v1";

/// Honest trust-role label for distilled hints (strictly untrusted synthesis hints; NEVER admits execution).
pub const DISTILLED_HINT_TRUST_ROLE: &str = "untrusted_synthesis_hint";

/// Domain separator for deterministic distilled-hint content IDs.
pub const DISTILLED_HINT_ID_DOMAIN: &str = "valence.distilled-hint.id.v1";

/// Maximum accepted size for a serialized `valence.distilled-hints.v1` JSON file (4 MiB).
pub const MAX_DISTILLED_HINTS_BYTES: u64 = 4 * 1024 * 1024;

/// Hard capacity ceiling on entries inside a [`DistilledHintStore`].
pub const MAX_DISTILLED_HINTS_ENTRIES: usize = 4_096;

/// Hard ceiling on matched hints returned by a single [`lookup_distilled_hints_for_functions`] call.
pub const MAX_HINTS_PER_LOOKUP: usize = 64;

/// Hard byte ceiling on a single distilled hint string.
pub const MAX_HINT_TEXT_BYTES: usize = 1_024;

/// Hard ceiling on diagnostic codes tagged on a single distilled hint entry.
pub const MAX_DIAGNOSTIC_CODES_PER_HINT: usize = 32;

/// Domain separator for Valence content-addressed proof-cache keys
/// (matches `valence-core::proof_cache::PROOF_CACHE_KEY_DOMAIN`).
pub const PROOF_CACHE_KEY_DOMAIN: &str = "valence.proof-cache.key.v1";

/// Schema identifier for an individual cached Valence verification receipt.
pub const VERIFICATION_RECEIPT_SCHEMA: &str = "valence.verification-receipt.v1";

/// Schema identifier for a serialized Valence verification cache store.
pub const VERIFICATION_CACHE_SCHEMA: &str = "valence.verification-cache.v1";

/// Canonical `valence-core::proof_cache::VerificationKind::NobleNpkg` wire identifier.
pub const VERIFIER_KIND_NOBLE_NPKG: &str = "noble_npkg";

/// Default hover provenance badge for verified Noble `.npkg` v3 receipts.
pub const BADGE_NOBLE_NPKG_VERIFIED: &str = "✓ Noble .npkg v3 proved";
/// Default hover provenance badge for refuted Noble `.npkg` receipts.
pub const BADGE_NOBLE_NPKG_REFUTED: &str = "✗ Noble .npkg refuted";
/// Default hover provenance badge for unknown/unverified Noble `.npkg` receipts.
pub const BADGE_NOBLE_NPKG_UNKNOWN: &str = "? Noble .npkg unknown";

/// Hard upper bound for `.nssa` files accepted by `guard-nssa` and `noble_guard_nssa` (2 MiB).
pub const MAX_GUARD_NSSA_BYTES: u64 = 2 * 1024 * 1024;
/// Hard upper bound for evidence JSON files accepted by `valence-export` (4 MiB).
pub const MAX_VALENCE_EVIDENCE_BYTES: u64 = 4 * 1024 * 1024;

/// 8-byte wire magic for `.npkg` v3 proof-carrying containers.
pub const NPKG_MAGIC_V3: [u8; 8] = *b"NPKG\x03\x00\x00\x00";
/// Canonical `.npkg` v3 verification depth constant (`SPEC_VERIFIED`).
pub const NPKG_V3_DEPTH_SPEC_VERIFIED: u32 = 3;

/// Structured fail-closed error returned by `valence_bridge` builders.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ValenceBridgeError {
    pub code: &'static str,
    pub message: String,
}

impl ValenceBridgeError {
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

impl fmt::Display for ValenceBridgeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl std::error::Error for ValenceBridgeError {}

/// Function metadata and canonical content-addressed hash emitted by [`guard_nssa_source`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct NssaGuardedFunction {
    pub name: String,
    pub canonical_fn_blake3: String,
    pub has_precondition: bool,
    pub param_count: usize,
}

/// Structured diagnostic emitted by [`guard_nssa_source`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct NssaGuardDiagnostic {
    pub code: String,
    pub severity: String,
    pub line: usize,
    pub message: String,
}

/// Structured FastVC diagnostic emitted by [`run_fastvc_precheck`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct FastVcDiagnostic {
    pub code: String,
    pub severity: String,
    pub function: String,
    pub line: usize,
    pub message: String,
    pub hint: String,
}

/// Deterministic `<50 ms` FastVC shift-left pre-check report (strictly preflight; never admits execution).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct FastVcReport {
    pub ok: bool,
    pub trust_role: String,
    pub execution_admitted: bool,
    pub spec_verified: bool,
    pub solver_status: String,
    pub proved_obligations: usize,
    pub verus_checked_certs: usize,
    pub bundle_blake3: Option<String>,
    pub ct_policy_declared: bool,
    pub ct_hazard_count: usize,
    pub bounds_error_count: usize,
    pub overflow_hazard_count: usize,
    pub missing_invariant_count: usize,
    pub diagnostics: Vec<FastVcDiagnostic>,
}

/// Per-function Valence verification cache lookup result for early-cutoff reporting.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ValenceCacheFunctionLookup {
    pub function: String,
    pub canonical_fn_blake3: String,
    pub cache_hit: bool,
    pub verdict: ValenceVerdict,
    pub key_hash: Option<String>,
    pub proof_artifact_hash: Option<String>,
    pub contract_hash: Option<String>,
    pub policy_hash: Option<String>,
    pub provenance_badge: String,
}

/// Aggregate Valence verification cache lookup report attached when `--cache` is supplied.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ValenceCacheLookupReport {
    pub cache_schema: String,
    pub total_functions: usize,
    pub hit_count: usize,
    pub miss_count: usize,
    pub early_cutoff_eligible: bool,
    pub execution_admitted: bool,
    pub lookups: Vec<ValenceCacheFunctionLookup>,
}

/// Category of an untrusted synthesis hint distilled from a prior verified proof.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum DistilledHintKind {
    LoopInvariant,
    BoundsGuard,
    LeanTactic,
    CtMasking,
    Precondition,
}

impl DistilledHintKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::LoopInvariant => "loop_invariant",
            Self::BoundsGuard => "bounds_guard",
            Self::LeanTactic => "lean_tactic",
            Self::CtMasking => "ct_masking",
            Self::Precondition => "precondition",
        }
    }
}

/// Canonical untrusted synthesis hint entry inside `valence.distilled-hints.v1`.
///
/// Strict TCB boundary: this is NEVER a proof witness (`trust_role == "untrusted_synthesis_hint"`,
/// `execution_admitted == false` enforced fail-closed by [`Self::validate`]).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DistilledHintEntry {
    pub hint_id: String,
    pub canonical_fn_blake3: String,
    pub function_name: String,
    pub kind: DistilledHintKind,
    pub diagnostic_codes: BTreeSet<String>,
    pub hint_text: String,
    pub source_proof_hash: Option<String>,
    pub trust_role: String,
    pub execution_admitted: bool,
    pub observed_success_count: u64,
}

impl DistilledHintEntry {
    /// Validate every field exhaustively (zero `..` wildcards) and enforce untrusted-hint posture.
    pub fn validate(&self) -> Result<(), ValenceBridgeError> {
        let Self {
            hint_id,
            canonical_fn_blake3,
            function_name,
            kind,
            diagnostic_codes,
            hint_text,
            source_proof_hash,
            trust_role,
            execution_admitted,
            observed_success_count,
        } = self;

        if trust_role != DISTILLED_HINT_TRUST_ROLE {
            return Err(ValenceBridgeError::new(
                "E_VALENCE_HINT_INVALID_TRUST_ROLE",
                format!(
                    "distilled hint trust_role `{trust_role}` must equal `{DISTILLED_HINT_TRUST_ROLE}`"
                ),
            ));
        }
        if *execution_admitted {
            return Err(ValenceBridgeError::new(
                "E_VALENCE_HINT_ADMISSION_FORBIDDEN",
                "distilled synthesis hints MUST NEVER set execution_admitted=true",
            ));
        }
        check_digest("hint_id", hint_id)?;
        check_digest("canonical_fn_blake3", canonical_fn_blake3)?;
        if let Some(proof_hex) = source_proof_hash {
            check_digest("source_proof_hash", proof_hex)?;
        }
        if function_name.trim().is_empty() {
            return Err(ValenceBridgeError::new(
                "E_VALENCE_HINT_EMPTY_FIELD",
                "distilled hint `function_name` must not be empty",
            ));
        }
        if hint_text.trim().is_empty() || hint_text.len() > MAX_HINT_TEXT_BYTES {
            return Err(ValenceBridgeError::new(
                "E_VALENCE_HINT_INVALID_TEXT",
                format!(
                    "distilled hint `hint_text` length {} must be in 1..={MAX_HINT_TEXT_BYTES}",
                    hint_text.len()
                ),
            ));
        }
        if diagnostic_codes.len() > MAX_DIAGNOSTIC_CODES_PER_HINT {
            return Err(ValenceBridgeError::new(
                "E_VALENCE_HINT_CAPACITY",
                format!(
                    "distilled hint has {} diagnostic_codes (cap {MAX_DIAGNOSTIC_CODES_PER_HINT})",
                    diagnostic_codes.len()
                ),
            ));
        }
        for code in diagnostic_codes {
            if code.trim().is_empty() {
                return Err(ValenceBridgeError::new(
                    "E_VALENCE_HINT_EMPTY_FIELD",
                    "distilled hint `diagnostic_codes` must not contain empty entries",
                ));
            }
        }
        if *observed_success_count == 0 {
            return Err(ValenceBridgeError::new(
                "E_VALENCE_HINT_ZERO_SUCCESS",
                "distilled hint `observed_success_count` must be >= 1",
            ));
        }
        let expected_id = compute_distilled_hint_id(canonical_fn_blake3, *kind, hint_text);
        if hint_id != &expected_id {
            return Err(ValenceBridgeError::new(
                "E_VALENCE_HINT_ID_MISMATCH",
                format!("distilled hint_id mismatch: expected `{expected_id}`, found `{hint_id}`"),
            ));
        }
        Ok(())
    }
}

/// Bounded deterministic `valence.distilled-hints.v1` feedback cache store.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DistilledHintStore {
    pub schema: String,
    pub trust_role: String,
    pub execution_admitted: bool,
    pub max_entries: usize,
    pub entries: BTreeMap<String, DistilledHintEntry>,
}

impl DistilledHintStore {
    #[must_use]
    pub fn new() -> Self {
        Self {
            schema: DISTILLED_HINTS_SCHEMA_V1.to_string(),
            trust_role: DISTILLED_HINT_TRUST_ROLE.to_string(),
            execution_admitted: false,
            max_entries: MAX_DISTILLED_HINTS_ENTRIES,
            entries: BTreeMap::new(),
        }
    }

    pub fn with_capacity_limit(max_entries: usize) -> Result<Self, ValenceBridgeError> {
        if max_entries == 0 || max_entries > MAX_DISTILLED_HINTS_ENTRIES {
            return Err(ValenceBridgeError::new(
                "E_VALENCE_HINT_CAPACITY",
                format!(
                    "distilled hint store max_entries {max_entries} must be in 1..={MAX_DISTILLED_HINTS_ENTRIES}"
                ),
            ));
        }
        Ok(Self {
            schema: DISTILLED_HINTS_SCHEMA_V1.to_string(),
            trust_role: DISTILLED_HINT_TRUST_ROLE.to_string(),
            execution_admitted: false,
            max_entries,
            entries: BTreeMap::new(),
        })
    }

    /// Validate schema, trust role, capacity bounds, and every entry exhaustively.
    pub fn validate(&self) -> Result<(), ValenceBridgeError> {
        let Self {
            schema,
            trust_role,
            execution_admitted,
            max_entries,
            entries,
        } = self;

        if schema != DISTILLED_HINTS_SCHEMA_V1 {
            return Err(ValenceBridgeError::new(
                "E_VALENCE_HINT_INVALID_SCHEMA",
                format!(
                    "invalid distilled hints schema `{schema}`; expected `{DISTILLED_HINTS_SCHEMA_V1}`"
                ),
            ));
        }
        if trust_role != DISTILLED_HINT_TRUST_ROLE {
            return Err(ValenceBridgeError::new(
                "E_VALENCE_HINT_INVALID_TRUST_ROLE",
                format!(
                    "distilled hint store trust_role `{trust_role}` must equal `{DISTILLED_HINT_TRUST_ROLE}`"
                ),
            ));
        }
        if *execution_admitted {
            return Err(ValenceBridgeError::new(
                "E_VALENCE_HINT_ADMISSION_FORBIDDEN",
                "distilled hint store MUST NEVER set execution_admitted=true",
            ));
        }
        if *max_entries == 0 || *max_entries > MAX_DISTILLED_HINTS_ENTRIES {
            return Err(ValenceBridgeError::new(
                "E_VALENCE_HINT_CAPACITY",
                format!(
                    "distilled hint store max_entries {max_entries} must be in 1..={MAX_DISTILLED_HINTS_ENTRIES}"
                ),
            ));
        }
        if entries.len() > *max_entries {
            return Err(ValenceBridgeError::new(
                "E_VALENCE_HINT_CAPACITY",
                format!(
                    "distilled hint store entry count {} exceeds max_entries {max_entries}",
                    entries.len()
                ),
            ));
        }
        for (map_key, entry) in entries {
            entry.validate()?;
            if map_key != &entry.hint_id {
                return Err(ValenceBridgeError::new(
                    "E_VALENCE_HINT_ID_MISMATCH",
                    format!(
                        "distilled hint map key `{map_key}` does not match entry hint_id `{}`",
                        entry.hint_id
                    ),
                ));
            }
        }
        Ok(())
    }

    /// Ingest a distilled synthesis hint into the bounded store (upserting & incrementing
    /// `observed_success_count` if already present, or failing closed when capacity is full).
    pub fn ingest_hint(
        &mut self,
        canonical_fn_blake3: &str,
        function_name: &str,
        kind: DistilledHintKind,
        diagnostic_codes: BTreeSet<String>,
        hint_text: &str,
        source_proof_hash: Option<String>,
    ) -> Result<DistilledHintEntry, ValenceBridgeError> {
        self.validate()?;
        check_digest("canonical_fn_blake3", canonical_fn_blake3)?;
        if let Some(ref proof_hex) = source_proof_hash {
            check_digest("source_proof_hash", proof_hex)?;
        }
        let hint_id = compute_distilled_hint_id(canonical_fn_blake3, kind, hint_text);

        if let Some(existing) = self.entries.get_mut(&hint_id) {
            for code in diagnostic_codes {
                if existing.diagnostic_codes.len() >= MAX_DIAGNOSTIC_CODES_PER_HINT {
                    break;
                }
                if !code.trim().is_empty() {
                    existing.diagnostic_codes.insert(code);
                }
            }
            if existing.source_proof_hash.is_none() && source_proof_hash.is_some() {
                existing.source_proof_hash = source_proof_hash;
            }
            existing.observed_success_count = existing.observed_success_count.saturating_add(1);
            let cloned = existing.clone();
            cloned.validate()?;
            return Ok(cloned);
        }

        if self.entries.len() >= self.max_entries {
            return Err(ValenceBridgeError::new(
                "E_VALENCE_HINT_CAPACITY",
                format!(
                    "distilled hint store reached bounded capacity ({} entries)",
                    self.max_entries
                ),
            ));
        }

        let entry = DistilledHintEntry {
            hint_id: hint_id.clone(),
            canonical_fn_blake3: canonical_fn_blake3.to_string(),
            function_name: function_name.trim().to_string(),
            kind,
            diagnostic_codes,
            hint_text: hint_text.to_string(),
            source_proof_hash,
            trust_role: DISTILLED_HINT_TRUST_ROLE.to_string(),
            execution_admitted: false,
            observed_success_count: 1,
        };
        entry.validate()?;
        self.entries.insert(hint_id, entry.clone());
        Ok(entry)
    }

    /// Ingest feedback distilled from a validated `ValenceVerdict::Verified` receipt.
    ///
    /// Fails closed if the receipt is not `Verified` or lacks a canonical `proof_artifact_hash`.
    pub fn ingest_feedback_from_verified_receipt(
        &mut self,
        receipt: &ValenceVerificationReceipt,
        function_name: &str,
        kind: DistilledHintKind,
        diagnostic_codes: BTreeSet<String>,
        hint_text: &str,
    ) -> Result<DistilledHintEntry, ValenceBridgeError> {
        receipt.validate()?;
        if receipt.verdict != ValenceVerdict::Verified || receipt.proof_artifact_hash.is_none() {
            return Err(ValenceBridgeError::new(
                "E_VALENCE_HINT_UNVERIFIED_SOURCE",
                "only verified receipts with a canonical proof_artifact_hash may feed distilled hints",
            ));
        }
        self.ingest_hint(
            &receipt.canonical_fn_blake3,
            function_name,
            kind,
            diagnostic_codes,
            hint_text,
            receipt.proof_artifact_hash.clone(),
        )
    }
}

impl Default for DistilledHintStore {
    fn default() -> Self {
        Self::new()
    }
}

/// Single matched distilled hint surfaced during `guard-nssa --hints` or `build-verified --hints`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct DistilledHintMatch {
    pub hint_id: String,
    pub function_name: String,
    pub match_basis: String,
    pub kind: DistilledHintKind,
    pub hint_text: String,
    pub source_proof_hash: Option<String>,
    pub observed_success_count: u64,
    pub trust_role: String,
    pub execution_admitted: bool,
}

/// Aggregate distilled-hint lookup report attached when `--hints` is supplied.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct DistilledHintsLookupReport {
    pub hints_schema: String,
    pub trust_role: String,
    pub execution_admitted: bool,
    pub matched_count: usize,
    pub matches: Vec<DistilledHintMatch>,
}

/// Canonical `<5ms` shift-left guard report (`noble.guard-nssa.v1`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct NssaGuardReport {
    pub schema: String,
    pub ok: bool,
    pub file: String,
    pub functions: Vec<NssaGuardedFunction>,
    pub diagnostics: Vec<NssaGuardDiagnostic>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub fastvc: Option<FastVcReport>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub cache: Option<ValenceCacheLookupReport>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub distilled_hints: Option<DistilledHintsLookupReport>,
}

/// Verification verdict matching `valence-core::proof_cache::VerificationVerdict`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ValenceVerdict {
    Verified,
    Refuted,
    Unknown,
}

impl ValenceVerdict {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Verified => "verified",
            Self::Refuted => "refuted",
            Self::Unknown => "unknown",
        }
    }

    pub const fn noble_npkg_badge(self) -> &'static str {
        match self {
            Self::Verified => BADGE_NOBLE_NPKG_VERIFIED,
            Self::Refuted => BADGE_NOBLE_NPKG_REFUTED,
            Self::Unknown => BADGE_NOBLE_NPKG_UNKNOWN,
        }
    }
}

/// Canonical `valence.verification-receipt.v1` payload compatible with
/// `valence_core::proof_cache::CachedVerificationReceipt` (`#[serde(deny_unknown_fields)]`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ValenceVerificationReceipt {
    pub schema: String,
    pub key_hash: String,
    pub canonical_fn_blake3: String,
    pub contract_hash: String,
    pub policy_hash: String,
    pub verifier_kind: String,
    pub verifier_version: String,
    pub verdict: ValenceVerdict,
    pub proof_artifact_hash: Option<String>,
    pub provenance_badge: String,
    pub observed_repos: BTreeSet<String>,
}

impl ValenceVerificationReceipt {
    /// Validate schema, canonical lowercase 64-hex BLAKE3 digests, `key_hash` recomputation,
    /// and strict TCB provenance invariants.
    pub fn validate(&self) -> Result<(), ValenceBridgeError> {
        let Self {
            schema,
            key_hash,
            canonical_fn_blake3,
            contract_hash,
            policy_hash,
            verifier_kind,
            verifier_version,
            verdict,
            proof_artifact_hash,
            provenance_badge,
            observed_repos,
        } = self;

        if schema != VERIFICATION_RECEIPT_SCHEMA {
            return Err(ValenceBridgeError::new(
                "E_VALENCE_INVALID_SCHEMA",
                format!(
                    "invalid receipt schema `{schema}`; expected `{VERIFICATION_RECEIPT_SCHEMA}`"
                ),
            ));
        }
        check_digest("canonical_fn_blake3", canonical_fn_blake3)?;
        check_digest("contract_hash", contract_hash)?;
        check_digest("policy_hash", policy_hash)?;
        check_digest("key_hash", key_hash)?;

        if verifier_kind != VERIFIER_KIND_NOBLE_NPKG {
            return Err(ValenceBridgeError::new(
                "E_VALENCE_INVALID_KIND",
                format!(
                    "invalid verifier_kind `{verifier_kind}`; expected `{VERIFIER_KIND_NOBLE_NPKG}`"
                ),
            ));
        }
        let expected_key_hash = compute_valence_key_hash(
            canonical_fn_blake3,
            contract_hash,
            policy_hash,
            verifier_kind,
        );
        if key_hash != &expected_key_hash {
            return Err(ValenceBridgeError::new(
                "E_VALENCE_KEY_HASH_MISMATCH",
                format!(
                    "receipt key_hash mismatch: expected `{expected_key_hash}`, found `{key_hash}`"
                ),
            ));
        }
        if verifier_version.trim().is_empty() {
            return Err(ValenceBridgeError::new(
                "E_VALENCE_EMPTY_FIELD",
                "field `verifier_version` must not be empty",
            ));
        }
        if let Some(proof_hex) = proof_artifact_hash {
            check_digest("proof_artifact_hash", proof_hex)?;
        } else if *verdict == ValenceVerdict::Verified {
            return Err(ValenceBridgeError::new(
                "E_VALENCE_UNVERIFIED_RECEIPT",
                "verdict `verified` requires a canonical 64-hex `proof_artifact_hash`",
            ));
        }
        if provenance_badge.trim().is_empty() {
            return Err(ValenceBridgeError::new(
                "E_VALENCE_EMPTY_FIELD",
                "field `provenance_badge` must not be empty",
            ));
        }
        for repo in observed_repos {
            if repo.trim().is_empty() {
                return Err(ValenceBridgeError::new(
                    "E_VALENCE_EMPTY_FIELD",
                    "field `observed_repos` must not contain empty repository names",
                ));
            }
        }
        Ok(())
    }
}

/// Canonical `valence.verification-cache.v1` store compatible with
/// `valence_core::proof_cache::VerificationCacheStore` (`#[serde(deny_unknown_fields)]`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ValenceVerificationCache {
    pub schema: String,
    pub entries: BTreeMap<String, ValenceVerificationReceipt>,
}

impl ValenceVerificationCache {
    pub fn new() -> Self {
        Self {
            schema: VERIFICATION_CACHE_SCHEMA.to_string(),
            entries: BTreeMap::new(),
        }
    }

    pub fn validate(&self) -> Result<(), ValenceBridgeError> {
        let Self { schema, entries } = self;
        if schema != VERIFICATION_CACHE_SCHEMA {
            return Err(ValenceBridgeError::new(
                "E_VALENCE_INVALID_SCHEMA",
                format!("invalid cache schema `{schema}`; expected `{VERIFICATION_CACHE_SCHEMA}`"),
            ));
        }
        for (map_key, receipt) in entries {
            receipt.validate()?;
            if map_key != &receipt.key_hash {
                return Err(ValenceBridgeError::new(
                    "E_VALENCE_KEY_HASH_MISMATCH",
                    format!(
                        "cache entry key `{map_key}` does not match receipt key_hash `{}`",
                        receipt.key_hash
                    ),
                ));
            }
        }
        Ok(())
    }
}

impl Default for ValenceVerificationCache {
    fn default() -> Self {
        Self::new()
    }
}

fn check_digest(field: &str, value: &str) -> Result<(), ValenceBridgeError> {
    validate_blake3_hex64(value, field).map_err(|err| {
        ValenceBridgeError::new(
            "E_VALENCE_INVALID_DIGEST",
            format!("field `{field}` must be a canonical lowercase 64-hex BLAKE3 digest: {err}"),
        )
    })
}

fn hash_length_prefixed(hasher: &mut blake3::Hasher, bytes: &[u8]) {
    let len = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
    hasher.update(&len.to_le_bytes());
    hasher.update(bytes);
}

/// Compute the deterministic Valence proof-cache `key_hash` matching
/// `valence_core::proof_cache::VerificationReceiptKey::compute_key_hash` bit-for-bit:
///
/// `BLAKE3(len+domain || len+canonical_fn_blake3 || len+contract_hash || len+policy_hash || len+verifier_kind)`
/// where every `len` is a little-endian `u64` byte length.
#[must_use]
pub fn compute_valence_key_hash(
    canonical_fn_blake3: &str,
    contract_hash: &str,
    policy_hash: &str,
    verifier_kind: &str,
) -> String {
    let mut hasher = blake3::Hasher::new();
    hash_length_prefixed(&mut hasher, PROOF_CACHE_KEY_DOMAIN.as_bytes());
    hash_length_prefixed(&mut hasher, canonical_fn_blake3.as_bytes());
    hash_length_prefixed(&mut hasher, contract_hash.as_bytes());
    hash_length_prefixed(&mut hasher, policy_hash.as_bytes());
    hash_length_prefixed(&mut hasher, verifier_kind.as_bytes());
    hasher.finalize().to_hex().to_string()
}

/// Compute the deterministic content-addressed `hint_id` for a `valence.distilled-hints.v1` entry.
#[must_use]
pub fn compute_distilled_hint_id(
    canonical_fn_blake3: &str,
    kind: DistilledHintKind,
    hint_text: &str,
) -> String {
    let mut hasher = blake3::Hasher::new();
    hash_length_prefixed(&mut hasher, DISTILLED_HINT_ID_DOMAIN.as_bytes());
    hash_length_prefixed(&mut hasher, canonical_fn_blake3.as_bytes());
    hash_length_prefixed(&mut hasher, kind.as_str().as_bytes());
    hash_length_prefixed(&mut hasher, hint_text.as_bytes());
    hasher.finalize().to_hex().to_string()
}

fn strip_line_comment(raw: &str) -> &str {
    match raw.find("//") {
        Some(idx) => &raw[..idx],
        None => raw,
    }
}

fn scan_store_world_fn_header(source: &str) -> (usize, bool, bool) {
    let mut has_pre = false;
    let mut fn_line = 1usize;
    let mut has_buffer_param = false;

    for (idx, raw) in source.lines().enumerate() {
        let trimmed = strip_line_comment(raw).trim();
        if trimmed.is_empty() {
            continue;
        }
        if trimmed.starts_with("@pre ") || trimmed == "@pre" {
            has_pre = true;
            continue;
        }
        if let Some(rest) = trimmed.strip_prefix("fn ") {
            fn_line = idx.saturating_add(1);
            if let (Some(open), Some(close)) = (rest.find('('), rest.find(')')) {
                if close > open {
                    let params = &rest[open.saturating_add(1)..close];
                    for raw_param in params.split(',') {
                        let p = raw_param.trim();
                        if p.starts_with("buf.u8 ") || p.starts_with("buf ") {
                            has_buffer_param = true;
                            break;
                        }
                    }
                }
            }
            break;
        }
    }

    (fn_line, has_pre, has_buffer_param)
}

fn extract_line_number(message: &str) -> Option<usize> {
    for needle in ["line ", "(line "] {
        if let Some(pos) = message.find(needle) {
            let after = &message[pos + needle.len()..];
            let digits: String = after.chars().take_while(|c| c.is_ascii_digit()).collect();
            if let Ok(line) = digits.parse::<usize>() {
                if line > 0 {
                    return Some(line);
                }
            }
        }
    }
    None
}

fn detect_forbidden_construct_line(source: &str) -> Option<(usize, &'static str, &'static str)> {
    for (idx, raw) in source.lines().enumerate() {
        let clean = strip_line_comment(raw).trim();
        if clean.is_empty() {
            continue;
        }
        let line_no = idx.saturating_add(1);
        if clean.starts_with("while ")
            || clean == "while"
            || clean.starts_with("loop ")
            || clean == "loop{"
            || clean == "loop {"
        {
            return Some((
                line_no,
                "E_NSSA_UNBOUNDED_LOOP",
                "unbounded `while`/`loop` construct is forbidden in Noble SSA (use bounded `for %i in 0..%n`)",
            ));
        }
        if clean.contains("unsafe") || clean.contains("call_indirect") {
            return Some((
                line_no,
                "E_NSSA_FORBIDDEN_CONSTRUCT",
                "forbidden low-level construct (`unsafe`/`call_indirect`) detected in Noble SSA",
            ));
        }
    }
    None
}

fn source_looks_multi_function_or_typed_module(source: &str) -> bool {
    let mut fn_count = 0usize;
    for raw in source.lines() {
        let clean = strip_line_comment(raw).trim();
        if clean.starts_with("struct ")
            || clean.starts_with("unique struct ")
            || clean.starts_with("enum ")
            || clean.starts_with("unique enum ")
        {
            return true;
        }
        if clean.starts_with("fn ") {
            fn_count = fn_count.saturating_add(1);
            if fn_count > 1 {
                return true;
            }
        }
    }
    false
}

fn source_has_vcgen_annotations(source: &str) -> bool {
    source.lines().any(|raw| {
        let clean = strip_line_comment(raw).trim();
        clean.starts_with("@post ")
            || clean == "@post"
            || clean.starts_with("@inv ")
            || clean == "@inv"
            || clean.starts_with("@decreases ")
            || clean == "@decreases"
            || clean.starts_with("@bound ")
            || clean == "@bound"
            || clean.starts_with("@requires ")
            || clean == "@requires"
    })
}

struct BuiltinCalleeAdapter<'a>(&'a CalleeRegistry);

impl CalleeLookup for BuiltinCalleeAdapter<'_> {
    fn resolve_builtin(
        &self,
        hash_selector: &str,
        arity: usize,
        callee_idx: usize,
    ) -> Result<ResolvedBuiltinCallee, AstError> {
        let rec = self
            .0
            .resolve_by_name_or_hash(hash_selector)
            .map_err(|e| AstError::new(e.code, e.message))?;
        if rec.arity != arity {
            return Err(AstError::new(
                "E_CALL_ARITY_MISMATCH",
                format!(
                    "built-in callee `{}` expects {} args, got {arity}",
                    rec.canonical_name, rec.arity
                ),
            ));
        }
        let kind = match rec.builtin_kind() {
            Some(LowerBuiltinCalleeKind::Fnv1aHashU8) => AstBuiltinCalleeKind::Fnv1aHashU8,
            Some(LowerBuiltinCalleeKind::BytesEqAvx512) => AstBuiltinCalleeKind::BytesEqAvx512,
            Some(LowerBuiltinCalleeKind::Rfc1071CksumU8) => AstBuiltinCalleeKind::Rfc1071CksumU8,
            Some(LowerBuiltinCalleeKind::RespIndexLfAvx512) => {
                AstBuiltinCalleeKind::RespIndexLfAvx512
            }
            Some(LowerBuiltinCalleeKind::K1BaseScalar) => AstBuiltinCalleeKind::K1BaseScalar,
            Some(LowerBuiltinCalleeKind::K1FastBitmask) => AstBuiltinCalleeKind::K1FastBitmask,
            Some(LowerBuiltinCalleeKind::K1Avx2Lut) => AstBuiltinCalleeKind::K1Avx2Lut,
            None => {
                return Err(AstError::new(
                    "E_CALL_UNKNOWN_HASH",
                    format!("callee `{}` is not a built-in proved kernel", rec.canonical_name),
                ));
            }
        };
        let ssa_blake3 = Blake3Hex::parse(rec.ssa_blake3.as_str())?;
        let raw_text_blake3 = Blake3Hex::parse(rec.raw_text_blake3.as_str())?;
        Ok(ResolvedBuiltinCallee {
            callee_idx,
            builtin_kind: kind,
            canonical_name: rec.canonical_name.clone(),
            arity: rec.arity,
            static_stack_bytes: rec.static_stack_bytes,
            ssa_blake3,
            raw_text_blake3,
        })
    }

    fn resolve_sw(
        &self,
        hash_selector: &str,
        _arity: usize,
        _callee_idx: usize,
    ) -> Result<ResolvedSwTarget, AstError> {
        Err(AstError::new(
            "E_SW_CALLEE_UNKNOWN_HASH",
            format!("no StoreWorld callee resolver configured for `#{hash_selector}`"),
        ))
    }
}

fn strip_requires_lines(source: &str) -> String {
    let mut out = String::with_capacity(source.len());
    for raw in source.lines() {
        let clean = strip_line_comment(raw).trim();
        if clean.starts_with("@requires ") || clean == "@requires" {
            continue;
        }
        out.push_str(raw);
        out.push('\n');
    }
    out
}

/// Run the `<5ms` shift-left structural guard and canonical BLAKE3 kernel fingerprinter on `.nssa`
/// source text.
///
/// Uses the real Noble SSA parsers (`noble-ssa-ast::parse_store_world_ssa` / built-in proved callee
/// registry for single-function `StoreWorld` kernels and `noble-ssa::nssa_merkle::hash_nssa_source`
/// for multi-function modules). Fails closed (`ok: false`) on any syntax, validation, or
/// definite-assignment error. Canonical function hashes are independent of filename, comments,
/// whitespace, variable names, and function names.
#[must_use]
pub fn guard_nssa_source(path: &str, source: &str) -> NssaGuardReport {
    let has_code = source
        .lines()
        .any(|line| !strip_line_comment(line).trim().is_empty());
    if !has_code {
        return NssaGuardReport {
            schema: GUARD_NSSA_SCHEMA_V1.to_string(),
            ok: false,
            file: path.to_string(),
            functions: Vec::new(),
            diagnostics: vec![NssaGuardDiagnostic {
                code: "E_NSSA_EMPTY".to_string(),
                severity: "error".to_string(),
                line: 1,
                message: "empty .nssa source (no function definitions found)".to_string(),
            }],
            fastvc: None,
            cache: None,
            distilled_hints: None,
        };
    }

    let exec_source_owned = if source_has_vcgen_annotations(source) {
        Some(AnnotatedNssaSpec::extract_executable_nssa(&strip_requires_lines(source)))
    } else {
        None
    };
    let exec_source = exec_source_owned.as_deref().unwrap_or(source);

    let sw_err = match parse_store_world_ssa(exec_source) {
        Ok(program) => {
            let (fn_line, has_pre, has_buffer_param) = scan_store_world_fn_header(source);
            let mut diagnostics = Vec::new();
            if has_buffer_param && !has_pre {
                diagnostics.push(NssaGuardDiagnostic {
                    code: "W_NSSA_MISSING_PRECONDITION".to_string(),
                    severity: "warning".to_string(),
                    line: fn_line,
                    message: format!(
                        "buffer-parameter kernel `{}` is missing `@pre` bounds preconditions",
                        program.fn_name()
                    ),
                });
            }
            let guarded_fn = NssaGuardedFunction {
                name: program.fn_name().to_string(),
                canonical_fn_blake3: program.ssa_blake3().to_string(),
                has_precondition: has_pre,
                param_count: program.arity(),
            };
            return NssaGuardReport {
                schema: GUARD_NSSA_SCHEMA_V1.to_string(),
                ok: true,
                file: path.to_string(),
                functions: vec![guarded_fn],
                diagnostics,
                fastvc: None,
                cache: None,
                distilled_hints: None,
            };
        }
        Err(err) => {
            if err.code == "E_CALL_UNKNOWN_HASH" {
                let registry = CalleeRegistry::with_builtin_proved_kernels();
                let adapter = BuiltinCalleeAdapter(&registry);
                if let Ok(program) = parse_store_world_ssa_with_resolver(exec_source, &adapter) {
                    let (fn_line, has_pre, has_buffer_param) = scan_store_world_fn_header(source);
                    let mut diagnostics = Vec::new();
                    if has_buffer_param && !has_pre {
                        diagnostics.push(NssaGuardDiagnostic {
                            code: "W_NSSA_MISSING_PRECONDITION".to_string(),
                            severity: "warning".to_string(),
                            line: fn_line,
                            message: format!(
                                "buffer-parameter kernel `{}` is missing `@pre` bounds preconditions",
                                program.fn_name()
                            ),
                        });
                    }
                    let guarded_fn = NssaGuardedFunction {
                        name: program.fn_name().to_string(),
                        canonical_fn_blake3: program.ssa_blake3().to_string(),
                        has_precondition: has_pre,
                        param_count: program.arity(),
                    };
                    return NssaGuardReport {
                        schema: GUARD_NSSA_SCHEMA_V1.to_string(),
                        ok: true,
                        file: path.to_string(),
                        functions: vec![guarded_fn],
                        diagnostics,
                        fastvc: None,
                        cache: None,
                        distilled_hints: None,
                    };
                }
            }
            Some(err)
        }
    };

    let mod_err = match hash_nssa_source(exec_source) {
        Ok(module_report) if !module_report.functions.is_empty() => {
            let meta_by_name: BTreeMap<&str, &MerkleFnMeta> = module_report
                .metadata_side_table
                .functions
                .iter()
                .map(|m| (m.name.as_str(), m))
                .collect();
            let mut functions = Vec::with_capacity(module_report.functions.len());
            let mut diagnostics = Vec::new();

            for fn_entry in &module_report.functions {
                let (param_count, has_buf, fn_line) = match meta_by_name.get(fn_entry.name.as_str())
                {
                    Some(meta) => (
                        meta.buf_param_names
                            .len()
                            .saturating_add(meta.value_param_names.len()),
                        !meta.buf_param_names.is_empty(),
                        usize::try_from(meta.line).unwrap_or(1),
                    ),
                    None => (0, false, 1),
                };
                if has_buf {
                    diagnostics.push(NssaGuardDiagnostic {
                        code: "W_NSSA_MISSING_PRECONDITION".to_string(),
                        severity: "warning".to_string(),
                        line: fn_line,
                        message: format!(
                            "buffer-parameter kernel `{}` is missing `@pre` bounds preconditions",
                            fn_entry.name
                        ),
                    });
                }
                functions.push(NssaGuardedFunction {
                    name: fn_entry.name.clone(),
                    canonical_fn_blake3: fn_entry.merkle_hash.clone(),
                    has_precondition: false,
                    param_count,
                });
            }

            return NssaGuardReport {
                schema: GUARD_NSSA_SCHEMA_V1.to_string(),
                ok: true,
                file: path.to_string(),
                functions,
                diagnostics,
                fastvc: None,
                cache: None,
                distilled_hints: None,
            };
        }
        Ok(_empty) => None,
        Err(err) => Some(err),
    };
    let mut diagnostics = Vec::new();
    if let Some((line, code, msg)) = detect_forbidden_construct_line(source) {
        diagnostics.push(NssaGuardDiagnostic {
            code: code.to_string(),
            severity: "error".to_string(),
            line,
            message: msg.to_string(),
        });
    }

    if source_looks_multi_function_or_typed_module(source) {
        if let Some(err_msg) = mod_err {
            let line = extract_line_number(&err_msg).unwrap_or(1);
            diagnostics.push(NssaGuardDiagnostic {
                code: "E_NSSA_MODULE_PARSE".to_string(),
                severity: "error".to_string(),
                line,
                message: err_msg,
            });
        } else if let Some(err) = sw_err {
            let line = extract_line_number(&err.message).unwrap_or(1);
            diagnostics.push(NssaGuardDiagnostic {
                code: err.code,
                severity: "error".to_string(),
                line,
                message: err.message,
            });
        }
    } else if let Some(err) = sw_err {
        let line = extract_line_number(&err.message).unwrap_or(1);
        diagnostics.push(NssaGuardDiagnostic {
            code: err.code,
            severity: "error".to_string(),
            line,
            message: err.message,
        });
    } else if let Some(err_msg) = mod_err {
        let line = extract_line_number(&err_msg).unwrap_or(1);
        diagnostics.push(NssaGuardDiagnostic {
            code: "E_NSSA_MODULE_PARSE".to_string(),
            severity: "error".to_string(),
            line,
            message: err_msg,
        });
    }

    NssaGuardReport {
        schema: GUARD_NSSA_SCHEMA_V1.to_string(),
        ok: false,
        file: path.to_string(),
        functions: Vec::new(),
        diagnostics,
        fastvc: None,
        cache: None,
        distilled_hints: None,
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct FastVcInterval {
    lo: u64,
    hi: u64,
}

impl FastVcInterval {
    const fn exact(v: u64) -> Self {
        Self { lo: v, hi: v }
    }

    const fn range(lo: u64, hi: u64) -> Self {
        Self { lo, hi }
    }

    const fn is_const(self) -> Option<u64> {
        if self.lo == self.hi {
            Some(self.lo)
        } else {
            None
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct FastVcBufCap {
    cap_bytes: Option<u64>,
    writable: bool,
    has_dynamic_bound: bool,
}

fn parse_nssa_u64_imm(raw: &str) -> Option<u64> {
    let t = raw.trim();
    if let Some(hex) = t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")) {
        u64::from_str_radix(hex, 16).ok()
    } else if let Some(neg) = t.strip_prefix('-') {
        neg.parse::<i64>().ok().map(|v| (-v) as u64)
    } else {
        t.parse::<u64>().ok()
    }
}

fn parse_access_width_bytes(tok: &str) -> Option<u64> {
    match tok.trim() {
        "u8" => Some(1),
        "u16" => Some(2),
        "u32" => Some(4),
        "u64" => Some(8),
        _ => None,
    }
}

fn extract_ct_secret_params(source: &str) -> (bool, BTreeSet<String>) {
    let mut declared = false;
    let mut secrets = BTreeSet::new();
    for raw in source.lines() {
        let Some(idx) = raw.find("//") else {
            continue;
        };
        let comment = raw[idx.saturating_add(2)..].trim();
        let Some(rest) = comment
            .strip_prefix("@contract.ct ")
            .or_else(|| comment.strip_prefix("@ct "))
        else {
            continue;
        };
        declared = true;
        if let Some(sec_pos) = rest.find("secret(") {
            let after = &rest[sec_pos.saturating_add("secret(".len())..];
            if let Some(close) = after.find(')') {
                for item in after[..close].split(',') {
                    let clean = item.trim();
                    if !clean.is_empty() {
                        if clean.starts_with('%') {
                            secrets.insert(clean.to_string());
                        } else {
                            secrets.insert(format!("%{clean}"));
                        }
                    }
                }
            }
        }
    }
    (declared, secrets)
}

fn verify_bounds_with_farkas_lia(name: &str, hi_idx: u64, width: u64, cap: u64) -> bool {
    let hi_i128 = i128::from(hi_idx);
    let Some(rhs_goal) = i128::from(cap).checked_sub(i128::from(width)) else {
        return false;
    };
    let prob = FarkasLiaProblem {
        name: name.to_string(),
        num_vars: 1,
        hyp_coeffs: vec![1],
        hyp_rhs: vec![hi_i128],
        goal_coeffs: vec![1],
        goal_rhs: rhs_goal,
    };
    match solve_farkas_lia(&prob) {
        VcSolveOutcome::Certified {
            cert: _,
            receipt,
            solve_and_check_us: _,
        } => !receipt.admitted_for_release && !receipt.spec_verified,
        VcSolveOutcome::Counterexample {
            assignment: _,
            detail: _,
            solve_us: _,
        }
        | VcSolveOutcome::Unknown {
            reason: _,
            solve_us: _,
        } => false,
    }
}

fn resolve_fastvc_operand(
    tok: &str,
    intervals: &BTreeMap<String, FastVcInterval>,
    secrets: &BTreeSet<String>,
    bounded: &BTreeSet<String>,
) -> (Option<String>, Option<FastVcInterval>, bool, bool) {
    let t = tok.trim();
    if t.starts_with('%') {
        let iv = intervals.get(t).copied();
        let is_sec = secrets.contains(t);
        let is_bnd = iv.is_some() || bounded.contains(t);
        (Some(t.to_string()), iv, is_sec, is_bnd)
    } else if let Some(imm) = parse_nssa_u64_imm(t) {
        (None, Some(FastVcInterval::exact(imm)), false, true)
    } else {
        (None, None, false, false)
    }
}

fn loop_body_contains_store(lines: &[(usize, String)], start_idx: usize) -> bool {
    let mut depth = 1usize;
    let mut idx = start_idx;
    while idx < lines.len() && depth > 0 {
        let text = lines[idx].1.as_str();
        if text.contains("buf.store.") || text.contains("buf.store_be.") {
            return true;
        }
        let opens = text.bytes().filter(|&b| b == b'{').count();
        let closes = text.bytes().filter(|&b| b == b'}').count();
        depth = depth.saturating_add(opens).saturating_sub(closes);
        idx = idx.saturating_add(1);
    }
    false
}

/// Run deterministic `<50 ms` FastVC shift-left pre-checks on `.nssa` source:
/// - buffer bounds & read-only write checks (verified via `vc_cert_solver::solve_farkas_lia`
///   and `vcgen_synth::synthesize_and_prove_nssa_fastvc_bundle` against Verus `vc_cert_checker_core`),
/// - shift-width and constant arithmetic overflow checks,
/// - constant-time (CT) secret-taint checks (`// @contract.ct secret(...)`),
/// - missing loop-bound / `@inv` invariant checks.
///
/// Strictly static preflight (`execution_admitted: false`, `spec_verified: false`).
#[must_use]
pub fn run_fastvc_precheck(source: &str, functions: &[NssaGuardedFunction]) -> FastVcReport {
    let default_fn = functions
        .first()
        .map(|f| f.name.clone())
        .unwrap_or_else(|| "<module>".to_string());
    let (ct_policy_declared, initial_secrets) = extract_ct_secret_params(source);

    let mut diagnostics: Vec<FastVcDiagnostic> = Vec::new();
    let mut proved_obligations = 0usize;
    let mut verus_checked_certs = 0usize;
    let mut ct_hazard_count = 0usize;
    let mut bounds_error_count = 0usize;
    let mut overflow_hazard_count = 0usize;
    let mut missing_invariant_count = 0usize;

    let mut readable_const_by_arg: BTreeMap<usize, u64> = BTreeMap::new();
    let mut writable_const_by_arg: BTreeMap<usize, u64> = BTreeMap::new();
    let mut readable_slice_by_arg: BTreeMap<usize, (usize, u64)> = BTreeMap::new();
    let mut writable_table_by_arg: BTreeMap<usize, (usize, u64, u64)> = BTreeMap::new();
    let mut arg_bounds_by_arg: BTreeMap<usize, FastVcInterval> = BTreeMap::new();

    let mut clean_lines: Vec<(usize, String)> = Vec::new();
    for (idx, raw) in source.lines().enumerate() {
        let text = strip_line_comment(raw).trim();
        if !text.is_empty() {
            clean_lines.push((idx.saturating_add(1), text.to_string()));
        }
    }

    let mut current_fn = default_fn.clone();
    let mut buf_caps: BTreeMap<String, FastVcBufCap> = BTreeMap::new();
    let mut intervals: BTreeMap<String, FastVcInterval> = BTreeMap::new();
    let mut bounded_vars: BTreeSet<String> = BTreeSet::new();
    let mut secrets: BTreeSet<String> = initial_secrets.clone();
    let mut saw_pending_inv = false;
    let mut in_function = false;
    let mut brace_depth = 0usize;
    let mut vc_seq = 0usize;

    for idx in 0..clean_lines.len() {
        let (line_no, text) = &clean_lines[idx];
        let line_no = *line_no;
        let text = text.as_str();

        if let Some(rest) = text.strip_prefix("@pre ") {
            let toks: Vec<&str> = rest.split_whitespace().collect();
            match toks.first().copied() {
                Some("readable_const") if toks.len() == 3 => {
                    if let (Ok(arg), Some(bytes)) =
                        (toks[1].parse::<usize>(), parse_nssa_u64_imm(toks[2]))
                    {
                        readable_const_by_arg.insert(arg, bytes);
                    }
                }
                Some("writable_const") if toks.len() == 3 => {
                    if let (Ok(arg), Some(bytes)) =
                        (toks[1].parse::<usize>(), parse_nssa_u64_imm(toks[2]))
                    {
                        writable_const_by_arg.insert(arg, bytes);
                    }
                }
                Some("readable_slice") if toks.len() == 4 => {
                    if let (Ok(ptr_arg), Ok(len_arg), Some(max_len)) = (
                        toks[1].parse::<usize>(),
                        toks[2].parse::<usize>(),
                        parse_nssa_u64_imm(toks[3]),
                    ) {
                        readable_slice_by_arg.insert(ptr_arg, (len_arg, max_len));
                        arg_bounds_by_arg.insert(len_arg, FastVcInterval::range(0, max_len));
                    }
                }
                Some("writable_table") if toks.len() == 5 => {
                    if let (Ok(ptr_arg), Ok(cap_arg), Some(stride), Some(max_cap)) = (
                        toks[1].parse::<usize>(),
                        toks[2].parse::<usize>(),
                        parse_nssa_u64_imm(toks[3]),
                        parse_nssa_u64_imm(toks[4]),
                    ) {
                        writable_table_by_arg.insert(ptr_arg, (cap_arg, stride, max_cap));
                        arg_bounds_by_arg.insert(cap_arg, FastVcInterval::range(0, max_cap));
                    }
                }
                Some("arg_bounds" | "arg_bound") if toks.len() == 4 => {
                    if let (Ok(arg), Some(lo), Some(hi)) = (
                        toks[1].parse::<usize>(),
                        parse_nssa_u64_imm(toks[2]),
                        parse_nssa_u64_imm(toks[3]),
                    ) {
                        if lo <= hi {
                            arg_bounds_by_arg.insert(arg, FastVcInterval::range(lo, hi));
                        }
                    }
                }
                _ => {}
            }
            continue;
        }

        if text.starts_with("@inv ") || text == "@inv" {
            saw_pending_inv = true;
            continue;
        }
        if text.starts_with("@post ")
            || text == "@post"
            || text.starts_with("@decreases ")
            || text == "@decreases"
            || text.starts_with("@bound ")
            || text == "@bound"
            || text.starts_with("@requires ")
            || text == "@requires"
        {
            continue;
        }

        if let Some(rest) = text.strip_prefix("fn ") {
            if let (Some(open), Some(close)) = (rest.find('('), rest.find(')')) {
                if close > open {
                    current_fn = rest[..open].trim().to_string();
                    buf_caps.clear();
                    intervals.clear();
                    bounded_vars.clear();
                    secrets = initial_secrets.clone();
                    saw_pending_inv = false;
                    in_function = true;
                    brace_depth = 1;

                    let params = rest[open.saturating_add(1)..close].trim();
                    for (arg_idx, raw_param) in params.split(',').enumerate() {
                        let p = raw_param.trim();
                        if p.is_empty() {
                            continue;
                        }
                        if let Some(v) = p.strip_prefix("buf.u8 ").or_else(|| p.strip_prefix("buf ")) {
                            let vname = v.trim().to_string();
                            let w_const = writable_const_by_arg.get(&arg_idx).copied();
                            let r_const = readable_const_by_arg.get(&arg_idx).copied();
                            let r_slice = readable_slice_by_arg.get(&arg_idx).copied();
                            let w_table = writable_table_by_arg.get(&arg_idx).copied();
                            let (cap_bytes, writable, has_dyn) = if let Some(cap) = w_const {
                                (Some(cap), true, false)
                            } else if let Some((_cap_arg, stride, max_cap)) = w_table {
                                (stride.checked_mul(max_cap), true, true)
                            } else if let Some(cap) = r_const {
                                (Some(cap), false, false)
                            } else if let Some((_len_arg, max_len)) = r_slice {
                                (Some(max_len), false, true)
                            } else {
                                (None, true, false)
                            };
                            buf_caps.insert(
                                vname,
                                FastVcBufCap {
                                    cap_bytes,
                                    writable,
                                    has_dynamic_bound: has_dyn,
                                },
                            );
                        } else if let Some((v, _ty)) = p.split_once(':') {
                            let vname = v.trim().to_string();
                            if let Some(iv) = arg_bounds_by_arg.get(&arg_idx).copied() {
                                intervals.insert(vname.clone(), iv);
                                bounded_vars.insert(vname);
                            }
                        }
                    }

                    readable_const_by_arg.clear();
                    writable_const_by_arg.clear();
                    readable_slice_by_arg.clear();
                    writable_table_by_arg.clear();
                    arg_bounds_by_arg.clear();
                }
            }
            continue;
        }

        if !in_function {
            continue;
        }

        if text == "}" {
            brace_depth = brace_depth.saturating_sub(1);
            if brace_depth == 0 {
                in_function = false;
            }
            saw_pending_inv = false;
            continue;
        }
        if text.starts_with('}') {
            let opens = text.bytes().filter(|&b| b == b'{').count();
            let closes = text.bytes().filter(|&b| b == b'}').count();
            brace_depth = brace_depth.saturating_sub(closes).saturating_add(opens);
            if brace_depth == 0 {
                in_function = false;
            }
            saw_pending_inv = false;
            continue;
        }

        if let Some(rest) = text.strip_prefix("for ") {
            brace_depth = brace_depth.saturating_add(1);
            let header = rest.strip_suffix('{').unwrap_or(rest).trim();
            if let Some((iter_raw, range_raw)) = header.split_once(" in ") {
                let iter_var = iter_raw.trim().to_string();
                let count_tok = range_raw.trim().strip_prefix("0..").unwrap_or(range_raw.trim());
                let (_cvar, count_iv, count_sec, count_bnd) =
                    resolve_fastvc_operand(count_tok, &intervals, &secrets, &bounded_vars);
                if count_sec {
                    ct_hazard_count = ct_hazard_count.saturating_add(1);
                    diagnostics.push(FastVcDiagnostic {
                        code: "W_FASTVC_CT_SECRET_LOOP".to_string(),
                        severity: "warning".to_string(),
                        function: current_fn.clone(),
                        line: line_no,
                        message: format!(
                            "secret-dependent loop bound `0..{}` leaks iteration count",
                            count_tok.trim()
                        ),
                        hint: "iterate over a public upper bound and use branchless masking inside the loop".to_string(),
                    });
                } else if !count_bnd {
                    diagnostics.push(FastVcDiagnostic {
                        code: "W_FASTVC_UNBOUNDED_LOOP_PARAM".to_string(),
                        severity: "warning".to_string(),
                        function: current_fn.clone(),
                        line: line_no,
                        message: format!(
                            "loop trip count `{}` has no static `@pre arg_bounds` / `@pre readable_slice` or `i64.ule` bound",
                            count_tok.trim()
                        ),
                        hint: "add `@pre arg_bounds <arg> 0 <MAX>` or an explicit `i64.ule` upper-bound guard".to_string(),
                    });
                }
                if let Some(iv) = count_iv {
                    if iv.hi > 0 {
                        intervals.insert(
                            iter_var.clone(),
                            FastVcInterval::range(0, iv.hi.saturating_sub(1)),
                        );
                    } else {
                        intervals.insert(iter_var.clone(), FastVcInterval::exact(0));
                    }
                    bounded_vars.insert(iter_var);
                } else {
                    bounded_vars.insert(iter_var);
                }
                if !saw_pending_inv && loop_body_contains_store(&clean_lines, idx.saturating_add(1))
                {
                    missing_invariant_count = missing_invariant_count.saturating_add(1);
                    diagnostics.push(FastVcDiagnostic {
                        code: "W_FASTVC_MISSING_LOOP_INV".to_string(),
                        severity: "warning".to_string(),
                        function: current_fn.clone(),
                        line: line_no,
                        message: format!(
                            "stateful `for` loop in `{current_fn}` writes memory without an `@inv` loop invariant"
                        ),
                        hint: format!(
                            "add `@inv {} <= {}` (or run `vcgen_synth`) before line {line_no}",
                            iter_raw.trim(),
                            count_tok.trim()
                        ),
                    });
                }
            }
            saw_pending_inv = false;
            continue;
        }
        saw_pending_inv = false;

        if let Some(rest) = text.strip_prefix("if ") {
            brace_depth = brace_depth.saturating_add(1);
            let cond = rest.strip_suffix('{').unwrap_or(rest).trim();
            let (_cv, _civ, cond_sec, _cb) =
                resolve_fastvc_operand(cond, &intervals, &secrets, &bounded_vars);
            if cond_sec {
                ct_hazard_count = ct_hazard_count.saturating_add(1);
                diagnostics.push(FastVcDiagnostic {
                    code: "W_FASTVC_CT_SECRET_BRANCH".to_string(),
                    severity: "warning".to_string(),
                    function: current_fn.clone(),
                    line: line_no,
                    message: format!(
                        "secret-dependent branch `if {cond}` violates constant-time discipline"
                    ),
                    hint: "replace branch with constant-time mask/select arithmetic (`i64.and`/`i64.or`/`i64.xor`)".to_string(),
                });
            }
            continue;
        }

        if let Some(cond) = text.strip_prefix("break_if ") {
            let (_cv, _civ, cond_sec, _cb) =
                resolve_fastvc_operand(cond, &intervals, &secrets, &bounded_vars);
            if cond_sec {
                ct_hazard_count = ct_hazard_count.saturating_add(1);
                diagnostics.push(FastVcDiagnostic {
                    code: "W_FASTVC_CT_SECRET_BRANCH".to_string(),
                    severity: "warning".to_string(),
                    function: current_fn.clone(),
                    line: line_no,
                    message: format!("secret-dependent `break_if {cond}` leaks loop exit timing"),
                    hint: "remove secret early exit and accumulate a branchless mask".to_string(),
                });
            }
            continue;
        }

        if let Some(rest) = text
            .strip_prefix("buf.store_be.")
            .or_else(|| text.strip_prefix("buf.store."))
        {
            let rest = rest.strip_prefix("volatile.").unwrap_or(rest);
            if let Some((width_tok, ops)) = rest.split_once(char::is_whitespace) {
                let parts: Vec<&str> = ops.split(',').collect();
                if let (Some(width), 3) = (parse_access_width_bytes(width_tok), parts.len()) {
                    let base = parts[0].trim();
                    let idx_tok = parts[1].trim();
                    let val_tok = parts[2].trim();
                    let (_iv_var, idx_iv, idx_sec, _idx_bnd) =
                        resolve_fastvc_operand(idx_tok, &intervals, &secrets, &bounded_vars);
                    let (_vv, _viv, val_sec, _vb) =
                        resolve_fastvc_operand(val_tok, &intervals, &secrets, &bounded_vars);
                    if idx_sec {
                        ct_hazard_count = ct_hazard_count.saturating_add(1);
                        diagnostics.push(FastVcDiagnostic {
                            code: "W_FASTVC_CT_SECRET_INDEX".to_string(),
                            severity: "warning".to_string(),
                            function: current_fn.clone(),
                            line: line_no,
                            message: format!(
                                "secret-dependent store index `{idx_tok}` leaks memory access pattern"
                            ),
                            hint: "use a public index and branchless masking".to_string(),
                        });
                    }
                    if val_sec {
                        secrets.insert(base.to_string());
                    }
                    if let Some(cap_info) = buf_caps.get(base).copied() {
                        if !cap_info.writable {
                            bounds_error_count = bounds_error_count.saturating_add(1);
                            diagnostics.push(FastVcDiagnostic {
                                code: "E_FASTVC_WRITE_TO_READONLY".to_string(),
                                severity: "error".to_string(),
                                function: current_fn.clone(),
                                line: line_no,
                                message: format!(
                                    "store to read-only buffer `{base}` (declared `readable_const`/`readable_slice` without `writable_*`)"
                                ),
                                hint: "declare `@pre writable_const` or `@pre writable_table` for written output buffers".to_string(),
                            });
                        } else if let Some(cap) = cap_info.cap_bytes {
                            if let Some(iv) = idx_iv {
                                let lo_end = iv.lo.checked_add(width);
                                let hi_end = iv.hi.checked_add(width);
                                if lo_end.is_none_or(|e| e > cap) {
                                    bounds_error_count = bounds_error_count.saturating_add(1);
                                    diagnostics.push(FastVcDiagnostic {
                                        code: "E_FASTVC_OOB_ACCESS".to_string(),
                                        severity: "error".to_string(),
                                        function: current_fn.clone(),
                                        line: line_no,
                                        message: format!(
                                            "out-of-bounds {width}-byte store to `{base}` at index `[{}, {}]` (capacity {cap} bytes)",
                                            iv.lo, iv.hi
                                        ),
                                        hint: format!(
                                            "ensure index + {width} <= {cap} or enlarge `@pre writable_const` extent"
                                        ),
                                    });
                                } else if hi_end.is_some_and(|e| e <= cap) {
                                    vc_seq = vc_seq.saturating_add(1);
                                    let vc_name = format!("{current_fn}_store_vc_{vc_seq}");
                                    if verify_bounds_with_farkas_lia(&vc_name, iv.hi, width, cap) {
                                        proved_obligations = proved_obligations.saturating_add(1);
                                        verus_checked_certs = verus_checked_certs.saturating_add(1);
                                    }
                                } else {
                                    diagnostics.push(FastVcDiagnostic {
                                        code: "W_FASTVC_BOUNDS_MAY_EXCEED".to_string(),
                                        severity: "warning".to_string(),
                                        function: current_fn.clone(),
                                        line: line_no,
                                        message: format!(
                                            "store to `{base}` at index range `[{}, {}]` (+{width}B) may exceed capacity {cap}B",
                                            iv.lo, iv.hi
                                        ),
                                        hint: format!(
                                            "tighten index upper bound so index + {width} <= {cap}"
                                        ),
                                    });
                                }
                            }
                        } else if !cap_info.has_dynamic_bound {
                            diagnostics.push(FastVcDiagnostic {
                                code: "W_FASTVC_UNBOUNDED_BUF_ACCESS".to_string(),
                                severity: "warning".to_string(),
                                function: current_fn.clone(),
                                line: line_no,
                                message: format!(
                                    "store to `{base}` has no `@pre writable_const` or `@pre writable_table` extent"
                                ),
                                hint: "declare `@pre writable_const <arg> <bytes>` or `@pre writable_table`".to_string(),
                            });
                        }
                    }
                }
            }
            continue;
        }

        // Assignment statement
        let assign_line = text
            .strip_prefix("let mut ")
            .or_else(|| text.strip_prefix("set "))
            .unwrap_or(text);
        let Some((lhs_raw, rhs_raw)) = assign_line.split_once('=') else {
            continue;
        };
        let lhs = lhs_raw.trim().to_string();
        let rhs = rhs_raw.trim();

        if let Some(imm_str) = rhs.strip_prefix("const ") {
            if let Some(v) = parse_nssa_u64_imm(imm_str) {
                intervals.insert(lhs.clone(), FastVcInterval::exact(v));
                bounded_vars.insert(lhs.clone());
            }
            secrets.remove(&lhs);
        } else if let Some(src_str) = rhs.strip_prefix("copy ") {
            let (_sv, siv, ssec, sbnd) =
                resolve_fastvc_operand(src_str, &intervals, &secrets, &bounded_vars);
            if let Some(iv) = siv {
                intervals.insert(lhs.clone(), iv);
            } else {
                intervals.remove(&lhs);
            }
            if sbnd {
                bounded_vars.insert(lhs.clone());
            }
            if ssec {
                secrets.insert(lhs);
            } else {
                secrets.remove(&lhs);
            }
        } else if let Some(rest) = rhs
            .strip_prefix("buf.load_be.")
            .or_else(|| rhs.strip_prefix("buf.load."))
        {
            let rest = rest.strip_prefix("volatile.").unwrap_or(rest);
            if let Some((width_tok, ops)) = rest.split_once(char::is_whitespace) {
                let parts: Vec<&str> = ops.split(',').collect();
                if let (Some(width), 2) = (parse_access_width_bytes(width_tok), parts.len()) {
                    let base = parts[0].trim();
                    let idx_tok = parts[1].trim();
                    let (_iv_var, idx_iv, idx_sec, _idx_bnd) =
                        resolve_fastvc_operand(idx_tok, &intervals, &secrets, &bounded_vars);
                    if idx_sec {
                        ct_hazard_count = ct_hazard_count.saturating_add(1);
                        diagnostics.push(FastVcDiagnostic {
                            code: "W_FASTVC_CT_SECRET_INDEX".to_string(),
                            severity: "warning".to_string(),
                            function: current_fn.clone(),
                            line: line_no,
                            message: format!(
                                "secret-dependent load index `{idx_tok}` leaks cache line access pattern"
                            ),
                            hint: "avoid secret-indexed table lookups; use bitsliced or constant-scan logic".to_string(),
                        });
                    }
                    if let Some(cap_info) = buf_caps.get(base).copied() {
                        if let Some(cap) = cap_info.cap_bytes {
                            if let Some(iv) = idx_iv {
                                let lo_end = iv.lo.checked_add(width);
                                let hi_end = iv.hi.checked_add(width);
                                if lo_end.is_none_or(|e| e > cap) {
                                    bounds_error_count = bounds_error_count.saturating_add(1);
                                    diagnostics.push(FastVcDiagnostic {
                                        code: "E_FASTVC_OOB_ACCESS".to_string(),
                                        severity: "error".to_string(),
                                        function: current_fn.clone(),
                                        line: line_no,
                                        message: format!(
                                            "out-of-bounds {width}-byte load from `{base}` at index `[{}, {}]` (capacity {cap} bytes)",
                                            iv.lo, iv.hi
                                        ),
                                        hint: format!(
                                            "ensure index + {width} <= {cap} or enlarge `@pre readable_const` extent"
                                        ),
                                    });
                                } else if hi_end.is_some_and(|e| e <= cap) {
                                    vc_seq = vc_seq.saturating_add(1);
                                    let vc_name = format!("{current_fn}_load_vc_{vc_seq}");
                                    if verify_bounds_with_farkas_lia(&vc_name, iv.hi, width, cap) {
                                        proved_obligations = proved_obligations.saturating_add(1);
                                        verus_checked_certs = verus_checked_certs.saturating_add(1);
                                    }
                                } else {
                                    diagnostics.push(FastVcDiagnostic {
                                        code: "W_FASTVC_BOUNDS_MAY_EXCEED".to_string(),
                                        severity: "warning".to_string(),
                                        function: current_fn.clone(),
                                        line: line_no,
                                        message: format!(
                                            "load from `{base}` at index range `[{}, {}]` (+{width}B) may exceed capacity {cap}B",
                                            iv.lo, iv.hi
                                        ),
                                        hint: format!(
                                            "tighten index upper bound so index + {width} <= {cap}"
                                        ),
                                    });
                                }
                            }
                        } else if !cap_info.has_dynamic_bound {
                            diagnostics.push(FastVcDiagnostic {
                                code: "W_FASTVC_UNBOUNDED_BUF_ACCESS".to_string(),
                                severity: "warning".to_string(),
                                function: current_fn.clone(),
                                line: line_no,
                                message: format!(
                                    "load from `{base}` has no `@pre readable_const` / `@pre readable_slice` extent"
                                ),
                                hint: "declare `@pre readable_const <arg> <bytes>` or `@pre readable_slice`".to_string(),
                            });
                        }
                    }
                    let max_val = match width {
                        1 => u64::from(u8::MAX),
                        2 => u64::from(u16::MAX),
                        4 => u64::from(u32::MAX),
                        _ => u64::MAX,
                    };
                    intervals.insert(lhs.clone(), FastVcInterval::range(0, max_val));
                    if secrets.contains(base) {
                        secrets.insert(lhs);
                    } else {
                        secrets.remove(&lhs);
                    }
                }
            }
        } else if let Some(rest) = rhs.strip_prefix("i64.") {
            if let Some((op_name, ops)) = rest.split_once(char::is_whitespace) {
                let parts: Vec<&str> = ops.split(',').collect();
                if parts.len() == 2 {
                    let (lv, liv, lsec, lbnd) =
                        resolve_fastvc_operand(parts[0], &intervals, &secrets, &bounded_vars);
                    let (rv, riv, rsec, rbnd) =
                        resolve_fastvc_operand(parts[1], &intervals, &secrets, &bounded_vars);
                    let op = op_name.trim();
                    if matches!(op, "ule" | "ult" | "sle" | "slt") && rbnd {
                        if let Some(lvar) = lv {
                            bounded_vars.insert(lvar.clone());
                            if let Some(r_iv) = riv {
                                let upper = if matches!(op, "ult" | "slt") {
                                    r_iv.hi.saturating_sub(1)
                                } else {
                                    r_iv.hi
                                };
                                intervals
                                    .entry(lvar)
                                    .and_modify(|cur| cur.hi = cur.hi.min(upper))
                                    .or_insert(FastVcInterval::range(0, upper));
                            }
                        }
                    }
                    if matches!(op, "uge" | "ugt" | "sge" | "sgt") && lbnd {
                        if let Some(rvar) = rv {
                            bounded_vars.insert(rvar);
                        }
                    }

                    let out_iv = match op {
                        "shl" | "shr" => {
                            if let Some(shift_c) = riv.and_then(FastVcInterval::is_const) {
                                if shift_c >= 64 {
                                    overflow_hazard_count = overflow_hazard_count.saturating_add(1);
                                    diagnostics.push(FastVcDiagnostic {
                                        code: "E_FASTVC_SHIFT_OOB".to_string(),
                                        severity: "error".to_string(),
                                        function: current_fn.clone(),
                                        line: line_no,
                                        message: format!(
                                            "`i64.{op}` shift amount {shift_c} is >= 64 bits"
                                        ),
                                        hint: "constrain shift amount strictly to 0..=63".to_string(),
                                    });
                                    None
                                } else if op == "shr" {
                                    let shift_u32 = u32::try_from(shift_c).unwrap_or(63);
                                    liv.map(|l| {
                                        FastVcInterval::range(l.lo >> shift_u32, l.hi >> shift_u32)
                                    })
                                    .or_else(|| {
                                        Some(FastVcInterval::range(0, u64::MAX >> shift_u32))
                                    })
                                } else {
                                    let shift_u32 = u32::try_from(shift_c).unwrap_or(63);
                                    liv.and_then(|l| {
                                        let lo = l.lo.checked_shl(shift_u32)?;
                                        let hi = l.hi.checked_shl(shift_u32)?;
                                        Some(FastVcInterval::range(lo, hi))
                                    })
                                }
                            } else {
                                None
                            }
                        }
                        "and" => match (liv, riv) {
                            (Some(l), Some(r)) => Some(FastVcInterval::range(0, l.hi.min(r.hi))),
                            (Some(l), None) => Some(FastVcInterval::range(0, l.hi)),
                            (None, Some(r)) => Some(FastVcInterval::range(0, r.hi)),
                            (None, None) => None,
                        },
                        "add" => match (liv, riv) {
                            (Some(l), Some(r)) => match (l.lo.checked_add(r.lo), l.hi.checked_add(r.hi)) {
                                (Some(lo), Some(hi)) => Some(FastVcInterval::range(lo, hi)),
                                _ => {
                                    if l.is_const().is_some() && r.is_const().is_some() {
                                        overflow_hazard_count =
                                            overflow_hazard_count.saturating_add(1);
                                        diagnostics.push(FastVcDiagnostic {
                                            code: "W_FASTVC_CONST_OVERFLOW".to_string(),
                                            severity: "warning".to_string(),
                                            function: current_fn.clone(),
                                            line: line_no,
                                            message: format!(
                                                "constant `i64.add` overflows 64-bit unsigned range ({} + {})",
                                                l.lo, r.lo
                                            ),
                                            hint: "verify wrapping arithmetic is intended or narrow operand bounds".to_string(),
                                        });
                                    }
                                    None
                                }
                            },
                            _ => None,
                        },
                        "sub" => match (liv, riv) {
                            (Some(l), Some(r)) => {
                                if l.lo >= r.hi {
                                    Some(FastVcInterval::range(
                                        l.lo.saturating_sub(r.hi),
                                        l.hi.saturating_sub(r.lo),
                                    ))
                                } else {
                                    if l.is_const().is_some() && r.is_const().is_some() {
                                        overflow_hazard_count =
                                            overflow_hazard_count.saturating_add(1);
                                        diagnostics.push(FastVcDiagnostic {
                                            code: "W_FASTVC_CONST_OVERFLOW".to_string(),
                                            severity: "warning".to_string(),
                                            function: current_fn.clone(),
                                            line: line_no,
                                            message: format!(
                                                "constant `i64.sub` underflows unsigned 64-bit range ({} - {})",
                                                l.lo, r.lo
                                            ),
                                            hint: "guard subtraction with `i64.uge` or confirm wrapping semantics".to_string(),
                                        });
                                    }
                                    None
                                }
                            }
                            _ => None,
                        },
                        "mul" => match (liv, riv) {
                            (Some(l), Some(r)) => match (l.lo.checked_mul(r.lo), l.hi.checked_mul(r.hi)) {
                                (Some(lo), Some(hi)) => Some(FastVcInterval::range(lo, hi)),
                                _ => {
                                    if l.is_const().is_some() && r.is_const().is_some() {
                                        overflow_hazard_count =
                                            overflow_hazard_count.saturating_add(1);
                                        diagnostics.push(FastVcDiagnostic {
                                            code: "W_FASTVC_CONST_OVERFLOW".to_string(),
                                            severity: "warning".to_string(),
                                            function: current_fn.clone(),
                                            line: line_no,
                                            message: format!(
                                                "constant `i64.mul` overflows 64-bit unsigned range ({} * {})",
                                                l.lo, r.lo
                                            ),
                                            hint: "constrain multiplicands before `i64.mul` to avoid wrapping overflow".to_string(),
                                        });
                                    }
                                    None
                                }
                            },
                            _ => None,
                        },
                        "eq" | "ne" | "ult" | "ule" | "ugt" | "uge" | "lt" | "slt" | "le"
                        | "sle" | "gt" | "sgt" | "ge" | "sge" => {
                            Some(FastVcInterval::range(0, 1))
                        }
                        _ => None,
                    };

                    if let Some(iv) = out_iv {
                        intervals.insert(lhs.clone(), iv);
                        bounded_vars.insert(lhs.clone());
                    } else {
                        intervals.remove(&lhs);
                    }
                    if lsec || rsec {
                        secrets.insert(lhs);
                    } else {
                        secrets.remove(&lhs);
                    }
                }
            }
        } else if let Some(v) = parse_nssa_u64_imm(rhs) {
            intervals.insert(lhs.clone(), FastVcInterval::exact(v));
            bounded_vars.insert(lhs.clone());
            secrets.remove(&lhs);
        }
    }

    // Also run the AST-driven Verus-verified FastVC certificate synthesizer when applicable.
    let mut bundle_blake3: Option<String> = None;
    let mut solver_status = if verus_checked_certs > 0 {
        "certified_local_verus".to_string()
    } else {
        "static_precheck_only".to_string()
    };

    if functions.len() == 1 {
        match synthesize_and_prove_nssa_fastvc_bundle(source, None) {
            Ok(factory) => {
                let count = factory.bundle().entries.len();
                proved_obligations = proved_obligations.saturating_add(count);
                verus_checked_certs = verus_checked_certs.saturating_add(count);
                bundle_blake3 = Some(encode_hex(&factory.bundle().bundle_blake3));
                solver_status = "certified_local_verus".to_string();
            }
            Err(err) => {
                let is_refutation = matches!(
                    err.code,
                    "E_SYNTH_OOB"
                        | "E_SYNTH_LIA_FAILED"
                        | "E_SYNTH_SLICE_FRAME_FAILED"
                        | "E_SYNTH_LOOP_INV_FAILED"
                        | "E_SYNTH_BV_FAILED"
                );
                if is_refutation {
                    let already_reported_oob =
                        err.code == "E_SYNTH_OOB" && bounds_error_count > 0;
                    if !already_reported_oob {
                        bounds_error_count = bounds_error_count.saturating_add(1);
                        let line = extract_line_number(&err.message).unwrap_or(1);
                        diagnostics.push(FastVcDiagnostic {
                            code: format!("E_FASTVC_{}", err.code.trim_start_matches("E_SYNTH_")),
                            severity: "error".to_string(),
                            function: default_fn,
                            line,
                            message: err.message,
                            hint: "fix the counterexample condition or tighten `@pre`/`@requires` bounds".to_string(),
                        });
                    }
                    solver_status = "refuted".to_string();
                }
            }
        }
    }

    let has_blocking_error = diagnostics.iter().any(|d| d.severity == "error");
    if has_blocking_error {
        solver_status = "refuted".to_string();
    }

    FastVcReport {
        ok: !has_blocking_error,
        trust_role: FASTVC_TRUST_ROLE.to_string(),
        execution_admitted: false,
        spec_verified: false,
        solver_status,
        proved_obligations,
        verus_checked_certs,
        bundle_blake3,
        ct_policy_declared,
        ct_hazard_count,
        bounds_error_count,
        overflow_hazard_count,
        missing_invariant_count,
        diagnostics,
    }
}

/// Strictly parse and validate a serialized `valence.verification-cache.v1` JSON document.
///
/// Rejects unknown fields, malformed digests, mismatched `key_hash` values, and any `"verified"`
/// receipt missing a canonical `proof_artifact_hash`.
pub fn parse_and_validate_valence_cache_json(
    raw_json: &str,
) -> Result<ValenceVerificationCache, ValenceBridgeError> {
    let cache: ValenceVerificationCache = serde_json::from_str(raw_json).map_err(|err| {
        ValenceBridgeError::new(
            "E_VALENCE_CACHE_JSON",
            format!("invalid Valence verification cache JSON: {err}"),
        )
    })?;
    cache.validate()?;
    Ok(cache)
}

/// Look up every guarded function's canonical `fn_blake3` in a validated Valence verification
/// cache store and report early-cutoff hits vs misses.
///
/// Strict TCB invariant: NEVER fabricates `ValenceVerdict::Verified` or `cache_hit: true` for
/// cache misses, `"unknown"` receipts, `"refuted"` receipts, or receipts lacking a canonical
/// `proof_artifact_hash`.
pub fn lookup_functions_in_valence_cache(
    functions: &[NssaGuardedFunction],
    guard_ok: bool,
    cache: &ValenceVerificationCache,
) -> Result<ValenceCacheLookupReport, ValenceBridgeError> {
    cache.validate()?;

    let mut lookups = Vec::with_capacity(functions.len());
    let mut hit_count = 0usize;
    let mut miss_count = 0usize;

    for func in functions {
        let mut best_match: Option<&ValenceVerificationReceipt> = None;
        for receipt in cache.entries.values() {
            if receipt.canonical_fn_blake3 != func.canonical_fn_blake3 {
                continue;
            }
            match best_match {
                None => best_match = Some(receipt),
                Some(prev) => {
                    let prev_verified =
                        prev.verdict == ValenceVerdict::Verified && prev.proof_artifact_hash.is_some();
                    let cur_verified = receipt.verdict == ValenceVerdict::Verified
                        && receipt.proof_artifact_hash.is_some();
                    if cur_verified && !prev_verified {
                        best_match = Some(receipt);
                    }
                }
            }
        }

        let entry = match best_match {
            Some(receipt) => {
                let is_verified_hit = receipt.verdict == ValenceVerdict::Verified
                    && receipt.proof_artifact_hash.is_some();
                if is_verified_hit {
                    hit_count = hit_count.saturating_add(1);
                } else {
                    miss_count = miss_count.saturating_add(1);
                }
                ValenceCacheFunctionLookup {
                    function: func.name.clone(),
                    canonical_fn_blake3: func.canonical_fn_blake3.clone(),
                    cache_hit: is_verified_hit,
                    verdict: receipt.verdict,
                    key_hash: Some(receipt.key_hash.clone()),
                    proof_artifact_hash: receipt.proof_artifact_hash.clone(),
                    contract_hash: Some(receipt.contract_hash.clone()),
                    policy_hash: Some(receipt.policy_hash.clone()),
                    provenance_badge: receipt.provenance_badge.clone(),
                }
            }
            None => {
                miss_count = miss_count.saturating_add(1);
                ValenceCacheFunctionLookup {
                    function: func.name.clone(),
                    canonical_fn_blake3: func.canonical_fn_blake3.clone(),
                    cache_hit: false,
                    verdict: ValenceVerdict::Unknown,
                    key_hash: None,
                    proof_artifact_hash: None,
                    contract_hash: None,
                    policy_hash: None,
                    provenance_badge: BADGE_NOBLE_NPKG_UNKNOWN.to_string(),
                }
            }
        };
        lookups.push(entry);
    }

    let total_functions = functions.len();
    let early_cutoff_eligible = guard_ok && total_functions > 0 && hit_count == total_functions;

    Ok(ValenceCacheLookupReport {
        cache_schema: cache.schema.clone(),
        total_functions,
        hit_count,
        miss_count,
        early_cutoff_eligible,
        execution_admitted: false,
        lookups,
    })
}

/// Strictly parse and validate a serialized `valence.distilled-hints.v1` JSON store.
///
/// Rejects unknown fields, forged `execution_admitted: true`, invalid `trust_role`, malformed
/// digests, mismatched `hint_id` values, and entries exceeding bounded capacity.
pub fn parse_and_validate_distilled_hints_json(
    raw_json: &str,
) -> Result<DistilledHintStore, ValenceBridgeError> {
    let store: DistilledHintStore = serde_json::from_str(raw_json).map_err(|err| {
        ValenceBridgeError::new(
            "E_VALENCE_HINTS_JSON",
            format!("invalid Valence distilled hints JSON: {err}"),
        )
    })?;
    store.validate()?;
    Ok(store)
}

/// Look up reusable `@inv` / bounds / Lean tactic synthesis hints from a validated
/// `valence.distilled-hints.v1` store for guarded functions and optional FastVC diagnostics.
///
/// Strict TCB boundary: every returned match is explicitly tagged
/// `trust_role: "untrusted_synthesis_hint"`, `execution_admitted: false`.
pub fn lookup_distilled_hints_for_functions(
    functions: &[NssaGuardedFunction],
    fastvc: Option<&FastVcReport>,
    store: &DistilledHintStore,
) -> Result<DistilledHintsLookupReport, ValenceBridgeError> {
    store.validate()?;

    let fn_hashes: BTreeSet<&str> = functions
        .iter()
        .map(|f| f.canonical_fn_blake3.as_str())
        .collect();
    let fn_names: BTreeSet<&str> = functions.iter().map(|f| f.name.as_str()).collect();
    let active_diag_codes: BTreeSet<&str> = fastvc
        .map(|fvc| {
            fvc.diagnostics
                .iter()
                .map(|d| d.code.as_str())
                .collect::<BTreeSet<&str>>()
        })
        .unwrap_or_default();

    let mut ranked: Vec<(u8, u64, &DistilledHintEntry, &'static str)> = Vec::new();
    for entry in store.entries.values() {
        let basis = if fn_hashes.contains(entry.canonical_fn_blake3.as_str()) {
            Some((0u8, "exact_fn_blake3"))
        } else if !active_diag_codes.is_empty()
            && entry
                .diagnostic_codes
                .iter()
                .any(|c| active_diag_codes.contains(c.as_str()))
        {
            Some((1u8, "diagnostic_code"))
        } else if fn_names.contains(entry.function_name.as_str()) {
            Some((2u8, "function_name"))
        } else {
            None
        };

        if let Some((priority, label)) = basis {
            ranked.push((priority, entry.observed_success_count, entry, label));
        }
    }

    ranked.sort_by(|a, b| {
        a.0.cmp(&b.0)
            .then_with(|| b.1.cmp(&a.1))
            .then_with(|| a.2.hint_id.cmp(&b.2.hint_id))
    });

    let mut matches = Vec::with_capacity(ranked.len().min(MAX_HINTS_PER_LOOKUP));
    for (_prio, _succ, entry, match_basis) in ranked.into_iter().take(MAX_HINTS_PER_LOOKUP) {
        matches.push(DistilledHintMatch {
            hint_id: entry.hint_id.clone(),
            function_name: entry.function_name.clone(),
            match_basis: match_basis.to_string(),
            kind: entry.kind,
            hint_text: entry.hint_text.clone(),
            source_proof_hash: entry.source_proof_hash.clone(),
            observed_success_count: entry.observed_success_count,
            trust_role: DISTILLED_HINT_TRUST_ROLE.to_string(),
            execution_admitted: false,
        });
    }

    let matched_count = matches.len();
    Ok(DistilledHintsLookupReport {
        hints_schema: store.schema.clone(),
        trust_role: DISTILLED_HINT_TRUST_ROLE.to_string(),
        execution_admitted: false,
        matched_count,
        matches,
    })
}

/// Run the full keystroke-time `<50 ms` shift-left guard combining:
/// 1. `<5 ms` AST + canonical alpha-normalized `fn_blake3` structural guard ([`guard_nssa_source`]),
/// 2. optional deterministic FastVC bounds/overflow/CT-taint/missing-invariant pre-check
///    ([`run_fastvc_precheck`]),
/// 3. optional Valence verification cache early-cutoff lookup ([`lookup_functions_in_valence_cache`]),
/// 4. optional Valence distilled synthesis-hint lookup ([`lookup_distilled_hints_for_functions`]).
///
/// Fails closed (`report.ok = false`) on any structural or blocking FastVC error, and NEVER
/// fabricates `verdict: "verified"` for cache misses or unverified entries.
pub fn guard_nssa_with_fastvc_cache_and_hints(
    path: &str,
    source: &str,
    run_fastvc: bool,
    cache: Option<&ValenceVerificationCache>,
    hints: Option<&DistilledHintStore>,
) -> Result<NssaGuardReport, ValenceBridgeError> {
    if let Some(cache_store) = cache {
        cache_store.validate()?;
    }
    if let Some(hint_store) = hints {
        hint_store.validate()?;
    }

    let mut report = guard_nssa_source(path, source);

    if run_fastvc && report.ok {
        let fastvc = run_fastvc_precheck(source, &report.functions);
        if !fastvc.ok {
            report.ok = false;
        }
        for diag in &fastvc.diagnostics {
            if diag.severity == "error" {
                report.diagnostics.push(NssaGuardDiagnostic {
                    code: diag.code.clone(),
                    severity: diag.severity.clone(),
                    line: diag.line,
                    message: format!("fn `{}`: {} (hint: {})", diag.function, diag.message, diag.hint),
                });
            }
        }
        report.fastvc = Some(fastvc);
    }

    if let Some(cache_store) = cache {
        let lookup = lookup_functions_in_valence_cache(&report.functions, report.ok, cache_store)?;
        report.cache = Some(lookup);
    }

    if let Some(hint_store) = hints {
        let lookup = lookup_distilled_hints_for_functions(
            &report.functions,
            report.fastvc.as_ref(),
            hint_store,
        )?;
        report.distilled_hints = Some(lookup);
    }

    Ok(report)
}

/// Run the full keystroke-time `<50 ms` shift-left guard combining structural guard, optional
/// FastVC pre-check, and optional Valence verification cache early-cutoff lookup.
pub fn guard_nssa_with_fastvc_and_cache(
    path: &str,
    source: &str,
    run_fastvc: bool,
    cache: Option<&ValenceVerificationCache>,
) -> Result<NssaGuardReport, ValenceBridgeError> {
    guard_nssa_with_fastvc_cache_and_hints(path, source, run_fastvc, cache, None)
}

/// Construct and validate a canonical `valence.verification-receipt.v1` entry.
///
/// Enforces canonical lowercase 64-hex BLAKE3 digests, exact `valence.proof-cache.key.v1`
/// length-prefixed `key_hash`, and rejects `ValenceVerdict::Verified` without a valid
/// `proof_artifact_hash`.
pub fn build_valence_cache_entry(
    canonical_fn_blake3: &str,
    contract_id: &str,
    spec_id: &str,
    verdict: ValenceVerdict,
    proof_artifact_hash: Option<String>,
    observed_repos: BTreeSet<String>,
) -> Result<ValenceVerificationReceipt, ValenceBridgeError> {
    check_digest("canonical_fn_blake3", canonical_fn_blake3)?;
    check_digest("contract_id", contract_id)?;
    check_digest("spec_id", spec_id)?;

    let key_hash = compute_valence_key_hash(
        canonical_fn_blake3,
        contract_id,
        spec_id,
        VERIFIER_KIND_NOBLE_NPKG,
    );
    let receipt = ValenceVerificationReceipt {
        schema: VERIFICATION_RECEIPT_SCHEMA.to_string(),
        key_hash,
        canonical_fn_blake3: canonical_fn_blake3.to_string(),
        contract_hash: contract_id.to_string(),
        policy_hash: spec_id.to_string(),
        verifier_kind: VERIFIER_KIND_NOBLE_NPKG.to_string(),
        verifier_version: env!("CARGO_PKG_VERSION").to_string(),
        verdict,
        proof_artifact_hash,
        provenance_badge: verdict.noble_npkg_badge().to_string(),
        observed_repos,
    };
    receipt.validate()?;
    Ok(receipt)
}

/// Inspect and cryptographically verify raw `.npkg` / `.unpkg` container bytes via
/// `noble-verify-core` and emit an honest `valence.verification-receipt.v1`.
///
/// Strict TCB rules:
/// - `.npkg` v3 (`NPKG\x03\x00\x00\x00`): runs `verify_npkg_v3_structural_bytes`, decodes every
///   embedded `NLD1` proof delta via `decode_binary_delta_export`, checks `verification_depth ==
///   SPEC_VERIFIED`, and checks header `spec_id` and `contract_id` match expected values. Emits
///   `"verified"` ONLY when every check passes; emits `"refuted"` on tamper/mismatch/invalid NLD1.
/// - `.unpkg` (`UNPK\x01\x00\x00\x00`): NEVER emits `"verified"`. Emits `"unknown"` if
///   structurally intact and `"refuted"` if corrupt/tampered.
/// - Legacy `.npkg` v1/v2 (`NPKG\x01...` / `NPKG\x02...`): lacks mandatory v3 embedded NLD1 proof
///   table, so NEVER emits `"verified"`. Emits `"unknown"` if structurally valid & matching
///   `spec_id`/`contract_id`, or `"refuted"` if tampered/mismatched.
/// - Any other malformed/unknown container bytes: emits `"refuted"`.
pub fn build_valence_receipt_from_npkg(
    canonical_fn_blake3: &str,
    expected_spec_id: &str,
    expected_contract_id: &str,
    npkg_bytes: &[u8],
    observed_repos: BTreeSet<String>,
) -> Result<ValenceVerificationReceipt, ValenceBridgeError> {
    check_digest("canonical_fn_blake3", canonical_fn_blake3)?;
    check_digest("spec_id", expected_spec_id)?;
    check_digest("contract_id", expected_contract_id)?;

    let container_blake3 = encode_hex(blake3::hash(npkg_bytes).as_bytes());

    if is_unpkg_magic(npkg_bytes) {
        let verdict = match verify_unpkg_structural_bytes(npkg_bytes) {
            Ok(_view) => ValenceVerdict::Unknown,
            Err(_err) => ValenceVerdict::Refuted,
        };
        return build_valence_cache_entry(
            canonical_fn_blake3,
            expected_contract_id,
            expected_spec_id,
            verdict,
            None,
            observed_repos,
        );
    }

    if npkg_bytes.len() >= NPKG_MAGIC_V3.len() && npkg_bytes[..NPKG_MAGIC_V3.len()] == NPKG_MAGIC_V3
    {
        let (verdict, proof_hash) = match verify_npkg_v3_structural_bytes(npkg_bytes) {
            Ok(view) => {
                let hdr_spec_hex = encode_hex(view.spec_id());
                let hdr_contract_hex = encode_hex(view.contract_id());
                let ids_match =
                    hdr_spec_hex == expected_spec_id && hdr_contract_hex == expected_contract_id;
                let has_proofs = view.verification_depth() == NPKG_V3_DEPTH_SPEC_VERIFIED
                    && !view.proof_entries().is_empty();
                let all_nld1_valid = view
                    .proof_entries()
                    .iter()
                    .all(|entry| decode_binary_delta_export(entry.nld1_slice()).is_ok());

                if !ids_match || !all_nld1_valid {
                    (ValenceVerdict::Refuted, Some(container_blake3))
                } else if !has_proofs {
                    (ValenceVerdict::Unknown, Some(container_blake3))
                } else {
                    (ValenceVerdict::Verified, Some(container_blake3))
                }
            }
            Err(_err) => (ValenceVerdict::Refuted, None),
        };
        return build_valence_cache_entry(
            canonical_fn_blake3,
            expected_contract_id,
            expected_spec_id,
            verdict,
            proof_hash,
            observed_repos,
        );
    }

    if npkg_bytes.len() >= NPKG_MAGIC.len()
        && (npkg_bytes[..NPKG_MAGIC.len()] == NPKG_MAGIC
            || npkg_bytes[..NPKG_MAGIC_V2.len()] == NPKG_MAGIC_V2)
    {
        let (verdict, proof_hash) = match verify_npkg_structural_bytes(npkg_bytes) {
            Ok(view) => {
                let hdr_spec_hex = encode_hex(view.spec_id());
                let hdr_contract_hex = encode_hex(view.contract_id());
                if hdr_spec_hex == expected_spec_id && hdr_contract_hex == expected_contract_id {
                    // Legacy v1/v2 has no mandatory embedded NLD1 proof table: NEVER fabricate verified.
                    (ValenceVerdict::Unknown, Some(container_blake3))
                } else {
                    (ValenceVerdict::Refuted, Some(container_blake3))
                }
            }
            Err(_err) => (ValenceVerdict::Refuted, None),
        };
        return build_valence_cache_entry(
            canonical_fn_blake3,
            expected_contract_id,
            expected_spec_id,
            verdict,
            proof_hash,
            observed_repos,
        );
    }

    // Unrecognized / corrupted binary bytes fail closed to Refuted.
    build_valence_cache_entry(
        canonical_fn_blake3,
        expected_contract_id,
        expected_spec_id,
        ValenceVerdict::Refuted,
        None,
        observed_repos,
    )
}

fn require_json_digest<'a>(
    obj: &'a serde_json::Map<String, Value>,
    field: &str,
) -> Result<&'a str, ValenceBridgeError> {
    let raw = obj.get(field).and_then(Value::as_str).ok_or_else(|| {
        ValenceBridgeError::new(
            "E_VALENCE_EVIDENCE_MISSING_FIELD",
            format!("Noble evidence JSON missing required string field `{field}`"),
        )
    })?;
    check_digest(field, raw)?;
    Ok(raw)
}

/// Build an honest `valence.verification-receipt.v1` from a Noble evidence JSON document carrying
/// canonical lowercase 64-hex `spec_id`, `contract_id`, `abi_id`, and `impl_cert`.
///
/// Strict TCB rule: emits `"verified"` ONLY when the evidence explicitly attests verification
/// succeeded (without unverified `.unpkg` or `proof_present: false` markers) AND matches any
/// caller-supplied `expected_spec_id` / `expected_contract_id`. Otherwise emits `"unknown"` or
/// `"refuted"`.
pub fn build_valence_receipt_from_evidence_json(
    canonical_fn_blake3: &str,
    expected_spec_id: Option<&str>,
    expected_contract_id: Option<&str>,
    evidence_json: &str,
    observed_repos: BTreeSet<String>,
) -> Result<ValenceVerificationReceipt, ValenceBridgeError> {
    check_digest("canonical_fn_blake3", canonical_fn_blake3)?;
    if let Some(s) = expected_spec_id {
        check_digest("spec_id", s)?;
    }
    if let Some(c) = expected_contract_id {
        check_digest("contract_id", c)?;
    }

    let parsed: Value = serde_json::from_str(evidence_json).map_err(|err| {
        ValenceBridgeError::new(
            "E_VALENCE_EVIDENCE_JSON",
            format!("invalid Noble evidence JSON: {err}"),
        )
    })?;
    let obj = parsed.as_object().ok_or_else(|| {
        ValenceBridgeError::new(
            "E_VALENCE_EVIDENCE_JSON",
            "Noble evidence JSON root must be an object",
        )
    })?;

    let spec_id = require_json_digest(obj, "spec_id")?;
    let contract_id = require_json_digest(obj, "contract_id")?;
    let _abi_id = require_json_digest(obj, "abi_id")?;
    let impl_cert = require_json_digest(obj, "impl_cert")?;

    let target_spec = expected_spec_id.unwrap_or(spec_id);
    let target_contract = expected_contract_id.unwrap_or(contract_id);

    let id_mismatch = spec_id != target_spec || contract_id != target_contract;
    let explicitly_refuted = obj.get("verified").and_then(Value::as_bool) == Some(false)
        || obj.get("ok").and_then(Value::as_bool) == Some(false)
        || obj.get("verdict").and_then(Value::as_str) == Some("refuted");
    let unverified_marker = obj.get("proof_present").and_then(Value::as_bool) == Some(false)
        || obj.get("kind").and_then(Value::as_str) == Some("unpkg_unverified");
    let explicitly_verified = obj.get("verified").and_then(Value::as_bool) == Some(true)
        || obj
            .get("independent_kernel_verified")
            .and_then(Value::as_bool)
            == Some(true)
        || obj.get("verification_depth").and_then(Value::as_str) == Some("spec_verified");

    let verdict = if id_mismatch || explicitly_refuted {
        ValenceVerdict::Refuted
    } else if explicitly_verified && !unverified_marker {
        ValenceVerdict::Verified
    } else {
        ValenceVerdict::Unknown
    };

    build_valence_cache_entry(
        canonical_fn_blake3,
        target_contract,
        target_spec,
        verdict,
        Some(impl_cert.to_string()),
        observed_repos,
    )
}

/// Assemble a validated `valence.verification-cache.v1` store from one or more receipts.
pub fn build_valence_cache_store(
    receipts: Vec<ValenceVerificationReceipt>,
) -> Result<ValenceVerificationCache, ValenceBridgeError> {
    let mut cache = ValenceVerificationCache::new();
    for receipt in receipts {
        receipt.validate()?;
        cache.entries.insert(receipt.key_hash.clone(), receipt);
    }
    cache.validate()?;
    Ok(cache)
}

/// Pure end-to-end exporter for `noble valence-export`:
/// guards the `.nssa` source, extracts canonical per-function BLAKE3 hashes, evaluates optional
/// `.npkg` container or Noble evidence JSON without ever fabricating `verified`, and emits a
/// validated `valence.verification-cache.v1` store.
pub fn export_valence_cache_for_nssa(
    path: &str,
    nssa_source: &str,
    spec_id: &str,
    contract_id: &str,
    npkg_bytes: Option<&[u8]>,
    evidence_json: Option<&str>,
    observed_repos: BTreeSet<String>,
) -> Result<ValenceVerificationCache, ValenceBridgeError> {
    if npkg_bytes.is_some() && evidence_json.is_some() {
        return Err(ValenceBridgeError::new(
            "E_VALENCE_CONFLICTING_SOURCES",
            "pass either --npkg or --evidence, not both",
        ));
    }
    check_digest("spec_id", spec_id)?;
    check_digest("contract_id", contract_id)?;

    let report = guard_nssa_source(path, nssa_source);
    if !report.ok || report.functions.is_empty() {
        let first_err = report
            .diagnostics
            .first()
            .map(|d| format!("line {}: [{}] {}", d.line, d.code, d.message))
            .unwrap_or_else(|| "invalid .nssa source".to_string());
        return Err(ValenceBridgeError::new(
            "E_VALENCE_INVALID_NSSA",
            format!("cannot export Valence cache for invalid .nssa `{path}`: {first_err}"),
        ));
    }

    let mut receipts = Vec::with_capacity(report.functions.len());
    for func in &report.functions {
        let receipt = if let Some(bytes) = npkg_bytes {
            build_valence_receipt_from_npkg(
                &func.canonical_fn_blake3,
                spec_id,
                contract_id,
                bytes,
                observed_repos.clone(),
            )?
        } else if let Some(json_str) = evidence_json {
            build_valence_receipt_from_evidence_json(
                &func.canonical_fn_blake3,
                Some(spec_id),
                Some(contract_id),
                json_str,
                observed_repos.clone(),
            )?
        } else {
            // Strict TCB rule: without a verified .npkg v3 or evidence JSON, NEVER fabricate verified.
            build_valence_cache_entry(
                &func.canonical_fn_blake3,
                contract_id,
                spec_id,
                ValenceVerdict::Unknown,
                None,
                observed_repos.clone(),
            )?
        };
        receipts.push(receipt);
    }

    build_valence_cache_store(receipts)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn hex_fill(ch: char) -> String {
        ch.to_string().repeat(64)
    }

    #[test]
    fn guard_nssa_source_mem_fill_and_rename_invariance() {
        let mem_fill = include_str!("../../../fixtures/pilot/mem_fill.nssa");
        let report_a = guard_nssa_source("fixtures/pilot/mem_fill.nssa", mem_fill);
        assert!(report_a.ok, "mem_fill.nssa should pass: {report_a:?}");
        assert_eq!(report_a.schema, GUARD_NSSA_SCHEMA_V1);
        assert_eq!(report_a.functions.len(), 1);
        assert!(report_a.diagnostics.is_empty());
        let fn_a = &report_a.functions[0];
        assert_eq!(fn_a.name, "noble_mem_fill");
        assert!(fn_a.has_precondition);
        assert_eq!(fn_a.param_count, 4);
        assert!(validate_blake3_hex64(&fn_a.canonical_fn_blake3, "canonical_fn_blake3").is_ok());

        // Rename function, rename all SSA variables, alter comments/whitespace, and change filename.
        let renamed = "\
// completely different header comment
@pre readable_const 0 8

fn different_kernel_name(buf.u8 %guard_ro, buf.u8 %dst_buf, %count: i64, %fill_val: i64) -> i64 {
    %mask = const 255
    %masked = i64.and %fill_val, %mask
    for %idx in 0..%count {
        buf.store.u8 %dst_buf, %idx, %masked
    }
    ret %count
}
";
        let report_b = guard_nssa_source("other/path/renamed_copy.nssa", renamed);
        assert!(report_b.ok, "renamed copy should pass: {report_b:?}");
        assert_eq!(report_b.functions.len(), 1);
        assert_eq!(report_b.functions[0].name, "different_kernel_name");
        assert_eq!(
            report_a.functions[0].canonical_fn_blake3,
            report_b.functions[0].canonical_fn_blake3,
            "canonical_fn_blake3 MUST be invariant to function name, var names, comments, whitespace, and file path"
        );
    }

    #[test]
    fn guard_nssa_source_warns_on_buffer_kernel_without_precondition() {
        let src = "\
fn unguarded(buf.u8 %out, %len: i64) -> i64 {
  %zero = const 0
  for %i in 0..%len {
    buf.store.u8 %out, %i, %zero
  }
  ret %len
}
";
        let report = guard_nssa_source("unguarded.nssa", src);
        assert!(report.ok);
        assert_eq!(report.functions.len(), 1);
        assert!(!report.functions[0].has_precondition);
        assert_eq!(report.diagnostics.len(), 1);
        assert_eq!(report.diagnostics[0].code, "W_NSSA_MISSING_PRECONDITION");
        assert_eq!(report.diagnostics[0].severity, "warning");
    }

    #[test]
    fn guard_nssa_source_fails_closed_on_invalid_syntax_and_unbounded_loops() {
        let invalid = "fn broken(%a: i64) -> i64 {\n  %x = i64.add %a, %ghost\n  ret %x\n}\n";
        let rep = guard_nssa_source("broken.nssa", invalid);
        assert!(!rep.ok);
        assert!(rep.functions.is_empty());
        assert!(!rep.diagnostics.is_empty());
        assert_eq!(rep.diagnostics[0].severity, "error");
        assert!(rep.diagnostics[0].line >= 1);

        let unbounded =
            "fn spin(%a: i64) -> i64 {\n  while %a {\n    %x = const 1\n  }\n  ret %a\n}\n";
        let rep_loop = guard_nssa_source("spin.nssa", unbounded);
        assert!(!rep_loop.ok);
        assert!(rep_loop
            .diagnostics
            .iter()
            .any(|d| d.code == "E_NSSA_UNBOUNDED_LOOP" && d.severity == "error"));
    }

    #[test]
    fn guard_nssa_source_handles_multi_function_module() {
        let multi = "\
fn qty_validate(%v: i64) -> i64 {
  %lo = const 0
  %ok = i64.sge %v, %lo
  ret %ok
}

fn qty_add(%a: i64, %b: i64) -> i64 {
  %sum = i64.add %a, %b
  ret %sum
}
";
        let report = guard_nssa_source("multi.nssa", multi);
        assert!(report.ok, "multi-fn module should pass: {report:?}");
        assert_eq!(report.functions.len(), 2);
        assert_eq!(report.functions[0].name, "qty_validate");
        assert_eq!(report.functions[1].name, "qty_add");
        assert_ne!(
            report.functions[0].canonical_fn_blake3,
            report.functions[1].canonical_fn_blake3
        );
    }

    #[test]
    fn key_hash_matches_valence_core_length_prefixed_formula() {
        let fn_h = hex_fill('a');
        let contract_h = hex_fill('b');
        let policy_h = hex_fill('c');

        let got = compute_valence_key_hash(&fn_h, &contract_h, &policy_h, VERIFIER_KIND_NOBLE_NPKG);

        let mut expected_hasher = blake3::Hasher::new();
        for part in [
            PROOF_CACHE_KEY_DOMAIN.as_bytes(),
            fn_h.as_bytes(),
            contract_h.as_bytes(),
            policy_h.as_bytes(),
            b"noble_npkg",
        ] {
            expected_hasher.update(&(part.len() as u64).to_le_bytes());
            expected_hasher.update(part);
        }
        let expected = expected_hasher.finalize().to_hex().to_string();
        assert_eq!(got, expected);
        assert!(validate_blake3_hex64(&got, "key_hash").is_ok());
    }

    #[test]
    fn strict_tcb_never_fabricates_verified_without_real_verification() {
        let fn_h = hex_fill('a');
        let contract_h = hex_fill('b');
        let spec_h = hex_fill('c');
        let repos = BTreeSet::from(["OnixResearch/noble-lang".to_string()]);

        // Direct verified receipt without proof_artifact_hash is rejected fail-closed.
        let err = build_valence_cache_entry(
            &fn_h,
            &contract_h,
            &spec_h,
            ValenceVerdict::Verified,
            None,
            repos.clone(),
        )
        .expect_err("verified without proof_artifact_hash must fail");
        assert_eq!(err.code, "E_VALENCE_UNVERIFIED_RECEIPT");

        // Evidence JSON without verification proof emits Unknown, NEVER Verified.
        let unverified_evidence = serde_json::json!({
            "spec_id": spec_h,
            "contract_id": contract_h,
            "abi_id": hex_fill('d'),
            "impl_cert": hex_fill('e'),
            "proof_present": false
        })
        .to_string();
        let receipt_unknown = build_valence_receipt_from_evidence_json(
            &fn_h,
            Some(&spec_h),
            Some(&contract_h),
            &unverified_evidence,
            repos.clone(),
        )
        .expect("unverified evidence produces unknown receipt");
        assert_eq!(receipt_unknown.verdict, ValenceVerdict::Unknown);
        assert_eq!(receipt_unknown.provenance_badge, BADGE_NOBLE_NPKG_UNKNOWN);

        // Verified evidence JSON with matching IDs emits Verified + exact badge.
        let verified_evidence = serde_json::json!({
            "spec_id": spec_h,
            "contract_id": contract_h,
            "abi_id": hex_fill('d'),
            "impl_cert": hex_fill('e'),
            "verification_depth": "spec_verified",
            "proof_present": true
        })
        .to_string();
        let receipt_verified = build_valence_receipt_from_evidence_json(
            &fn_h,
            Some(&spec_h),
            Some(&contract_h),
            &verified_evidence,
            repos.clone(),
        )
        .expect("verified evidence produces verified receipt");
        assert_eq!(receipt_verified.verdict, ValenceVerdict::Verified);
        assert_eq!(receipt_verified.provenance_badge, BADGE_NOBLE_NPKG_VERIFIED);
        assert_eq!(
            receipt_verified.proof_artifact_hash.as_deref(),
            Some(hex_fill('e').as_str())
        );

        // Corrupt/random bytes passed as .npkg produce Refuted, NEVER Verified.
        let receipt_corrupt = build_valence_receipt_from_npkg(
            &fn_h,
            &spec_h,
            &contract_h,
            b"not-a-valid-npkg-container",
            repos,
        )
        .expect("corrupt bytes produce refuted receipt");
        assert_eq!(receipt_corrupt.verdict, ValenceVerdict::Refuted);
        assert_eq!(receipt_corrupt.provenance_badge, BADGE_NOBLE_NPKG_REFUTED);
    }

    #[test]
    fn fastvc_catches_oob_readonly_shift_overflow_ct_taint_and_proves_safe_bounds() {
        // 1. Real negative control: unsafe_oob_caller.nssa (readable_const 0 16, loads at 16)
        let oob_src = include_str!("../../../kernels/nssa1/unsafe_oob_caller.nssa");
        let rep_oob = guard_nssa_with_fastvc_and_cache(
            "kernels/nssa1/unsafe_oob_caller.nssa",
            oob_src,
            true,
            None,
        )
        .expect("fastvc check runs");
        assert!(!rep_oob.ok, "OOB caller must fail FastVC: {rep_oob:?}");
        let fvc_oob = rep_oob.fastvc.as_ref().expect("fastvc report");
        assert!(!fvc_oob.ok);
        assert!(!fvc_oob.execution_admitted);
        assert!(!fvc_oob.spec_verified);
        assert_eq!(fvc_oob.solver_status, "refuted");
        assert!(
            fvc_oob
                .diagnostics
                .iter()
                .any(|d| d.code == "E_FASTVC_OOB_ACCESS" && d.line == 8 && d.function == "unsafe_oob_caller"),
            "expected E_FASTVC_OOB_ACCESS at line 8: {:?}",
            fvc_oob.diagnostics
        );

        // 2. Write to read-only buffer + shift >= 64 + CT taint
        let bad_src = "\
// @contract.ct public(ro, out) secret(key)
@pre readable_const 0 16
@pre writable_const 1 16
fn bad_kernel(buf.u8 %ro, buf.u8 %out, %key: i64, %n: i64) -> i64 {
  %c64 = const 64
  %bad_sh = i64.shl %n, %c64
  buf.store.u8 %ro, 0, %bad_sh
  %m15 = const 15
  %kidx = i64.and %key, %m15
  %leak = buf.load.u8 %ro, %kidx
  if %key {
    buf.store.u8 %out, 0, %leak
  }
  ret %leak
}
";
        let rep_bad = guard_nssa_with_fastvc_and_cache("bad.nssa", bad_src, true, None)
            .expect("fastvc runs");
        assert!(!rep_bad.ok);
        let fvc_bad = rep_bad.fastvc.as_ref().expect("fastvc");
        assert!(fvc_bad
            .diagnostics
            .iter()
            .any(|d| d.code == "E_FASTVC_WRITE_TO_READONLY" && d.severity == "error"));
        assert!(fvc_bad
            .diagnostics
            .iter()
            .any(|d| d.code == "E_FASTVC_SHIFT_OOB" && d.severity == "error"));
        assert!(fvc_bad
            .diagnostics
            .iter()
            .any(|d| d.code == "W_FASTVC_CT_SECRET_INDEX"));
        assert!(fvc_bad
            .diagnostics
            .iter()
            .any(|d| d.code == "W_FASTVC_CT_SECRET_BRANCH"));
        assert!(fvc_bad.ct_policy_declared);
        assert!(fvc_bad.ct_hazard_count >= 2);

        // 3. Safe bounded kernel discharges Verus-checked Farkas LIA certificates
        let safe_src = "\
@pre readable_const 0 16
@pre writable_const 1 32
fn safe_copy(buf.u8 %ro, buf.u8 %out, %x: i64, %y: i64) -> i64 {
  %c0 = const 0
  %c8 = const 8
  %v0 = buf.load.u64 %ro, %c0
  %v1 = buf.load.u64 %ro, %c8
  buf.store.u64 %out, %c0, %v0
  buf.store.u64 %out, %c8, %v1
  ret %v0
}
";
        let rep_safe = guard_nssa_with_fastvc_and_cache("safe.nssa", safe_src, true, None)
            .expect("safe fastvc runs");
        assert!(rep_safe.ok, "safe kernel should pass: {rep_safe:?}");
        let fvc_safe = rep_safe.fastvc.as_ref().expect("fastvc");
        assert!(fvc_safe.ok);
        assert!(fvc_safe.proved_obligations >= 4);
        assert!(fvc_safe.verus_checked_certs >= 4);
        assert_eq!(fvc_safe.solver_status, "certified_local_verus");
        assert!(!fvc_safe.execution_admitted);
        assert!(!fvc_safe.spec_verified);
    }

    #[test]
    fn guard_nssa_valence_cache_early_cutoff_hit_vs_miss_never_fabricates_verified() {
        let mem_fill = include_str!("../../../fixtures/pilot/mem_fill.nssa");
        let base_rep = guard_nssa_source("fixtures/pilot/mem_fill.nssa", mem_fill);
        let fn_hash = base_rep.functions[0].canonical_fn_blake3.clone();
        let contract_h = hex_fill('b');
        let spec_h = hex_fill('c');
        let proof_h = hex_fill('e');
        let repos = BTreeSet::from(["OnixResearch/noble-lang".to_string()]);

        // Verified receipt -> early-cutoff hit
        let verified_receipt = build_valence_cache_entry(
            &fn_hash,
            &contract_h,
            &spec_h,
            ValenceVerdict::Verified,
            Some(proof_h.clone()),
            repos.clone(),
        )
        .expect("verified receipt");
        let verified_cache =
            build_valence_cache_store(vec![verified_receipt.clone()]).expect("cache store");
        let rep_hit = guard_nssa_with_fastvc_and_cache(
            "fixtures/pilot/mem_fill.nssa",
            mem_fill,
            true,
            Some(&verified_cache),
        )
        .expect("guard with verified cache");
        assert!(rep_hit.ok);
        let cache_hit = rep_hit.cache.as_ref().expect("cache lookup");
        assert_eq!(cache_hit.hit_count, 1);
        assert_eq!(cache_hit.miss_count, 0);
        assert!(cache_hit.early_cutoff_eligible);
        assert!(!cache_hit.execution_admitted);
        assert!(cache_hit.lookups[0].cache_hit);
        assert_eq!(cache_hit.lookups[0].verdict, ValenceVerdict::Verified);
        assert_eq!(
            cache_hit.lookups[0].proof_artifact_hash.as_deref(),
            Some(proof_h.as_str())
        );
        assert_eq!(
            cache_hit.lookups[0].key_hash.as_deref(),
            Some(verified_receipt.key_hash.as_str())
        );

        // Empty cache -> miss, NEVER verified
        let empty_cache = ValenceVerificationCache::new();
        let rep_miss = guard_nssa_with_fastvc_and_cache(
            "fixtures/pilot/mem_fill.nssa",
            mem_fill,
            false,
            Some(&empty_cache),
        )
        .expect("guard with empty cache");
        let cache_miss = rep_miss.cache.as_ref().expect("cache lookup");
        assert_eq!(cache_miss.hit_count, 0);
        assert_eq!(cache_miss.miss_count, 1);
        assert!(!cache_miss.early_cutoff_eligible);
        assert!(!cache_miss.lookups[0].cache_hit);
        assert_eq!(cache_miss.lookups[0].verdict, ValenceVerdict::Unknown);
        assert!(cache_miss.lookups[0].proof_artifact_hash.is_none());

        // Unknown receipt in cache -> NOT a verified cache hit!
        let unknown_receipt = build_valence_cache_entry(
            &fn_hash,
            &contract_h,
            &spec_h,
            ValenceVerdict::Unknown,
            None,
            repos,
        )
        .expect("unknown receipt");
        let unknown_cache = build_valence_cache_store(vec![unknown_receipt]).expect("cache store");
        let rep_unk = guard_nssa_with_fastvc_and_cache(
            "fixtures/pilot/mem_fill.nssa",
            mem_fill,
            false,
            Some(&unknown_cache),
        )
        .expect("guard with unknown cache");
        let cache_unk = rep_unk.cache.as_ref().expect("cache lookup");
        assert_eq!(cache_unk.hit_count, 0);
        assert_eq!(cache_unk.miss_count, 1);
        assert!(!cache_unk.early_cutoff_eligible);
        assert!(!cache_unk.lookups[0].cache_hit);
        assert_eq!(cache_unk.lookups[0].verdict, ValenceVerdict::Unknown);

        // Annotated mem_fill produces identical canonical_fn_blake3 and hits the same verified cache!
        let mem_fill_ann = include_str!("../../../fixtures/pilot/mem_fill_annotated.nssa");
        let rep_ann = guard_nssa_with_fastvc_and_cache(
            "fixtures/pilot/mem_fill_annotated.nssa",
            mem_fill_ann,
            true,
            Some(&verified_cache),
        )
        .expect("annotated mem_fill");
        assert!(rep_ann.ok);
        assert_eq!(rep_ann.functions[0].canonical_fn_blake3, fn_hash);
        assert!(rep_ann.cache.as_ref().expect("cache").early_cutoff_eligible);
    }
}
