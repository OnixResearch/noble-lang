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

use noble_lower::nssa_merkle::{hash_nssa_source, MerkleFnMeta};
use noble_ssa_ast::parse_store_world_ssa;
use noble_verify_core::binary_delta_export::decode_binary_delta_export;
use noble_verify_core::npkg_core::{verify_npkg_structural_bytes, NPKG_MAGIC, NPKG_MAGIC_V2};
use noble_verify_core::npkg_v3_core::verify_npkg_v3_structural_bytes;
use noble_verify_core::pqc_lms::encode_hex;
use noble_verify_core::recipe::validate_blake3_hex64;
use serde::{Deserialize, Serialize};
use serde_json::Value;

use crate::workflow_cli::{is_unpkg_magic, verify_unpkg_structural_bytes};

/// Schema identifier for `<5ms` `.nssa` shift-left guard reports.
pub const GUARD_NSSA_SCHEMA_V1: &str = "noble.guard-nssa.v1";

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

/// Canonical `<5ms` shift-left guard report (`noble.guard-nssa.v1`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct NssaGuardReport {
    pub schema: String,
    pub ok: bool,
    pub file: String,
    pub functions: Vec<NssaGuardedFunction>,
    pub diagnostics: Vec<NssaGuardDiagnostic>,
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

/// Run the `<5ms` shift-left structural guard and canonical BLAKE3 kernel fingerprinter on `.nssa`
/// source text.
///
/// Uses the real Noble SSA parsers (`noble-ssa-ast::parse_store_world_ssa` for single-function
/// `StoreWorld` kernels and `noble-ssa::nssa_merkle::hash_nssa_source` for multi-function modules).
/// Fails closed (`ok: false`) on any syntax, validation, or definite-assignment error.
/// Canonical function hashes are independent of filename, comments, whitespace, variable names,
/// and function names.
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
        };
    }

    let sw_err = match parse_store_world_ssa(source) {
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
            };
        }
        Err(err) => Some(err),
    };

    let mod_err = match hash_nssa_source(source) {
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
    }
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
}
