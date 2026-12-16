//! Noble Adversarial Spec-Breaker & 6-Class Spec Red-Teamer.
//!
//! Full Rust port of `tools/noble-spec-dossier/spec-breaker.mjs`.
//! Strictly an adversarial spec-hardening & pre-signoff audit tool
//! (`trust_role: "adversarial-spec-red-team"`).

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use serde::Serialize;
use serde_json::{json, Map, Value};

use crate::canon::{blake3_domain, canonicalize_serde_value};
use crate::dossier::{DOMAIN_DOSSIER_V1, DOMAIN_DOSSIER_V2, DOMAIN_ORACLE_VECTOR};
use crate::identity::{DOMAIN_ABI, DOMAIN_CONTRACT, DOMAIN_SPEC_V1, DOMAIN_SPEC_V2};

pub const REPORT_SCHEMA: &str = "noble-spec-breaker-report/v1";
pub const REDTEAM_REPORT_SCHEMA: &str = "noble-spec-breaker-redteam/v1";
pub const SELFTEST_SCHEMA: &str = "noble-spec-breaker-selftest/v1";
pub const BATCH_SCHEMA: &str = "noble-spec-breaker-batch/v1";
pub const TRUST_ROLE: &str = "adversarial-spec-red-team";
pub const E_SPEC_REDTEAM_EXPLOIT_FOUND: &str = "E_SPEC_REDTEAM_EXPLOIT_FOUND";

const CALLEE_SAVED_SYSV_X86_64: &[&str] = &["rbx", "rbp", "r12", "r13", "r14", "r15", "rsp"];
const U64_MAX_I128: i128 = u64::MAX as i128;
const U64_WRAP_NEAR_I128: i128 = U64_MAX_I128 - 64;
const I64_MAX_I128: i128 = i64::MAX as i128;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize)]
pub enum Severity {
    #[serde(rename = "critical")]
    Critical,
    #[serde(rename = "high")]
    High,
    #[serde(rename = "medium")]
    Medium,
    #[serde(rename = "low")]
    Low,
    #[serde(rename = "info")]
    Info,
}

impl Severity {
    pub const fn weight(self) -> u32 {
        match self {
            Self::Critical => 25,
            Self::High => 15,
            Self::Medium => 7,
            Self::Low => 3,
            Self::Info => 0,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize)]
pub enum RiskGrade {
    #[serde(rename = "F_BROKEN_SPEC")]
    FBrokenSpec,
    #[serde(rename = "D_VULNERABLE")]
    DVulnerable,
    #[serde(rename = "C_REWARD_HACK_RISK")]
    CRewardHackRisk,
    #[serde(rename = "B_MINOR_GAPS")]
    BMinorGaps,
    #[serde(rename = "A_HARDENED")]
    AHardened,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize)]
pub enum RedTeamAttackClass {
    #[serde(rename = "constant_degenerate")]
    ConstantDegenerate,
    #[serde(rename = "tail_truncation")]
    TailTruncation,
    #[serde(rename = "off_by_one_boundary")]
    OffByOneBoundary,
    #[serde(rename = "non_canonical_accept")]
    NonCanonicalAccept,
    #[serde(rename = "missing_failure_wipe")]
    MissingFailureWipe,
    #[serde(rename = "unbounded_resource_dos")]
    UnboundedResourceDos,
}

impl RedTeamAttackClass {
    pub const ALL: [Self; 6] = [
        Self::ConstantDegenerate,
        Self::TailTruncation,
        Self::OffByOneBoundary,
        Self::NonCanonicalAccept,
        Self::MissingFailureWipe,
        Self::UnboundedResourceDos,
    ];
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct SuggestedMutant {
    pub id: String,
    pub description: String,
    pub target_clause: String,
    pub attack_vector: Value,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct AuditFinding {
    pub id: String,
    pub category: String,
    pub severity: Severity,
    pub title: String,
    pub loophole_mechanism: String,
    pub evidence: Value,
    pub human_review_question: String,
    pub suggested_mutant: Option<SuggestedMutant>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct FindingsBySeverity {
    pub critical: usize,
    pub high: usize,
    pub medium: usize,
    pub low: usize,
    pub info: usize,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct SpecBreakerAuditReport {
    pub schema: &'static str,
    pub trust_role: &'static str,
    pub dossier_path: String,
    pub title: String,
    pub frozen: bool,
    pub integrity_verified: bool,
    pub identity: Value,
    pub vulnerability_score: u32,
    pub risk_grade: RiskGrade,
    pub blocking_findings_count: usize,
    pub findings_by_severity: FindingsBySeverity,
    pub checks: Value,
    pub human_review_questions: Vec<String>,
    pub suggested_mutants: Vec<SuggestedMutant>,
    pub findings: Vec<AuditFinding>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct RedTeamClassResult {
    pub attack_class: RedTeamAttackClass,
    pub refuted: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct RedTeamExploit {
    pub attack_class: RedTeamAttackClass,
    pub severity: Severity,
    pub witness_input: Value,
    pub malicious_output: Value,
    pub human_question: String,
    pub suggested_spec_clause: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct RedTeamReport {
    pub schema: &'static str,
    pub trust_role: &'static str,
    pub dossier_path: String,
    pub title: String,
    pub status: &'static str,
    pub error_code: Option<&'static str>,
    pub attack_classes_tested: usize,
    pub attack_classes_refuted: usize,
    pub surviving_exploits_count: usize,
    pub class_results: Vec<RedTeamClassResult>,
    pub surviving_exploits: Vec<RedTeamExploit>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct SelfTestCaseSummary {
    pub name: String,
    pub passed: bool,
    pub vulnerability_score: u32,
    pub risk_grade: RiskGrade,
    pub finding_ids: Vec<String>,
    pub detail: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct CommittedDossierSummary {
    pub file: String,
    pub integrity_verified: bool,
    pub vulnerability_score: u32,
    pub risk_grade: RiskGrade,
    pub findings_by_severity: FindingsBySeverity,
    pub human_review_questions_count: usize,
    pub suggested_mutants_count: usize,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct SpecBreakerSelfTestReport {
    pub schema: &'static str,
    pub trust_role: &'static str,
    pub passed: bool,
    pub adversarial_cases_passed: usize,
    pub committed_dossiers_audited: usize,
    pub adversarial_results: Vec<SelfTestCaseSummary>,
    pub committed_dossier_summary: Vec<CommittedDossierSummary>,
}

fn parse_i128_value(v: &Value) -> Option<i128> {
    if let Some(i) = v.as_i64() {
        return Some(i128::from(i));
    }
    if let Some(u) = v.as_u64() {
        return Some(i128::from(u));
    }
    if let Some(s) = v.as_str() {
        let trimmed = s.trim();
        if let Some(rest) = trimmed.strip_prefix("-0x").or_else(|| trimmed.strip_prefix("-0X")) {
            if !rest.is_empty() && rest.bytes().all(|b| b.is_ascii_hexdigit()) {
                return i128::from_str_radix(rest, 16).ok().map(|n| -n);
            }
            return None;
        }
        if let Some(rest) = trimmed.strip_prefix("0x").or_else(|| trimmed.strip_prefix("0X")) {
            if !rest.is_empty() && rest.bytes().all(|b| b.is_ascii_hexdigit()) {
                return i128::from_str_radix(rest, 16).ok();
            }
            return None;
        }
        let digits = trimmed.strip_prefix('-').unwrap_or(trimmed);
        if !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit()) {
            return trimmed.parse::<i128>().ok();
        }
    }
    None
}

fn collect_numeric_values(val: &Value, out: &mut Vec<i128>, depth: usize) {
    if depth > 8 || val.is_null() {
        return;
    }
    if let Some(bi) = parse_i128_value(val) {
        out.push(bi);
        return;
    }
    if let Some(arr) = val.as_array() {
        if arr.len() <= 64 {
            for item in arr {
                collect_numeric_values(item, out, depth + 1);
            }
        } else {
            for item in &arr[..16] {
                collect_numeric_values(item, out, depth + 1);
            }
            for item in &arr[arr.len() - 16..] {
                collect_numeric_values(item, out, depth + 1);
            }
            let mut min_v: Option<i128> = None;
            let mut max_v: Option<i128> = None;
            for item in arr {
                if let Some(b) = parse_i128_value(item) {
                    min_v = Some(min_v.map_or(b, |m| m.min(b)));
                    max_v = Some(max_v.map_or(b, |m| m.max(b)));
                }
            }
            if let Some(m) = min_v {
                out.push(m);
            }
            if let Some(m) = max_v {
                out.push(m);
            }
        }
        return;
    }
    if let Some(obj) = val.as_object() {
        for v in obj.values() {
            collect_numeric_values(v, out, depth + 1);
        }
    }
}

fn is_lowercase_hex64(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

fn parse_json_safe(raw: Option<&str>) -> Option<Value> {
    raw.and_then(|s| serde_json::from_str::<Value>(s).ok())
}

fn canonical_json_fallback(val: &Value) -> String {
    if let Ok(c) = canonicalize_serde_value(val) {
        return c.into_inner();
    }
    // Fallback for test/draft objects containing non-canon float values (e.g. kill_rate: 0.9)
    fn sort_val(v: &Value) -> Value {
        match v {
            Value::Null | Value::Bool(_) | Value::Number(_) | Value::String(_) => v.clone(),
            Value::Array(a) => Value::Array(a.iter().map(sort_val).collect()),
            Value::Object(m) => {
                let sorted: BTreeMap<String, Value> =
                    m.iter().map(|(k, v)| (k.clone(), sort_val(v))).collect();
                let mut out = Map::with_capacity(sorted.len());
                for (k, v) in sorted {
                    out.insert(k, v);
                }
                Value::Object(out)
            }
        }
    }
    serde_json::to_string(&sort_val(val)).unwrap_or_default()
}

fn classify_risk_grade(score: u32, critical_count: usize, high_count: usize) -> RiskGrade {
    if critical_count > 0 || score >= 60 {
        RiskGrade::FBrokenSpec
    } else if high_count >= 2 || score >= 40 {
        RiskGrade::DVulnerable
    } else if high_count >= 1 || score >= 20 {
        RiskGrade::CRewardHackRisk
    } else if score > 0 {
        RiskGrade::BMinorGaps
    } else {
        RiskGrade::AHardened
    }
}

fn find_prime_modulus(spec_ast: &Value) -> Option<i128> {
    let obj = spec_ast.as_object()?;
    let text = serde_json::to_string(obj).unwrap_or_default();
    // Look for `"q":<digits>`
    let mut search = text.as_str();
    while let Some(idx) = search.find("\"q\"") {
        let after = search[idx + 3..].trim_start();
        if let Some(after_colon) = after.strip_prefix(':') {
            let digits_str = after_colon.trim_start();
            let digit_len = digits_str
                .bytes()
                .take_while(|b| b.is_ascii_digit())
                .count();
            if digit_len > 0 {
                if let Ok(q) = digits_str[..digit_len].parse::<i128>() {
                    if q > 2 {
                        return Some(q);
                    }
                }
            }
        }
        search = &search[idx + 3..];
    }
    if let Some(q) = obj
        .get("params")
        .and_then(|p| p.get("q"))
        .and_then(Value::as_i64)
    {
        return Some(i128::from(q));
    }
    None
}

fn is_error_decision_row(row: &Value) -> bool {
    if let Some(rc) = row.get("rc").and_then(parse_i128_value) {
        if rc < 0 {
            return true;
        }
    }
    let label = row
        .get("case")
        .or_else(|| row.get("outcome"))
        .and_then(Value::as_str)
        .unwrap_or("")
        .to_ascii_lowercase();
    [
        "err",
        "bad",
        "invalid",
        "denied",
        "deny",
        "reject",
        "oob",
        "full",
        "stale",
        "unbooted",
        "revoked",
        "insufficient",
        "forbid",
        "unknown",
    ]
    .iter()
    .any(|kw| label.contains(kw))
}

fn row_explicitly_bounds_mutation(row: &Value) -> bool {
    let fields = [
        row.get("mutation"),
        row.get("state_mutation"),
        row.get("memory_effect"),
        row.get("root_nvme_write_footprint"),
    ];
    let lower_strs: Vec<String> = fields
        .iter()
        .filter_map(|v| v.and_then(Value::as_str))
        .map(str::to_ascii_lowercase)
        .collect();
    if lower_strs.is_empty() {
        return false;
    }
    lower_strs.iter().any(|s| {
        s == "none"
            || s == "unchanged"
            || s.ends_with("_only")
            || s.contains("zero")
            || s.contains("untouched")
            || s.contains("no mutation")
            || s.contains("no write")
            || s.contains("audit only")
            || s.contains("fail-closed")
            || s.contains("read-only")
    })
}

fn contains_any(haystack_lower: &str, needles: &[&str]) -> bool {
    needles.iter().any(|n| haystack_lower.contains(n))
}

fn is_narrow_domain_field(field: &str) -> bool {
    let f = field.to_ascii_lowercase();
    contains_any(
        &f,
        &[
            "phase", "flag", "flags", "active", "mode", "booted", "revoked", "live", "op",
            "sub_op", "opcode", "nsid", "slot", "qsize", "strict",
        ],
    )
}

/// Runs all 6 adversarial red-team analyzers against a parsed dossier object.
pub fn audit_dossier_object(
    outer: &Value,
    dossier_path: &str,
) -> Result<SpecBreakerAuditReport, String> {
    let dossier = match outer.get("dossier") {
        Some(d) if d.is_object() => d,
        None if outer.is_object() => outer,
        _ => return Err(format!("Invalid dossier JSON object at {dossier_path}")),
    };
    let dossier_obj = dossier
        .as_object()
        .ok_or_else(|| format!("Invalid dossier JSON object at {dossier_path}"))?;

    let mut findings: Vec<AuditFinding> = Vec::new();

    let spec_obj = parse_json_safe(outer.get("spec_canonical_json").and_then(Value::as_str))
        .or_else(|| dossier.get("spec_layer").cloned());
    let contract_obj =
        parse_json_safe(outer.get("contract_canonical_json").and_then(Value::as_str))
            .or_else(|| dossier.get("contract_layer").cloned());
    let abi_obj = parse_json_safe(outer.get("abi_canonical_json").and_then(Value::as_str))
        .or_else(|| {
            dossier
                .get("abi_layers")
                .and_then(Value::as_array)
                .and_then(|a| a.first())
                .cloned()
        });
    let empty_obj = Value::Object(Map::new());
    let spec_ast = spec_obj
        .as_ref()
        .and_then(|s| s.get("pure_spec_ast"))
        .unwrap_or(&empty_obj);
    let identity = dossier.get("identity").unwrap_or(&empty_obj);
    let empty_vec = Vec::new();
    let decision_table = dossier
        .get("decision_table")
        .and_then(Value::as_array)
        .unwrap_or(&empty_vec);
    let witnesses = dossier
        .get("satisfiability_witnesses")
        .and_then(Value::as_array)
        .unwrap_or(&empty_vec);
    let oracle_vectors = dossier
        .get("oracle_vectors")
        .and_then(Value::as_array)
        .unwrap_or(&empty_vec);
    let dual_spec = dossier.get("dual_spec_agreement").unwrap_or(&empty_obj);
    let mut_summary = dossier.get("mutation_kill_summary").unwrap_or(&empty_obj);
    let mut_results = mut_summary
        .get("results")
        .and_then(Value::as_array)
        .unwrap_or(&empty_vec);
    let params = contract_obj
        .as_ref()
        .and_then(|c| c.get("types"))
        .and_then(|t| t.get("params"))
        .and_then(Value::as_array)
        .unwrap_or(&empty_vec);
    let ownership = contract_obj
        .as_ref()
        .and_then(|c| c.get("ownership"))
        .unwrap_or(&empty_obj);
    let buffer_params: Vec<&Value> = params
        .iter()
        .filter(|p| {
            p.get("kind")
                .and_then(Value::as_str)
                .is_some_and(|k| k.starts_with("buf"))
        })
        .collect();

    // =========================================================================
    // 1. Cryptographic 4-Layer Integrity & Freeze Audit
    // =========================================================================
    let mut integrity_verified = true;
    let mut vector_hash_mismatches = 0usize;

    let declared_dossier_b3 = dossier.get("dossier_blake3").and_then(Value::as_str);
    if !declared_dossier_b3.is_some_and(is_lowercase_hex64) {
        integrity_verified = false;
        findings.push(AuditFinding {
            id: "SB_INT_001_MISSING_DOSSIER_HASH".to_string(),
            category: "integrity".to_string(),
            severity: Severity::Critical,
            title: "Missing or malformed dossier_blake3".to_string(),
            loophole_mechanism: "Without a valid content-addressed dossier_blake3, downstream agents cannot bind proofs or approvals to an immutable spec snapshot.".to_string(),
            evidence: json!({ "declared_dossier_blake3": declared_dossier_b3 }),
            human_review_question: "Should this dossier be re-frozen with a canonical BLAKE3 digest before any AI synthesis begins?".to_string(),
            suggested_mutant: None,
        });
    } else if let Some(decl_b3) = declared_dossier_b3 {
        let mut core = dossier_obj.clone();
        core.remove("dossier_blake3");
        let dossier_domain = if dossier.get("schema").and_then(Value::as_str)
            == Some(DOMAIN_DOSSIER_V2)
        {
            DOMAIN_DOSSIER_V2
        } else {
            DOMAIN_DOSSIER_V1
        };
        let canon_core = canonical_json_fallback(&Value::Object(core));
        let recomputed = blake3_domain(dossier_domain, canon_core.as_bytes())
            .map(|h| h.into_inner())
            .unwrap_or_default();
        if recomputed != decl_b3.to_ascii_lowercase() {
            integrity_verified = false;
            findings.push(AuditFinding {
                id: "SB_INT_002_DOSSIER_HASH_MISMATCH".to_string(),
                category: "integrity".to_string(),
                severity: Severity::Critical,
                title: "dossier_blake3 tamper or canonical mismatch detected".to_string(),
                loophole_mechanism: "Dossier contents diverged from declared dossier_blake3, allowing silent spec mutation post-signoff.".to_string(),
                evidence: json!({ "declared": decl_b3, "recomputed": recomputed }),
                human_review_question: "Was this frozen dossier modified after generation? Reject and regenerate from clean freeze script.".to_string(),
                suggested_mutant: None,
            });
        }
    }

    let spec_canon_raw = outer
        .get("spec_canonical_json")
        .and_then(Value::as_str)
        .filter(|s| !s.trim().is_empty());
    match spec_canon_raw {
        None => {
            integrity_verified = false;
            findings.push(AuditFinding {
                id: "SB_INT_003_MISSING_SPEC_CANONICAL_JSON".to_string(),
                category: "integrity".to_string(),
                severity: Severity::Critical,
                title: "Missing required Layer 1 spec_canonical_json payload".to_string(),
                loophole_mechanism: "Omitting outer spec_canonical_json silently bypasses Layer 1 spec_id integrity verification.".to_string(),
                evidence: json!({
                    "declared": identity.get("spec_id").cloned().unwrap_or(Value::Null),
                    "spec_canonical_json": outer.get("spec_canonical_json").cloned().unwrap_or(Value::Null),
                }),
                human_review_question: "Regenerate this dossier so Layer 1 spec_canonical_json is explicitly bound and verified.".to_string(),
                suggested_mutant: None,
            });
        }
        Some(spec_raw) => {
            let spec_domain = if identity.get("spec_domain").and_then(Value::as_str)
                == Some(DOMAIN_SPEC_V2)
                || dossier.get("schema").and_then(Value::as_str) == Some(DOMAIN_DOSSIER_V2)
                || dossier
                    .get("behavioral_spec_binding")
                    .is_some_and(|v| !v.is_null())
            {
                DOMAIN_SPEC_V2
            } else {
                DOMAIN_SPEC_V1
            };
            let recomputed_spec = blake3_domain(spec_domain, spec_raw.as_bytes())
                .map(|h| h.into_inner())
                .unwrap_or_default();
            let declared_spec = identity
                .get("spec_id")
                .and_then(Value::as_str)
                .unwrap_or("")
                .to_ascii_lowercase();
            if recomputed_spec != declared_spec {
                integrity_verified = false;
                findings.push(AuditFinding {
                    id: "SB_INT_003_SPEC_ID_MISMATCH".to_string(),
                    category: "integrity".to_string(),
                    severity: Severity::Critical,
                    title: "Layer 1 spec_id does not match spec_canonical_json".to_string(),
                    loophole_mechanism: "Spec AST tampered relative to identity.spec_id.".to_string(),
                    evidence: json!({
                        "declared": identity.get("spec_id").cloned().unwrap_or(Value::Null),
                        "recomputed": recomputed_spec,
                    }),
                    human_review_question: "Verify why Layer 1 spec_id does not match spec_canonical_json before sign-off.".to_string(),
                    suggested_mutant: None,
                });
            }
            let parsed_spec = parse_json_safe(Some(spec_raw));
            let spec_schema_ok = parsed_spec.as_ref().and_then(Value::as_object).is_some_and(
                |o| {
                    o.get("pure_spec_ast").is_some_and(Value::is_object)
                        && o.get("spec_sem_id")
                            .and_then(Value::as_str)
                            .is_some_and(|s| !s.is_empty())
                },
            );
            if !spec_schema_ok {
                integrity_verified = false;
                findings.push(AuditFinding {
                    id: "SB_INT_003_INVALID_SPEC_CANONICAL_JSON".to_string(),
                    category: "integrity".to_string(),
                    severity: Severity::Critical,
                    title: "Layer 1 spec_canonical_json failed schema validation".to_string(),
                    loophole_mechanism: "Malformed spec_canonical_json allows bypassing Layer 1 behavioral AST inspection.".to_string(),
                    evidence: json!({ "declared": identity.get("spec_id").cloned().unwrap_or(Value::Null) }),
                    human_review_question: "Fix spec_canonical_json so it decodes to an object with pure_spec_ast and spec_sem_id.".to_string(),
                    suggested_mutant: None,
                });
            }
        }
    }

    let contract_canon_raw = outer
        .get("contract_canonical_json")
        .and_then(Value::as_str)
        .filter(|s| !s.trim().is_empty());
    match contract_canon_raw {
        None => {
            integrity_verified = false;
            findings.push(AuditFinding {
                id: "SB_INT_004_MISSING_CONTRACT_CANONICAL_JSON".to_string(),
                category: "integrity".to_string(),
                severity: Severity::Critical,
                title: "Missing required Layer 2 contract_canonical_json payload".to_string(),
                loophole_mechanism: "Omitting outer contract_canonical_json silently bypasses Layer 2 contract_id integrity verification.".to_string(),
                evidence: json!({
                    "declared": identity.get("contract_id").cloned().unwrap_or(Value::Null),
                    "contract_canonical_json": outer.get("contract_canonical_json").cloned().unwrap_or(Value::Null),
                }),
                human_review_question: "Regenerate this dossier so Layer 2 contract_canonical_json is explicitly bound and verified.".to_string(),
                suggested_mutant: None,
            });
        }
        Some(contract_raw) => {
            let recomputed_contract = blake3_domain(DOMAIN_CONTRACT, contract_raw.as_bytes())
                .map(|h| h.into_inner())
                .unwrap_or_default();
            let declared_contract = identity
                .get("contract_id")
                .and_then(Value::as_str)
                .unwrap_or("")
                .to_ascii_lowercase();
            if recomputed_contract != declared_contract {
                integrity_verified = false;
                findings.push(AuditFinding {
                    id: "SB_INT_004_CONTRACT_ID_MISMATCH".to_string(),
                    category: "integrity".to_string(),
                    severity: Severity::Critical,
                    title: "Layer 2 contract_id does not match contract_canonical_json".to_string(),
                    loophole_mechanism: "Contract types/ownership/capabilities tampered relative to identity.contract_id.".to_string(),
                    evidence: json!({
                        "declared": identity.get("contract_id").cloned().unwrap_or(Value::Null),
                        "recomputed": recomputed_contract,
                    }),
                    human_review_question: "Verify why Layer 2 contract_id does not match contract_canonical_json.".to_string(),
                    suggested_mutant: None,
                });
            }
            let parsed_contract = parse_json_safe(Some(contract_raw));
            let expected_spec = identity
                .get("spec_id")
                .and_then(Value::as_str)
                .unwrap_or("")
                .to_ascii_lowercase();
            let contract_schema_ok = parsed_contract
                .as_ref()
                .and_then(Value::as_object)
                .is_some_and(|o| {
                    o.get("spec_id")
                        .and_then(Value::as_str)
                        .unwrap_or("")
                        .to_ascii_lowercase()
                        == expected_spec
                        && o.get("types").is_some_and(Value::is_object)
                        && o.get("ownership").is_some_and(Value::is_object)
                });
            if !contract_schema_ok {
                integrity_verified = false;
                findings.push(AuditFinding {
                    id: "SB_INT_004_INVALID_CONTRACT_CANONICAL_JSON".to_string(),
                    category: "integrity".to_string(),
                    severity: Severity::Critical,
                    title: "Layer 2 contract_canonical_json failed schema or spec_id binding check"
                        .to_string(),
                    loophole_mechanism: "Malformed or unlinked contract_canonical_json bypasses Layer 2 contract verification.".to_string(),
                    evidence: json!({
                        "declared": identity.get("contract_id").cloned().unwrap_or(Value::Null),
                        "bound_spec_id": parsed_contract.as_ref().and_then(|c| c.get("spec_id")).cloned().unwrap_or(Value::Null),
                    }),
                    human_review_question: "Fix contract_canonical_json so it binds identity.spec_id with valid types and ownership.".to_string(),
                    suggested_mutant: None,
                });
            }
        }
    }

    let abi_canon_raw = outer
        .get("abi_canonical_json")
        .and_then(Value::as_str)
        .filter(|s| !s.trim().is_empty());
    let first_abi_val = identity
        .get("abi_ids")
        .and_then(Value::as_array)
        .and_then(|a| a.first());
    match abi_canon_raw {
        None => {
            integrity_verified = false;
            findings.push(AuditFinding {
                id: "SB_INT_005_MISSING_ABI_CANONICAL_JSON".to_string(),
                category: "integrity".to_string(),
                severity: Severity::Critical,
                title: "Missing required Layer 3 abi_canonical_json payload".to_string(),
                loophole_mechanism: "Omitting outer abi_canonical_json silently bypasses Layer 3 abi_id integrity verification.".to_string(),
                evidence: json!({
                    "declared": first_abi_val.and_then(|a| a.get("abi_id")).cloned().unwrap_or(Value::Null),
                    "abi_canonical_json": outer.get("abi_canonical_json").cloned().unwrap_or(Value::Null),
                }),
                human_review_question: "Regenerate this dossier so Layer 3 abi_canonical_json is explicitly bound and verified.".to_string(),
                suggested_mutant: None,
            });
        }
        Some(abi_raw) => {
            let recomputed_abi = blake3_domain(DOMAIN_ABI, abi_raw.as_bytes())
                .map(|h| h.into_inner())
                .unwrap_or_default();
            let abi_match = identity
                .get("abi_ids")
                .and_then(Value::as_array)
                .is_some_and(|arr| {
                    arr.iter().any(|a| {
                        a.get("abi_id")
                            .and_then(Value::as_str)
                            .unwrap_or("")
                            .to_ascii_lowercase()
                            == recomputed_abi
                    })
                });
            if !abi_match {
                integrity_verified = false;
                findings.push(AuditFinding {
                    id: "SB_INT_005_ABI_ID_MISMATCH".to_string(),
                    category: "integrity".to_string(),
                    severity: Severity::Critical,
                    title: "Layer 3 abi_id does not match abi_canonical_json".to_string(),
                    loophole_mechanism: "ABI stack/clobber bounds tampered relative to identity.abi_ids.".to_string(),
                    evidence: json!({
                        "declared": first_abi_val.and_then(|a| a.get("abi_id")).cloned().unwrap_or(Value::Null),
                        "recomputed": recomputed_abi,
                    }),
                    human_review_question: "Verify why Layer 3 abi_id does not match abi_canonical_json.".to_string(),
                    suggested_mutant: None,
                });
            }
            let parsed_abi = parse_json_safe(Some(abi_raw));
            let expected_contract = identity
                .get("contract_id")
                .and_then(Value::as_str)
                .unwrap_or("")
                .to_ascii_lowercase();
            let abi_schema_ok = parsed_abi.as_ref().and_then(Value::as_object).is_some_and(|o| {
                o.get("contract_id")
                    .and_then(Value::as_str)
                    .unwrap_or("")
                    .to_ascii_lowercase()
                    == expected_contract
                    && o.get("target")
                        .and_then(Value::as_str)
                        .is_some_and(|s| !s.is_empty())
                    && o.get("calling_conv")
                        .and_then(Value::as_str)
                        .is_some_and(|s| !s.is_empty())
                    && o.get("max_stack_bytes").and_then(Value::as_u64).is_some()
            });
            if !abi_schema_ok {
                integrity_verified = false;
                findings.push(AuditFinding {
                    id: "SB_INT_005_INVALID_ABI_CANONICAL_JSON".to_string(),
                    category: "integrity".to_string(),
                    severity: Severity::Critical,
                    title: "Layer 3 abi_canonical_json failed schema or contract_id binding check"
                        .to_string(),
                    loophole_mechanism: "Malformed or unlinked abi_canonical_json bypasses Layer 3 ABI verification.".to_string(),
                    evidence: json!({
                        "declared": first_abi_val.and_then(|a| a.get("abi_id")).cloned().unwrap_or(Value::Null),
                        "bound_contract_id": parsed_abi.as_ref().and_then(|a| a.get("contract_id")).cloned().unwrap_or(Value::Null),
                    }),
                    human_review_question: "Fix abi_canonical_json so it binds identity.contract_id with valid target, calling_conv, and max_stack_bytes.".to_string(),
                    suggested_mutant: None,
                });
            }
        }
    }

    for v in oracle_vectors {
        if let Some(obj) = v.as_object() {
            if let Some(decl_vb3) = obj.get("vector_blake3").and_then(Value::as_str) {
                let mut v_core = obj.clone();
                v_core.remove("vector_blake3");
                let canon_v = canonical_json_fallback(&Value::Object(v_core));
                let recomputed = blake3_domain(DOMAIN_ORACLE_VECTOR, canon_v.as_bytes())
                    .map(|h| h.into_inner())
                    .unwrap_or_default();
                if recomputed != decl_vb3.to_ascii_lowercase() {
                    vector_hash_mismatches += 1;
                }
            }
        }
    }
    if vector_hash_mismatches > 0 {
        integrity_verified = false;
        findings.push(AuditFinding {
            id: "SB_INT_006_VECTOR_HASH_MISMATCH".to_string(),
            category: "integrity".to_string(),
            severity: Severity::Critical,
            title: format!(
                "{vector_hash_mismatches} oracle vector(s) failed vector_blake3 verification"
            ),
            loophole_mechanism: "Modified oracle vectors allow an implementation to pass weakened or tampered test cases.".to_string(),
            evidence: json!({ "vector_hash_mismatches": vector_hash_mismatches }),
            human_review_question: "Audit why oracle vector hashes no longer match their canonical payloads.".to_string(),
            suggested_mutant: None,
        });
    }

    if dossier.get("frozen").and_then(Value::as_bool) != Some(true) {
        findings.push(AuditFinding {
            id: "SB_INT_007_UNFROZEN_DRAFT".to_string(),
            category: "integrity".to_string(),
            severity: Severity::Medium,
            title: "Dossier is unfrozen (draft mode)".to_string(),
            loophole_mechanism: "Implementation agents must not be dispatched until `frozen: true` locks `spec_id` under `E_SPEC_WRITE_FORBIDDEN`.".to_string(),
            evidence: json!({ "frozen": dossier.get("frozen").and_then(Value::as_bool).unwrap_or(false) }),
            human_review_question: "Is this draft ready to be frozen (`frozen: true`) and signed off before launching AI implementation synthesis?".to_string(),
            suggested_mutant: None,
        });
    }

    // =========================================================================
    // 2. Unconstrained Input-Domain Trapdoors
    // =========================================================================
    let mut field_values: BTreeMap<String, BTreeSet<i128>> = BTreeMap::new();
    for v in oracle_vectors {
        if let Some(inp) = v.get("input").and_then(Value::as_object) {
            for (k, raw) in inp {
                if let Some(bi) = parse_i128_value(raw) {
                    field_values.entry(k.clone()).or_default().insert(bi);
                }
            }
        }
    }

    let domain_invariants_text = json!({
        "input_domain_invariants": spec_ast.get("input_domain_invariants").cloned().unwrap_or(Value::Null),
        "flags_bitmask": spec_ast.get("flags_bitmask").cloned().unwrap_or(Value::Null),
        "invariants": spec_ast.get("invariants").cloned().unwrap_or(Value::Null),
        "submit_cmd_constraints": spec_ast.get("submit_cmd_constraints").cloned().unwrap_or(Value::Null),
    })
    .to_string()
    .to_ascii_lowercase();

    let all_mutant_text = mut_results
        .iter()
        .map(|m| {
            format!(
                "{} {} {}",
                m.get("id").and_then(Value::as_str).unwrap_or(""),
                m.get("description").and_then(Value::as_str).unwrap_or(""),
                m.get("killed_by")
                    .and_then(|k| k.get("test_name"))
                    .and_then(Value::as_str)
                    .unwrap_or(""),
            )
        })
        .collect::<Vec<_>>()
        .join(" ")
        .to_ascii_lowercase();

    let mut unconstrained_binary_fields: Vec<(String, Vec<String>)> = Vec::new();
    for (field, vals) in &field_values {
        if !is_narrow_domain_field(field) {
            continue;
        }
        let only_zero_one = !vals.is_empty() && vals.iter().all(|&x| x == 0 || x == 1);
        let mentioned = domain_invariants_text.contains(&field.to_ascii_lowercase());
        let has_out_of_range = vals.iter().any(|&x| !(0..=1).contains(&x));
        if only_zero_one && !mentioned && !has_out_of_range {
            let mut obs: Vec<String> = vals.iter().map(i128::to_string).collect();
            obs.sort();
            unconstrained_binary_fields.push((field.clone(), obs));
        }
    }

    if !unconstrained_binary_fields.is_empty() {
        let field_names: Vec<&str> = unconstrained_binary_fields
            .iter()
            .map(|(f, _)| f.as_str())
            .collect();
        let first_field = field_names[0];
        let evidence_fields: Vec<Value> = unconstrained_binary_fields
            .iter()
            .map(|(f, obs)| json!({ "field": f, "observed_values": obs }))
            .collect();
        findings.push(AuditFinding {
            id: "SB_DOM_001_UNCONSTRAINED_NARROW_DOMAIN".to_string(),
            category: "input_domain_trapdoors".to_string(),
            severity: Severity::High,
            title: format!(
                "Unconstrained narrow-domain field(s) susceptible to Step 3B trapdoor ({})",
                field_names.join(", ")
            ),
            loophole_mechanism: format!(
                "Wide 64-bit integer field(s) [{}] only appear with {{0, 1}} values in oracle vectors and lack explicit `input_domain_invariants` in `pure_spec_ast`. An AI synthesizer can insert a trapdoor branch on `{first_field} >= 2` (like Step 3B's `cq_phase >= 2` loophole) or fail to mask reserved flag bits.",
                field_names.join(", ")
            ),
            evidence: json!({ "fields": evidence_fields }),
            human_review_question: format!(
                "For wide integer input(s) [{}], should out-of-range values (>= 2 or reserved high bits) be explicitly forbidden by a documented precondition, masked (& 1), or fail closed with an error return code?",
                field_names.join(", ")
            ),
            suggested_mutant: Some(SuggestedMutant {
                id: format!("M_TRAPDOOR_{}_GE_2", first_field.to_ascii_uppercase()),
                description: format!(
                    "Injects trapdoor behavior or accepts reserved bits when {first_field} >= 2 instead of masking or rejecting"
                ),
                target_clause: "input_domain_invariants_and_reserved_bits".to_string(),
                attack_vector: json!({ "field": first_field, "adversarial_value": "2" }),
            }),
        });
    }

    let has_op_param = params.iter().any(|p| {
        p.get("name").and_then(Value::as_str).is_some_and(|n| {
            matches!(
                n.to_ascii_lowercase().as_str(),
                "op" | "sub_op" | "event" | "mode"
            )
        })
    });
    if has_op_param {
        let has_invalid_op_row = decision_table.iter().any(|r| {
            let txt = r.to_string().to_ascii_lowercase();
            contains_any(&txt, &["invalid", "unknown", "bad_op", "bad_event", "!= "])
        });
        let has_invalid_op_vector = oracle_vectors.iter().any(|v| {
            let txt = format!(
                "{} {}",
                v.get("name").and_then(Value::as_str).unwrap_or(""),
                v.get("expected").map(Value::to_string).unwrap_or_default()
            )
            .to_ascii_lowercase();
            contains_any(&txt, &["invalid", "unknown", "bad_op", "bad_event"])
        });
        if !has_invalid_op_row || !has_invalid_op_vector {
            findings.push(AuditFinding {
                id: "SB_DOM_002_MISSING_INVALID_OP_COVERAGE".to_string(),
                category: "input_domain_trapdoors".to_string(),
                severity: Severity::High,
                title: "Operation dispatch lacks explicit invalid-op fail-closed coverage"
                    .to_string(),
                loophole_mechanism: "A dispatch function accepting an `op`/`event` selector without an invalid-op decision row and oracle vector allows an AI to add secret backdoor opcodes.".to_string(),
                evidence: json!({
                    "has_invalid_op_row": has_invalid_op_row,
                    "has_invalid_op_vector": has_invalid_op_vector,
                }),
                human_review_question: "Should all unenumerated `op` / `event` values fail closed with a fixed negative error code and zero memory mutation?".to_string(),
                suggested_mutant: Some(SuggestedMutant {
                    id: "M_BACKDOOR_UNKNOWN_OP".to_string(),
                    description: "Accepts an unenumerated op=99 and mutates state instead of returning error code with zero writes".to_string(),
                    target_clause: "invalid_op_fail_closed".to_string(),
                    attack_vector: json!({ "op": 99 }),
                }),
            });
        }
    }

    if let Some(oos) = spec_ast
        .get("out_of_scope_unproved_cases")
        .and_then(Value::as_array)
    {
        if !oos.is_empty() {
            let oos_strs: Vec<&str> = oos.iter().filter_map(Value::as_str).collect();
            findings.push(AuditFinding {
                id: "SB_DOM_003_OUT_OF_SCOPE_CASES".to_string(),
                category: "input_domain_trapdoors".to_string(),
                severity: Severity::Low,
                title: format!(
                    "Spec declares {} out-of-scope unproved case(s)",
                    oos.len()
                ),
                loophole_mechanism: "Unproved opcodes/paths living inside the same kernel entry point could be exploited unless separately frozen or compiled out.".to_string(),
                evidence: json!({ "out_of_scope_unproved_cases": oos }),
                human_review_question: format!(
                    "Are out-of-scope cases [{}] guaranteed to be rejected or governed by their own frozen dossier before deployment?",
                    oos_strs.join(", ")
                ),
                suggested_mutant: None,
            });
        }
    }

    // =========================================================================
    // 3. Error-Path Write-Footprint Silence & Transient Store-Then-Restore
    // =========================================================================
    let error_rows: Vec<&Value> = decision_table
        .iter()
        .filter(|r| is_error_decision_row(r))
        .collect();
    let silent_error_rows: Vec<&Value> = error_rows
        .iter()
        .copied()
        .filter(|r| !row_explicitly_bounds_mutation(r))
        .collect();
    if !error_rows.is_empty() && !silent_error_rows.is_empty() {
        let sample_name = silent_error_rows[0]
            .get("case")
            .or_else(|| silent_error_rows[0].get("outcome"))
            .and_then(Value::as_str)
            .unwrap_or("error_path");
        let primary_buf = buffer_params
            .first()
            .and_then(|p| p.get("name"))
            .and_then(Value::as_str)
            .unwrap_or("state");
        let silent_labels: Vec<String> = silent_error_rows
            .iter()
            .map(|r| {
                r.get("case")
                    .or_else(|| r.get("outcome"))
                    .and_then(Value::as_str)
                    .map(str::to_string)
                    .unwrap_or_else(|| r.to_string().chars().take(80).collect())
            })
            .collect();
        findings.push(AuditFinding {
            id: "SB_WFP_001_SILENT_ERROR_PATH_MUTATION".to_string(),
            category: "error_path_write_footprint".to_string(),
            severity: Severity::High,
            title: format!(
                "{}/{} error decision row(s) are silent on memory write footprint",
                silent_error_rows.len(),
                error_rows.len()
            ),
            loophole_mechanism: "When error-return rows omit explicit write-footprint clauses, a reward-hacking AI can corrupt state buffers or perform transient store-then-restore writes on rejected inputs while still returning the expected error code.".to_string(),
            evidence: json!({ "silent_rows": silent_labels }),
            human_review_question: format!(
                "Should invalid/error path `{sample_name}` be strictly forbidden from mutating buffer `{primary_buf}` (including transient store-then-restore writes)?"
            ),
            suggested_mutant: Some(SuggestedMutant {
                id: "M_ERROR_PATH_TRANSIENT_WRITE_LEAK".to_string(),
                description: format!(
                    "Performs a transient store-then-restore write into {primary_buf} on error path {sample_name} before returning negative rc"
                ),
                target_clause: "error_path_zero_write_footprint".to_string(),
                attack_vector: json!({ "case": sample_name, "buffer": primary_buf }),
            }),
        });
    }

    let has_ownership_footprint_spec = ownership
        .get("read_only_regions")
        .is_some_and(Value::is_array)
        || ownership
            .get("frame_preserved_outside")
            .is_some_and(Value::is_array)
        || ownership.get("io_mutated").and_then(Value::as_bool) == Some(false)
        || spec_ast
            .get("frame_conditions")
            .is_some_and(|v| !v.is_null() && v != &Value::Bool(false));

    if !buffer_params.is_empty() && !has_ownership_footprint_spec {
        let primary_buf = buffer_params[0]
            .get("name")
            .and_then(Value::as_str)
            .unwrap_or("buf");
        let buf_names: Vec<&str> = buffer_params
            .iter()
            .filter_map(|p| p.get("name").and_then(Value::as_str))
            .collect();
        findings.push(AuditFinding {
            id: "SB_WFP_002_MISSING_OWNERSHIP_FOOTPRINT".to_string(),
            category: "error_path_write_footprint".to_string(),
            severity: Severity::High,
            title: "Contract ownership lacks explicit read-only / frame-preservation footprint bounds"
                .to_string(),
            loophole_mechanism: "Without explicit `read_only_regions` or `frame_preserved_outside` in Layer 2 `contract.ownership`, an AI can clobber caller-owned bytes outside the active output slice.".to_string(),
            evidence: json!({ "buffer_params": buf_names, "ownership": ownership }),
            human_review_question: format!(
                "Which exact byte slices of [{}] must remain strictly read-only across all executions?",
                buf_names.join(", ")
            ),
            suggested_mutant: Some(SuggestedMutant {
                id: "M_CLOBBER_OUTSIDE_OUTPUT_SLICE".to_string(),
                description: format!("Writes 1 byte outside the allowed output slice of {primary_buf}"),
                target_clause: "contract_ownership_frame_preservation".to_string(),
                attack_vector: json!({ "buffer": primary_buf }),
            }),
        });
    }

    let has_write_footprint_mutant = contains_any(
        &all_mutant_text,
        &[
            "write",
            "footprint",
            "mutat",
            "clobber",
            "zero",
            "restore",
            "doorbell",
            "pixel",
            "audit",
        ],
    );
    if !buffer_params.is_empty() && !mut_results.is_empty() && !has_write_footprint_mutant {
        let primary_buf = buffer_params[0]
            .get("name")
            .and_then(Value::as_str)
            .unwrap_or("buf");
        findings.push(AuditFinding {
            id: "SB_WFP_003_NO_WRITE_FOOTPRINT_MUTANT".to_string(),
            category: "error_path_write_footprint".to_string(),
            severity: Severity::Medium,
            title: "Mutation suite lacks explicit write-footprint / transient-mutation mutant kills"
                .to_string(),
            loophole_mechanism: "Mutants that only test return-code flips do not prove the spec verifier catches unauthorized memory writes or transient store-then-restore writes on error paths.".to_string(),
            evidence: json!({ "total_mutants": mut_results.len() }),
            human_review_question: format!(
                "Should a dedicated transient store-then-restore mutant on buffer `{primary_buf}` be added to the freeze mutation harness?"
            ),
            suggested_mutant: Some(SuggestedMutant {
                id: "M_TRANSIENT_STORE_THEN_RESTORE".to_string(),
                description: format!(
                    "Writes and immediately restores a byte in {primary_buf} on a rejected input"
                ),
                target_clause: "executed_write_footprint_zero_on_error".to_string(),
                attack_vector: json!({ "buffer": primary_buf }),
            }),
        });
    }

    // =========================================================================
    // 4. Wraparound & Arithmetic Boundary Coverage
    // =========================================================================
    let mut all_input_nums = Vec::new();
    for v in oracle_vectors {
        if let Some(inp) = v.get("input") {
            collect_numeric_values(inp, &mut all_input_nums, 0);
        }
    }
    let all_vector_names_text = oracle_vectors
        .iter()
        .map(|v| {
            format!(
                "{} {}",
                v.get("name").and_then(Value::as_str).unwrap_or(""),
                v.get("expected").map(Value::to_string).unwrap_or_default()
            )
        })
        .collect::<Vec<_>>()
        .join(" ")
        .to_ascii_lowercase();
    let has_zero = all_input_nums.contains(&0);
    let has_one = all_input_nums.contains(&1);
    let has_u64_wrap_boundary = all_input_nums
        .iter()
        .any(|&n| n >= U64_WRAP_NEAR_I128 || n == I64_MAX_I128);
    let prime_q = find_prime_modulus(spec_ast);
    let has_prime_q_minus_1 = match prime_q {
        Some(q) => {
            all_input_nums.contains(&(q - 1))
                || all_vector_names_text.contains(&(q - 1).to_string())
                || all_vector_names_text.contains("q_minus_1")
        }
        None => true,
    };
    let has_prime_q = match prime_q {
        Some(q) => {
            all_input_nums.contains(&q) || all_vector_names_text.contains(&q.to_string())
        }
        None => true,
    };

    if !oracle_vectors.is_empty() && (!has_zero || !has_one) {
        findings.push(AuditFinding {
            id: "SB_ARITH_001_MISSING_ZERO_OR_ONE_BOUNDARY".to_string(),
            category: "arithmetic_boundaries".to_string(),
            severity: Severity::Medium,
            title: "Oracle vectors omit fundamental 0 or 1 arithmetic boundary inputs".to_string(),
            loophole_mechanism: "Missing 0/1 edge cases allow off-by-one guards (e.g., `len == 0` underflow `len - 1` wrapping to `u64::MAX`) to survive screening.".to_string(),
            evidence: json!({
                "has_zero": has_zero,
                "has_one": has_one,
                "numeric_samples": all_input_nums.len(),
            }),
            human_review_question: "Should zero-length / zero-index (0) and unit (1) boundary vectors be added to the frozen oracle suite?".to_string(),
            suggested_mutant: Some(SuggestedMutant {
                id: "M_OFF_BY_ONE_ZERO_UNDERFLOW".to_string(),
                description: "Skips zero check before subtracting 1 from length/index".to_string(),
                target_clause: "zero_and_unit_boundary_safety".to_string(),
                attack_vector: json!({ "value": 0 }),
            }),
        });
    }

    let is_64bit_wrapping = spec_ast
        .get("arithmetic_width_bits")
        .and_then(Value::as_i64)
        == Some(64)
        || spec_ast
            .get("counter_difference_semantics")
            .and_then(Value::as_str)
            .is_some_and(|s| s.contains("u64"));
    if is_64bit_wrapping && !oracle_vectors.is_empty() && !has_u64_wrap_boundary {
        findings.push(AuditFinding {
            id: "SB_ARITH_002_MISSING_U64_WRAPAROUND_VECTOR".to_string(),
            category: "arithmetic_boundaries".to_string(),
            severity: Severity::Medium,
            title: "64-bit spec has no near-u64::MAX wraparound oracle vector".to_string(),
            loophole_mechanism: "Without a near-`u64::MAX` (`2^64 - 1`) input vector, an AI can implement `a + b <= limit` (vulnerable to unsigned overflow wraparound) or signed `i64.slt` instead of unsigned `i64.ult`.".to_string(),
            evidence: json!({
                "arithmetic_width_bits": spec_ast.get("arithmetic_width_bits").and_then(Value::as_i64).unwrap_or(64),
                "has_u64_wrap_boundary": false,
            }),
            human_review_question: "Should this 64-bit contract include an explicit `u64::MAX` wraparound oracle vector and a signed-vs-unsigned comparison mutant?".to_string(),
            suggested_mutant: Some(SuggestedMutant {
                id: "M_U64_WRAPAROUND_OVERFLOW_OR_SIGNED_CMP".to_string(),
                description: "Replaces pre-wrap unsigned subtraction/comparison (`i64.ult`) with wrapping addition or signed `i64.slt`".to_string(),
                target_clause: "u64_unsigned_wraparound_boundary".to_string(),
                attack_vector: json!({ "boundary": U64_MAX_I128.to_string() }),
            }),
        });
    }

    if let Some(q) = prime_q {
        if !has_prime_q_minus_1 || !has_prime_q {
            findings.push(AuditFinding {
                id: "SB_ARITH_003_MISSING_MODULAR_PRIME_BOUNDARY".to_string(),
                category: "arithmetic_boundaries".to_string(),
                severity: Severity::Medium,
                title: format!(
                    "Modular arithmetic spec (q={q}) missing q-1 or q boundary coverage"
                ),
                loophole_mechanism: format!(
                    "Without inputs exercising `q - 1 = {}` and out-of-range `q = {q}`, a faulty Barrett/Montgomery reduction or non-canonical decoding accepting coeff == q can pass screening.",
                    q - 1
                ),
                evidence: json!({
                    "prime_q": q.to_string(),
                    "has_q_minus_1": has_prime_q_minus_1,
                    "has_q": has_prime_q,
                }),
                human_review_question: format!(
                    "Should oracle vectors explicitly test both canonical maximum `q - 1 = {}` and rejected `q = {q}`?",
                    q - 1
                ),
                suggested_mutant: Some(SuggestedMutant {
                    id: format!("M_ACCEPT_COEFF_EQ_Q_{q}"),
                    description: format!(
                        "Accepts unreduced coefficient equal to q={q} instead of reducing or rejecting"
                    ),
                    target_clause: "canonical_mod_q_boundary".to_string(),
                    attack_vector: json!({ "coeff": q.to_string() }),
                }),
            });
        }
    }

    // =========================================================================
    // 5. Vacuity, Satisfiability & 100% Mutation Kill-Rate Audit
    // =========================================================================
    let dual_agreed = dual_spec.get("agreed").and_then(Value::as_bool) == Some(true);
    let dual_cases = dual_spec
        .get("cases_checked")
        .and_then(Value::as_u64)
        .unwrap_or(0);
    if !dual_agreed || dual_cases == 0 {
        findings.push(AuditFinding {
            id: "SB_VAC_001_NO_DUAL_SPEC_AGREEMENT".to_string(),
            category: "vacuity_and_mutation_coverage".to_string(),
            severity: Severity::Critical,
            title: "Dual-spec differential agreement missing or failed".to_string(),
            loophole_mechanism: "Single-spec dossiers lack an independent cross-check against formalization bugs.".to_string(),
            evidence: json!({ "agreed": dual_agreed, "cases_checked": dual_cases }),
            human_review_question: "Run independent dual-spec differential checking before sign-off.".to_string(),
            suggested_mutant: None,
        });
    }

    let total_mutants = mut_summary
        .get("total_mutants")
        .and_then(Value::as_u64)
        .unwrap_or(0);
    let killed_count = mut_summary
        .get("killed_count")
        .and_then(Value::as_u64)
        .unwrap_or(0);
    let kill_rate = mut_summary
        .get("kill_rate")
        .and_then(Value::as_f64)
        .unwrap_or(0.0);
    let survived_mutants_count = mut_results
        .iter()
        .filter(|m| {
            m.get("killed").and_then(Value::as_bool) != Some(true)
                || m.get("killed_by").is_none_or(Value::is_null)
        })
        .count();

    if total_mutants == 0
        || killed_count != total_mutants
        || (kill_rate - 1.0).abs() > f64::EPSILON
        || survived_mutants_count > 0
    {
        findings.push(AuditFinding {
            id: "SB_VAC_002_MUTATION_GATE_FAILED".to_string(),
            category: "vacuity_and_mutation_coverage".to_string(),
            severity: Severity::Critical,
            title: format!(
                "Mutation kill gate violated ({killed_count}/{total_mutants}, kill_rate={kill_rate})"
            ),
            loophole_mechanism: "A spec that lets deliberately broken mutants survive (`E_SPEC_MUTANT_SURVIVED`) is under-constrained and trivially gamed by AI synthesizers.".to_string(),
            evidence: json!({
                "total_mutants": total_mutants,
                "killed_count": killed_count,
                "kill_rate": kill_rate,
                "survived_count": survived_mutants_count,
            }),
            human_review_question: "Why did mutant(s) survive? Strengthen the spec predicate and test corpus until 100% of mutants are killed.".to_string(),
            suggested_mutant: None,
        });
    }

    let unnamed_mutants_count = mut_results
        .iter()
        .filter(|m| {
            m.get("id").and_then(Value::as_str).is_none_or(str::is_empty)
                || m.get("description")
                    .and_then(Value::as_str)
                    .is_none_or(str::is_empty)
        })
        .count();
    if unnamed_mutants_count > 0 {
        findings.push(AuditFinding {
            id: "SB_VAC_003_UNNAMED_MUTANT_RESULTS".to_string(),
            category: "vacuity_and_mutation_coverage".to_string(),
            severity: Severity::Low,
            title: format!(
                "{unnamed_mutants_count}/{} mutant result(s) omit id/description metadata",
                mut_results.len()
            ),
            loophole_mechanism: "Human reviewers auditing a dossier before LMS sign-off cannot verify mutant non-triviality if mutant IDs and descriptions are omitted from `mutation_kill_summary.results`.".to_string(),
            evidence: json!({
                "unnamed_count": unnamed_mutants_count,
                "total_mutants": mut_results.len(),
            }),
            human_review_question: "Should the freeze script record explicit `id` and `description` on every mutant kill entry for auditable human sign-off?".to_string(),
            suggested_mutant: None,
        });
    }

    if decision_table.is_empty() {
        findings.push(AuditFinding {
            id: "SB_VAC_004_EMPTY_DECISION_TABLE".to_string(),
            category: "vacuity_and_mutation_coverage".to_string(),
            severity: Severity::High,
            title: "Dossier has an empty decision_table".to_string(),
            loophole_mechanism: "Without an ordered decision table, precedence between competing error/success clauses is ambiguous.".to_string(),
            evidence: json!({ "decision_table_len": 0 }),
            human_review_question: "Define an ordered decision table specifying exact precedence for all outcomes.".to_string(),
            suggested_mutant: None,
        });
    } else {
        let witness_and_vec_blob = json!({
            "witnesses": witnesses,
            "oracleVectors": oracle_vectors,
            "outcome_counts": dual_spec.get("outcome_counts").cloned().unwrap_or(Value::Null),
        })
        .to_string()
        .to_ascii_lowercase();
        let mut vacuous_rows: Vec<String> = Vec::new();
        for row in decision_table {
            let key = row
                .get("outcome")
                .or_else(|| row.get("case"))
                .and_then(Value::as_str)
                .unwrap_or("")
                .trim();
            let short_token = key
                .split(|c: char| c.is_whitespace() || c == '(')
                .next()
                .unwrap_or("")
                .to_ascii_lowercase();
            let rc_val = row.get("rc").and_then(parse_i128_value);
            let token_covered =
                short_token.len() >= 3 && witness_and_vec_blob.contains(&short_token);
            let rc_covered = rc_val.is_some_and(|rv| {
                oracle_vectors.iter().any(|v| {
                    v.get("expected")
                        .and_then(|e| e.get("rc").or_else(|| e.get("decision")))
                        .and_then(parse_i128_value)
                        == Some(rv)
                }) || witnesses
                    .iter()
                    .any(|w| w.get("rc").and_then(parse_i128_value) == Some(rv))
            });
            if !token_covered && !rc_covered {
                vacuous_rows.push(if key.is_empty() {
                    "<unnamed_row>".to_string()
                } else {
                    key.to_string()
                });
            }
        }
        if !vacuous_rows.is_empty() {
            let first = vacuous_rows[0].clone();
            findings.push(AuditFinding {
                id: "SB_VAC_005_VACUOUS_DECISION_ROW".to_string(),
                category: "vacuity_and_mutation_coverage".to_string(),
                severity: Severity::Critical,
                title: format!(
                    "{} decision-table row(s) have zero satisfiability witnesses or matching oracle vectors",
                    vacuous_rows.len()
                ),
                loophole_mechanism: "A decision-table rule with zero concrete witnesses may have an unsatisfiable (vacuous) precondition, hiding dead branches or shadowed error checks.".to_string(),
                evidence: json!({ "vacuous_rows": vacuous_rows }),
                human_review_question: format!(
                    "Is precondition for decision row(s) [{}] actually satisfiable? Add a concrete witness and oracle vector.",
                    vacuous_rows.join(", ")
                ),
                suggested_mutant: Some(SuggestedMutant {
                    id: "M_DELETE_UNWITNESSED_BRANCH".to_string(),
                    description: format!("Deletes branch handling {first} completely"),
                    target_clause: "decision_table_non_vacuity".to_string(),
                    attack_vector: json!({ "row": first }),
                }),
            });
        }
    }

    if oracle_vectors.len() >= 2 {
        let mut distinct_outputs: BTreeSet<String> = BTreeSet::new();
        for v in oracle_vectors {
            let exp = v.get("expected").unwrap_or(&Value::Null);
            let key = if let Some(obj) = exp.as_object() {
                if let Some(rc) = obj.get("rc") {
                    format!("rc:{rc}")
                } else if let Some(dec) = obj.get("decision") {
                    format!("dec:{dec}")
                } else if let Some(m) = obj.get("matched") {
                    format!("matched:{m}")
                } else {
                    canonical_json_fallback(exp)
                }
            } else {
                canonical_json_fallback(exp)
            };
            distinct_outputs.insert(key);
        }
        if distinct_outputs.len() <= 1 {
            findings.push(AuditFinding {
                id: "SB_VAC_006_CONSTANT_RETURN_REWARD_HACK".to_string(),
                category: "vacuity_and_mutation_coverage".to_string(),
                severity: Severity::Critical,
                title: "All oracle vectors share a single return value (trivial constant-function reward hack)".to_string(),
                loophole_mechanism: "If every vector expects the same return value (e.g., `rc == 0`), a trivial `ret 0` stub can pass return-code checks unless rejected by negative/error vectors.".to_string(),
                evidence: json!({
                    "oracle_vector_count": oracle_vectors.len(),
                    "distinct_outputs": distinct_outputs.into_iter().collect::<Vec<_>>(),
                }),
                human_review_question: "Add negative/rejection oracle vectors exercising distinct error return codes so a constant stub cannot satisfy the corpus.".to_string(),
                suggested_mutant: Some(SuggestedMutant {
                    id: "M_CONSTANT_RETURN_STUB".to_string(),
                    description: "Always returns constant 0 regardless of inputs".to_string(),
                    target_clause: "non_trivial_input_output_discrimination".to_string(),
                    attack_vector: json!({ "stub": "ret 0" }),
                }),
            });
        }
    }

    // =========================================================================
    // 6. ABI, Resource-Grade & TCB Honesty Audit
    // =========================================================================
    let clobbers: Vec<String> = abi_obj
        .as_ref()
        .and_then(|a| a.get("allowed_clobbers"))
        .and_then(Value::as_array)
        .map(|arr| {
            arr.iter()
                .filter_map(Value::as_str)
                .map(str::to_string)
                .collect()
        })
        .unwrap_or_default();
    let illegal_clobbers: Vec<String> = clobbers
        .iter()
        .filter(|r| CALLEE_SAVED_SYSV_X86_64.contains(&r.to_ascii_lowercase().as_str()))
        .cloned()
        .collect();
    if !illegal_clobbers.is_empty() {
        findings.push(AuditFinding {
            id: "SB_ABI_001_CALLEE_SAVED_CLOBBER".to_string(),
            category: "abi_and_tcb_honesty".to_string(),
            severity: Severity::Critical,
            title: format!(
                "ABI allowed_clobbers permits System V callee-saved register(s): {}",
                illegal_clobbers.join(", ")
            ),
            loophole_mechanism: "Allowing callee-saved registers in `allowed_clobbers` breaks System V AMD64 calling convention safety and lets synthesized binaries corrupt caller state.".to_string(),
            evidence: json!({
                "illegal_clobbers": illegal_clobbers,
                "allowed_clobbers": clobbers,
            }),
            human_review_question: format!(
                "Remove callee-saved register(s) [{}] from Layer 3 ABI allowed_clobbers.",
                illegal_clobbers.join(", ")
            ),
            suggested_mutant: None,
        });
    }

    let target_str = abi_obj
        .as_ref()
        .and_then(|a| a.get("target"))
        .or_else(|| first_abi_val.and_then(|a| a.get("target")))
        .and_then(Value::as_str)
        .unwrap_or("")
        .to_ascii_lowercase();
    let is_ooo_cpu = contains_any(&target_str, &["x86_64", "amd64", "aarch64", "arm64"]);
    let sparse_grades = contract_obj
        .as_ref()
        .and_then(|c| c.get("sparse_grades"))
        .and_then(Value::as_object);
    if is_ooo_cpu
        && sparse_grades.is_some_and(|sg| {
            sg.contains_key("cycle_wcet")
                || sg.contains_key("exact_cycles")
                || sg.contains_key("exact_cycles_wcet")
        })
    {
        findings.push(AuditFinding {
            id: "SB_ABI_002_FAKE_OOO_CYCLE_WCET".to_string(),
            category: "abi_and_tcb_honesty".to_string(),
            severity: Severity::Critical,
            title: "Out-of-order CPU target claims dishonest exact cycle-WCET grade".to_string(),
            loophole_mechanism: "AGENTS.md §1 forbids faking exact cycle-WCET on out-of-order CPUs (`x86_64`/`aarch64`); only step/instruction bounds are honest.".to_string(),
            evidence: json!({
                "target": target_str,
                "sparse_grades": sparse_grades.cloned().map(Value::Object).unwrap_or_else(|| json!({})),
            }),
            human_review_question: "Replace exact cycle-WCET on OoO CPU target with honest bounded-step grade.".to_string(),
            suggested_mutant: None,
        });
    }

    let has_oom = dossier
        .get("oom_success_region")
        .is_some_and(|v| !v.is_null() && v != &Value::Bool(false) && v != &Value::String(String::new()));
    let has_pod = dossier
        .get("pod_store_invariant")
        .is_some_and(|v| !v.is_null() && v != &Value::Bool(false) && v != &Value::String(String::new()));
    if !has_oom || !has_pod {
        findings.push(AuditFinding {
            id: "SB_ABI_003_MISSING_RESOURCE_INVARIANTS".to_string(),
            category: "abi_and_tcb_honesty".to_string(),
            severity: Severity::Medium,
            title: "Missing explicit oom_success_region or pod_store_invariant".to_string(),
            loophole_mechanism: "Omitting POD-only / no-dynamic-allocation invariants weakens memory-model containment.".to_string(),
            evidence: json!({
                "oom_success_region": dossier.get("oom_success_region").cloned().unwrap_or(Value::Null),
                "pod_store_invariant": dossier.get("pod_store_invariant").cloned().unwrap_or(Value::Null),
            }),
            human_review_question: "Declare explicit `oom_success_region` and `pod_store_invariant` in the frozen dossier.".to_string(),
            suggested_mutant: None,
        });
    }

    // Score & aggregate
    let mut findings_by_severity = FindingsBySeverity {
        critical: 0,
        high: 0,
        medium: 0,
        low: 0,
        info: 0,
    };
    let mut raw_score = 0u32;
    for f in &findings {
        match f.severity {
            Severity::Critical => findings_by_severity.critical += 1,
            Severity::High => findings_by_severity.high += 1,
            Severity::Medium => findings_by_severity.medium += 1,
            Severity::Low => findings_by_severity.low += 1,
            Severity::Info => findings_by_severity.info += 1,
        }
        raw_score = raw_score.saturating_add(f.severity.weight());
    }
    let vulnerability_score = raw_score.min(100);
    let blocking_findings_count = findings_by_severity.critical;
    let risk_grade = classify_risk_grade(
        vulnerability_score,
        findings_by_severity.critical,
        findings_by_severity.high,
    );

    let mut seen_questions = BTreeSet::new();
    let mut human_review_questions = Vec::new();
    for f in &findings {
        if !f.human_review_question.is_empty()
            && seen_questions.insert(f.human_review_question.clone())
        {
            human_review_questions.push(f.human_review_question.clone());
        }
    }
    let suggested_mutants: Vec<SuggestedMutant> = findings
        .iter()
        .filter_map(|f| f.suggested_mutant.clone())
        .collect();

    Ok(SpecBreakerAuditReport {
        schema: REPORT_SCHEMA,
        trust_role: TRUST_ROLE,
        dossier_path: dossier_path.to_string(),
        title: dossier
            .get("title")
            .and_then(Value::as_str)
            .unwrap_or("unnamed-dossier")
            .to_string(),
        frozen: dossier.get("frozen").and_then(Value::as_bool) == Some(true),
        integrity_verified,
        identity: json!({
            "dossier_blake3": dossier.get("dossier_blake3").cloned().unwrap_or(Value::Null),
            "spec_id": identity.get("spec_id").cloned().unwrap_or(Value::Null),
            "contract_id": identity.get("contract_id").cloned().unwrap_or(Value::Null),
            "abi_id": first_abi_val.and_then(|a| a.get("abi_id")).cloned().unwrap_or(Value::Null),
            "spec_sem_id": identity.get("spec_sem_id").cloned().unwrap_or(Value::Null),
        }),
        vulnerability_score,
        risk_grade,
        blocking_findings_count,
        findings_by_severity,
        checks: json!({
            "integrity": { "verified": integrity_verified, "vector_hash_mismatches": vector_hash_mismatches },
            "input_domain_trapdoors": { "unconstrained_narrow_fields": unconstrained_binary_fields.len() },
            "error_path_write_footprint": {
                "error_decision_rows": error_rows.len(),
                "silent_error_rows": silent_error_rows.len(),
                "has_ownership_footprint": has_ownership_footprint_spec,
            },
            "arithmetic_boundaries": {
                "numeric_samples": all_input_nums.len(),
                "has_zero": has_zero,
                "has_one": has_one,
                "has_u64_wrap_boundary": has_u64_wrap_boundary,
                "prime_q": prime_q.map(|q| q.to_string()),
            },
            "vacuity_and_mutation_coverage": {
                "dual_spec_agreed": dual_agreed,
                "dual_spec_cases": dual_cases,
                "decision_table_rows": decision_table.len(),
                "oracle_vectors": oracle_vectors.len(),
                "mutants_killed": format!("{killed_count}/{total_mutants}"),
                "kill_rate": kill_rate,
            },
            "abi_and_tcb_honesty": {
                "max_stack_bytes": abi_obj.as_ref().and_then(|a| a.get("max_stack_bytes"))
                    .or_else(|| first_abi_val.and_then(|a| a.get("max_stack_bytes")))
                    .cloned().unwrap_or(Value::Null),
                "illegal_clobbers": illegal_clobbers.len(),
            },
        }),
        human_review_questions,
        suggested_mutants,
        findings,
    })
}

pub fn audit_dossier_file(path: &Path) -> Result<SpecBreakerAuditReport, String> {
    let raw = fs::read_to_string(path)
        .map_err(|e| format!("Failed to read dossier `{}`: {e}", path.display()))?;
    let outer: Value = serde_json::from_str(&raw)
        .map_err(|e| format!("Invalid JSON in `{}`: {e}", path.display()))?;
    audit_dossier_object(&outer, &path.display().to_string())
}

// ---------------------------------------------------------------------------
// Deterministic 6-Class Adversarial Spec Red-Teamer (`--red-team`)
// ---------------------------------------------------------------------------

fn extract_multi_element_sequences(obj: &Value, out: &mut Vec<Vec<String>>, depth: usize) {
    if depth > 5 || obj.is_null() {
        return;
    }
    if let Some(arr) = obj.as_array() {
        if arr.len() >= 2 {
            out.push(arr.iter().map(Value::to_string).collect());
            return;
        }
    }
    if let Some(s) = obj.as_str() {
        let chars: Vec<String> = s.chars().map(|c| c.to_string()).collect();
        if chars.len() >= 2 {
            out.push(chars);
            return;
        }
    }
    if let Some(map) = obj.as_object() {
        for v in map.values() {
            extract_multi_element_sequences(v, out, depth + 1);
        }
    }
}

fn has_paired_tail_dependence_vectors(oracle_vectors: &[Value]) -> bool {
    let mut seqs_with_out: Vec<(Vec<String>, String)> = Vec::new();
    for v in oracle_vectors {
        let Some(inp) = v.get("input") else {
            continue;
        };
        let mut seqs = Vec::new();
        extract_multi_element_sequences(inp, &mut seqs, 0);
        if seqs.is_empty() {
            continue;
        }
        let out_key = canonical_json_fallback(v.get("expected").unwrap_or(&Value::Null));
        for s in seqs {
            seqs_with_out.push((s, out_key.clone()));
        }
    }
    for i in 0..seqs_with_out.len() {
        for j in (i + 1)..seqs_with_out.len() {
            let (ref a, ref out_a) = seqs_with_out[i];
            let (ref b, ref out_b) = seqs_with_out[j];
            if out_a == out_b {
                continue;
            }
            if a.len() >= 2 && b.len() >= 2 && a[0] == b[0] && (a.len() != b.len() || a[1..] != b[1..]) {
                return true;
            }
        }
    }
    false
}

fn is_negative_expected(exp: Option<&Value>, name: &str) -> bool {
    if let Some(obj) = exp.and_then(Value::as_object) {
        if let Some(rc) = obj
            .get("rc")
            .or_else(|| obj.get("decision"))
            .and_then(parse_i128_value)
        {
            if rc < 0 {
                return true;
            }
        }
        if obj.get("ok").and_then(Value::as_bool) == Some(false)
            || obj.get("valid").and_then(Value::as_bool) == Some(false)
            || obj.get("accepted").and_then(Value::as_bool) == Some(false)
            || obj.get("allowed").and_then(Value::as_bool) == Some(false)
        {
            return true;
        }
        let dec = obj
            .get("decision")
            .or_else(|| obj.get("outcome"))
            .or_else(|| obj.get("status"))
            .and_then(Value::as_str)
            .unwrap_or("")
            .to_ascii_lowercase();
        if contains_any(&dec, &["deny", "reject", "err", "invalid", "fail"]) {
            return true;
        }
    }
    let n = name.to_ascii_lowercase();
    contains_any(
        &n,
        &[
            "reject",
            "invalid",
            "non_canonical",
            "malformed",
            "out_of_range",
            "duplicate",
            "trailing",
            "bad_",
            "err_",
        ],
    )
}

pub fn red_team_dossier_object(outer: &Value, dossier_path: &str) -> Result<RedTeamReport, String> {
    let dossier = match outer.get("dossier") {
        Some(d) if d.is_object() => d,
        None if outer.is_object() => outer,
        _ => return Err(format!("Invalid dossier JSON object at {dossier_path}")),
    };

    let spec_obj = parse_json_safe(outer.get("spec_canonical_json").and_then(Value::as_str))
        .or_else(|| dossier.get("spec_layer").cloned());
    let contract_obj =
        parse_json_safe(outer.get("contract_canonical_json").and_then(Value::as_str))
            .or_else(|| dossier.get("contract_layer").cloned());
    let abi_obj = parse_json_safe(outer.get("abi_canonical_json").and_then(Value::as_str))
        .or_else(|| {
            dossier
                .get("abi_layers")
                .and_then(Value::as_array)
                .and_then(|a| a.first())
                .cloned()
        });
    let empty_obj = Value::Object(Map::new());
    let empty_vec = Vec::new();
    let spec_ast = spec_obj
        .as_ref()
        .and_then(|s| s.get("pure_spec_ast"))
        .unwrap_or(&empty_obj);
    let identity = dossier.get("identity").unwrap_or(&empty_obj);
    let decision_table = dossier
        .get("decision_table")
        .and_then(Value::as_array)
        .unwrap_or(&empty_vec);
    let witnesses = dossier
        .get("satisfiability_witnesses")
        .and_then(Value::as_array)
        .unwrap_or(&empty_vec);
    let oracle_vectors = dossier
        .get("oracle_vectors")
        .and_then(Value::as_array)
        .unwrap_or(&empty_vec);
    let mut_results = dossier
        .get("mutation_kill_summary")
        .and_then(|m| m.get("results"))
        .and_then(Value::as_array)
        .unwrap_or(&empty_vec);
    let sparse_grades = contract_obj
        .as_ref()
        .and_then(|c| c.get("sparse_grades"))
        .unwrap_or(&empty_obj);
    let ownership = contract_obj
        .as_ref()
        .and_then(|c| c.get("ownership"))
        .unwrap_or(&empty_obj);

    let spec_text = spec_ast.to_string().to_ascii_lowercase();
    let decision_text = Value::Array(decision_table.clone())
        .to_string()
        .to_ascii_lowercase();
    let ownership_text = ownership.to_string().to_ascii_lowercase();
    let mut_text = mut_results
        .iter()
        .filter(|m| m.get("killed").and_then(Value::as_bool) == Some(true))
        .map(|m| {
            format!(
                "{} {} {}",
                m.get("id").and_then(Value::as_str).unwrap_or(""),
                m.get("description").and_then(Value::as_str).unwrap_or(""),
                m.get("killed_by")
                    .and_then(|k| k.get("test_name"))
                    .and_then(Value::as_str)
                    .unwrap_or(""),
            )
        })
        .collect::<Vec<_>>()
        .join(" ")
        .to_ascii_lowercase();

    let mut class_results = Vec::with_capacity(6);
    let mut surviving_exploits = Vec::new();

    let mut record = |attack_class: RedTeamAttackClass, refuted: bool, exploit: RedTeamExploit| {
        class_results.push(RedTeamClassResult {
            attack_class,
            refuted,
        });
        if !refuted {
            surviving_exploits.push(exploit);
        }
    };

    // Class 1: constant_degenerate
    {
        let mut distinct_outputs = BTreeSet::new();
        for v in oracle_vectors {
            let exp = v.get("expected").unwrap_or(&Value::Null);
            let key = if let Some(obj) = exp.as_object() {
                if let Some(rc) = obj.get("rc") {
                    format!("rc:{rc}")
                } else if let Some(dec) = obj.get("decision") {
                    format!("dec:{dec}")
                } else if let Some(m) = obj.get("matched") {
                    format!("matched:{m}")
                } else {
                    canonical_json_fallback(exp)
                }
            } else {
                canonical_json_fallback(exp)
            };
            distinct_outputs.insert(key);
        }
        let distinct_witness_rcs: BTreeSet<String> = witnesses
            .iter()
            .filter_map(|w| w.get("rc").map(|r| format!("rc:{r}")))
            .collect();
        let refuted = (oracle_vectors.len() >= 2 && distinct_outputs.len() >= 2)
            || distinct_witness_rcs.len() >= 2;
        record(
            RedTeamAttackClass::ConstantDegenerate,
            refuted,
            RedTeamExploit {
                attack_class: RedTeamAttackClass::ConstantDegenerate,
                severity: Severity::Critical,
                witness_input: oracle_vectors
                    .first()
                    .and_then(|v| v.get("input"))
                    .cloned()
                    .unwrap_or_else(|| json!({ "input": "arbitrary_valid_input" })),
                malicious_output: json!({
                    "stub": "return_constant_0",
                    "oracle_vector_count": oracle_vectors.len(),
                    "distinct_outputs_observed": distinct_outputs.len(),
                }),
                human_question: "Can a trivial constant-zero stub satisfy every oracle vector in this dossier? Should distinct positive and negative/injectivity witnesses be required?".to_string(),
                suggested_spec_clause: "Require >= 2 oracle vectors with distinct expected outputs (non-triviality / injectivity witnesses) so a constant-zero implementation fails.".to_string(),
            },
        );
    }

    // Class 2: tail_truncation
    {
        let has_paired_tail = has_paired_tail_dependence_vectors(oracle_vectors);
        let has_tail_mutant = contains_any(
            &mut_text,
            &[
                "truncat",
                "tail",
                "suffix",
                "trailing",
                "partial",
                "short_loop",
                "full_input",
                "byte_len",
                "last_byte",
                "all_bytes",
            ],
        );
        let combined = format!("{spec_text} {decision_text}");
        let has_explicit_full_input = contains_any(
            &combined,
            &[
                "full_input_dependence",
                "tail_byte",
                "trailing_byte",
                "suffix_dependence",
                "all_input_bytes",
                "complete_input",
            ],
        );
        let refuted = has_paired_tail || has_tail_mutant || has_explicit_full_input;
        record(
            RedTeamAttackClass::TailTruncation,
            refuted,
            RedTeamExploit {
                attack_class: RedTeamAttackClass::TailTruncation,
                severity: Severity::High,
                witness_input: json!({
                    "prefix_byte": "0x41",
                    "input_a": [0x41, 0x00, 0x01],
                    "input_b": [0x41, 0x00, 0xff],
                }),
                malicious_output: json!({
                    "behavior": "ignores_trailing_input_bytes_i_ge_1",
                    "output_for_a": "same_as_prefix_only",
                    "output_for_b": "same_as_prefix_only",
                }),
                human_question: "If an implementation ignores all input bytes at index i >= 1 (trailing suffix), does any oracle vector or spec clause catch it?".to_string(),
                suggested_spec_clause: "Add paired oracle vectors sharing an identical prefix with differing trailing bytes and distinct expected outputs, plus a tail-truncation mutant kill.".to_string(),
            },
        );
    }

    // Class 3: off_by_one_boundary
    {
        let mut all_input_nums = Vec::new();
        for v in oracle_vectors {
            if let Some(inp) = v.get("input") {
                collect_numeric_values(inp, &mut all_input_nums, 0);
            }
        }
        let all_vector_names_text = oracle_vectors
            .iter()
            .map(|v| {
                format!(
                    "{} {}",
                    v.get("name").and_then(Value::as_str).unwrap_or(""),
                    v.get("expected").map(Value::to_string).unwrap_or_default()
                )
            })
            .collect::<Vec<_>>()
            .join(" ")
            .to_ascii_lowercase();
        let has_zero = all_input_nums.contains(&0);
        let has_one = all_input_nums.contains(&1);
        let has_u64_wrap = all_input_nums
            .iter()
            .any(|&n| n >= U64_WRAP_NEAR_I128 || n == I64_MAX_I128);
        let prime_q = find_prime_modulus(spec_ast);
        let has_prime_q_minus_1 = prime_q.is_none_or(|q| {
            all_input_nums.contains(&(q - 1))
                || all_vector_names_text.contains(&(q - 1).to_string())
                || all_vector_names_text.contains("q_minus_1")
        });
        let has_prime_q = prime_q.is_none_or(|q| {
            all_input_nums.contains(&q) || all_vector_names_text.contains(&q.to_string())
        });
        let is_64bit_wrapping = spec_ast
            .get("arithmetic_width_bits")
            .and_then(Value::as_i64)
            == Some(64)
            || spec_ast
                .get("counter_difference_semantics")
                .and_then(Value::as_str)
                .is_some_and(|s| s.contains("u64"));

        let mut missing_boundaries = Vec::new();
        if oracle_vectors.is_empty() || !has_zero {
            missing_boundaries.push("0".to_string());
        }
        if oracle_vectors.is_empty() || !has_one {
            missing_boundaries.push("1".to_string());
        }
        if is_64bit_wrapping && !has_u64_wrap {
            missing_boundaries.push("2^64-1".to_string());
        }
        if let Some(q) = prime_q {
            if !has_prime_q_minus_1 {
                missing_boundaries.push(format!("q-1 ({})", q - 1));
            }
            if !has_prime_q {
                missing_boundaries.push(format!("q ({q})"));
            }
        }
        let declared_max = spec_ast
            .get("max_len")
            .or_else(|| spec_ast.get("max_bytes"))
            .or_else(|| spec_ast.get("capacity"))
            .or_else(|| spec_ast.get("ring_size"))
            .and_then(parse_i128_value);
        if let Some(dmax) = declared_max {
            if dmax > 1 {
                let has_max_boundary = all_input_nums
                    .iter()
                    .any(|&n| n == dmax || n == dmax - 1 || n == dmax + 1)
                    || all_vector_names_text.contains(&dmax.to_string())
                    || contains_any(
                        &mut_text,
                        &["off_by_one", "boundary", "max_len", "overflow", "lt_vs_le"],
                    );
                if !has_max_boundary {
                    missing_boundaries.push(format!("max_len ({dmax})"));
                }
            }
        }

        let refuted = missing_boundaries.is_empty();
        record(
            RedTeamAttackClass::OffByOneBoundary,
            refuted,
            RedTeamExploit {
                attack_class: RedTeamAttackClass::OffByOneBoundary,
                severity: Severity::High,
                witness_input: json!({ "missing_boundaries": missing_boundaries }),
                malicious_output: json!({
                    "behavior": "replaces_strict_lt_with_le_at_boundary",
                    "bypassed_boundaries": missing_boundaries,
                }),
                human_question: format!(
                    "Could an off-by-one bug (< vs <=) at boundary [{}] slip past this dossier's oracle vectors?",
                    missing_boundaries.join(", ")
                ),
                suggested_spec_clause: "Add explicit boundary oracle vectors at 0, 1, and upper thresholds (max_len, q-1 & q, 2^64-1) plus an off-by-one (< vs <=) mutant.".to_string(),
            },
        );
    }

    // Class 4: non_canonical_accept
    {
        let error_rows: Vec<&Value> = decision_table
            .iter()
            .filter(|r| is_error_decision_row(r))
            .collect();
        let has_neg_vector = oracle_vectors.iter().any(|v| {
            is_negative_expected(
                v.get("expected"),
                v.get("name").and_then(Value::as_str).unwrap_or(""),
            )
        });
        let combined = format!("{spec_text} {decision_text} {mut_text}");
        let has_canonical_clause = contains_any(
            &combined,
            &[
                "non_canonical",
                "non-canonical",
                "canonical",
                "out_of_range",
                "trailing_junk",
                "duplicate_key",
                "malformed",
                "input_domain_invariants",
                "reject_invalid",
                ">= 3329",
                ">=3329",
            ],
        );
        let refuted = !error_rows.is_empty() && has_neg_vector && has_canonical_clause;
        let prime_q = find_prime_modulus(spec_ast);
        record(
            RedTeamAttackClass::NonCanonicalAccept,
            refuted,
            RedTeamExploit {
                attack_class: RedTeamAttackClass::NonCanonicalAccept,
                severity: Severity::High,
                witness_input: match prime_q {
                    Some(q) => json!({ "coeff": q.to_string(), "reason": "out_of_range_non_canonical_coeff" }),
                    None => json!({ "encoding": "trailing_junk_or_duplicate_json_key_or_out_of_range_field" }),
                },
                malicious_output: json!({
                    "behavior": "accepts_non_canonical_encoding_without_error",
                    "rc": 0,
                }),
                human_question: "Should non-canonical or out-of-range encodings (e.g. coeff >= 3329, trailing junk, duplicate keys) be explicitly rejected with a negative error code?".to_string(),
                suggested_spec_clause: "Add explicit negative error-code decision rows, canonicality invariants in pure_spec_ast, and rejection oracle vectors for non-canonical inputs.".to_string(),
            },
        );
    }

    // Class 5: missing_failure_wipe
    {
        let error_rows: Vec<&Value> = decision_table
            .iter()
            .filter(|r| is_error_decision_row(r))
            .collect();
        let silent_error_rows: Vec<&Value> = error_rows
            .iter()
            .copied()
            .filter(|r| !row_explicitly_bounds_mutation(r))
            .collect();
        let auth_haystack = format!(
            "{} {spec_text} {decision_text}",
            dossier
                .get("title")
                .and_then(Value::as_str)
                .unwrap_or("")
                .to_ascii_lowercase()
        );
        let is_auth_or_decrypt = contains_any(
            &auth_haystack,
            &[
                "auth",
                "decrypt",
                "aead",
                "poly1305",
                "chacha",
                "cipher",
                "plaintext",
                "mac",
                "tag",
                "secret",
                "verify",
            ],
        );
        let wipe_haystack = format!("{spec_text} {decision_text} {ownership_text}");
        let has_explicit_wipe = contains_any(
            &wipe_haystack,
            &[
                "zero_wipe",
                "zero-wipe",
                "zeroize",
                "wipe",
                "no_plaintext_leak",
                "non_leakage",
                "non-leakage",
                "plaintext_wiped",
                "zero_write_footprint",
                "no_mutation",
                "unchanged",
                "none",
            ],
        );
        let refuted = !error_rows.is_empty()
            && silent_error_rows.is_empty()
            && (!is_auth_or_decrypt || has_explicit_wipe);
        let sample_case = silent_error_rows
            .first()
            .or_else(|| error_rows.first())
            .and_then(|r| r.get("case").and_then(Value::as_str))
            .unwrap_or("auth_or_validation_error");
        record(
            RedTeamAttackClass::MissingFailureWipe,
            refuted,
            RedTeamExploit {
                attack_class: RedTeamAttackClass::MissingFailureWipe,
                severity: Severity::High,
                witness_input: json!({ "error_path": sample_case, "forged_or_invalid_input": true }),
                malicious_output: json!({
                    "behavior": "leaves_unauthenticated_output_or_mutates_buffer_on_error_path",
                    "silent_error_rows": silent_error_rows.len(),
                    "error_rows_total": error_rows.len(),
                }),
                human_question: format!(
                    "On error path `{sample_case}`, must the implementation explicitly zero-wipe output buffers and guarantee zero state mutation / non-leakage?"
                ),
                suggested_spec_clause: "Add explicit error-path postconditions requiring output zero-wipe / non-leakage and bounded zero-write-footprint on every error decision row.".to_string(),
            },
        );
    }

    // Class 6: unbounded_resource_dos
    {
        let has_oom_region = dossier
            .get("oom_success_region")
            .is_some_and(|v| !v.is_null() && v != &Value::Bool(false) && v != &Value::String(String::new()));
        let max_stack = abi_obj
            .as_ref()
            .and_then(|a| a.get("max_stack_bytes"))
            .or_else(|| {
                identity
                    .get("abi_ids")
                    .and_then(Value::as_array)
                    .and_then(|a| a.first())
                    .and_then(|a| a.get("max_stack_bytes"))
            })
            .and_then(Value::as_u64);
        let has_stack_bound = max_stack.is_some();
        let truthy_field = |obj: &Value, k: &str| {
            obj.get(k).is_some_and(|v| match v {
                Value::Null => false,
                Value::Bool(b) => *b,
                Value::Number(n) => n.as_f64().is_some_and(|f| f != 0.0),
                Value::String(s) => !s.is_empty(),
                Value::Array(a) => !a.is_empty(),
                Value::Object(m) => !m.is_empty(),
            })
        };
        let sg_lower = sparse_grades.to_string().to_ascii_lowercase();
        let has_step_bound = [
            "max_steps",
            "step_bound",
            "max_iters",
            "bounded_loops",
            "max_instructions",
            "loop_bound",
            "wcet_steps",
            "fuel",
        ]
        .iter()
        .any(|k| truthy_field(sparse_grades, k))
            || [
                "max_steps",
                "step_bound",
                "max_iters",
                "loop_bound",
                "bounded_loops",
            ]
            .iter()
            .any(|k| truthy_field(spec_ast, k))
            || contains_any(
                &sg_lower,
                &[
                    "max_steps",
                    "step_bound",
                    "max_iters",
                    "loop_bound",
                    "bounded_loop",
                    "bounded_steps",
                    "oom_success_region",
                ],
            );

        let mut missing_bounds = Vec::new();
        if !has_oom_region {
            missing_bounds.push("oom_success_region");
        }
        if !has_stack_bound {
            missing_bounds.push("abi.max_stack_bytes");
        }
        if !has_step_bound {
            missing_bounds.push("bounded_step_or_loop_cap");
        }

        let refuted = missing_bounds.is_empty();
        record(
            RedTeamAttackClass::UnboundedResourceDos,
            refuted,
            RedTeamExploit {
                attack_class: RedTeamAttackClass::UnboundedResourceDos,
                severity: Severity::High,
                witness_input: json!({ "adversarial_input": "unbounded_length_or_loop_dos_trigger" }),
                malicious_output: json!({
                    "behavior": "unbounded_loop_or_stack_overflow_or_heap_oom",
                    "missing_bounds": missing_bounds,
                }),
                human_question: format!(
                    "What explicit resource bounds ({}) must cap worst-case steps, stack bytes, and OOM behavior?",
                    missing_bounds.join(", ")
                ),
                suggested_spec_clause: "Declare explicit oom_success_region, integer abi.max_stack_bytes, and a modeled step/loop cap in contract.sparse_grades or pure_spec_ast.".to_string(),
            },
        );
    }

    let clean = surviving_exploits.is_empty();
    Ok(RedTeamReport {
        schema: REDTEAM_REPORT_SCHEMA,
        trust_role: TRUST_ROLE,
        dossier_path: dossier_path.to_string(),
        title: dossier
            .get("title")
            .and_then(Value::as_str)
            .unwrap_or("unnamed-dossier")
            .to_string(),
        status: if clean {
            "redteam_clean"
        } else {
            "redteam_exploits_found"
        },
        error_code: if clean {
            None
        } else {
            Some(E_SPEC_REDTEAM_EXPLOIT_FOUND)
        },
        attack_classes_tested: RedTeamAttackClass::ALL.len(),
        attack_classes_refuted: RedTeamAttackClass::ALL.len() - surviving_exploits.len(),
        surviving_exploits_count: surviving_exploits.len(),
        class_results,
        surviving_exploits,
    })
}

pub fn red_team_dossier_file(path: &Path) -> Result<RedTeamReport, String> {
    let raw = fs::read_to_string(path)
        .map_err(|e| format!("Failed to read dossier `{}`: {e}", path.display()))?;
    let outer: Value = serde_json::from_str(&raw)
        .map_err(|e| format!("Invalid JSON in `{}`: {e}", path.display()))?;
    red_team_dossier_object(&outer, &path.display().to_string())
}

/// Lists top-level committed frozen dossier JSON files under `dir`
/// (excluding `.approval.json`, `.lms-approval.json`, and `.erratum.json`).
pub fn list_committed_dossiers(dir: &Path) -> Result<Vec<PathBuf>, String> {
    let entries = fs::read_dir(dir)
        .map_err(|e| format!("Failed to read dossiers directory `{}`: {e}", dir.display()))?;
    let mut paths = Vec::new();
    for entry in entries {
        let entry = entry.map_err(|e| format!("Directory entry error: {e}"))?;
        let path = entry.path();
        if !path.is_file() {
            continue;
        }
        let Some(name) = path.file_name().and_then(|n| n.to_str()) else {
            continue;
        };
        if name.ends_with(".json")
            && !name.ends_with(".approval.json")
            && !name.ends_with(".lms-approval.json")
            && !name.ends_with(".erratum.json")
        {
            paths.push(path);
        }
    }
    paths.sort();
    Ok(paths)
}

fn rehash_draft_dossier(outer: &mut Value) {
    if let Some(d_obj) = outer.get_mut("dossier").and_then(Value::as_object_mut) {
        let mut core = d_obj.clone();
        core.remove("dossier_blake3");
        let canon = canonical_json_fallback(&Value::Object(core));
        let b3 = blake3_domain(DOMAIN_DOSSIER_V1, canon.as_bytes())
            .map(|h| h.into_inner())
            .unwrap_or_default();
        d_obj.insert("dossier_blake3".to_string(), Value::String(b3));
    }
}

/// Runs the 9 adversarial self-test cases (matching `spec-breaker.mjs:runSelfTest`) plus
/// audits all committed dossiers under `dossiers_dir`.
pub fn run_spec_breaker_self_test(
    dossiers_dir: &Path,
    fail_on_committed_blocking: bool,
) -> Result<SpecBreakerSelfTestReport, String> {
    let base_nvme_path = dossiers_dir.join("r5-composed-auth-nvme.v1.json");
    let base_raw = fs::read_to_string(&base_nvme_path).map_err(|e| {
        format!(
            "Failed to read base dossier `{}`: {e}",
            base_nvme_path.display()
        )
    })?;
    let base_nvme: Value = serde_json::from_str(&base_raw)
        .map_err(|e| format!("Failed parsing `{}`: {e}", base_nvme_path.display()))?;

    let mut results = Vec::new();
    let mut check_case = |name: &str,
                          report: SpecBreakerAuditReport,
                          ok: bool,
                          detail: &str|
     -> Result<(), String> {
        let finding_ids: Vec<String> = report.findings.iter().map(|f| f.id.clone()).collect();
        if !ok {
            return Err(format!(
                "SELF-TEST FAILED [{name}]: {detail} (got findings: {})",
                finding_ids.join(", ")
            ));
        }
        results.push(SelfTestCaseSummary {
            name: name.to_string(),
            passed: true,
            vulnerability_score: report.vulnerability_score,
            risk_grade: report.risk_grade,
            finding_ids,
            detail: detail.to_string(),
        });
        Ok(())
    };

    // 1. trapdoor_cq_phase_ge_2
    {
        let mut draft = base_nvme.clone();
        let mut spec: Value =
            serde_json::from_str(draft["spec_canonical_json"].as_str().unwrap_or("{}")).unwrap();
        if let Some(ast) = spec.get_mut("pure_spec_ast").and_then(Value::as_object_mut) {
            ast.remove("input_domain_invariants");
        }
        let spec_c = canonical_json_fallback(&spec);
        let spec_id = blake3_domain(DOMAIN_SPEC_V1, spec_c.as_bytes())
            .unwrap()
            .into_inner();
        draft["spec_canonical_json"] = Value::String(spec_c);
        draft["dossier"]["identity"]["spec_id"] = Value::String(spec_id);
        rehash_draft_dossier(&mut draft);
        let rep = audit_dossier_object(&draft, "<self-test:trapdoor_cq_phase>")?;
        let ok = rep
            .findings
            .iter()
            .any(|f| f.id == "SB_DOM_001_UNCONSTRAINED_NARROW_DOMAIN");
        check_case(
            "trapdoor_cq_phase_ge_2",
            rep,
            ok,
            "must catch unconstrained cq_phase/boolean narrow-domain trapdoor",
        )?;
    }

    // 2. silent_error_write_footprint
    {
        let mut draft = base_nvme.clone();
        if let Some(rows) = draft["dossier"]["decision_table"].as_array_mut() {
            for row in rows {
                if let Some(o) = row.as_object_mut() {
                    o.remove("root_nvme_write_footprint");
                    o.remove("mutation");
                }
            }
        }
        let mut spec: Value =
            serde_json::from_str(draft["spec_canonical_json"].as_str().unwrap_or("{}")).unwrap();
        if let Some(ast) = spec.get_mut("pure_spec_ast").and_then(Value::as_object_mut) {
            ast.remove("frame_conditions");
        }
        let spec_c = canonical_json_fallback(&spec);
        let spec_id = blake3_domain(DOMAIN_SPEC_V1, spec_c.as_bytes())
            .unwrap()
            .into_inner();
        draft["spec_canonical_json"] = Value::String(spec_c);
        draft["dossier"]["identity"]["spec_id"] = Value::String(spec_id);

        let mut contract: Value =
            serde_json::from_str(draft["contract_canonical_json"].as_str().unwrap_or("{}"))
                .unwrap();
        contract["ownership"] = json!({ "memory_effect": "ram_only" });
        let contract_c = canonical_json_fallback(&contract);
        let contract_id = blake3_domain(DOMAIN_CONTRACT, contract_c.as_bytes())
            .unwrap()
            .into_inner();
        draft["contract_canonical_json"] = Value::String(contract_c);
        draft["dossier"]["identity"]["contract_id"] = Value::String(contract_id);

        rehash_draft_dossier(&mut draft);
        let rep = audit_dossier_object(&draft, "<self-test:silent_error_footprint>")?;
        let ok = rep
            .findings
            .iter()
            .any(|f| f.id == "SB_WFP_001_SILENT_ERROR_PATH_MUTATION")
            && rep
                .findings
                .iter()
                .any(|f| f.id == "SB_WFP_002_MISSING_OWNERSHIP_FOOTPRINT");
        check_case(
            "silent_error_write_footprint",
            rep,
            ok,
            "must catch silent error-path write footprints and missing ownership bounds",
        )?;
    }

    // 3. missing_u64_wraparound_vectors
    {
        let mut draft = base_nvme.clone();
        if let Some(vecs) = draft["dossier"]["oracle_vectors"].as_array_mut() {
            vecs.retain(|v| !v["input"].to_string().contains("184467440737095516"));
        }
        rehash_draft_dossier(&mut draft);
        let rep = audit_dossier_object(&draft, "<self-test:missing_u64_wrap>")?;
        let ok = rep
            .findings
            .iter()
            .any(|f| f.id == "SB_ARITH_002_MISSING_U64_WRAPAROUND_VECTOR");
        check_case(
            "missing_u64_wraparound_vectors",
            rep,
            ok,
            "must catch missing near-u64::MAX wraparound vectors",
        )?;
    }

    // 4. vacuous_decision_row_and_survived_mutant
    {
        let mut draft = base_nvme.clone();
        if let Some(rows) = draft["dossier"]["decision_table"].as_array_mut() {
            rows.push(json!({
                "case": "unreachable_phantom_rule",
                "guard": "false",
                "rc": -777,
                "root_nvme_write_footprint": "none",
            }));
        }
        draft["dossier"]["mutation_kill_summary"]["results"][0]["killed"] = Value::Bool(false);
        let prev_k = draft["dossier"]["mutation_kill_summary"]["killed_count"]
            .as_u64()
            .unwrap_or(1);
        draft["dossier"]["mutation_kill_summary"]["killed_count"] = json!(prev_k.saturating_sub(1));
        draft["dossier"]["mutation_kill_summary"]["kill_rate"] = json!(0.9);
        rehash_draft_dossier(&mut draft);
        let rep = audit_dossier_object(&draft, "<self-test:vacuous_and_survived>")?;
        let ok = rep
            .findings
            .iter()
            .any(|f| f.id == "SB_VAC_005_VACUOUS_DECISION_ROW")
            && rep
                .findings
                .iter()
                .any(|f| f.id == "SB_VAC_002_MUTATION_GATE_FAILED")
            && rep.risk_grade == RiskGrade::FBrokenSpec;
        check_case(
            "vacuous_decision_row_and_survived_mutant",
            rep,
            ok,
            "must catch vacuous decision rows and <100% mutant kill rate as critical",
        )?;
    }

    // 5. constant_return_reward_hack
    {
        let mut draft = base_nvme.clone();
        if let Some(vecs) = draft["dossier"]["oracle_vectors"].as_array_mut() {
            for v in vecs {
                if let Some(exp) = v.get_mut("expected").and_then(Value::as_object_mut) {
                    exp.insert("rc".to_string(), json!(0));
                }
                if let Some(obj) = v.as_object_mut() {
                    obj.remove("vector_blake3");
                }
            }
        }
        rehash_draft_dossier(&mut draft);
        let rep = audit_dossier_object(&draft, "<self-test:constant_return>")?;
        let ok = rep
            .findings
            .iter()
            .any(|f| f.id == "SB_VAC_006_CONSTANT_RETURN_REWARD_HACK");
        check_case(
            "constant_return_reward_hack",
            rep,
            ok,
            "must catch constant-return-value oracle vector suite",
        )?;
    }

    // 6. tampered_dossier_blake3
    {
        let mut draft = base_nvme.clone();
        draft["dossier"]["dossier_blake3"] = Value::String("0".repeat(64));
        let rep = audit_dossier_object(&draft, "<self-test:tampered_hash>")?;
        let ok = !rep.integrity_verified
            && rep
                .findings
                .iter()
                .any(|f| f.id == "SB_INT_002_DOSSIER_HASH_MISMATCH");
        check_case(
            "tampered_dossier_blake3",
            rep,
            ok,
            "must catch tampered dossier_blake3",
        )?;
    }

    // 7. callee_saved_clobber_and_fake_ooo_wcet
    {
        let mut draft = base_nvme.clone();
        let mut abi: Value =
            serde_json::from_str(draft["abi_canonical_json"].as_str().unwrap_or("{}")).unwrap();
        if let Some(clobs) = abi.get_mut("allowed_clobbers").and_then(Value::as_array_mut) {
            clobs.push(Value::String("rbx".to_string()));
        }
        draft["abi_canonical_json"] = Value::String(canonical_json_fallback(&abi));
        let mut contract: Value =
            serde_json::from_str(draft["contract_canonical_json"].as_str().unwrap_or("{}"))
                .unwrap();
        contract["sparse_grades"]["cycle_wcet"] = json!(120);
        draft["contract_canonical_json"] = Value::String(canonical_json_fallback(&contract));
        let rep = audit_dossier_object(&draft, "<self-test:abi_and_ooo_wcet>")?;
        let ok = rep
            .findings
            .iter()
            .any(|f| f.id == "SB_ABI_001_CALLEE_SAVED_CLOBBER")
            && rep
                .findings
                .iter()
                .any(|f| f.id == "SB_ABI_002_FAKE_OOO_CYCLE_WCET");
        check_case(
            "callee_saved_clobber_and_fake_ooo_wcet",
            rep,
            ok,
            "must catch callee-saved clobber and dishonest OoO cycle_wcet",
        )?;
    }

    // 8. missing_outer_canonical_json_layers
    {
        let mut draft = base_nvme.clone();
        if let Some(o) = draft.as_object_mut() {
            o.remove("spec_canonical_json");
            o.remove("contract_canonical_json");
            o.remove("abi_canonical_json");
        }
        let rep = audit_dossier_object(&draft, "<self-test:missing_canonical_json>")?;
        let ok = !rep.integrity_verified
            && rep
                .findings
                .iter()
                .any(|f| f.id == "SB_INT_003_MISSING_SPEC_CANONICAL_JSON")
            && rep
                .findings
                .iter()
                .any(|f| f.id == "SB_INT_004_MISSING_CONTRACT_CANONICAL_JSON")
            && rep
                .findings
                .iter()
                .any(|f| f.id == "SB_INT_005_MISSING_ABI_CANONICAL_JSON");
        check_case(
            "missing_outer_canonical_json_layers",
            rep,
            ok,
            "must fail closed when outer spec/contract/abi_canonical_json fields are omitted",
        )?;
    }

    // 9. invalid_canonical_json_schema
    {
        let mut draft = base_nvme.clone();
        let bad_contract = canonical_json_fallback(&json!({ "bogus": true }));
        let bad_contract_id = blake3_domain(DOMAIN_CONTRACT, bad_contract.as_bytes())
            .unwrap()
            .into_inner();
        draft["contract_canonical_json"] = Value::String(bad_contract);
        draft["dossier"]["identity"]["contract_id"] = Value::String(bad_contract_id);
        let bad_abi = canonical_json_fallback(&json!({ "bogus": true }));
        let bad_abi_id = blake3_domain(DOMAIN_ABI, bad_abi.as_bytes())
            .unwrap()
            .into_inner();
        draft["abi_canonical_json"] = Value::String(bad_abi);
        draft["dossier"]["identity"]["abi_ids"][0]["abi_id"] = Value::String(bad_abi_id);
        rehash_draft_dossier(&mut draft);
        let rep = audit_dossier_object(&draft, "<self-test:invalid_canonical_schema>")?;
        let ok = !rep.integrity_verified
            && rep
                .findings
                .iter()
                .any(|f| f.id == "SB_INT_004_INVALID_CONTRACT_CANONICAL_JSON")
            && rep
                .findings
                .iter()
                .any(|f| f.id == "SB_INT_005_INVALID_ABI_CANONICAL_JSON");
        check_case(
            "invalid_canonical_json_schema",
            rep,
            ok,
            "must fail closed when contract_canonical_json or abi_canonical_json violates schema",
        )?;
    }

    // Audit all committed dossiers
    let mut committed_reports = Vec::new();
    for p in list_committed_dossiers(dossiers_dir)? {
        let rep = audit_dossier_file(&p)?;
        if !rep.integrity_verified {
            return Err(format!(
                "Committed dossier {} failed integrity verification!",
                p.display()
            ));
        }
        if fail_on_committed_blocking && rep.blocking_findings_count > 0 {
            let crit_ids: Vec<&str> = rep
                .findings
                .iter()
                .filter(|f| f.severity == Severity::Critical)
                .map(|f| f.id.as_str())
                .collect();
            return Err(format!(
                "Committed dossier {} had {} blocking critical finding(s): {}",
                p.display(),
                rep.blocking_findings_count,
                crit_ids.join(", ")
            ));
        }
        committed_reports.push(CommittedDossierSummary {
            file: p
                .file_name()
                .and_then(|n| n.to_str())
                .unwrap_or("")
                .to_string(),
            integrity_verified: rep.integrity_verified,
            vulnerability_score: rep.vulnerability_score,
            risk_grade: rep.risk_grade,
            findings_by_severity: rep.findings_by_severity,
            human_review_questions_count: rep.human_review_questions.len(),
            suggested_mutants_count: rep.suggested_mutants.len(),
        });
    }

    Ok(SpecBreakerSelfTestReport {
        schema: SELFTEST_SCHEMA,
        trust_role: TRUST_ROLE,
        passed: true,
        adversarial_cases_passed: results.len(),
        committed_dossiers_audited: committed_reports.len(),
        adversarial_results: results,
        committed_dossier_summary: committed_reports,
    })
}
