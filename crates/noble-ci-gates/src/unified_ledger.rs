#![forbid(unsafe_code)]
//! Unified Coverage & Baseline-Manifest Cross-Consistency Verifier (`noble-unified-coverage-ledger/v1`).
//!
//! Cross-checks `verification/baseline-manifest.json`, `verification/pcc-route-coverage.json`,
//! and `default_must_reject_rules()` in ONE deterministic, fail-closed pass:
//! - Fails closed with `E_UNIFIED_LEDGER_DRIFT` if `pcc-route-coverage.json` and
//!   `baseline-manifest.json` disagree on ANY kernel's compile status, verification status,
//!   must-reject error code, or internal summary counts.
//! - Fails closed with `E_UNIFIED_LEDGER_MUST_REJECT_BREACH` if ANY must-reject negative control
//!   (e.g. `kernels/nssa1/unsafe_oob_caller.nssa`) is marked `verified` or `release_eligible`
//!   in either ledger.
//! - Strictly `#![forbid(unsafe_code)]`, ZERO `#[allow(...)]`, ZERO `..` struct wildcards in
//!   binding/validation paths, and ZERO `Deserialize` on verified summary/ledger outputs.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::fs;
use std::path::Path;

use serde::{Deserialize, Serialize};

use crate::baseline_manifest::{
    enforce_must_reject_rules, ArtifactClaim, BaselineManifestDoc, BaselineManifestSummary,
    LoweringRoute, ManifestOutcomeEntry, MustRejectRule, MustRejectStage, OutcomeStatus,
    RouteOutcomeCounts, BASELINE_MANIFEST_SCHEMA,
};

/// Schema identifier for the unified coverage/baseline summary report.
pub const UNIFIED_LEDGER_SCHEMA: &str = "noble-unified-coverage-ledger/v1";

/// Expected schema identifier for `verification/pcc-route-coverage.json`.
pub const ROUTE_COVERAGE_SCHEMA: &str = "noble-pcc-route-coverage/v1";

/// Error code: drift/disagreement between `baseline-manifest.json`, `pcc-route-coverage.json`,
/// or internal summary counts.
pub const E_UNIFIED_LEDGER_DRIFT: &str = "E_UNIFIED_LEDGER_DRIFT";

/// Error code: must-reject negative control was marked `verified` or `release_eligible` in a ledger.
pub const E_UNIFIED_LEDGER_MUST_REJECT_BREACH: &str = "E_UNIFIED_LEDGER_MUST_REJECT_BREACH";

/// Error code: missing or unparseable ledger file.
pub const E_UNIFIED_LEDGER_IO: &str = "E_UNIFIED_LEDGER_IO";

/// Structured fail-closed error returned by [`verify_unified_ledger_consistency`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnifiedLedgerError {
    pub code: &'static str,
    pub detail: String,
}

impl UnifiedLedgerError {
    fn drift(detail: impl Into<String>) -> Self {
        Self {
            code: E_UNIFIED_LEDGER_DRIFT,
            detail: detail.into(),
        }
    }

    fn must_reject_breach(detail: impl Into<String>) -> Self {
        Self {
            code: E_UNIFIED_LEDGER_MUST_REJECT_BREACH,
            detail: detail.into(),
        }
    }

    fn io(detail: impl Into<String>) -> Self {
        Self {
            code: E_UNIFIED_LEDGER_IO,
            detail: detail.into(),
        }
    }
}

impl fmt::Display for UnifiedLedgerError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.detail)
    }
}

impl std::error::Error for UnifiedLedgerError {}

/// Deserializable route summary entry inside `verification/pcc-route-coverage.json`.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct RouteCoverageSummaryCounts {
    pub verified: usize,
    pub rejected: usize,
    pub skipped: usize,
    pub not_compiled: usize,
}

/// Deserializable top-level summary inside `verification/pcc-route-coverage.json`.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct RouteCoverageSummary {
    pub kernels: usize,
    pub proven_by_some_route: usize,
    pub routes: BTreeMap<String, RouteCoverageSummaryCounts>,
}

/// Deserializable per-kernel, per-route record inside `verification/pcc-route-coverage.json`.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct RouteCoverageEntry {
    pub compile: String,
    #[serde(default)]
    pub text_len: Option<usize>,
    #[serde(default)]
    pub baseline_text_len: Option<usize>,
    #[serde(default)]
    pub verify: Option<String>,
    #[serde(default)]
    pub error_code: Option<String>,
}

/// Deserializable document model for `verification/pcc-route-coverage.json`.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct RouteCoverageDoc {
    pub schema: String,
    pub trust_model: String,
    pub lean_version: String,
    pub resource_skips: BTreeMap<String, Vec<String>>,
    pub note: String,
    pub summary: RouteCoverageSummary,
    pub kernels: BTreeMap<String, BTreeMap<String, RouteCoverageEntry>>,
}

/// Deterministic per-route summary across the unified ledger (ZERO `Deserialize`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct UnifiedRouteSummary {
    pub total: usize,
    pub compiled: usize,
    pub compile_failed: usize,
    pub verified: usize,
    pub rejected: usize,
    pub skipped: usize,
    pub not_compiled: usize,
}

/// Single deterministic summary emitted by [`verify_unified_ledger_consistency`] (ZERO `Deserialize`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct UnifiedLedgerSummary {
    pub schema: &'static str,
    pub total_kernels: usize,
    pub route_coverage_kernels: usize,
    pub baseline_manifest_entries: usize,
    pub baseline_only_kernels: Vec<String>,
    pub proven_by_some_route: usize,
    pub routes: BTreeMap<String, UnifiedRouteSummary>,
    pub must_reject_rules_enforced: usize,
    pub zero_drift: bool,
}

/// Complete cross-checked unified ledger result (ZERO `Deserialize`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct UnifiedCoverageLedger {
    pub schema: &'static str,
    pub baseline_manifest_blake3: String,
    pub route_coverage_blake3: String,
    pub summary: UnifiedLedgerSummary,
}

/// Canonical must-reject negative-control rules shared across Noble's baseline and coverage ledgers.
pub fn default_must_reject_rules() -> Vec<MustRejectRule> {
    vec![
        MustRejectRule {
            kernel: "kernels/nssa1/unsafe_oob_caller.nssa".to_string(),
            lowering_route: LoweringRoute::RegallocLeaf,
            flags: vec!["compile-store-world-regalloc".to_string()],
            rejection_stage: MustRejectStage::Compile,
            expected_error_code: "E_REGALLOC_NON_LEAF".to_string(),
            reason: "Out-of-bounds caller with call site must never compile on leaf regalloc route."
                .to_string(),
        },
        MustRejectRule {
            kernel: "kernels/nssa1/unsafe_oob_caller.nssa".to_string(),
            lowering_route: LoweringRoute::Superopt,
            flags: vec!["compile-store-world-superopt".to_string()],
            rejection_stage: MustRejectStage::Compile,
            expected_error_code: "E_SUPEROPT_NON_LEAF".to_string(),
            reason: "Out-of-bounds caller with call site must never compile on leaf superopt route."
                .to_string(),
        },
        MustRejectRule {
            kernel: "kernels/nssa1/unsafe_oob_caller.nssa".to_string(),
            lowering_route: LoweringRoute::Avx2,
            flags: vec!["emit-literal-find-avx2".to_string()],
            rejection_stage: MustRejectStage::Compile,
            expected_error_code: "E_LITERAL_FIND_NOT_SPEC".to_string(),
            reason:
                "Out-of-bounds caller must be rejected by literal_find AVX2 spec recognizer."
                    .to_string(),
        },
        MustRejectRule {
            kernel: "kernels/nssa1/unsafe_oob_caller.nssa".to_string(),
            lowering_route: LoweringRoute::RegallocLinked,
            flags: vec![
                "compile-store-world-regalloc".to_string(),
                "--canonical-linked-pcc".to_string(),
            ],
            rejection_stage: MustRejectStage::Verify,
            expected_error_code: "E_PCC_PROG_SAFETY_FAILED".to_string(),
            reason: "Untrusted compiler lowers unsafe_oob_caller with valid alloc_map; Lean safety checker must reject OOB access and never mark it verified."
                .to_string(),
        },
        MustRejectRule {
            kernel: "kernels/nssa1/unsafe_oob_caller.nssa".to_string(),
            lowering_route: LoweringRoute::CallEmission,
            flags: vec!["compile-linked-call".to_string()],
            rejection_stage: MustRejectStage::Verify,
            expected_error_code: "E_PCC_PROG_SAFETY_FAILED".to_string(),
            reason: "NSSA-1.5 negative control (1 byte past extent): untrusted compiler emits bytes, Lean checkProgSafe MUST reject via noble-pcc-legacy verify-linked-pcc."
                .to_string(),
        },
        MustRejectRule {
            kernel: "kernels/search/levenshtein.nssa".to_string(),
            lowering_route: LoweringRoute::Avx2,
            flags: vec!["emit-literal-find-avx2".to_string()],
            rejection_stage: MustRejectStage::Compile,
            expected_error_code: "E_LITERAL_FIND_NOT_SPEC".to_string(),
            reason: "Non-literal-find kernel must be rejected fail-closed by literal_find AVX2 template recognizer."
                .to_string(),
        },
    ]
}

fn route_from_coverage_key(key: &str) -> Option<LoweringRoute> {
    match key {
        "regalloc_leaf" => Some(LoweringRoute::RegallocLeaf),
        "regalloc_linked" => Some(LoweringRoute::RegallocLinked),
        _ => None,
    }
}

fn verify_baseline_summary(doc: &BaselineManifestDoc) -> Result<(), UnifiedLedgerError> {
    let BaselineManifestSummary {
        total_entries,
        must_reject_rules,
        baseline_corrections,
        routes,
    } = &doc.summary;

    if *total_entries != doc.outcomes.len() {
        return Err(UnifiedLedgerError::drift(format!(
            "baseline-manifest summary.total_entries ({total_entries}) != outcomes.len() ({})",
            doc.outcomes.len()
        )));
    }
    if *must_reject_rules != doc.must_reject.len() {
        return Err(UnifiedLedgerError::drift(format!(
            "baseline-manifest summary.must_reject_rules ({must_reject_rules}) != must_reject.len() ({})",
            doc.must_reject.len()
        )));
    }
    if *baseline_corrections != doc.baseline_corrections.len() {
        return Err(UnifiedLedgerError::drift(format!(
            "baseline-manifest summary.baseline_corrections ({baseline_corrections}) != baseline_corrections.len() ({})",
            doc.baseline_corrections.len()
        )));
    }

    let mut recomputed: BTreeMap<String, RouteOutcomeCounts> = BTreeMap::new();
    for outcome in &doc.outcomes {
        let counts = recomputed
            .entry(outcome.lowering_route.as_str().to_string())
            .or_default();
        counts.total += 1;
        match outcome.status {
            OutcomeStatus::Compiled => counts.compiled += 1,
            OutcomeStatus::CompileFailed => counts.compile_failed += 1,
            OutcomeStatus::Verified => counts.verified += 1,
            OutcomeStatus::VerifyFailed => counts.verify_failed += 1,
            OutcomeStatus::Skipped => counts.skipped += 1,
        }
    }
    if *routes != recomputed {
        return Err(UnifiedLedgerError::drift(format!(
            "baseline-manifest summary.routes mismatch: declared={routes:?} recomputed={recomputed:?}"
        )));
    }
    Ok(())
}

fn verify_route_coverage_summary(doc: &RouteCoverageDoc) -> Result<(), UnifiedLedgerError> {
    let RouteCoverageSummary {
        kernels,
        proven_by_some_route,
        routes,
    } = &doc.summary;

    if *kernels != doc.kernels.len() {
        return Err(UnifiedLedgerError::drift(format!(
            "pcc-route-coverage summary.kernels ({kernels}) != kernels.len() ({})",
            doc.kernels.len()
        )));
    }

    let mut recomputed_routes: BTreeMap<String, RouteCoverageSummaryCounts> = BTreeMap::new();
    let mut recomputed_proven = 0usize;

    for (kernel, route_map) in &doc.kernels {
        let mut kernel_proven = false;
        for (route_name, entry) in route_map {
            let RouteCoverageEntry {
                compile,
                text_len: _,
                baseline_text_len: _,
                verify,
                error_code: _,
            } = entry;
            let counts = recomputed_routes
                .entry(route_name.clone())
                .or_insert(RouteCoverageSummaryCounts {
                    verified: 0,
                    rejected: 0,
                    skipped: 0,
                    not_compiled: 0,
                });
            if compile != "ok" {
                counts.not_compiled += 1;
            } else {
                match verify.as_deref() {
                    Some("verified") => {
                        counts.verified += 1;
                        kernel_proven = true;
                    }
                    Some("rejected") => {
                        counts.rejected += 1;
                    }
                    Some("skipped") => {
                        counts.skipped += 1;
                    }
                    other => {
                        return Err(UnifiedLedgerError::drift(format!(
                            "pcc-route-coverage {kernel} [{route_name}] has invalid verify verdict {other:?} when compile=ok"
                        )));
                    }
                }
            }
        }
        if kernel_proven {
            recomputed_proven += 1;
        }
    }

    if *proven_by_some_route != recomputed_proven {
        return Err(UnifiedLedgerError::drift(format!(
            "pcc-route-coverage summary.proven_by_some_route ({proven_by_some_route}) != recomputed ({recomputed_proven})"
        )));
    }
    if *routes != recomputed_routes {
        return Err(UnifiedLedgerError::drift(format!(
            "pcc-route-coverage summary.routes mismatch: declared={routes:?} recomputed={recomputed_routes:?}"
        )));
    }
    Ok(())
}

/// Cross-check parsed `BaselineManifestDoc`, `RouteCoverageDoc`, and `must_reject_rules`
/// in one deterministic, fail-closed pass.
pub fn verify_unified_ledger_docs(
    baseline: &BaselineManifestDoc,
    coverage: &RouteCoverageDoc,
    must_reject_rules: &[MustRejectRule],
    baseline_manifest_blake3: String,
    route_coverage_blake3: String,
) -> Result<UnifiedCoverageLedger, UnifiedLedgerError> {
    if baseline.schema != BASELINE_MANIFEST_SCHEMA {
        return Err(UnifiedLedgerError::drift(format!(
            "baseline-manifest schema `{}` != `{BASELINE_MANIFEST_SCHEMA}`",
            baseline.schema
        )));
    }
    if coverage.schema != ROUTE_COVERAGE_SCHEMA {
        return Err(UnifiedLedgerError::drift(format!(
            "pcc-route-coverage schema `{}` != `{ROUTE_COVERAGE_SCHEMA}`",
            coverage.schema
        )));
    }

    verify_baseline_summary(baseline)?;
    verify_route_coverage_summary(coverage)?;

    // 1. Check that every mandatory must-reject rule is pinned verbatim in baseline.must_reject.
    for required in must_reject_rules {
        if !baseline.must_reject.contains(required) {
            return Err(UnifiedLedgerError::drift(format!(
                "baseline-manifest is missing required must_reject rule for {} [{}]",
                required.kernel,
                required.lowering_route.as_str()
            )));
        }
    }

    // 2. Check every must-reject rule (both required defaults and manifest-declared) against BOTH
    //    ledgers, distinguishing `E_UNIFIED_LEDGER_MUST_REJECT_BREACH` from `E_UNIFIED_LEDGER_DRIFT`.
    let mut all_rules: Vec<&MustRejectRule> = Vec::new();
    for r in must_reject_rules {
        all_rules.push(r);
    }
    for r in &baseline.must_reject {
        if !all_rules.iter().any(|existing| *existing == r) {
            all_rules.push(r);
        }
    }

    for rule in &all_rules {
        let MustRejectRule {
            kernel,
            lowering_route,
            flags,
            rejection_stage,
            expected_error_code,
            reason: _,
        } = rule;

        // Check baseline-manifest outcome explicitly for must-reject breach first.
        let matches: Vec<&ManifestOutcomeEntry> = baseline
            .outcomes
            .iter()
            .filter(|o| {
                o.kernel == *kernel
                    && o.lowering_route == *lowering_route
                    && o.flags == *flags
            })
            .collect();
        if matches.len() != 1 {
            return Err(UnifiedLedgerError::drift(format!(
                "must_reject rule for {kernel} [{}] matched {} baseline outcomes (expected 1)",
                lowering_route.as_str(),
                matches.len()
            )));
        }
        let outcome = matches[0];
        if outcome.status == OutcomeStatus::Verified
            || outcome.claim.release_eligible
            || outcome.claim.diagnostic_ledger_verify.as_deref() == Some("verified")
        {
            return Err(UnifiedLedgerError::must_reject_breach(format!(
                "must-reject negative control {kernel} [{}] was marked verified/release_eligible in baseline-manifest",
                lowering_route.as_str()
            )));
        }

        // Check pcc-route-coverage entry whenever the rule targets a route tracked by coverage.
        if matches!(
            lowering_route,
            LoweringRoute::RegallocLeaf | LoweringRoute::RegallocLinked
        ) {
            let route_key = lowering_route.as_str();
            let cov_entry = coverage
                .kernels
                .get(kernel)
                .and_then(|m| m.get(route_key))
                .ok_or_else(|| {
                    UnifiedLedgerError::drift(format!(
                        "must_reject negative control {kernel} [{route_key}] missing from pcc-route-coverage.json"
                    ))
                })?;

            if cov_entry.verify.as_deref() == Some("verified") {
                return Err(UnifiedLedgerError::must_reject_breach(format!(
                    "must-reject negative control {kernel} [{route_key}] was marked verified in pcc-route-coverage.json"
                )));
            }

            match rejection_stage {
                MustRejectStage::Compile => {
                    if cov_entry.compile != *expected_error_code {
                        return Err(UnifiedLedgerError::drift(format!(
                            "must_reject compile control {kernel} [{route_key}] has pcc-route-coverage compile=`{}` != expected `{expected_error_code}`",
                            cov_entry.compile
                        )));
                    }
                }
                MustRejectStage::Verify => {
                    if cov_entry.compile != "ok" {
                        return Err(UnifiedLedgerError::drift(format!(
                            "must_reject verify control {kernel} [{route_key}] unexpectedly failed compile=`{}` in pcc-route-coverage",
                            cov_entry.compile
                        )));
                    }
                    if cov_entry.verify.as_deref() != Some("rejected") {
                        return Err(UnifiedLedgerError::drift(format!(
                            "must_reject verify control {kernel} [{route_key}] has pcc-route-coverage verify={:?} (expected Some(\"rejected\"))",
                            cov_entry.verify
                        )));
                    }
                    if cov_entry.error_code.as_deref() != Some(expected_error_code.as_str()) {
                        return Err(UnifiedLedgerError::drift(format!(
                            "must_reject verify control {kernel} [{route_key}] has pcc-route-coverage error_code={:?} != expected `{expected_error_code}`",
                            cov_entry.error_code
                        )));
                    }
                }
            }
        }
    }

    // Also run baseline_manifest's canonical must-reject enforcer.
    enforce_must_reject_rules(must_reject_rules, &baseline.outcomes)
        .map_err(UnifiedLedgerError::drift)?;

    // 3. Index baseline outcomes for `regalloc_leaf` and `regalloc_linked` (detecting duplicates).
    let mut baseline_regalloc_index: BTreeMap<(String, LoweringRoute), &ManifestOutcomeEntry> =
        BTreeMap::new();
    for outcome in &baseline.outcomes {
        if matches!(
            outcome.lowering_route,
            LoweringRoute::RegallocLeaf | LoweringRoute::RegallocLinked
        ) {
            let key = (outcome.kernel.clone(), outcome.lowering_route);
            if baseline_regalloc_index.insert(key, outcome).is_some() {
                return Err(UnifiedLedgerError::drift(format!(
                    "duplicate baseline-manifest entry for {} [{}]",
                    outcome.kernel,
                    outcome.lowering_route.as_str()
                )));
            }
        }
    }

    // 4. Cross-check every `(kernel, route)` in `pcc-route-coverage.json` against `baseline-manifest.json`.
    let mut covered_keys: BTreeSet<(String, LoweringRoute)> = BTreeSet::new();
    for (kernel, route_map) in &coverage.kernels {
        for (route_name, cov_entry) in route_map {
            let route = route_from_coverage_key(route_name).ok_or_else(|| {
                UnifiedLedgerError::drift(format!(
                    "unknown route `{route_name}` for {kernel} in pcc-route-coverage.json"
                ))
            })?;
            covered_keys.insert((kernel.clone(), route));

            let bm_entry = baseline_regalloc_index
                .get(&(kernel.clone(), route))
                .ok_or_else(|| {
                    UnifiedLedgerError::drift(format!(
                        "pcc-route-coverage entry {kernel} [{route_name}] missing from baseline-manifest.json"
                    ))
                })?;

            let RouteCoverageEntry {
                compile: rc_compile,
                text_len: _,
                baseline_text_len: _,
                verify: rc_verify,
                error_code: rc_error_code,
            } = cov_entry;

            let ManifestOutcomeEntry {
                kernel: _,
                kernel_source_blake3: _,
                target: _,
                features: _,
                lowering_route: _,
                flags: _,
                callee_closure: _,
                status: bm_status,
                error_code: bm_error_code,
                loader_hashes: _,
                claim,
            } = bm_entry;

            let ArtifactClaim {
                claim_kind: _,
                semantic_depth: _,
                verifier_route: _,
                release_eligible: _,
                diagnostic_ledger_verify: bm_diag_verify,
                diagnostic_ledger_error_code: bm_diag_err,
                residual_assumptions: _,
            } = claim;

            let rc_compiled = rc_compile == "ok";
            let bm_compiled = *bm_status != OutcomeStatus::CompileFailed;

            if rc_compiled != bm_compiled {
                return Err(UnifiedLedgerError::drift(format!(
                    "compile status drift for {kernel} [{route_name}]: coverage compile=`{rc_compile}` vs baseline status={bm_status:?}"
                )));
            }

            if !rc_compiled {
                if bm_error_code.as_deref() != Some(rc_compile.as_str()) {
                    return Err(UnifiedLedgerError::drift(format!(
                        "compile error code drift for {kernel} [{route_name}]: coverage=`{rc_compile}` vs baseline={bm_error_code:?}"
                    )));
                }
                if bm_diag_verify.is_some() || bm_diag_err.is_some() {
                    return Err(UnifiedLedgerError::drift(format!(
                        "compile_failed entry {kernel} [{route_name}] carries stale diagnostic_ledger fields ({bm_diag_verify:?}, {bm_diag_err:?})"
                    )));
                }
            } else {
                if bm_diag_verify.as_deref() != rc_verify.as_deref() {
                    return Err(UnifiedLedgerError::drift(format!(
                        "verification status drift for {kernel} [{route_name}]: baseline diagnostic_ledger_verify={bm_diag_verify:?} vs coverage verify={rc_verify:?}"
                    )));
                }
                if bm_diag_err.as_deref() != rc_error_code.as_deref() {
                    return Err(UnifiedLedgerError::drift(format!(
                        "verification error code drift for {kernel} [{route_name}]: baseline diagnostic_ledger_error_code={bm_diag_err:?} vs coverage error_code={rc_error_code:?}"
                    )));
                }
                match bm_status {
                    OutcomeStatus::Verified => {
                        if rc_verify.as_deref() != Some("verified") {
                            return Err(UnifiedLedgerError::drift(format!(
                                "baseline marks {kernel} [{route_name}] Verified but coverage verify={rc_verify:?}"
                            )));
                        }
                    }
                    OutcomeStatus::VerifyFailed => {
                        if rc_verify.as_deref() != Some("rejected") {
                            return Err(UnifiedLedgerError::drift(format!(
                                "baseline marks {kernel} [{route_name}] VerifyFailed but coverage verify={rc_verify:?}"
                            )));
                        }
                        if bm_error_code.as_deref() != rc_error_code.as_deref() {
                            return Err(UnifiedLedgerError::drift(format!(
                                "VerifyFailed error code drift for {kernel} [{route_name}]: baseline={bm_error_code:?} vs coverage={rc_error_code:?}"
                            )));
                        }
                    }
                    OutcomeStatus::Compiled | OutcomeStatus::Skipped => {}
                    OutcomeStatus::CompileFailed => {
                        return Err(UnifiedLedgerError::drift(format!(
                            "unreachable CompileFailed after rc_compiled check for {kernel} [{route_name}]"
                        )));
                    }
                }
            }
        }
    }

    // 5. Any regalloc kernel present only in `baseline-manifest.json` MUST NOT carry a phantom
    //    `diagnostic_ledger_verify` / `diagnostic_ledger_error_code` hint.
    let mut baseline_only_set: BTreeSet<String> = BTreeSet::new();
    for ((kernel, route), bm_entry) in &baseline_regalloc_index {
        if !covered_keys.contains(&(kernel.clone(), *route)) {
            if bm_entry.claim.diagnostic_ledger_verify.is_some()
                || bm_entry.claim.diagnostic_ledger_error_code.is_some()
            {
                return Err(UnifiedLedgerError::drift(format!(
                    "baseline-only kernel {kernel} [{}] claims phantom diagnostic_ledger ({:?}, {:?}) absent from pcc-route-coverage.json",
                    route.as_str(),
                    bm_entry.claim.diagnostic_ledger_verify,
                    bm_entry.claim.diagnostic_ledger_error_code
                )));
            }
            baseline_only_set.insert(kernel.clone());
        }
    }

    // 6. Build deterministic unified summary across all 6 routes.
    let mut all_kernels: BTreeSet<String> = BTreeSet::new();
    for o in &baseline.outcomes {
        all_kernels.insert(o.kernel.clone());
    }
    for k in coverage.kernels.keys() {
        all_kernels.insert(k.clone());
    }

    let mut routes_summary: BTreeMap<String, UnifiedRouteSummary> = BTreeMap::new();
    for route in LoweringRoute::ALL {
        let route_key = route.as_str().to_string();
        let bm_counts = baseline.summary.routes.get(&route_key);
        let rc_counts = coverage.summary.routes.get(&route_key);

        let total = bm_counts.map_or(0, |c| c.total);
        let compiled = bm_counts.map_or(0, |c| c.compiled + c.verified + c.verify_failed);
        let compile_failed = bm_counts.map_or(0, |c| c.compile_failed);
        let (verified, rejected, skipped, not_compiled) = match rc_counts {
            Some(rc) => (rc.verified, rc.rejected, rc.skipped, rc.not_compiled),
            None => (
                bm_counts.map_or(0, |c| c.verified),
                bm_counts.map_or(0, |c| c.verify_failed),
                bm_counts.map_or(0, |c| c.skipped),
                compile_failed,
            ),
        };

        routes_summary.insert(
            route_key,
            UnifiedRouteSummary {
                total,
                compiled,
                compile_failed,
                verified,
                rejected,
                skipped,
                not_compiled,
            },
        );
    }

    Ok(UnifiedCoverageLedger {
        schema: UNIFIED_LEDGER_SCHEMA,
        baseline_manifest_blake3,
        route_coverage_blake3,
        summary: UnifiedLedgerSummary {
            schema: UNIFIED_LEDGER_SCHEMA,
            total_kernels: all_kernels.len(),
            route_coverage_kernels: coverage.kernels.len(),
            baseline_manifest_entries: baseline.outcomes.len(),
            baseline_only_kernels: baseline_only_set.into_iter().collect(),
            proven_by_some_route: coverage.summary.proven_by_some_route,
            routes: routes_summary,
            must_reject_rules_enforced: all_rules.len(),
            zero_drift: true,
        },
    })
}

/// Load `verification/baseline-manifest.json` and `verification/pcc-route-coverage.json` from
/// `repo_root` and verify cross-ledger consistency + `default_must_reject_rules()` in one pass.
pub fn verify_unified_ledger_consistency(
    repo_root: &Path,
) -> Result<UnifiedCoverageLedger, UnifiedLedgerError> {
    let baseline_path = repo_root
        .join("verification")
        .join("baseline-manifest.json");
    let coverage_path = repo_root
        .join("verification")
        .join("pcc-route-coverage.json");

    let baseline_bytes = fs::read(&baseline_path).map_err(|e| {
        UnifiedLedgerError::io(format!(
            "failed reading {}: {e}",
            baseline_path.display()
        ))
    })?;
    let coverage_bytes = fs::read(&coverage_path).map_err(|e| {
        UnifiedLedgerError::io(format!(
            "failed reading {}: {e}",
            coverage_path.display()
        ))
    })?;

    let baseline_blake3 = blake3::hash(&baseline_bytes).to_hex().to_string();
    let coverage_blake3 = blake3::hash(&coverage_bytes).to_hex().to_string();

    let baseline_doc: BaselineManifestDoc =
        serde_json::from_slice(&baseline_bytes).map_err(|e| {
            UnifiedLedgerError::io(format!(
                "failed parsing {}: {e}",
                baseline_path.display()
            ))
        })?;
    let coverage_doc: RouteCoverageDoc = serde_json::from_slice(&coverage_bytes).map_err(|e| {
        UnifiedLedgerError::io(format!(
            "failed parsing {}: {e}",
            coverage_path.display()
        ))
    })?;

    let rules = default_must_reject_rules();
    verify_unified_ledger_docs(
        &baseline_doc,
        &coverage_doc,
        &rules,
        baseline_blake3,
        coverage_blake3,
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;

    fn repo_root() -> PathBuf {
        let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
        manifest_dir
            .parent()
            .and_then(Path::parent)
            .expect("crates/noble-ci-gates -> repo root")
            .to_path_buf()
    }

    fn load_live_docs() -> (BaselineManifestDoc, RouteCoverageDoc) {
        let root = repo_root();
        let bm_raw = fs::read(root.join("verification/baseline-manifest.json"))
            .expect("read live baseline-manifest.json");
        let rc_raw = fs::read(root.join("verification/pcc-route-coverage.json"))
            .expect("read live pcc-route-coverage.json");
        let bm: BaselineManifestDoc =
            serde_json::from_slice(&bm_raw).expect("parse live baseline-manifest.json");
        let rc: RouteCoverageDoc =
            serde_json::from_slice(&rc_raw).expect("parse live pcc-route-coverage.json");
        (bm, rc)
    }

    #[test]
    fn live_repo_unified_ledger_has_zero_drift_and_enforces_must_reject() {
        let ledger = verify_unified_ledger_consistency(&repo_root())
            .expect("live repo unified ledger must pass with zero drift");
        assert_eq!(ledger.schema, UNIFIED_LEDGER_SCHEMA);
        assert!(ledger.summary.zero_drift);
        assert_eq!(ledger.summary.must_reject_rules_enforced, 6);
        assert_eq!(ledger.summary.route_coverage_kernels, 76);
        assert!(ledger.summary.total_kernels >= 78);
        assert_eq!(ledger.summary.proven_by_some_route, 45);

        let linked = ledger
            .summary
            .routes
            .get("regalloc_linked")
            .expect("regalloc_linked route present");
        assert_eq!(linked.verified, 45);
        assert_eq!(linked.rejected, 20);
        assert_eq!(linked.skipped, 4);
        assert_eq!(linked.not_compiled, 7);
    }

    #[test]
    fn tamper_kernel_verify_status_fails_closed_with_drift() {
        let (bm, mut rc) = load_live_docs();
        let entry = rc
            .kernels
            .get_mut("kernels/crypto/blake3_compress.nssa")
            .and_then(|m| m.get_mut("regalloc_linked"))
            .expect("blake3_compress regalloc_linked");
        entry.verify = Some("rejected".to_string());
        entry.error_code = Some("E_TAMPERED".to_string());
        // Update summary counts so only cross-ledger disagreement triggers.
        let linked_sum = rc.summary.routes.get_mut("regalloc_linked").expect("summary");
        linked_sum.verified -= 1;
        linked_sum.rejected += 1;
        rc.summary.proven_by_some_route -= 1;

        let err = verify_unified_ledger_docs(
            &bm,
            &rc,
            &default_must_reject_rules(),
            "aa".repeat(32),
            "bb".repeat(32),
        )
        .expect_err("tampered verification status must fail closed");
        assert_eq!(err.code, E_UNIFIED_LEDGER_DRIFT);
    }

    #[test]
    fn tamper_must_reject_unsafe_oob_in_route_coverage_fails_closed_with_breach() {
        let (bm, mut rc) = load_live_docs();
        let entry = rc
            .kernels
            .get_mut("kernels/nssa1/unsafe_oob_caller.nssa")
            .and_then(|m| m.get_mut("regalloc_linked"))
            .expect("unsafe_oob_caller regalloc_linked");
        entry.verify = Some("verified".to_string());
        entry.error_code = None;
        let linked_sum = rc.summary.routes.get_mut("regalloc_linked").expect("summary");
        linked_sum.verified += 1;
        linked_sum.rejected -= 1;
        rc.summary.proven_by_some_route += 1;

        let err = verify_unified_ledger_docs(
            &bm,
            &rc,
            &default_must_reject_rules(),
            "aa".repeat(32),
            "bb".repeat(32),
        )
        .expect_err("marking unsafe_oob_caller verified in route coverage must fail closed");
        assert_eq!(err.code, E_UNIFIED_LEDGER_MUST_REJECT_BREACH);
    }

    #[test]
    fn tamper_must_reject_unsafe_oob_in_baseline_manifest_fails_closed_with_breach() {
        let (mut bm, rc) = load_live_docs();
        let outcome = bm
            .outcomes
            .iter_mut()
            .find(|o| {
                o.kernel == "kernels/nssa1/unsafe_oob_caller.nssa"
                    && o.lowering_route == LoweringRoute::RegallocLinked
            })
            .expect("unsafe_oob_caller in baseline");
        outcome.status = OutcomeStatus::Verified;
        outcome.error_code = None;
        let linked_sum = bm.summary.routes.get_mut("regalloc_linked").expect("summary");
        linked_sum.verified += 1;
        linked_sum.verify_failed -= 1;

        let err = verify_unified_ledger_docs(
            &bm,
            &rc,
            &default_must_reject_rules(),
            "aa".repeat(32),
            "bb".repeat(32),
        )
        .expect_err("marking unsafe_oob_caller verified in baseline manifest must fail closed");
        assert_eq!(err.code, E_UNIFIED_LEDGER_MUST_REJECT_BREACH);
    }

    #[test]
    fn tamper_must_reject_error_code_fails_closed_with_drift() {
        let (bm, mut rc) = load_live_docs();
        let entry = rc
            .kernels
            .get_mut("kernels/nssa1/unsafe_oob_caller.nssa")
            .and_then(|m| m.get_mut("regalloc_linked"))
            .expect("unsafe_oob_caller regalloc_linked");
        entry.error_code = Some("E_WRONG_CODE".to_string());

        let err = verify_unified_ledger_docs(
            &bm,
            &rc,
            &default_must_reject_rules(),
            "aa".repeat(32),
            "bb".repeat(32),
        )
        .expect_err("wrong must-reject error code must fail closed");
        assert_eq!(err.code, E_UNIFIED_LEDGER_DRIFT);
    }

    #[test]
    fn tamper_route_coverage_summary_count_fails_closed_with_drift() {
        let (bm, mut rc) = load_live_docs();
        rc.summary.proven_by_some_route += 1;

        let err = verify_unified_ledger_docs(
            &bm,
            &rc,
            &default_must_reject_rules(),
            "aa".repeat(32),
            "bb".repeat(32),
        )
        .expect_err("tampered summary count must fail closed");
        assert_eq!(err.code, E_UNIFIED_LEDGER_DRIFT);
    }

    #[test]
    fn tamper_phantom_diagnostic_hint_on_baseline_only_kernel_fails_closed() {
        let (mut bm, rc) = load_live_docs();
        let outcome = bm
            .outcomes
            .iter_mut()
            .find(|o| {
                o.kernel == "kernels/parse/asn1_der_parse.nssa"
                    && o.lowering_route == LoweringRoute::RegallocLinked
            })
            .expect("asn1_der_parse in baseline");
        outcome.claim.diagnostic_ledger_verify = Some("verified".to_string());

        let err = verify_unified_ledger_docs(
            &bm,
            &rc,
            &default_must_reject_rules(),
            "aa".repeat(32),
            "bb".repeat(32),
        )
        .expect_err("phantom diagnostic hint on baseline-only kernel must fail closed");
        assert_eq!(err.code, E_UNIFIED_LEDGER_DRIFT);
    }
}
