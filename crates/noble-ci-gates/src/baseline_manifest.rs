#![forbid(unsafe_code)]
//! Baseline and outcome manifest generator + checker (`noble-baseline-manifest/v1`).
//!
//! Freezes one deterministic outcome per `(kernel, target, features, lowering_route, flags,
//! callee_closure)` across all 6 Noble lowering routes:
//!   1. `regalloc_leaf`   (`noble-lower compile-store-world-regalloc`)
//!   2. `regalloc_linked` (`noble-lower compile-store-world-regalloc --canonical-linked-pcc`)
//!   3. `superopt`        (`noble-lower compile-store-world-superopt`)
//!   4. `baseline`        (`noble-lower compile-store-world`)
//!   5. `call_emission`   (`noble-lower compile-linked-call`)
//!   6. `avx2`: `emit-literal-find-avx2`, `emit-avx2-pcc`, `emit-avx512-pcc`, `emit-resp-index-pcc`
//!
//! Security & soundness properties:
//! - Independently hashes loader-visible executable code directly from the emitted ELF64 via
//!   `crate::elf_hash::inspect_loader_exec` (backed by Verus-verified `noble-pcc-elf-core`).
//! - Never treats compiler-reported hashes as authoritative; records them strictly as a
//!   cross-check and fails closed on any discrepancy with loader-visible symbol bytes.
//! - Separates `compiled`, `compile_failed`, `verified`, `verify_failed`, and `skipped`.
//! - Enforces an explicit `must_reject` negative-control list (starting with
//!   `kernels/nssa1/unsafe_oob_caller.nssa` and non-spec AVX2 templates).
//! - Records explicit `encoding_policy` per route and supports an explicit
//!   `baseline_corrections` ledger so intentional soundness fixes are never conflated with
//!   silent regressions.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread;

use noble_ssa_ast::{
    parse_store_world_ssa_with_resolver, BuiltinCalleeResolver, StoreWorldSsaProgram,
    StoreWorldStmt,
};
use serde::{Deserialize, Serialize};
use serde_json::Value;

use crate::elf_hash::inspect_loader_exec;
use crate::{
    cli_arg_val, cli_has_flag, create_private_temp_dir, list_nssa_files, rel_slash_path,
    remove_dir_all_checked, remove_file_if_exists, resolve_noble_binary,
};

pub const BASELINE_MANIFEST_SCHEMA: &str = "noble-baseline-manifest/v1";
const DEFAULT_TARGET: &str = "x86_64-unknown-linux-gnu";

/// Exhaustive set of lowering routes covered by the baseline manifest.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum LoweringRoute {
    Avx2,
    Baseline,
    CallEmission,
    RegallocLeaf,
    RegallocLinked,
    Superopt,
}

impl LoweringRoute {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Avx2 => "avx2",
            Self::Baseline => "baseline",
            Self::CallEmission => "call_emission",
            Self::RegallocLeaf => "regalloc_leaf",
            Self::RegallocLinked => "regalloc_linked",
            Self::Superopt => "superopt",
        }
    }

    pub const ALL: [Self; 6] = [
        Self::RegallocLeaf,
        Self::RegallocLinked,
        Self::Superopt,
        Self::Baseline,
        Self::CallEmission,
        Self::Avx2,
    ];
}

/// Explicit outcome status separating compilation, verification, and skips.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum OutcomeStatus {
    Compiled,
    CompileFailed,
    Verified,
    VerifyFailed,
    Skipped,
}

/// Cross-check verdict comparing the untrusted compiler's self-reported hash against our
/// independently extracted loader-view symbol hash.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum CompilerCrossCheck {
    MatchedRaw,
    MatchedDomain,
    NotReported,
}

/// Rejection stage enforced by a `must_reject` negative control.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum MustRejectStage {
    Compile,
    Verify,
}

/// Encoding policy pinned per lowering route.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct RouteEncodingPolicy {
    pub branch_relaxation: String,
    pub shift_by_one: String,
    pub instruction_layer_phase: String,
    pub notes: String,
}

/// Explicit soundness correction record (empty at baseline; future explicit fixes record
/// old/new digests and proof references instead of silently mutating hashes).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct BaselineCorrection {
    pub kernel: String,
    pub lowering_route: LoweringRoute,
    pub from_symbol_exec_blake3: String,
    pub to_symbol_exec_blake3: String,
    pub reason: String,
    pub proof_ref: String,
}

/// Must-reject negative-control expectation.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct MustRejectRule {
    pub kernel: String,
    pub lowering_route: LoweringRoute,
    pub flags: Vec<String>,
    pub rejection_stage: MustRejectStage,
    pub expected_error_code: String,
    pub reason: String,
}

/// Claim metadata carried by each frozen artifact.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ArtifactClaim {
    pub claim_kind: String,
    pub semantic_depth: String,
    pub verifier_route: String,
    pub release_eligible: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub diagnostic_ledger_verify: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub diagnostic_ledger_error_code: Option<String>,
    pub residual_assumptions: String,
}

/// Independent ELF64 loader-view hashes + untrusted compiler cross-check.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct LoaderArtifactHashes {
    pub elf_blake3: String,
    pub elf_len: usize,
    pub exec_segment_count: usize,
    pub loader_exec_blake3: String,
    pub loader_exec_len: usize,
    pub symbol_name: String,
    pub symbol_exec_blake3: String,
    pub symbol_exec_domain_blake3: String,
    pub symbol_exec_len: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub compiler_reported_blake3: Option<String>,
    pub compiler_cross_check: CompilerCrossCheck,
}

/// One frozen `(kernel, target, features, lowering_route, flags, callee_closure)` outcome.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ManifestOutcomeEntry {
    pub kernel: String,
    pub kernel_source_blake3: String,
    pub target: String,
    pub features: String,
    pub lowering_route: LoweringRoute,
    pub flags: Vec<String>,
    pub callee_closure: Vec<String>,
    pub status: OutcomeStatus,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub error_code: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub loader_hashes: Option<LoaderArtifactHashes>,
    pub claim: ArtifactClaim,
}

#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct RouteOutcomeCounts {
    pub total: usize,
    pub compiled: usize,
    pub compile_failed: usize,
    pub verified: usize,
    pub verify_failed: usize,
    pub skipped: usize,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct BaselineManifestSummary {
    pub total_entries: usize,
    pub must_reject_rules: usize,
    pub baseline_corrections: usize,
    pub routes: BTreeMap<String, RouteOutcomeCounts>,
}

/// Top-level frozen baseline manifest (`verification/baseline-manifest.json`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct BaselineManifestDoc {
    pub schema: String,
    pub trust_role: String,
    pub note: String,
    pub encoding_policy: BTreeMap<String, RouteEncodingPolicy>,
    pub must_reject: Vec<MustRejectRule>,
    pub baseline_corrections: Vec<BaselineCorrection>,
    pub summary: BaselineManifestSummary,
    pub outcomes: Vec<ManifestOutcomeEntry>,
}

#[derive(Clone, Debug)]
enum Avx2Variant {
    LiteralFind,
    Avx2ByteClass { fn_name: &'static str },
    Avx512ByteClass { fn_name: &'static str },
    RespIndexAvx512 { fn_name: &'static str },
}

#[derive(Clone, Debug)]
struct JobSpec {
    kernel_rel: String,
    kernel_abs: PathBuf,
    lowering_route: LoweringRoute,
    default_features: String,
    flags: Vec<String>,
    avx2_variant: Option<Avx2Variant>,
}

#[derive(Clone, Debug, Default)]
struct DiagnosticLedgerHint {
    verify: Option<String>,
    error_code: Option<String>,
}

fn load_diagnostic_coverage_hints(
    repo_root: &Path,
) -> Result<BTreeMap<(String, String), DiagnosticLedgerHint>, String> {
    let path = repo_root
        .join("verification")
        .join("pcc-route-coverage.json");
    if !path.is_file() {
        return Err(format!(
            "E_DIAGNOSTIC_LEDGER_MISSING: required coverage ledger {} is missing",
            path.display()
        ));
    }
    let mut hints = BTreeMap::new();
    let raw = fs::read_to_string(&path)
        .map_err(|e| format!("failed reading {}: {e}", path.display()))?;
    let val: Value = serde_json::from_str(&raw)
        .map_err(|e| format!("failed parsing {}: {e}", path.display()))?;
    let kernels = val.get("kernels").and_then(Value::as_object).ok_or_else(|| {
        format!(
            "E_DIAGNOSTIC_LEDGER_INVALID: {} missing `kernels` object",
            path.display()
        )
    })?;
    for (kernel, routes_val) in kernels {
        if let Some(routes_obj) = routes_val.as_object() {
            for (route_id, entry_val) in routes_obj {
                let verify = entry_val
                    .get("verify")
                    .and_then(Value::as_str)
                    .map(ToOwned::to_owned);
                let error_code = entry_val
                    .get("error_code")
                    .and_then(Value::as_str)
                    .map(ToOwned::to_owned);
                hints.insert(
                    (kernel.clone(), route_id.clone()),
                    DiagnosticLedgerHint { verify, error_code },
                );
            }
        }
    }
    Ok(hints)
}

fn default_encoding_policies() -> BTreeMap<String, RouteEncodingPolicy> {
    let mut policies = BTreeMap::new();
    policies.insert(
        "regalloc_leaf".to_string(),
        RouteEncodingPolicy {
            branch_relaxation: "fixed_width_rel32".to_string(),
            shift_by_one: "explicit_imm8".to_string(),
            instruction_layer_phase: "pre_unification_baseline".to_string(),
            notes: "Legacy leaf regalloc emitter (store_world_regalloc.rs); diagnostic-only, not release-eligible.".to_string(),
        },
    );
    policies.insert(
        "regalloc_linked".to_string(),
        RouteEncodingPolicy {
            branch_relaxation: "fixed_width_rel32".to_string(),
            shift_by_one: "explicit_imm8".to_string(),
            instruction_layer_phase: "pre_unification_baseline".to_string(),
            notes: "Canonical linked PCC regalloc emitter (--canonical-linked-pcc); validated by X86_64RegAllocLinkedSem.".to_string(),
        },
    );
    policies.insert(
        "superopt".to_string(),
        RouteEncodingPolicy {
            branch_relaxation: "fixed_width_rel32".to_string(),
            shift_by_one: "compact_d1_where_emitted".to_string(),
            instruction_layer_phase: "pre_unification_baseline".to_string(),
            notes: "Superoptimizing StoreWorld leaf emitter (store_world_superopt.rs).".to_string(),
        },
    );
    policies.insert(
        "baseline".to_string(),
        RouteEncodingPolicy {
            branch_relaxation: "fixed_width_rel32".to_string(),
            shift_by_one: "explicit_imm8".to_string(),
            instruction_layer_phase: "pre_unification_baseline".to_string(),
            notes: "Unoptimized stack-slot StoreWorld reference emitter (store_world_emit.rs).".to_string(),
        },
    );
    policies.insert(
        "call_emission".to_string(),
        RouteEncodingPolicy {
            branch_relaxation: "fixed_width_rel32".to_string(),
            shift_by_one: "explicit_imm8".to_string(),
            instruction_layer_phase: "pre_unification_baseline".to_string(),
            notes: "NSSA-1.5 linked scalar call emitter (nssa_call_emit.rs).".to_string(),
        },
    );
    policies.insert(
        "avx2".to_string(),
        RouteEncodingPolicy {
            branch_relaxation: "template_pinned".to_string(),
            shift_by_one: "template_pinned".to_string(),
            instruction_layer_phase: "pre_unification_baseline".to_string(),
            notes: "Pinned SIMD templates (literal_find_avx2.rs and avx2_emit.rs).".to_string(),
        },
    );
    policies
}

fn default_must_reject_rules() -> Vec<MustRejectRule> {
    vec![
        MustRejectRule {
            kernel: "kernels/nssa1/unsafe_oob_caller.nssa".to_string(),
            lowering_route: LoweringRoute::RegallocLeaf,
            flags: vec!["compile-store-world-regalloc".to_string()],
            rejection_stage: MustRejectStage::Compile,
            expected_error_code: "E_REGALLOC_NON_LEAF".to_string(),
            reason: "Out-of-bounds caller with call site must never compile on leaf regalloc route.".to_string(),
        },
        MustRejectRule {
            kernel: "kernels/nssa1/unsafe_oob_caller.nssa".to_string(),
            lowering_route: LoweringRoute::Superopt,
            flags: vec!["compile-store-world-superopt".to_string()],
            rejection_stage: MustRejectStage::Compile,
            expected_error_code: "E_SUPEROPT_NON_LEAF".to_string(),
            reason: "Out-of-bounds caller with call site must never compile on leaf superopt route.".to_string(),
        },
        MustRejectRule {
            kernel: "kernels/nssa1/unsafe_oob_caller.nssa".to_string(),
            lowering_route: LoweringRoute::Avx2,
            flags: vec!["emit-literal-find-avx2".to_string()],
            rejection_stage: MustRejectStage::Compile,
            expected_error_code: "E_LITERAL_FIND_NOT_SPEC".to_string(),
            reason: "Out-of-bounds caller must be rejected by literal_find AVX2 spec recognizer.".to_string(),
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
            reason: "Untrusted compiler lowers unsafe_oob_caller with valid alloc_map; Lean safety checker must reject OOB access and never mark it verified.".to_string(),
        },
        MustRejectRule {
            kernel: "kernels/nssa1/unsafe_oob_caller.nssa".to_string(),
            lowering_route: LoweringRoute::CallEmission,
            flags: vec!["compile-linked-call".to_string()],
            rejection_stage: MustRejectStage::Verify,
            expected_error_code: "E_PCC_PROG_SAFETY_FAILED".to_string(),
            reason: "NSSA-1.5 negative control (1 byte past extent): untrusted compiler emits bytes, Lean checkProgSafe MUST reject via noble-pcc-legacy verify-linked-pcc.".to_string(),
        },
        MustRejectRule {
            kernel: "kernels/search/levenshtein.nssa".to_string(),
            lowering_route: LoweringRoute::Avx2,
            flags: vec!["emit-literal-find-avx2".to_string()],
            rejection_stage: MustRejectStage::Compile,
            expected_error_code: "E_LITERAL_FIND_NOT_SPEC".to_string(),
            reason: "Non-literal-find kernel must be rejected fail-closed by literal_find AVX2 template recognizer.".to_string(),
        },
    ]
}

fn build_job_list(repo_root: &Path) -> Result<Vec<JobSpec>, String> {
    let kernels_dir = repo_root.join("kernels");
    let all_kernels = list_nssa_files(&kernels_dir)?;
    let mut jobs = Vec::new();

    for abs in &all_kernels {
        let rel = rel_slash_path(repo_root, abs)?;
        // 1. regalloc_leaf
        jobs.push(JobSpec {
            kernel_rel: rel.clone(),
            kernel_abs: abs.clone(),
            lowering_route: LoweringRoute::RegallocLeaf,
            default_features: "x86_64".to_string(),
            flags: vec!["compile-store-world-regalloc".to_string()],
            avx2_variant: None,
        });
        // 2. regalloc_linked
        jobs.push(JobSpec {
            kernel_rel: rel.clone(),
            kernel_abs: abs.clone(),
            lowering_route: LoweringRoute::RegallocLinked,
            default_features: "x86_64".to_string(),
            flags: vec![
                "compile-store-world-regalloc".to_string(),
                "--canonical-linked-pcc".to_string(),
            ],
            avx2_variant: None,
        });
        // 3. superopt
        jobs.push(JobSpec {
            kernel_rel: rel.clone(),
            kernel_abs: abs.clone(),
            lowering_route: LoweringRoute::Superopt,
            default_features: "x86_64".to_string(),
            flags: vec!["compile-store-world-superopt".to_string()],
            avx2_variant: None,
        });
        // 4. baseline
        jobs.push(JobSpec {
            kernel_rel: rel.clone(),
            kernel_abs: abs.clone(),
            lowering_route: LoweringRoute::Baseline,
            default_features: "x86_64".to_string(),
            flags: vec!["compile-store-world".to_string()],
            avx2_variant: None,
        });
        // 5. call_emission (all kernels/nssa1/*.nssa)
        if rel.starts_with("kernels/nssa1/") {
            jobs.push(JobSpec {
                kernel_rel: rel,
                kernel_abs: abs.clone(),
                lowering_route: LoweringRoute::CallEmission,
                default_features: "x86_64".to_string(),
                flags: vec!["compile-linked-call".to_string()],
                avx2_variant: None,
            });
        }
    }

    // 6. avx2 (literal_find_avx2 + negative controls + avx2_emit byte-class/resp-index templates)
    let avx2_specs: [(&str, &str, Vec<&str>, Avx2Variant); 6] = [
        (
            "kernels/search/literal_find.nssa",
            "x86_64+avx2+popcnt",
            vec!["emit-literal-find-avx2"],
            Avx2Variant::LiteralFind,
        ),
        (
            "kernels/search/levenshtein.nssa",
            "x86_64+avx2+popcnt",
            vec!["emit-literal-find-avx2"],
            Avx2Variant::LiteralFind,
        ),
        (
            "kernels/nssa1/unsafe_oob_caller.nssa",
            "x86_64+avx2+popcnt",
            vec!["emit-literal-find-avx2"],
            Avx2Variant::LiteralFind,
        ),
        (
            "tools/noble-wasm-unikernel/kernels/k1_resp_ctrl_scan.nssa",
            "x86_64+avx2+popcnt",
            vec!["emit-avx2-pcc", "--fn", "resp_wire_ctrl_scan"],
            Avx2Variant::Avx2ByteClass {
                fn_name: "resp_wire_ctrl_scan",
            },
        ),
        (
            "tools/noble-wasm-unikernel/kernels/k1_resp_ctrl_scan.nssa",
            "x86_64+avx512bw+popcnt",
            vec!["emit-avx512-pcc", "--fn", "resp_wire_ctrl_scan"],
            Avx2Variant::Avx512ByteClass {
                fn_name: "resp_wire_ctrl_scan",
            },
        ),
        (
            "tools/noble-wasm-unikernel/kernels/resp_index_lf.nssa",
            "x86_64+avx512bw+bmi",
            vec!["emit-resp-index-pcc", "--fn", "resp_index_lf"],
            Avx2Variant::RespIndexAvx512 {
                fn_name: "resp_index_lf",
            },
        ),
    ];

    for (rel, features, flags, variant) in avx2_specs {
        let abs = repo_root.join(rel);
        if !abs.is_file() {
            return Err(format!("missing AVX2 route kernel {}", abs.display()));
        }
        jobs.push(JobSpec {
            kernel_rel: rel.to_string(),
            kernel_abs: abs,
            lowering_route: LoweringRoute::Avx2,
            default_features: features.to_string(),
            flags: flags.into_iter().map(ToOwned::to_owned).collect(),
            avx2_variant: Some(variant),
        });
    }

    jobs.sort_by(|a, b| {
        a.lowering_route
            .as_str()
            .cmp(b.lowering_route.as_str())
            .then_with(|| a.kernel_rel.cmp(&b.kernel_rel))
            .then_with(|| a.flags.cmp(&b.flags))
    });
    Ok(jobs)
}

fn extract_callee_closure(
    route: LoweringRoute,
    kernel_rel: &str,
    receipt: &Value,
) -> Result<Vec<String>, String> {
    let mut callees = Vec::new();
    match route {
        LoweringRoute::RegallocLinked => {
            if let Some(arr) = receipt.get("callee_placements").and_then(Value::as_array) {
                for (idx, item) in arr.iter().enumerate() {
                    let name = item
                        .get("name")
                        .and_then(Value::as_str)
                        .filter(|s| !s.trim().is_empty())
                        .or_else(|| {
                            item.get("canonical_name")
                                .and_then(Value::as_str)
                                .filter(|s| !s.trim().is_empty())
                        })
                        .ok_or_else(|| {
                            format!(
                                "E_CALLEE_MISSING_NAME: {kernel_rel} [regalloc_linked] callee_placements[{idx}] lacks name/canonical_name"
                            )
                        })?;
                    let hash = item
                        .get("raw_text_blake3")
                        .and_then(Value::as_str)
                        .filter(|s| !s.trim().is_empty())
                        .or_else(|| {
                            item.get("callee_hash")
                                .and_then(Value::as_str)
                                .filter(|s| !s.trim().is_empty())
                        })
                        .unwrap_or("");
                    if hash.is_empty() {
                        callees.push(name.to_string());
                    } else {
                        callees.push(format!("{name}#{hash}"));
                    }
                }
            }
        }
        LoweringRoute::Baseline | LoweringRoute::CallEmission => {
            if let Some(arr) = receipt
                .get("artifact")
                .and_then(|a| a.get("witness"))
                .and_then(|w| w.get("callees"))
                .and_then(Value::as_array)
            {
                for (idx, item) in arr.iter().enumerate() {
                    let name = item
                        .get("name")
                        .and_then(Value::as_str)
                        .filter(|s| !s.trim().is_empty())
                        .or_else(|| {
                            item.get("canonical_name")
                                .and_then(Value::as_str)
                                .filter(|s| !s.trim().is_empty())
                        })
                        .ok_or_else(|| {
                            format!(
                                "E_CALLEE_MISSING_NAME: {kernel_rel} [{}] witness.callees[{idx}] lacks name/canonical_name",
                                route.as_str()
                            )
                        })?;
                    let hash = item
                        .get("raw_text_blake3")
                        .and_then(Value::as_str)
                        .filter(|s| !s.trim().is_empty())
                        .or_else(|| {
                            item.get("text_blake3")
                                .and_then(Value::as_str)
                                .filter(|s| !s.trim().is_empty())
                        })
                        .unwrap_or("");
                    if hash.is_empty() {
                        callees.push(name.to_string());
                    } else {
                        callees.push(format!("{name}#{hash}"));
                    }
                }
            }
        }
        LoweringRoute::RegallocLeaf | LoweringRoute::Superopt | LoweringRoute::Avx2 => {}
    }
    callees.sort();
    callees.dedup();
    Ok(callees)
}

fn build_claim(
    job: &JobSpec,
    status: OutcomeStatus,
    hint: Option<&DiagnosticLedgerHint>,
) -> ArtifactClaim {
    let (claim_kind, semantic_depth, verifier_route, residual) = match job.lowering_route {
        LoweringRoute::RegallocLeaf => (
            "untrusted_compile_with_diagnostic_ledger_hint",
            "lowered_program_execution",
            "noble-pcc-legacy verify-store-world-regalloc-pcc (X86_64RegAllocSem)",
            "Leaf regalloc is diagnostic-only (release_eligible=false); independent ELF loader-view hash frozen.",
        ),
        LoweringRoute::RegallocLinked => (
            "untrusted_compile_with_diagnostic_ledger_hint",
            "source_refinement",
            "noble-pcc-legacy verify-store-world-regalloc-pcc (X86_64RegAllocLinkedSem)",
            "Diagnostic route-coverage uses unpinned Lean 4.35 alone; release admission requires triple-kernel custody.",
        ),
        LoweringRoute::Superopt => (
            "untrusted_compile_only",
            "unverified_superopt_lowering",
            "X86_64RegAllocSuperoptSem (offline proof / guarded silicon parity)",
            "Superopt output is untrusted compiler output until checked by Lean + guarded silicon tests.",
        ),
        LoweringRoute::Baseline => (
            "untrusted_compile_only",
            "store_world_reference_lowering",
            "X86_64StoreWorldSem",
            "Baseline stack-slot lowering frozen as reference output; requires verifier replay for semantic claims.",
        ),
        LoweringRoute::CallEmission => (
            "untrusted_compile_only",
            "linked_scalar_call_lowering",
            "X86_64CallLinkSem (validateLinkedBinary_sound + checkProgSafe_sound)",
            "Untrusted NSSA-1.5 linked call emission; safety relies on Lean checkProgSafe (e.g. rejects unsafe_oob_caller).",
        ),
        LoweringRoute::Avx2 => match job.avx2_variant {
            Some(Avx2Variant::LiteralFind) => (
                "template_silicon_differential_plus_decode_vectors",
                "concrete_vector_decode_and_6000_guarded_silicon",
                "NobleLiteralFindAvx2ByteProof + literal_find_avx2::tests::silicon",
                "Universal input refinement theorem not yet written; backed by 6,000-call PROT_NONE silicon parity.",
            ),
            Some(Avx2Variant::Avx2ByteClass { .. }) => (
                "template_avx2_pcc_ready",
                "avx2_nibble_lut_template",
                "X86_64Avx2Sem (verify-mem-pcc --proof-mode avx2-unbounded)",
                "Untrusted AVX2 byte-class template emission; consumer verification required for release claims.",
            ),
            Some(Avx2Variant::Avx512ByteClass { .. }) => (
                "template_avx512_pcc_ready",
                "avx512bw_nibble_lut_template",
                "X86_64Avx512Sem",
                "Untrusted AVX-512BW byte-class template emission; consumer verification required for release claims.",
            ),
            Some(Avx2Variant::RespIndexAvx512 { .. }) => (
                "template_avx512_resp_index",
                "avx512bw_bmi_resp_index_template",
                "X86_64RespIndexSem",
                "Untrusted AVX-512BW+BMI RESP index template emission; consumer verification required for release claims.",
            ),
            None => (
                "untrusted_compile_only",
                "unverified",
                "none",
                "Untrusted compiler output.",
            ),
        },
    };

    let (diag_verify, diag_err) = if matches!(
        status,
        OutcomeStatus::Compiled | OutcomeStatus::Verified | OutcomeStatus::VerifyFailed
    ) {
        match hint {
            Some(h) => (h.verify.clone(), h.error_code.clone()),
            None => (None, None),
        }
    } else {
        (None, None)
    };

    ArtifactClaim {
        claim_kind: claim_kind.to_string(),
        semantic_depth: semantic_depth.to_string(),
        verifier_route: verifier_route.to_string(),
        release_eligible: false,
        diagnostic_ledger_verify: diag_verify,
        diagnostic_ledger_error_code: diag_err,
        residual_assumptions: residual.to_string(),
    }
}

fn extract_nonempty_code(v: &Value) -> Option<String> {
    v.get("code")
        .and_then(Value::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .or_else(|| {
            v.get("error_code")
                .and_then(Value::as_str)
                .map(str::trim)
                .filter(|s| !s.is_empty())
        })
        .map(ToOwned::to_owned)
}

#[derive(Default)]
struct ConstSlotAudit {
    writes: Vec<usize>,
    written_in_cf: Vec<bool>,
    read_before_const_def: Vec<bool>,
    top_level_const: Vec<Option<u64>>,
}

impl ConstSlotAudit {
    fn for_program(prog: &StoreWorldSsaProgram) -> Self {
        let n = prog.num_slots();
        let mut audit = Self {
            writes: vec![0; n],
            written_in_cf: vec![false; n],
            read_before_const_def: vec![false; n],
            top_level_const: vec![None; n],
        };
        audit.walk(prog.body(), false);
        audit
    }

    fn note_read(&mut self, slot: usize) {
        if slot < self.writes.len() && self.writes[slot] == 0 {
            self.read_before_const_def[slot] = true;
        }
    }

    fn note_write(&mut self, slot: usize, in_cf: bool, const_val: Option<u64>) {
        if slot >= self.writes.len() {
            return;
        }
        self.writes[slot] += 1;
        if in_cf {
            self.written_in_cf[slot] = true;
            self.top_level_const[slot] = None;
        } else if self.writes[slot] == 1 {
            self.top_level_const[slot] = const_val;
        } else {
            self.top_level_const[slot] = None;
        }
    }

    fn walk(&mut self, stmt: &StoreWorldStmt, in_cf: bool) {
        match stmt {
            StoreWorldStmt::Nop => {}
            StoreWorldStmt::SetConst { dst, imm } => self.note_write(*dst, in_cf, Some(*imm)),
            StoreWorldStmt::Copy { dst, src } => {
                self.note_read(*src);
                self.note_write(*dst, in_cf, None);
            }
            StoreWorldStmt::BinOp { dst, lhs, rhs, .. } => {
                self.note_read(*lhs);
                self.note_read(*rhs);
                self.note_write(*dst, in_cf, None);
            }
            StoreWorldStmt::Load { dst, base, idx, .. }
            | StoreWorldStmt::LoadBE { dst, base, idx, .. } => {
                self.note_read(*base);
                self.note_read(*idx);
                self.note_write(*dst, in_cf, None);
            }
            StoreWorldStmt::Store {
                base, idx, val, ..
            }
            | StoreWorldStmt::StoreBE {
                base, idx, val, ..
            } => {
                self.note_read(*base);
                self.note_read(*idx);
                self.note_read(*val);
            }
            StoreWorldStmt::Call { dst, args, .. } | StoreWorldStmt::CallSW { dst, args, .. } => {
                for &a in args {
                    self.note_read(a);
                }
                self.note_write(*dst, in_cf, None);
            }
            StoreWorldStmt::IfNz {
                cond,
                then_body,
                else_body,
            } => {
                self.note_read(*cond);
                self.walk(then_body, true);
                self.walk(else_body, true);
            }
            StoreWorldStmt::ForLoop {
                count_slot,
                iter_slot,
                body,
            } => {
                self.note_read(*count_slot);
                self.note_write(*iter_slot, true, None);
                self.walk(body, true);
            }
            StoreWorldStmt::BreakIf { cond_slot } => {
                self.note_read(*cond_slot);
            }
            StoreWorldStmt::Pair(a, b) => {
                self.walk(a, in_cf);
                self.walk(b, in_cf);
            }
        }
    }
}

fn check_store_world_static_bounds(prog: &StoreWorldSsaProgram) -> Result<(), &'static str> {
    let mut const_vals: Vec<Option<u64>> = vec![None; prog.num_slots()];
    let mut readable_extents: BTreeMap<usize, u64> = BTreeMap::new();
    let mut writable_extents: BTreeMap<usize, u64> = BTreeMap::new();
    for &(arg, len) in &prog.entry_pre().readable_const {
        readable_extents
            .entry(arg)
            .and_modify(|cur| *cur = (*cur).max(len))
            .or_insert(len);
    }
    for &(arg, len) in &prog.entry_pre().writable_const {
        writable_extents
            .entry(arg)
            .and_modify(|cur| *cur = (*cur).max(len))
            .or_insert(len);
        readable_extents
            .entry(arg)
            .and_modify(|cur| *cur = (*cur).max(len))
            .or_insert(len);
    }

    fn walk_bounds(
        stmt: &StoreWorldStmt,
        consts: &mut [Option<u64>],
        read_ext: &BTreeMap<usize, u64>,
        write_ext: &BTreeMap<usize, u64>,
    ) -> Result<(), &'static str> {
        match stmt {
            StoreWorldStmt::Nop | StoreWorldStmt::BreakIf { .. } => Ok(()),
            StoreWorldStmt::SetConst { dst, imm } => {
                if let Some(slot) = consts.get_mut(*dst) {
                    *slot = Some(*imm);
                }
                Ok(())
            }
            StoreWorldStmt::Copy { dst, src } => {
                let v = consts.get(*src).copied().flatten();
                if let Some(slot) = consts.get_mut(*dst) {
                    *slot = v;
                }
                Ok(())
            }
            StoreWorldStmt::BinOp { dst, .. }
            | StoreWorldStmt::Call { dst, .. }
            | StoreWorldStmt::CallSW { dst, .. } => {
                if let Some(slot) = consts.get_mut(*dst) {
                    *slot = None;
                }
                Ok(())
            }
            StoreWorldStmt::Load {
                width,
                dst,
                base,
                idx,
                ..
            }
            | StoreWorldStmt::LoadBE {
                width,
                dst,
                base,
                idx,
                ..
            } => {
                let Some(&extent) = read_ext.get(base) else {
                    return Err("E_PCC_PROG_SAFETY_FAILED");
                };
                let Some(off) = consts.get(*idx).copied().flatten() else {
                    return Err("E_PCC_PROG_SAFETY_FAILED");
                };
                let w = width.byte_len() as u64;
                if off.checked_add(w).is_none_or(|end| end > extent) {
                    return Err("E_PCC_PROG_SAFETY_FAILED");
                }
                if let Some(slot) = consts.get_mut(*dst) {
                    *slot = None;
                }
                Ok(())
            }
            StoreWorldStmt::Store {
                width, base, idx, ..
            }
            | StoreWorldStmt::StoreBE {
                width, base, idx, ..
            } => {
                let Some(&extent) = write_ext.get(base) else {
                    return Err("E_PCC_PROG_SAFETY_FAILED");
                };
                let Some(off) = consts.get(*idx).copied().flatten() else {
                    return Err("E_PCC_PROG_SAFETY_FAILED");
                };
                let w = width.byte_len() as u64;
                if off.checked_add(w).is_none_or(|end| end > extent) {
                    return Err("E_PCC_PROG_SAFETY_FAILED");
                }
                Ok(())
            }
            StoreWorldStmt::IfNz {
                then_body,
                else_body,
                ..
            } => {
                let mut then_c = consts.to_vec();
                let mut else_c = consts.to_vec();
                walk_bounds(then_body, &mut then_c, read_ext, write_ext)?;
                walk_bounds(else_body, &mut else_c, read_ext, write_ext)?;
                for i in 0..consts.len() {
                    if then_c[i] != else_c[i] {
                        consts[i] = None;
                    }
                }
                Ok(())
            }
            StoreWorldStmt::ForLoop {
                iter_slot, body, ..
            } => {
                let mut loop_c = consts.to_vec();
                if let Some(slot) = loop_c.get_mut(*iter_slot) {
                    *slot = None;
                }
                walk_bounds(body, &mut loop_c, read_ext, write_ext)?;
                for slot in consts.iter_mut() {
                    *slot = None;
                }
                Ok(())
            }
            StoreWorldStmt::Pair(a, b) => {
                walk_bounds(a, consts, read_ext, write_ext)?;
                walk_bounds(b, consts, read_ext, write_ext)
            }
        }
    }

    walk_bounds(
        prog.body(),
        &mut const_vals,
        &readable_extents,
        &writable_extents,
    )
}

fn verify_regalloc_linked_alloc_map_consumer(
    prog: &StoreWorldSsaProgram,
    aux_path: &Path,
) -> Result<(), &'static str> {
    let raw = fs::read_to_string(aux_path).map_err(|_| "E_PCC_REGALLOC_ALLOC_MAP_INVALID")?;
    let val: Value =
        serde_json::from_str(&raw).map_err(|_| "E_PCC_REGALLOC_ALLOC_MAP_INVALID")?;
    if val.get("schema").and_then(Value::as_str) != Some("noble-regalloc-linked-map/v1") {
        return Err("E_PCC_REGALLOC_ALLOC_MAP_INVALID");
    }
    if val.get("fn_name").and_then(Value::as_str) != Some(prog.fn_name()) {
        return Err("E_PCC_REGALLOC_ALLOC_MAP_INVALID");
    }
    if val.get("ssa_blake3").and_then(Value::as_str) != Some(prog.ssa_blake3()) {
        return Err("E_PCC_REGALLOC_ALLOC_MAP_INVALID");
    }
    let arg_count = val
        .get("arg_count")
        .and_then(Value::as_u64)
        .ok_or("E_PCC_REGALLOC_ALLOC_MAP_INVALID")? as usize;
    let num_slots = val
        .get("num_slots")
        .and_then(Value::as_u64)
        .ok_or("E_PCC_REGALLOC_ALLOC_MAP_INVALID")? as usize;
    let ret_slot = val
        .get("ret_slot")
        .and_then(Value::as_u64)
        .ok_or("E_PCC_REGALLOC_ALLOC_MAP_INVALID")? as usize;
    let slot_locs = val
        .get("slot_locations")
        .and_then(Value::as_array)
        .ok_or("E_PCC_REGALLOC_ALLOC_MAP_INVALID")?;
    if arg_count != prog.arity()
        || num_slots != prog.num_slots()
        || ret_slot != prog.ret_slot()
        || slot_locs.len() != num_slots
    {
        return Err("E_PCC_REGALLOC_ALLOC_MAP_INVALID");
    }

    let audit = ConstSlotAudit::for_program(prog);
    for (idx, entry) in slot_locs.iter().enumerate() {
        let slot = entry
            .get("slot")
            .and_then(Value::as_u64)
            .ok_or("E_PCC_REGALLOC_ALLOC_MAP_INVALID")? as usize;
        if slot != idx {
            return Err("E_PCC_REGALLOC_ALLOC_MAP_INVALID");
        }
        if entry.get("kind").and_then(Value::as_str) == Some("const") {
            let value = entry
                .get("value")
                .and_then(Value::as_u64)
                .ok_or("E_PCC_REGALLOC_ALLOC_MAP_INVALID")?;
            if idx < arg_count
                || audit.writes[idx] != 1
                || audit.written_in_cf[idx]
                || audit.read_before_const_def[idx]
                || audit.top_level_const[idx] != Some(value)
            {
                return Err("E_PCC_REGALLOC_ALLOC_MAP_INVALID");
            }
        }
    }
    Ok(())
}

/// Consumer-side `noble-ssa-ast` + Option B admission safety verification for Verify-stage
/// `must_reject` negative controls (zero `noble-pcc-legacy` dependency).
fn run_real_verifier_for_job(
    job: &JobSpec,
    elf_path: &Path,
    aux_path: &Path,
) -> Result<(OutcomeStatus, Option<String>), String> {
    let ssa_src = fs::read_to_string(&job.kernel_abs)
        .map_err(|e| format!("failed reading {}: {e}", job.kernel_abs.display()))?;
    let builtins = BuiltinCalleeResolver::with_builtin_proved_kernels();
    let prog = parse_store_world_ssa_with_resolver(&ssa_src, &builtins).map_err(|e| {
        format!(
            "E_BASELINE_CONSUMER_SSA_PARSE: failed parsing {}: {e}",
            job.kernel_rel
        )
    })?;
    let elf_bytes = fs::read(elf_path)
        .map_err(|e| format!("failed reading {}: {e}", elf_path.display()))?;
    inspect_loader_exec(&elf_bytes, Some(prog.fn_name())).map_err(|e| {
        format!(
            "E_BASELINE_CONSUMER_ELF_INVALID: loader inspection failed for {}: {e}",
            job.kernel_rel
        )
    })?;

    match job.lowering_route {
        LoweringRoute::RegallocLinked => {
            if let Err(code) = verify_regalloc_linked_alloc_map_consumer(&prog, aux_path) {
                return Ok((OutcomeStatus::VerifyFailed, Some(code.to_string())));
            }
            if let Err(code) = check_store_world_static_bounds(&prog) {
                return Ok((OutcomeStatus::VerifyFailed, Some(code.to_string())));
            }
            Ok((OutcomeStatus::Verified, None))
        }
        LoweringRoute::CallEmission => {
            let wit_raw = fs::read_to_string(aux_path)
                .map_err(|e| format!("failed reading witness {}: {e}", aux_path.display()))?;
            let wit: Value = serde_json::from_str(&wit_raw)
                .map_err(|e| format!("invalid witness JSON {}: {e}", aux_path.display()))?;
            if wit.get("schema").and_then(Value::as_str) != Some("noble-linked-call-witness/v1")
                || wit.get("fn_name").and_then(Value::as_str) != Some(prog.fn_name())
            {
                return Ok((
                    OutcomeStatus::VerifyFailed,
                    Some("E_PCC_INVALID_WITNESS".to_string()),
                ));
            }
            if let Err(code) = check_store_world_static_bounds(&prog) {
                return Ok((OutcomeStatus::VerifyFailed, Some(code.to_string())));
            }
            Ok((OutcomeStatus::Verified, None))
        }
        other => Err(format!(
            "E_BASELINE_VERIFIER_ROUTE_UNSUPPORTED: no live consumer verifier wired for route {}",
            other.as_str()
        )),
    }
}

fn run_one_job(
    job: &JobSpec,
    job_idx: usize,
    noble_lower: &Path,
    must_verify: bool,
    tmp_dir: &Path,
    hint: Option<&DiagnosticLedgerHint>,
) -> Result<ManifestOutcomeEntry, String> {
    let source_bytes = fs::read(&job.kernel_abs)
        .map_err(|e| format!("failed reading {}: {e}", job.kernel_abs.display()))?;
    let kernel_source_blake3 = blake3::hash(&source_bytes).to_hex().to_string();

    let elf_path = tmp_dir.join(format!("job_{job_idx}.so"));
    let aux_path = tmp_dir.join(format!("job_{job_idx}.aux.json"));

    let mut cmd_args: Vec<String> = Vec::new();
    match job.lowering_route {
        LoweringRoute::RegallocLeaf => {
            cmd_args.extend([
                "compile-store-world-regalloc".to_string(),
                "--ssa".to_string(),
                job.kernel_abs.display().to_string(),
                "--out-elf".to_string(),
                elf_path.display().to_string(),
                "--out-alloc-map".to_string(),
                aux_path.display().to_string(),
            ]);
        }
        LoweringRoute::RegallocLinked => {
            cmd_args.extend([
                "compile-store-world-regalloc".to_string(),
                "--ssa".to_string(),
                job.kernel_abs.display().to_string(),
                "--canonical-linked-pcc".to_string(),
                "--out-elf".to_string(),
                elf_path.display().to_string(),
                "--out-alloc-map".to_string(),
                aux_path.display().to_string(),
            ]);
        }
        LoweringRoute::Superopt => {
            cmd_args.extend([
                "compile-store-world-superopt".to_string(),
                "--ssa".to_string(),
                job.kernel_abs.display().to_string(),
                "--out-elf".to_string(),
                elf_path.display().to_string(),
                "--out-witness".to_string(),
                aux_path.display().to_string(),
            ]);
        }
        LoweringRoute::Baseline => {
            cmd_args.extend([
                "compile-store-world".to_string(),
                "--ssa".to_string(),
                job.kernel_abs.display().to_string(),
                "--out-elf".to_string(),
                elf_path.display().to_string(),
                "--out-witness".to_string(),
                aux_path.display().to_string(),
            ]);
        }
        LoweringRoute::CallEmission => {
            cmd_args.extend([
                "compile-linked-call".to_string(),
                "--nssa".to_string(),
                job.kernel_abs.display().to_string(),
                "--out-elf".to_string(),
                elf_path.display().to_string(),
                "--out-witness".to_string(),
                aux_path.display().to_string(),
            ]);
        }
        LoweringRoute::Avx2 => match job.avx2_variant {
            Some(Avx2Variant::LiteralFind) => {
                cmd_args.extend([
                    "emit-literal-find-avx2".to_string(),
                    "--ssa".to_string(),
                    job.kernel_abs.display().to_string(),
                    "--out-elf".to_string(),
                    elf_path.display().to_string(),
                ]);
            }
            Some(Avx2Variant::Avx2ByteClass { fn_name }) => {
                cmd_args.extend([
                    "emit-avx2-pcc".to_string(),
                    "--ssa".to_string(),
                    job.kernel_abs.display().to_string(),
                    "--fn".to_string(),
                    fn_name.to_string(),
                    "--out-elf".to_string(),
                    elf_path.display().to_string(),
                ]);
            }
            Some(Avx2Variant::Avx512ByteClass { fn_name }) => {
                cmd_args.extend([
                    "emit-avx512-pcc".to_string(),
                    "--ssa".to_string(),
                    job.kernel_abs.display().to_string(),
                    "--fn".to_string(),
                    fn_name.to_string(),
                    "--out-elf".to_string(),
                    elf_path.display().to_string(),
                ]);
            }
            Some(Avx2Variant::RespIndexAvx512 { fn_name }) => {
                cmd_args.extend([
                    "emit-resp-index-pcc".to_string(),
                    "--ssa".to_string(),
                    job.kernel_abs.display().to_string(),
                    "--fn".to_string(),
                    fn_name.to_string(),
                    "--out-elf".to_string(),
                    elf_path.display().to_string(),
                ]);
            }
            None => return Err("missing avx2 variant".to_string()),
        },
    }

    let output = Command::new(noble_lower)
        .args(&cmd_args)
        .output()
        .map_err(|e| format!("failed spawning noble-lower: {e}"))?;
    let stdout = String::from_utf8_lossy(&output.stdout);
    let receipt: Option<Value> = serde_json::from_str(&stdout).ok();

    let status_ok = output.status.success()
        && receipt
            .as_ref()
            .and_then(|v| v.get("status"))
            .and_then(Value::as_str)
            == Some("ok");

    if !status_ok {
        let error_code = receipt
            .as_ref()
            .and_then(extract_nonempty_code)
            .unwrap_or_else(|| "E_COMPILE_FAILED".to_string());
        remove_file_if_exists(&elf_path)?;
        remove_file_if_exists(&aux_path)?;
        return Ok(ManifestOutcomeEntry {
            kernel: job.kernel_rel.clone(),
            kernel_source_blake3,
            target: DEFAULT_TARGET.to_string(),
            features: job.default_features.clone(),
            lowering_route: job.lowering_route,
            flags: job.flags.clone(),
            callee_closure: Vec::new(),
            status: OutcomeStatus::CompileFailed,
            error_code: Some(error_code),
            loader_hashes: None,
            claim: build_claim(job, OutcomeStatus::CompileFailed, hint),
        });
    }

    let receipt = receipt.ok_or_else(|| {
        format!(
            "noble-lower returned exit 0 without valid JSON for {} [{}]",
            job.kernel_rel,
            job.lowering_route.as_str()
        )
    })?;

    let fn_name = match job.lowering_route {
        LoweringRoute::Baseline | LoweringRoute::CallEmission => receipt
            .get("artifact")
            .and_then(|a| a.get("fn_name"))
            .and_then(Value::as_str),
        LoweringRoute::RegallocLeaf
        | LoweringRoute::RegallocLinked
        | LoweringRoute::Superopt
        | LoweringRoute::Avx2 => receipt.get("fn_name").and_then(Value::as_str),
    }
    .ok_or_else(|| {
        format!(
            "compile receipt missing fn_name for {} [{}]",
            job.kernel_rel,
            job.lowering_route.as_str()
        )
    })?
    .to_string();

    let features = match job.lowering_route {
        LoweringRoute::Superopt => receipt
            .get("isa_required")
            .and_then(Value::as_str)
            .unwrap_or(&job.default_features)
            .to_string(),
        LoweringRoute::Avx2 => receipt
            .get("isa_required")
            .and_then(Value::as_str)
            .unwrap_or(&job.default_features)
            .to_string(),
        _ => job.default_features.clone(),
    };

    let compiler_reported_blake3: Option<String> = match job.lowering_route {
        LoweringRoute::RegallocLeaf => receipt
            .get("raw_text_blake3")
            .and_then(Value::as_str)
            .map(ToOwned::to_owned),
        LoweringRoute::RegallocLinked => receipt
            .get("raw_linked_text_blake3")
            .and_then(Value::as_str)
            .map(ToOwned::to_owned),
        LoweringRoute::Superopt => receipt
            .get("raw_text_blake3")
            .and_then(Value::as_str)
            .map(ToOwned::to_owned),
        LoweringRoute::Baseline | LoweringRoute::CallEmission => receipt
            .get("artifact")
            .and_then(|a| a.get("raw_linked_text_blake3"))
            .and_then(Value::as_str)
            .map(ToOwned::to_owned),
        LoweringRoute::Avx2 => receipt
            .get("text_blake3")
            .and_then(Value::as_str)
            .map(ToOwned::to_owned),
    };

    let elf_bytes = fs::read(&elf_path).map_err(|e| {
        format!(
            "missing emitted ELF {} for {} [{}]: {e}",
            elf_path.display(),
            job.kernel_rel,
            job.lowering_route.as_str()
        )
    })?;

    let (final_status, final_error_code) = if must_verify {
        let ver_res = run_real_verifier_for_job(job, &elf_path, &aux_path);
        remove_file_if_exists(&elf_path)?;
        remove_file_if_exists(&aux_path)?;
        ver_res?
    } else {
        remove_file_if_exists(&elf_path)?;
        remove_file_if_exists(&aux_path)?;
        (OutcomeStatus::Compiled, None)
    };

    let digest = inspect_loader_exec(&elf_bytes, Some(&fn_name)).map_err(|e| {
        format!(
            "independent ELF64 loader-view inspection failed for {} [{}]: {e}",
            job.kernel_rel,
            job.lowering_route.as_str()
        )
    })?;

    if let Some(reported_elf) = receipt.get("elf_blake3").and_then(Value::as_str) {
        if reported_elf != digest.elf_blake3 {
            return Err(format!(
                "E_COMPILER_ELF_HASH_MISMATCH: {} [{}] compiler reported elf_blake3={} != independent {}",
                job.kernel_rel,
                job.lowering_route.as_str(),
                reported_elf,
                digest.elf_blake3
            ));
        }
    }

    let sym_raw = digest
        .symbol_exec_blake3
        .ok_or_else(|| "missing symbol_exec_blake3".to_string())?;
    let sym_dom = digest
        .symbol_exec_domain_blake3
        .ok_or_else(|| "missing symbol_exec_domain_blake3".to_string())?;
    let sym_len = digest
        .symbol_exec_len
        .ok_or_else(|| "missing symbol_exec_len".to_string())?;
    let sym_name = digest
        .symbol_name
        .ok_or_else(|| "missing symbol_name".to_string())?;

    let cross_check = match compiler_reported_blake3.as_deref() {
        Some(reported) if reported == sym_raw => CompilerCrossCheck::MatchedRaw,
        Some(reported) if reported == sym_dom => CompilerCrossCheck::MatchedDomain,
        Some(reported) => {
            return Err(format!(
                "E_COMPILER_TEXT_HASH_MISMATCH: {} [{}] compiler reported {} != independent raw {} (domain {})",
                job.kernel_rel,
                job.lowering_route.as_str(),
                reported,
                sym_raw,
                sym_dom
            ));
        }
        None => CompilerCrossCheck::NotReported,
    };

    let callee_closure = extract_callee_closure(job.lowering_route, &job.kernel_rel, &receipt)?;

    Ok(ManifestOutcomeEntry {
        kernel: job.kernel_rel.clone(),
        kernel_source_blake3,
        target: DEFAULT_TARGET.to_string(),
        features,
        lowering_route: job.lowering_route,
        flags: job.flags.clone(),
        callee_closure,
        status: final_status,
        error_code: final_error_code,
        loader_hashes: Some(LoaderArtifactHashes {
            elf_blake3: digest.elf_blake3,
            elf_len: digest.elf_len,
            exec_segment_count: digest.exec_segment_count,
            loader_exec_blake3: digest.loader_exec_blake3,
            loader_exec_len: digest.loader_exec_len,
            symbol_name: sym_name,
            symbol_exec_blake3: sym_raw,
            symbol_exec_domain_blake3: sym_dom,
            symbol_exec_len: sym_len,
            compiler_reported_blake3,
            compiler_cross_check: cross_check,
        }),
        claim: build_claim(job, final_status, hint),
    })
}

/// Enforce every `must_reject` rule against computed outcomes (fail-closed).
pub fn enforce_must_reject_rules(
    rules: &[MustRejectRule],
    outcomes: &[ManifestOutcomeEntry],
) -> Result<(), String> {
    for rule in rules {
        let matching: Vec<&ManifestOutcomeEntry> = outcomes
            .iter()
            .filter(|o| {
                o.kernel == rule.kernel
                    && o.lowering_route == rule.lowering_route
                    && o.flags == rule.flags
            })
            .collect();
        if matching.len() != 1 {
            return Err(format!(
                "E_MUST_REJECT_MISSING: rule for {} [{}] matched {} outcomes (expected 1)",
                rule.kernel,
                rule.lowering_route.as_str(),
                matching.len()
            ));
        }
        let outcome = matching[0];
        match rule.rejection_stage {
            MustRejectStage::Compile => {
                if outcome.status != OutcomeStatus::CompileFailed {
                    return Err(format!(
                        "E_MUST_REJECT_COMPILED: {} [{}] unexpectedly had status {:?} (must be compile_failed with {})",
                        rule.kernel,
                        rule.lowering_route.as_str(),
                        outcome.status,
                        rule.expected_error_code
                    ));
                }
                if outcome.error_code.as_deref() != Some(rule.expected_error_code.as_str()) {
                    return Err(format!(
                        "E_MUST_REJECT_CODE_DRIFT: {} [{}] failed with {:?} != expected {}",
                        rule.kernel,
                        rule.lowering_route.as_str(),
                        outcome.error_code,
                        rule.expected_error_code
                    ));
                }
            }
            MustRejectStage::Verify => {
                if outcome.status == OutcomeStatus::Verified {
                    return Err(format!(
                        "E_MUST_REJECT_VERIFIED: {} [{}] was marked verified!",
                        rule.kernel,
                        rule.lowering_route.as_str()
                    ));
                }
                if outcome.status != OutcomeStatus::VerifyFailed {
                    return Err(format!(
                        "E_MUST_REJECT_UNVERIFIED: {} [{}] had status {:?} (must be verify_failed with {}; vacuous compile-only checks are forbidden)",
                        rule.kernel,
                        rule.lowering_route.as_str(),
                        outcome.status,
                        rule.expected_error_code
                    ));
                }
                if outcome.error_code.as_deref() != Some(rule.expected_error_code.as_str()) {
                    return Err(format!(
                        "E_MUST_REJECT_CODE_DRIFT: {} [{}] verify_failed with {:?} != expected {}",
                        rule.kernel,
                        rule.lowering_route.as_str(),
                        outcome.error_code,
                        rule.expected_error_code
                    ));
                }
                if outcome.claim.release_eligible {
                    return Err(format!(
                        "E_MUST_REJECT_RELEASE_ELIGIBLE: {} [{}] marked release_eligible=true!",
                        rule.kernel,
                        rule.lowering_route.as_str()
                    ));
                }
                if let Some(ref diag_verify) = outcome.claim.diagnostic_ledger_verify {
                    if diag_verify != "rejected" {
                        return Err(format!(
                            "E_MUST_REJECT_LEDGER_DRIFT: {} [{}] diagnostic ledger verify=`{diag_verify}` (must be `rejected`)",
                            rule.kernel,
                            rule.lowering_route.as_str()
                        ));
                    }
                    if outcome.claim.diagnostic_ledger_error_code.as_deref()
                        != Some(rule.expected_error_code.as_str())
                    {
                        return Err(format!(
                            "E_MUST_REJECT_LEDGER_CODE_DRIFT: {} [{}] diagnostic ledger code={:?} != expected {}",
                            rule.kernel,
                            rule.lowering_route.as_str(),
                            outcome.claim.diagnostic_ledger_error_code,
                            rule.expected_error_code
                        ));
                    }
                }
            }
        }
    }
    Ok(())
}

/// Generate a complete, deterministically sorted baseline manifest across all 6 routes,
/// executing consumer-side `noble-ssa-ast` + ELF64 loader-view safety verification on every
/// Verify-stage `must_reject` rule.
pub fn generate_baseline_manifest(
    repo_root: &Path,
    noble_lower: &Path,
    jobs_override: Option<usize>,
) -> Result<BaselineManifestDoc, String> {
    let hints = load_diagnostic_coverage_hints(repo_root)?;
    let job_specs = build_job_list(repo_root)?;
    let must_reject = default_must_reject_rules();

    let tmp_dir = create_private_temp_dir("noble-baseline-manifest")?;

    let worker_count = jobs_override
        .unwrap_or_else(|| {
            thread::available_parallelism()
                .map(|n| n.get())
                .unwrap_or(4)
        })
        .clamp(1, job_specs.len().max(1));

    let next_idx = AtomicUsize::new(0);
    let results: Result<Vec<(usize, ManifestOutcomeEntry)>, String> = thread::scope(|scope| {
        let mut handles = Vec::with_capacity(worker_count);
        for _ in 0..worker_count {
            let job_specs_ref = &job_specs;
            let hints_ref = &hints;
            let must_reject_ref = &must_reject;
            let next_ref = &next_idx;
            let tmp_ref = &tmp_dir;
            handles.push(scope.spawn(move || -> Result<Vec<(usize, ManifestOutcomeEntry)>, String> {
                let mut local = Vec::new();
                loop {
                    let idx = next_ref.fetch_add(1, Ordering::Relaxed);
                    if idx >= job_specs_ref.len() {
                        break;
                    }
                    let job = &job_specs_ref[idx];
                    let hint = hints_ref.get(&(
                        job.kernel_rel.clone(),
                        job.lowering_route.as_str().to_string(),
                    ));
                    let must_verify = must_reject_ref.iter().any(|r| {
                        r.rejection_stage == MustRejectStage::Verify
                            && r.kernel == job.kernel_rel
                            && r.lowering_route == job.lowering_route
                            && r.flags == job.flags
                    });
                    let outcome = run_one_job(
                        job,
                        idx,
                        noble_lower,
                        must_verify,
                        tmp_ref,
                        hint,
                    )?;
                    local.push((idx, outcome));
                }
                Ok(local)
            }));
        }
        let mut merged = Vec::with_capacity(job_specs.len());
        for handle in handles {
            let chunk = handle
                .join()
                .map_err(|_| "worker thread panicked during baseline manifest run".to_string())??;
            merged.extend(chunk);
        }
        Ok(merged)
    });

    if let Err(cleanup_err) = remove_dir_all_checked(&tmp_dir) {
        if results.is_ok() {
            return Err(cleanup_err);
        }
        eprintln!("[baseline-manifest] warning: {cleanup_err}");
    }
    let mut indexed = results?;
    indexed.sort_by_key(|(idx, _)| *idx);
    let outcomes: Vec<ManifestOutcomeEntry> = indexed.into_iter().map(|(_, entry)| entry).collect();

    enforce_must_reject_rules(&must_reject, &outcomes)?;

    let mut route_counts: BTreeMap<String, RouteOutcomeCounts> = BTreeMap::new();
    for route in LoweringRoute::ALL {
        route_counts.insert(route.as_str().to_string(), RouteOutcomeCounts::default());
    }
    for o in &outcomes {
        let c = route_counts
            .entry(o.lowering_route.as_str().to_string())
            .or_default();
        c.total += 1;
        match o.status {
            OutcomeStatus::Compiled => c.compiled += 1,
            OutcomeStatus::CompileFailed => c.compile_failed += 1,
            OutcomeStatus::Verified => c.verified += 1,
            OutcomeStatus::VerifyFailed => c.verify_failed += 1,
            OutcomeStatus::Skipped => c.skipped += 1,
        }
    }

    let baseline_corrections: Vec<BaselineCorrection> = Vec::new();

    Ok(BaselineManifestDoc {
        schema: BASELINE_MANIFEST_SCHEMA.to_string(),
        trust_role: "independent_loader_view_baseline_manifest".to_string(),
        note: "Frozen pre-unification baseline outcomes across all 6 Noble lowering routes; every executable digest is independently extracted from ELF64 PT_LOAD PF_X + PT_DYNAMIC via noble-pcc-elf-core (never trusting compiler self-reports as authoritative).".to_string(),
        encoding_policy: default_encoding_policies(),
        must_reject: must_reject.clone(),
        baseline_corrections,
        summary: BaselineManifestSummary {
            total_entries: outcomes.len(),
            must_reject_rules: must_reject.len(),
            baseline_corrections: 0,
            routes: route_counts,
        },
        outcomes,
    })
}

/// Compare two manifests, reporting exact drift entries if they differ.
pub fn diff_manifests(
    committed: &BaselineManifestDoc,
    actual: &BaselineManifestDoc,
) -> Vec<String> {
    let mut diffs = Vec::new();
    if committed.schema != actual.schema {
        diffs.push(format!(
            "schema drift: committed `{}` != actual `{}`",
            committed.schema, actual.schema
        ));
    }
    if committed.encoding_policy != actual.encoding_policy {
        diffs.push("encoding_policy drift detected".to_string());
    }
    if committed.must_reject != actual.must_reject {
        diffs.push("must_reject rules drift detected".to_string());
    }
    if committed.outcomes.len() != actual.outcomes.len() {
        diffs.push(format!(
            "outcome count drift: committed {} != actual {}",
            committed.outcomes.len(),
            actual.outcomes.len()
        ));
    }

    type OutcomeKey = (String, String, Vec<String>);
    let committed_map: BTreeMap<OutcomeKey, &ManifestOutcomeEntry> = committed
        .outcomes
        .iter()
        .map(|o| {
            (
                (
                    o.lowering_route.as_str().to_string(),
                    o.kernel.clone(),
                    o.flags.clone(),
                ),
                o,
            )
        })
        .collect();
    let actual_map: BTreeMap<OutcomeKey, &ManifestOutcomeEntry> = actual
        .outcomes
        .iter()
        .map(|o| {
            (
                (
                    o.lowering_route.as_str().to_string(),
                    o.kernel.clone(),
                    o.flags.clone(),
                ),
                o,
            )
        })
        .collect();

    for (k, actual_entry) in &actual_map {
        match committed_map.get(k) {
            None => diffs.push(format!("NEW outcome: {} [{}] {:?}", k.1, k.0, k.2)),
            Some(comm_entry) => {
                if comm_entry != actual_entry {
                    let c_hash = comm_entry
                        .loader_hashes
                        .as_ref()
                        .map(|h| h.symbol_exec_blake3.as_str())
                        .unwrap_or("none");
                    let a_hash = actual_entry
                        .loader_hashes
                        .as_ref()
                        .map(|h| h.symbol_exec_blake3.as_str())
                        .unwrap_or("none");
                    diffs.push(format!(
                        "DRIFT {} [{}]: committed status={:?} err={:?} sym={} != actual status={:?} err={:?} sym={}",
                        k.1,
                        k.0,
                        comm_entry.status,
                        comm_entry.error_code,
                        c_hash,
                        actual_entry.status,
                        actual_entry.error_code,
                        a_hash
                    ));
                }
            }
        }
    }
    for k in committed_map.keys() {
        if !actual_map.contains_key(k) {
            diffs.push(format!("REMOVED outcome: {} [{}] {:?}", k.1, k.0, k.2));
        }
    }
    diffs
}

pub fn run_baseline_manifest_cli(repo_root: &Path, args: &[String]) -> Result<(), String> {
    let check = cli_has_flag(args, "--check");
    let out_path = cli_arg_val(args, "--out")
        .or_else(|| cli_arg_val(args, "--manifest"))
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            repo_root
                .join("verification")
                .join("baseline-manifest.json")
        });
    let jobs_override = match cli_arg_val(args, "--jobs") {
        Some(raw) => Some(
            raw.parse::<usize>()
                .map_err(|_| format!("invalid --jobs value `{raw}`"))?,
        ),
        None => None,
    };
    let noble_lower = resolve_noble_binary(
        cli_arg_val(args, "--noble-lower").map(PathBuf::from),
        repo_root,
        "noble-lower",
    )?;

    let manifest = generate_baseline_manifest(repo_root, &noble_lower, jobs_override)?;
    let rendered = format!(
        "{}\n",
        serde_json::to_string_pretty(&manifest)
            .map_err(|e| format!("failed serializing baseline manifest: {e}"))?
    );

    if check {
        let committed_raw = fs::read_to_string(&out_path).map_err(|e| {
            format!(
                "E_BASELINE_MANIFEST_MISSING: cannot read {}: {e}",
                out_path.display()
            )
        })?;
        let committed: BaselineManifestDoc = serde_json::from_str(&committed_raw).map_err(|e| {
            format!(
                "E_BASELINE_MANIFEST_PARSE: cannot parse {}: {e}",
                out_path.display()
            )
        })?;
        let diffs = diff_manifests(&committed, &manifest);
        if !diffs.is_empty() || committed_raw != rendered {
            for d in diffs.iter().take(40) {
                eprintln!("  {d}");
            }
            if diffs.len() > 40 {
                eprintln!("  ... and {} more drift entries", diffs.len() - 40);
            }
            return Err(format!(
                "E_BASELINE_MANIFEST_DRIFT: {} does not match recomputed baseline manifest ({} diffs)",
                out_path.display(),
                diffs.len()
            ));
        }
        eprintln!(
            "[baseline-manifest] PASS: {} matches ({} outcomes across {} routes, {} must_reject rules enforced)",
            out_path.display(),
            manifest.summary.total_entries,
            manifest.summary.routes.len(),
            manifest.summary.must_reject_rules
        );
    } else {
        if let Some(parent) = out_path.parent().filter(|p| !p.as_os_str().is_empty()) {
            fs::create_dir_all(parent)
                .map_err(|e| format!("failed creating {}: {e}", parent.display()))?;
        }
        fs::write(&out_path, &rendered)
            .map_err(|e| format!("failed writing {}: {e}", out_path.display()))?;
        eprintln!(
            "[baseline-manifest] wrote {} ({} outcomes across {} routes, {} must_reject rules enforced)",
            out_path.display(),
            manifest.summary.total_entries,
            manifest.summary.routes.len(),
            manifest.summary.must_reject_rules
        );
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_outcome(
        kernel: &str,
        route: LoweringRoute,
        flags: &[&str],
        status: OutcomeStatus,
        error_code: Option<&str>,
        diag_verify: Option<&str>,
        diag_code: Option<&str>,
    ) -> ManifestOutcomeEntry {
        ManifestOutcomeEntry {
            kernel: kernel.to_string(),
            kernel_source_blake3: "0".repeat(64),
            target: DEFAULT_TARGET.to_string(),
            features: "x86_64".to_string(),
            lowering_route: route,
            flags: flags.iter().map(|s| (*s).to_string()).collect(),
            callee_closure: Vec::new(),
            status,
            error_code: error_code.map(ToOwned::to_owned),
            loader_hashes: None,
            claim: ArtifactClaim {
                claim_kind: "test".to_string(),
                semantic_depth: "test".to_string(),
                verifier_route: "test".to_string(),
                release_eligible: false,
                diagnostic_ledger_verify: diag_verify.map(ToOwned::to_owned),
                diagnostic_ledger_error_code: diag_code.map(ToOwned::to_owned),
                residual_assumptions: "test".to_string(),
            },
        }
    }

    #[test]
    fn must_reject_catches_unexpected_compile_or_verify() {
        let rule_compile = MustRejectRule {
            kernel: "kernels/nssa1/unsafe_oob_caller.nssa".to_string(),
            lowering_route: LoweringRoute::RegallocLeaf,
            flags: vec!["compile-store-world-regalloc".to_string()],
            rejection_stage: MustRejectStage::Compile,
            expected_error_code: "E_REGALLOC_NON_LEAF".to_string(),
            reason: "test".to_string(),
        };
        let ok_outcome = sample_outcome(
            "kernels/nssa1/unsafe_oob_caller.nssa",
            LoweringRoute::RegallocLeaf,
            &["compile-store-world-regalloc"],
            OutcomeStatus::CompileFailed,
            Some("E_REGALLOC_NON_LEAF"),
            None,
            None,
        );
        enforce_must_reject_rules(std::slice::from_ref(&rule_compile), &[ok_outcome])
            .expect("rejected compile must pass");

        let bad_outcome = sample_outcome(
            "kernels/nssa1/unsafe_oob_caller.nssa",
            LoweringRoute::RegallocLeaf,
            &["compile-store-world-regalloc"],
            OutcomeStatus::Compiled,
            None,
            None,
            None,
        );
        let err = enforce_must_reject_rules(&[rule_compile], &[bad_outcome])
            .expect_err("compiled must_reject kernel must fail closed");
        assert!(err.contains("E_MUST_REJECT_COMPILED"));

        let rule_verify = MustRejectRule {
            kernel: "kernels/nssa1/unsafe_oob_caller.nssa".to_string(),
            lowering_route: LoweringRoute::RegallocLinked,
            flags: vec![
                "compile-store-world-regalloc".to_string(),
                "--canonical-linked-pcc".to_string(),
            ],
            rejection_stage: MustRejectStage::Verify,
            expected_error_code: "E_PCC_REGALLOC_ALLOC_MAP_INVALID".to_string(),
            reason: "test".to_string(),
        };

        // Vacuous `Compiled` outcome (verifier never ran!) MUST fail closed
        let vacuous_compiled = sample_outcome(
            "kernels/nssa1/unsafe_oob_caller.nssa",
            LoweringRoute::RegallocLinked,
            &["compile-store-world-regalloc", "--canonical-linked-pcc"],
            OutcomeStatus::Compiled,
            None,
            None,
            None,
        );
        let err_vacuous = enforce_must_reject_rules(
            std::slice::from_ref(&rule_verify),
            &[vacuous_compiled],
        )
        .expect_err("compile-only outcome on Verify must_reject rule must fail closed");
        assert!(err_vacuous.contains("E_MUST_REJECT_UNVERIFIED"));

        // `Verified` outcome MUST fail closed
        let bad_verified = sample_outcome(
            "kernels/nssa1/unsafe_oob_caller.nssa",
            LoweringRoute::RegallocLinked,
            &["compile-store-world-regalloc", "--canonical-linked-pcc"],
            OutcomeStatus::Verified,
            None,
            Some("verified"),
            None,
        );
        let err_ver =
            enforce_must_reject_rules(std::slice::from_ref(&rule_verify), &[bad_verified])
                .expect_err("verified must_reject kernel must fail closed");
        assert!(err_ver.contains("E_MUST_REJECT_VERIFIED"));

        // Wrong verify_failed error_code MUST fail closed
        let wrong_code = sample_outcome(
            "kernels/nssa1/unsafe_oob_caller.nssa",
            LoweringRoute::RegallocLinked,
            &["compile-store-world-regalloc", "--canonical-linked-pcc"],
            OutcomeStatus::VerifyFailed,
            Some("E_SOME_OTHER_ERROR"),
            Some("rejected"),
            Some("E_PCC_REGALLOC_ALLOC_MAP_INVALID"),
        );
        let err_code =
            enforce_must_reject_rules(std::slice::from_ref(&rule_verify), &[wrong_code])
                .expect_err("mismatched verify error_code must fail closed");
        assert!(err_code.contains("E_MUST_REJECT_CODE_DRIFT"));

        // Real VerifyFailed with matching error_code passes
        let ok_verify_failed = sample_outcome(
            "kernels/nssa1/unsafe_oob_caller.nssa",
            LoweringRoute::RegallocLinked,
            &["compile-store-world-regalloc", "--canonical-linked-pcc"],
            OutcomeStatus::VerifyFailed,
            Some("E_PCC_REGALLOC_ALLOC_MAP_INVALID"),
            Some("rejected"),
            Some("E_PCC_REGALLOC_ALLOC_MAP_INVALID"),
        );
        enforce_must_reject_rules(&[rule_verify], &[ok_verify_failed])
            .expect("real VerifyFailed with exact expected error_code must pass");
    }

    #[test]
    fn missing_diagnostic_coverage_ledger_fails_closed() {
        let tmp = create_private_temp_dir("noble-bm-missing-ledger").expect("tmp dir");
        let err = load_diagnostic_coverage_hints(&tmp)
            .expect_err("missing verification/pcc-route-coverage.json must fail closed");
        assert!(err.contains("E_DIAGNOSTIC_LEDGER_MISSING"));
        remove_dir_all_checked(&tmp).expect("cleanup");
    }

    #[test]
    fn callee_closure_rejects_unnamed_callee_entry() {
        let receipt = serde_json::json!({
            "callee_placements": [
                { "raw_text_blake3": "abcd" }
            ]
        });
        let err = extract_callee_closure(LoweringRoute::RegallocLinked, "test.nssa", &receipt)
            .expect_err("missing callee name must fail closed");
        assert!(err.contains("E_CALLEE_MISSING_NAME"));
    }
}
