#![forbid(unsafe_code)]
//! Verdict, parity, and fail-closed negative-control tests for all ported `noble-ci-gates`
//! subcommands (`tcb-footprint-report`, `check-tcb-rule-ledger`, `pcc-safety-diagnose`,
//! `check-full-parser-refinement`, `verify-release-claims`, `mjs-ratchet`, `route-binding`).

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

use noble_ci_gates::find_repo_root;
use noble_ci_gates::mjs_ratchet::{
    check_mjs_against_closure, check_mjs_count, load_website_closure_paths, DEFAULT_MJS_CEILING,
};
use noble_ci_gates::pcc_safety_diagnose::build_diagnostic_lean_source;
use noble_ci_gates::tcb_footprint::build_tcb_footprint_report;
use noble_ci_gates::tcb_rule_ledger::verify_tcb_rule_ledger;
use noble_ci_gates::verify_release_claims::verify_frozen_dossier_file;
use serde_json::Value;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn repo_root() -> PathBuf {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    find_repo_root(&manifest_dir).expect("must locate repo root")
}

fn gates_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_noble-ci-gates"))
}

fn make_temp_dir(tag: &str) -> PathBuf {
    let nonce = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "noble-ci-gates-test-{tag}-{}-{nonce}-{seq}",
        std::process::id()
    ));
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn run_gates(args: &[&str]) -> Output {
    Command::new(gates_bin())
        .current_dir(repo_root())
        .args(args)
        .output()
        .expect("spawn noble-ci-gates")
}

fn require_tool(name: &str) -> PathBuf {
    let root = repo_root();
    let mut candidates = Vec::new();
    if let Some(dir) = gates_bin().parent() {
        candidates.push(dir.join(name));
    }
    candidates.push(root.join("target/release").join(name));
    candidates.push(root.join("target/debug").join(name));
    if let Ok(td) = std::env::var("CARGO_TARGET_DIR") {
        if !td.is_empty() {
            candidates.push(PathBuf::from(&td).join("release").join(name));
            candidates.push(PathBuf::from(&td).join("debug").join(name));
        }
    }
    if let Ok(home) = std::env::var("HOME") {
        if !home.is_empty() {
            candidates.push(
                PathBuf::from(&home)
                    .join(".cargo-target/release")
                    .join(name),
            );
            candidates.push(PathBuf::from(&home).join(".cargo-target/debug").join(name));
        }
    }
    if let Some(found) = candidates.iter().find(|p| p.is_file()) {
        return found.clone();
    }
    let checked = candidates
        .iter()
        .map(|p| p.display().to_string())
        .collect::<Vec<_>>()
        .join(", ");
    panic!(
        "required binary `{name}` not found (never silently skip live gate tests!). Checked: {checked}. Build with: cargo build --release -p noble-lower -p noble-pcc"
    );
}

fn write_file(path: &Path, content: &str) {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).expect("create parent dirs");
    }
    fs::write(path, content).expect("write test fixture");
}

// ============================================================================
// 1. tcb-footprint-report: valid + fail-closed TCB cutover regression controls
// ============================================================================

#[test]
fn tcb_footprint_report_live_repo_and_cli_modes() {
    let report = build_tcb_footprint_report(&repo_root()).expect("live TCB footprint must pass");
    assert_eq!(report.schema, "noble-tcb-footprint-report/v2");
    assert!(
        !report
            .option_b_receipt_dependencies
            .totals
            .noble_pcc_depends_on_noble_ssa
    );
    assert!(
        !report
            .option_b_receipt_dependencies
            .totals
            .noble_witness_check_depends_on_noble_ssa
    );
    assert!(
        !report
            .option_b_receipt_dependencies
            .totals
            .noble_witness_check_depends_on_full_pcc_core
    );
    assert!(
        report
            .option_b_receipt_dependencies
            .totals
            .option_b_live_rust_tcb_prod_loc
            > 0
    );

    let br = &report.honest_tcb_compression_breakdown;
    assert!(br.accounting_invariants_ok);
    assert_eq!(
        br.minimal_admission_bedrock_loc + br.orchestration_and_cli_verus_loc,
        br.userland_verus_tcb_loc
    );
    assert_eq!(
        br.userland_verus_tcb_loc + br.pvh_os_verus_tcb_loc,
        br.total_verus_tcb_loc
    );
    assert_eq!(
        br.userland_verus_tcb_loc,
        report
            .option_b_receipt_dependencies
            .rust_crates
            .noble_pcc_elf_core
            .prod_loc
    );
    assert_eq!(
        br.pvh_os_verus_tcb_loc,
        report
            .separate_disclosure_outside_option_b_admission
            .noble_pcc_core_pvh_os
            .prod_loc
    );
    assert!(br.minimal_admission_bedrock_loc > 0);
    assert!(br.orchestration_and_cli_verus_loc > 0);
    assert_eq!(br.noble_pcc_elf_core_categories.len(), 9);
    let cat_sum: usize = br
        .noble_pcc_elf_core_categories
        .iter()
        .map(|c| c.prod_loc)
        .sum();
    assert_eq!(cat_sum, br.userland_verus_tcb_loc);
    let parser_sum: usize = br
        .tcb_parsers_breakdown
        .files
        .iter()
        .map(|f| f.prod_loc)
        .sum();
    assert_eq!(parser_sum, br.tcb_parsers_breakdown.prod_loc);
    assert_eq!(
        br.tcb_parsers_breakdown.bedrock_prod_loc
            + br.tcb_parsers_breakdown.orchestration_and_cli_prod_loc,
        br.tcb_parsers_breakdown.prod_loc
    );
    assert_eq!(
        br.effective_minimal_admission_tcb_loc,
        br.minimal_admission_bedrock_loc
            + report
                .option_b_receipt_dependencies
                .rust_crates
                .noble_ssa_ast
                .prod_loc
            + report
                .option_b_receipt_dependencies
                .rust_crates
                .noble_verify_core
                .prod_loc
            + report
                .option_b_receipt_dependencies
                .rust_crates
                .noble_witness_check
                .prod_loc
            + br.lean_base_closure_loc.minimal_base_defs_loc
    );
    assert!(br.lean_base_closure_loc.minimal_base_defs_loc > 0);
    assert!(br.lean_base_closure_loc.core_7_modules_loc > 0);
    assert!(br.lean_base_closure_loc.full_transitive_closure_loc > 0);
    assert!(br.lean_base_closure_loc.canonical_x86_sem_loc.is_some());

    let out_json = run_gates(&["tcb-footprint-report", "--json"]);
    assert!(
        out_json.status.success(),
        "stderr={}",
        String::from_utf8_lossy(&out_json.stderr)
    );
    let parsed: Value = serde_json::from_slice(&out_json.stdout).expect("valid JSON");
    assert_eq!(parsed["schema"], "noble-tcb-footprint-report/v2");
    assert_eq!(
        parsed["honest_tcb_compression_breakdown"]["accounting_invariants_ok"],
        true
    );
    assert!(
        parsed["honest_tcb_compression_breakdown"]["total_verus_tcb_loc"]
            .as_u64()
            .unwrap_or(0)
            > 0
    );

    let out_md = run_gates(&["tcb-footprint-report", "--markdown"]);
    assert!(out_md.status.success());
    let md = String::from_utf8_lossy(&out_md.stdout);
    assert!(md.contains("Noble Total Option B Receipt-Dependency TCB Footprint"));
    assert!(md.contains("Honest Total TCB & Semantic Closure Breakdown"));
    assert!(md.contains("minimal_admission_bedrock_loc"));
    assert!(md.contains("orchestration_and_cli_verus_loc"));
    assert!(md.contains("effective_minimal_admission_tcb_loc"));
    assert!(!md.contains("## Machine-Readable JSON"));

    let out_bad_flag = run_gates(&["tcb-footprint-report", "--no-such-flag"]);
    assert!(!out_bad_flag.status.success());
}

#[test]
fn tcb_footprint_report_rejects_uncategorized_verus_file_fail_closed() {
    let err = noble_ci_gates::tcb_footprint::classify_pcc_elf_core_file(
        "tcb_parsers/unregistered_mystery_core.rs",
    )
    .expect_err("uncategorized Verus TCB file must fail closed");
    assert!(
        err.contains("E_TCB_FOOTPRINT_UNCATEGORIZED_VERUS_FILE"),
        "unexpected err: {err}"
    );
}

#[test]
fn tcb_footprint_report_fails_closed_on_tcb_dependency_regression_or_missing_files() {
    let tmp = make_temp_dir("fp-reg");
    write_file(
        &tmp.join("crates/noble-pcc/Cargo.toml"),
        "[package]\nname = \"noble-pcc\"\n[dependencies]\nnoble-ssa = { path = \"../noble-ssa\" }\n",
    );
    write_file(
        &tmp.join("crates/noble-witness-check/Cargo.toml"),
        "[package]\nname = \"noble-witness-check\"\n[dependencies]\n",
    );
    let err =
        build_tcb_footprint_report(&tmp).expect_err("reintroducing noble-ssa must fail closed");
    assert!(
        err.contains("TCB cutover regression"),
        "unexpected err: {err}"
    );

    write_file(
        &tmp.join("crates/noble-pcc/Cargo.toml"),
        "[package]\nname = \"noble-pcc\"\n[dependencies]\n",
    );
    write_file(
        &tmp.join("crates/noble-witness-check/Cargo.toml"),
        "[package]\nname = \"noble-witness-check\"\n[dependencies]\nnoble-pcc-core = { path = \"../noble-pcc-core\" }\n",
    );
    let err2 = build_tcb_footprint_report(&tmp)
        .expect_err("reintroducing noble-pcc-core must fail closed");
    assert!(
        err2.contains("TCB split regression"),
        "unexpected err: {err2}"
    );

    let empty = make_temp_dir("fp-empty");
    let out = run_gates(&[
        "tcb-footprint-report",
        "--repo-root",
        empty.to_str().expect("utf8"),
    ]);
    assert!(!out.status.success());

    let _ = fs::remove_dir_all(&tmp);
    let _ = fs::remove_dir_all(&empty);
}

// ============================================================================
// 2. check-tcb-rule-ledger: valid + malformed / unsupported / tampered controls
// ============================================================================

#[test]
fn tcb_rule_ledger_live_repo_passes() {
    let summary = verify_tcb_rule_ledger(&repo_root()).expect("live TCB rule ledger must pass");
    assert_eq!(summary.status, "passed");
    assert_eq!(summary.rules_verified, 31);
    assert!(summary.tcb_lock_verified);
    assert!(summary.symbols_verified > 0);
    assert!(summary.tests_verified > 0);

    let out = run_gates(&["check-tcb-rule-ledger"]);
    assert!(
        out.status.success(),
        "stderr={}",
        String::from_utf8_lossy(&out.stderr)
    );
    let parsed: Value = serde_json::from_slice(&out.stdout).expect("valid JSON");
    assert_eq!(parsed["status"], "passed");
    assert_eq!(parsed["tcb_lock_verified"], true);
}

#[test]
fn tcb_rule_ledger_fails_closed_on_corrupted_json_unsupported_schema_host_paths_and_missing_files()
{
    // Missing files
    let empty = make_temp_dir("rl-empty");
    let fail = verify_tcb_rule_ledger(&empty).expect_err("empty repo must fail closed");
    assert_eq!(fail.status, "failed");
    assert!(fail
        .errors
        .iter()
        .any(|e| e.contains("missing required file docs/tcb-rule-ledger.json")));
    assert!(fail
        .errors
        .iter()
        .any(|e| e.contains("missing required file docs/tcb.lock")));

    // Corrupted JSON + host-local path leak
    let bad = make_temp_dir("rl-bad");
    let leak_path = format!("{}{}{}", "/", "home/", "alice/secret");
    write_file(
        &bad.join("docs/tcb-rule-ledger.json"),
        &format!("{{ not valid json {leak_path}"),
    );
    write_file(
        &bad.join("docs/tcb.lock"),
        r#"{"schema":"noble-tcb-lock/v999"}"#,
    );
    let fail2 = verify_tcb_rule_ledger(&bad)
        .expect_err("corrupted ledger + unsupported lock schema must fail");
    assert!(fail2
        .errors
        .iter()
        .any(|e| e.contains("forbidden host-local path")));
    assert!(fail2.errors.iter().any(|e| e.contains("invalid JSON")));
    assert!(fail2
        .errors
        .iter()
        .any(|e| e.contains("expected schema \"noble-tcb-lock/v1\"")));

    // Unsupported ledger schema
    let bad_schema = make_temp_dir("rl-schema");
    write_file(
        &bad_schema.join("docs/tcb-rule-ledger.json"),
        r#"{"schema":"noble-tcb-rule-ledger/v99","rules":[],"bedrock_loc_firewalls":[]}"#,
    );
    write_file(
        &bad_schema.join("docs/tcb.lock"),
        r#"{"schema":"noble-tcb-lock/v1"}"#,
    );
    let out = run_gates(&[
        "check-tcb-rule-ledger",
        "--repo-root",
        bad_schema.to_str().expect("utf8"),
    ]);
    assert!(!out.status.success());
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("noble-tcb-rule-ledger/v1"));

    let _ = fs::remove_dir_all(&empty);
    let _ = fs::remove_dir_all(&bad);
    let _ = fs::remove_dir_all(&bad_schema);
}

// ============================================================================
// 3. pcc-safety-diagnose: missing args, missing binaries, missing oleans, AST
// ============================================================================

#[test]
fn pcc_safety_diagnose_fails_closed_on_missing_inputs_and_binaries() {
    let empty = make_temp_dir("diag-empty");

    let out_no_args = run_gates(&["pcc-safety-diagnose"]);
    assert!(!out_no_args.status.success());

    let out_no_lean = run_gates(&[
        "pcc-safety-diagnose",
        "--lean-bin",
        "/nonexistent/lean",
        "--olean-dir",
        empty.to_str().expect("utf8"),
        "kernels/crypto/chacha20_block.nssa",
    ]);
    assert!(!out_no_lean.status.success());

    // Valid lean binary path simulated with a real file but missing .oleans in empty olean-dir
    let fake_bin = empty.join("fake-bin");
    write_file(&fake_bin, "#!/bin/sh\nexit 0\n");
    let out_missing_oleans = run_gates(&[
        "pcc-safety-diagnose",
        "--lean-bin",
        fake_bin.to_str().expect("utf8"),
        "--olean-dir",
        empty.to_str().expect("utf8"),
        "--noble-lower",
        fake_bin.to_str().expect("utf8"),
        "kernels/crypto/chacha20_block.nssa",
    ]);
    assert!(!out_missing_oleans.status.success());
    let stderr = String::from_utf8_lossy(&out_missing_oleans.stderr);
    assert!(
        stderr.contains(".olean"),
        "expected missing olean error, got: {stderr}"
    );

    assert!(
        build_diagnostic_lean_source("namespace X\ndef a := 1\ntheorem t : True := trivial\n")
            .is_some()
    );
    assert!(build_diagnostic_lean_source("no namespace here").is_none());

    let _ = fs::remove_dir_all(&empty);
}

// ============================================================================
// 4. check-full-parser-refinement: valid + tamper + status + release claim + soundness fixes
// ============================================================================

#[test]
fn full_parser_refinement_valid_and_negative_controls() {
    // Explicit nonexistent --noble-lower MUST fail closed (soundness fix vs JS fallback)
    let out_bad_bin = run_gates(&[
        "check-full-parser-refinement",
        "--check",
        "--noble-lower",
        "/nonexistent/noble-lower",
    ]);
    assert!(!out_bad_bin.status.success());
    assert!(String::from_utf8_lossy(&out_bad_bin.stderr).contains("not found"));

    // Unknown CLI argument MUST fail closed
    let out_unknown = run_gates(&["check-full-parser-refinement", "--unknown-flag"]);
    assert!(!out_unknown.status.success());

    // Live binary checks (NEVER silently skip if noble-lower is missing!)
    let lower = require_tool("noble-lower");
    let lower_s = lower.to_str().expect("utf8");
    let tmp = make_temp_dir("fpr");

    // Positive control
    let out_ok = run_gates(&[
        "check-full-parser-refinement",
        "--check",
        "--strict-release-claim",
        "--fuzz",
        "25",
        "--json",
        "--noble-lower",
        lower_s,
    ]);
    assert!(
        out_ok.status.success(),
        "stdout={}\nstderr={}",
        String::from_utf8_lossy(&out_ok.stdout),
        String::from_utf8_lossy(&out_ok.stderr)
    );
    let ok_json: Value = serde_json::from_slice(&out_ok.stdout).expect("valid JSON");
    assert_eq!(ok_json["schema"], "noble-full-parser-refinement-check/v1");
    assert_eq!(ok_json["result"], "pass");
    assert_eq!(ok_json["outcomes"]["http1"]["divergences"], 0);
    assert_eq!(ok_json["outcomes"]["dns"]["divergences"], 0);

    // Negative control A: tampered embedded bytes -> E_MODULE_BYTES_DRIFT
    let mod_src = fs::read_to_string(
        repo_root().join("verification/gpu-lower/proofs/NobleFullParserRefinement.lean"),
    )
    .expect("read Lean module");
    let bad_bytes = tmp.join("bad_bytes.lean");
    write_file(&bad_bytes, &mod_src.replacen("0x55", "0x54", 1));
    let out_drift = run_gates(&[
        "check-full-parser-refinement",
        "--check",
        "--fuzz",
        "5",
        "--json",
        "--noble-lower",
        lower_s,
        "--module",
        bad_bytes.to_str().expect("utf8"),
    ]);
    assert!(!out_drift.status.success());
    let drift_json: Value = serde_json::from_slice(&out_drift.stdout).expect("valid JSON");
    assert_eq!(drift_json["failures"][0]["code"], "E_MODULE_BYTES_DRIFT");

    // Negative control B: status drift -> E_MODULE_PROOF_STATUS_CHANGED
    let bad_depth = tmp.join("bad_depth.lean");
    write_file(
        &bad_depth,
        &mod_src.replacen(
            "def http1ProofDepth : ParserProofDepth := .observedBytesKAT",
            "def http1ProofDepth : ParserProofDepth := .universalBytesExecution",
            1,
        ),
    );
    let out_depth = run_gates(&[
        "check-full-parser-refinement",
        "--check",
        "--fuzz",
        "5",
        "--json",
        "--noble-lower",
        lower_s,
        "--module",
        bad_depth.to_str().expect("utf8"),
    ]);
    assert!(!out_depth.status.success());
    let depth_json: Value = serde_json::from_slice(&out_depth.stdout).expect("valid JSON");
    assert_eq!(
        depth_json["failures"][0]["code"],
        "E_MODULE_PROOF_STATUS_CHANGED"
    );

    // Negative control C: overstated T1 claim -> E_FULL_PARSER_T1_CLAIM_UNSUPPORTED
    // Tested BOTH with `--check` AND standalone `--strict-release-claim` (soundness fix vs JS!).
    let rel_src = fs::read_to_string(repo_root().join("crates/noble-tools/src/release_bundle.rs"))
        .expect("read release bundle source");
    let bad_rel = tmp.join("bad_rel.rs");
    write_file(
        &bad_rel,
        &rel_src.replace("AUTHENTICATED_BYTES_TIER", "\"T1_NATIVE_BYTES\""),
    );
    for mode_flag in ["--check", "--strict-release-claim"] {
        let out_rel = run_gates(&[
            "check-full-parser-refinement",
            mode_flag,
            "--fuzz",
            "5",
            "--json",
            "--noble-lower",
            lower_s,
            "--release-script",
            bad_rel.to_str().expect("utf8"),
        ]);
        assert!(
            !out_rel.status.success(),
            "{mode_flag} must fail closed on overstated T1 claim"
        );
        let rel_json: Value = serde_json::from_slice(&out_rel.stdout).expect("valid JSON");
        assert_eq!(rel_json["result"], "fail");
        assert_eq!(
            rel_json["failures"][0]["code"],
            "E_FULL_PARSER_T1_CLAIM_UNSUPPORTED"
        );
    }

    // Negative control D: missing release script -> E_RELEASE_SCRIPT_UNREADABLE
    let missing_rel = tmp.join("missing.mjs");
    let out_missing = run_gates(&[
        "check-full-parser-refinement",
        "--check",
        "--fuzz",
        "5",
        "--json",
        "--noble-lower",
        lower_s,
        "--release-script",
        missing_rel.to_str().expect("utf8"),
    ]);
    assert!(!out_missing.status.success());
    let miss_json: Value = serde_json::from_slice(&out_missing.stdout).expect("valid JSON");
    assert_eq!(
        miss_json["failures"][0]["code"],
        "E_RELEASE_SCRIPT_UNREADABLE"
    );

    // Negative control E: missing or tierless transport file MUST fail closed (never default to AUTHENTICATED_BYTES)
    let missing_transport = tmp.join("missing_transport.rs");
    let out_miss_tr = run_gates(&[
        "check-full-parser-refinement",
        "--check",
        "--fuzz",
        "5",
        "--json",
        "--noble-lower",
        lower_s,
        "--transport-script",
        missing_transport.to_str().expect("utf8"),
    ]);
    assert!(
        !out_miss_tr.status.success(),
        "missing transport file must fail closed"
    );
    let miss_tr_json: Value = serde_json::from_slice(&out_miss_tr.stdout).expect("valid JSON");
    assert_eq!(miss_tr_json["result"], "fail");
    assert!(miss_tr_json["failures"][0]["message"]
        .as_str()
        .unwrap_or("")
        .contains("E_TRANSPORT_SCRIPT_UNREADABLE"));

    let bad_transport = tmp.join("corrupt_transport.rs");
    write_file(
        &bad_transport,
        "// corrupted transport without tier constant\n",
    );
    let out_bad_tr = run_gates(&[
        "check-full-parser-refinement",
        "--check",
        "--fuzz",
        "5",
        "--json",
        "--noble-lower",
        lower_s,
        "--transport-script",
        bad_transport.to_str().expect("utf8"),
    ]);
    assert!(
        !out_bad_tr.status.success(),
        "corrupted transport file without AUTHENTICATED_BYTES_TIER must fail closed"
    );
    let bad_tr_json: Value = serde_json::from_slice(&out_bad_tr.stdout).expect("valid JSON");
    assert_eq!(bad_tr_json["result"], "fail");
    assert!(bad_tr_json["failures"][0]["message"]
        .as_str()
        .unwrap_or("")
        .contains("E_TRANSPORT_TIER_MISSING"));

    let _ = fs::remove_dir_all(&tmp);
}

// ============================================================================
// 5. verify-release-claims: frozen dossier controls + tamper + live E2E
// ============================================================================

#[test]
fn verify_release_claims_dossier_tamper_and_schema_controls() {
    let root = repo_root();
    let nvme_rel = "tools/noble-spec-dossier/dossiers/r5-nvme-queue-behavioral.v2.json";
    let ok = verify_frozen_dossier_file(
        &root,
        nvme_rel,
        "noble-frozen-spec-dossier-artifact/v2",
        "cbb80cca9347b220a33606cfdf9390f16c19405f34b5699667fc465fd5a2d1e8",
        "c6ddf13168995553b55ae51849b2ed0fefacbdfde633349144968942e61e3d5d",
        "47fca442e661624dec3463cad5589734e4177e0ce73fccc0d32692d0b2361b01",
        "e9c879bbe3bf1d63deaa09833150caff745ad702b8083b63b2db3401d2106fae",
    )
    .expect("committed NVMe v2 dossier must verify");
    assert_eq!(ok.dual_spec_cases, 2007);
    assert_eq!(ok.mutation_kill_rate, 1);

    let raw = fs::read_to_string(root.join(nvme_rel)).expect("read nvme dossier");
    let tmp = make_temp_dir("vrc-tamper");

    // 5a. Corrupted JSON
    write_file(&tmp.join("corrupt.json"), "{ invalid");
    assert!(verify_frozen_dossier_file(
        &tmp,
        "corrupt.json",
        "noble-frozen-spec-dossier-artifact/v2",
        &ok.dossier_blake3,
        &ok.spec_id,
        &ok.contract_id,
        &ok.abi_id,
    )
    .is_err());

    // 5b. Unsupported artifact schema
    let mut v_schema: Value = serde_json::from_str(&raw).expect("parse");
    v_schema["schema"] = Value::String("noble-frozen-spec-dossier-artifact/v99".to_string());
    write_file(
        &tmp.join("bad_schema.json"),
        &serde_json::to_string(&v_schema).expect("ser"),
    );
    assert!(verify_frozen_dossier_file(
        &tmp,
        "bad_schema.json",
        "noble-frozen-spec-dossier-artifact/v2",
        &ok.dossier_blake3,
        &ok.spec_id,
        &ok.contract_id,
        &ok.abi_id,
    )
    .is_err());

    // 5c. Tampered dossier content without updating dossier_blake3
    let mut v_tamper: Value = serde_json::from_str(&raw).expect("parse");
    v_tamper["dossier"]["title"] = Value::String("TAMPERED TITLE".to_string());
    write_file(
        &tmp.join("tampered.json"),
        &serde_json::to_string(&v_tamper).expect("ser"),
    );
    assert!(verify_frozen_dossier_file(
        &tmp,
        "tampered.json",
        "noble-frozen-spec-dossier-artifact/v2",
        &ok.dossier_blake3,
        &ok.spec_id,
        &ok.contract_id,
        &ok.abi_id,
    )
    .is_err());

    // 5d. Surviving mutant (kill_rate < 1)
    let mut v_mut: Value = serde_json::from_str(&raw).expect("parse");
    v_mut["dossier"]["mutation_kill_summary"]["kill_rate"] = serde_json::json!(0.5);
    write_file(
        &tmp.join("mutant.json"),
        &serde_json::to_string(&v_mut).expect("ser"),
    );
    assert!(verify_frozen_dossier_file(
        &tmp,
        "mutant.json",
        "noble-frozen-spec-dossier-artifact/v2",
        &ok.dossier_blake3,
        &ok.spec_id,
        &ok.contract_id,
        &ok.abi_id,
    )
    .is_err());

    // 5e. Nonexistent explicit binary fails closed (soundness fix vs JS fallback)
    let out_bad_bin = run_gates(&[
        "verify-release-claims",
        "--check-only",
        "--noble-pcc",
        "/nonexistent/noble-pcc",
    ]);
    assert!(!out_bad_bin.status.success());

    // 5f. Missing receipts/dossiers in synthetic repo root fails closed
    let out_empty = run_gates(&[
        "verify-release-claims",
        "--check-only",
        "--repo-root",
        tmp.to_str().expect("utf8"),
    ]);
    assert!(!out_empty.status.success());

    // 5g. Live end-to-end check (NEVER silently skip if required binaries are missing!)
    let pcc = require_tool("noble-pcc");
    let lower = require_tool("noble-lower");
    let out_live = run_gates(&[
        "verify-release-claims",
        "--check-only",
        "--noble-pcc",
        pcc.to_str().expect("utf8"),
        "--noble-lower",
        lower.to_str().expect("utf8"),
    ]);
    assert!(
        out_live.status.success(),
        "stderr={}",
        String::from_utf8_lossy(&out_live.stderr)
    );
    let parsed: Value = serde_json::from_slice(&out_live.stdout).expect("valid JSON");
    assert_eq!(parsed["status"], "passed");
    assert_eq!(parsed["mode"], "check-only");
    assert_eq!(parsed["stage2_claim_counts"]["total"], 10);
    assert_eq!(parsed["stage2_claim_counts"]["joined_kernels"], 2);

    let _ = fs::remove_dir_all(&tmp);
}

// ============================================================================
// 6. mjs-ratchet ceiling & website closure verification
// ============================================================================

#[test]
fn mjs_ratchet_enforces_website_closure_ceiling() {
    assert_eq!(DEFAULT_MJS_CEILING, 0);
    let at_ceiling: Vec<String> = Vec::new();
    assert!(check_mjs_count(&at_ceiling, DEFAULT_MJS_CEILING).is_ok());

    let over = vec!["scripts/forbidden.mjs".to_string()];
    let err = check_mjs_count(&over, DEFAULT_MJS_CEILING).expect_err("must reject above ceiling");
    assert!(err.contains("E_MJS_RATCHET_EXCEEDED"));

    // Closure enforcement rejects non-website .mjs even when count <= ceiling
    let allowed: BTreeSet<String> = ["tools/site.mjs".to_string()].into_iter().collect();
    let bad = vec![
        "tools/site.mjs".to_string(),
        "tools/noble-spec-dossier/blake3.mjs".to_string(),
    ];
    let err_closure = check_mjs_against_closure(&bad, &allowed, 2)
        .expect_err("must reject non-website .mjs outside closure");
    assert!(err_closure.contains("E_MJS_OUTSIDE_WEBSITE_CLOSURE"));

    // Empty closure rejects any .mjs file even when explicit ceiling allows it
    let empty_allowed: BTreeSet<String> = BTreeSet::new();
    let err_empty = check_mjs_against_closure(&over, &empty_allowed, 1)
        .expect_err("must reject any .mjs under empty closure");
    assert!(err_empty.contains("E_MJS_OUTSIDE_WEBSITE_CLOSURE"));

    // Fixture closure loader controls: valid non-empty, tampered total mismatch, missing summary
    let tmp = make_temp_dir("mjs-closure");
    let valid_closure = tmp.join("valid-closure.json");
    write_file(
        &valid_closure,
        r#"{"schema":"noble-website-js-closure/v1","summary":{"total_mjs_files":1},"files":[{"path":"tools/site.mjs"}]}"#,
    );
    let loaded =
        load_website_closure_paths(&valid_closure).expect("valid non-empty closure must load");
    assert_eq!(loaded, allowed);

    let mismatch_closure = tmp.join("mismatch-closure.json");
    write_file(
        &mismatch_closure,
        r#"{"schema":"noble-website-js-closure/v1","summary":{"total_mjs_files":2},"files":[{"path":"tools/site.mjs"}]}"#,
    );
    let err_mismatch = load_website_closure_paths(&mismatch_closure)
        .expect_err("tampered total_mjs_files must fail closed");
    assert!(err_mismatch.contains("E_MJS_CLOSURE_SCHEMA"));

    let missing_summary = tmp.join("missing-summary.json");
    write_file(
        &missing_summary,
        r#"{"schema":"noble-website-js-closure/v1","files":[]}"#,
    );
    let err_missing = load_website_closure_paths(&missing_summary)
        .expect_err("missing summary.total_mjs_files must fail closed");
    assert!(err_missing.contains("E_MJS_CLOSURE_SCHEMA"));
    let _ = fs::remove_dir_all(&tmp);

    // Live repository check: zero tracked .mjs files under zero-headroom ceiling 0
    let out = run_gates(&["mjs-ratchet"]);
    assert!(
        out.status.success(),
        "live mjs-ratchet failed: stderr={}",
        String::from_utf8_lossy(&out.stderr)
    );
    let live: Value = serde_json::from_slice(&out.stdout).expect("valid JSON");
    assert_eq!(live["tracked_mjs_count"], 0);
    assert_eq!(live["ceiling"], 0);
    assert_eq!(live["headroom"], 0);
    assert_eq!(live["website_closure_verified"], true);
    assert_eq!(live["website_closure_size"], 0);
}
