#![forbid(unsafe_code)]
//! E2E integration tests for ChaosControl-backed pre-proof DST falsification,
//! deterministic fault injection, and delta-debugging counterexample shrinking.

use std::process::Command;

use noble_chaoscontrol_dst::preflight_shrink::{
    generate_fault_schedule, run_fault_schedule, run_preflight_dst_campaign,
    verify_schedule_replay_bit_identical, PreflightDstConfig, PreflightFaultKind,
    PreflightInvariantViolation, PreflightScenarioMode, ALL_FAULT_CLASS_NAMES,
    PREFLIGHT_RECEIPT_SCHEMA,
};
use serde_json::Value;

#[test]
fn honest_production_model_passes_1000_plus_seeded_fault_runs() {
    let config = PreflightDstConfig::honest(1, 1_024, 18);
    let receipt = run_preflight_dst_campaign(&config);

    assert_eq!(receipt.schema, PREFLIGHT_RECEIPT_SCHEMA);
    assert_eq!(receipt.scenario_mode, "none");
    assert_eq!(receipt.seed_start, 1);
    assert_eq!(receipt.num_seeds, 1_024);
    assert_eq!(receipt.runs_executed, 1_024);
    assert!(
        receipt.passed,
        "HonestProductionModel MUST pass >= 1,000 fault-injected seeds: {receipt:?}"
    );
    assert!(
        receipt.replay_bit_identical,
        "HonestProductionModel MUST replay bit-identically"
    );
    assert!(receipt.first_failure.is_none());

    // Mandatory honest non-exhaustiveness boundary fields.
    assert!(!receipt.exhaustive, "DST MUST declare exhaustive: false");
    assert!(
        !receipt.replaces_lean_proofs,
        "DST MUST declare replaces_lean_proofs: false"
    );
    assert!(
        !receipt.replaces_verus_proofs,
        "DST MUST declare replaces_verus_proofs: false"
    );

    // Every single fault class must be exercised across the campaign.
    assert_eq!(receipt.fault_classes_exercised.len(), ALL_FAULT_CLASS_NAMES.len());
    for fault_name in ALL_FAULT_CLASS_NAMES {
        let count = receipt
            .fault_classes_exercised
            .get(fault_name)
            .copied()
            .unwrap_or(0);
        assert!(
            count >= 1_024,
            "expected fault class `{fault_name}` to be exercised >= 1,024 times, got {count}"
        );
    }

    // Paired campaign determinism check on a slice of seeds.
    let slice_cfg = PreflightDstConfig::honest(777, 16, 24);
    let r1 = run_preflight_dst_campaign(&slice_cfg);
    let r2 = run_preflight_dst_campaign(&slice_cfg);
    assert_eq!(r1, r2, "identical campaign config MUST produce bit-identical receipts");
}

#[test]
fn planted_torn_write_no_fsync_bug_fails_closed_and_shrinks_strictly() {
    let config = PreflightDstConfig {
        seed_start: 42,
        num_seeds: 32,
        steps_per_seed: 32,
        scenario_mode: PreflightScenarioMode::PlantedTornWriteNoFsyncBug,
    };
    let receipt = run_preflight_dst_campaign(&config);

    assert_eq!(receipt.schema, PREFLIGHT_RECEIPT_SCHEMA);
    assert_eq!(receipt.scenario_mode, "torn-write");
    assert!(!receipt.passed, "PlantedTornWriteNoFsyncBug MUST fail closed");
    assert!(
        receipt.replay_bit_identical,
        "PlantedTornWriteNoFsyncBug failure + shrunk counterexample MUST replay bit-identically"
    );
    assert!(!receipt.exhaustive);
    assert!(!receipt.replaces_lean_proofs);
    assert!(!receipt.replaces_verus_proofs);

    let shrunk = receipt
        .first_failure
        .as_ref()
        .expect("PlantedTornWriteNoFsyncBug MUST populate first_failure");
    assert_eq!(
        shrunk.violation,
        PreflightInvariantViolation::TornWriteSilentCorruption
    );
    assert_eq!(
        shrunk.failure_code,
        PreflightInvariantViolation::TornWriteSilentCorruption.error_code()
    );
    assert_eq!(shrunk.original_len, 32);
    assert!(
        shrunk.shrunk_len < shrunk.original_len,
        "counterexample shrinker MUST strictly shrink schedule: shrunk={} vs original={}",
        shrunk.shrunk_len,
        shrunk.original_len
    );
    assert_eq!(
        shrunk.shrunk_len, 1,
        "single-op torn-write bug MUST shrink all the way down to 1 minimal op"
    );
    assert!(matches!(
        shrunk.minimal_schedule[0].fault,
        PreflightFaultKind::TornDiskWrite { .. }
    ));

    // Re-running the shrunk schedule independently MUST reproduce the exact same failure code
    // and bit-identical trace digest.
    let repro_a = run_fault_schedule(
        shrunk.seed,
        &shrunk.minimal_schedule,
        PreflightScenarioMode::PlantedTornWriteNoFsyncBug,
    );
    let repro_b = run_fault_schedule(
        shrunk.seed,
        &shrunk.minimal_schedule,
        PreflightScenarioMode::PlantedTornWriteNoFsyncBug,
    );
    assert_eq!(repro_a, repro_b);
    assert!(!repro_a.passed);
    assert_eq!(
        repro_a.violation,
        Some(PreflightInvariantViolation::TornWriteSilentCorruption)
    );
    assert_eq!(repro_a.failure_code.as_deref(), Some(shrunk.failure_code.as_str()));
    assert_eq!(repro_a.trace_blake3, shrunk.minimal_schedule_trace_blake3);

    // Same shrunk schedule MUST pass cleanly under HonestProductionModel!
    let honest_repro = run_fault_schedule(
        shrunk.seed,
        &shrunk.minimal_schedule,
        PreflightScenarioMode::HonestProductionModel,
    );
    assert!(
        honest_repro.passed,
        "HonestProductionModel MUST survive the torn-write counterexample cleanly"
    );
}

#[test]
fn planted_missing_tlb_flush_bug_fails_closed_and_shrinks_strictly() {
    let config = PreflightDstConfig {
        seed_start: 100,
        num_seeds: 32,
        steps_per_seed: 36,
        scenario_mode: PreflightScenarioMode::PlantedMissingTlbFlushBug,
    };
    let receipt = run_preflight_dst_campaign(&config);

    assert_eq!(receipt.schema, PREFLIGHT_RECEIPT_SCHEMA);
    assert_eq!(receipt.scenario_mode, "unflushed-tlb");
    assert!(!receipt.passed, "PlantedMissingTlbFlushBug MUST fail closed");
    assert!(
        receipt.replay_bit_identical,
        "PlantedMissingTlbFlushBug failure + shrunk counterexample MUST replay bit-identically"
    );
    assert!(!receipt.exhaustive);
    assert!(!receipt.replaces_lean_proofs);
    assert!(!receipt.replaces_verus_proofs);

    let shrunk = receipt
        .first_failure
        .as_ref()
        .expect("PlantedMissingTlbFlushBug MUST populate first_failure");
    assert_eq!(
        shrunk.violation,
        PreflightInvariantViolation::UnflushedTlbStaleRxExecution
    );
    assert_eq!(
        shrunk.failure_code,
        PreflightInvariantViolation::UnflushedTlbStaleRxExecution.error_code()
    );
    assert_eq!(shrunk.original_len, 36);
    assert!(
        shrunk.shrunk_len < shrunk.original_len,
        "counterexample shrinker MUST strictly shrink schedule: shrunk={} vs original={}",
        shrunk.shrunk_len,
        shrunk.original_len
    );
    assert_eq!(
        shrunk.shrunk_len, 1,
        "single-op missing-TLB-flush bug MUST shrink all the way down to 1 minimal op"
    );
    assert_eq!(
        shrunk.minimal_schedule[0].fault,
        PreflightFaultKind::MidHotswapPowerLoss
    );

    // Re-running the shrunk schedule independently MUST reproduce the exact same failure code
    // and bit-identical trace digest.
    let repro = run_fault_schedule(
        shrunk.seed,
        &shrunk.minimal_schedule,
        PreflightScenarioMode::PlantedMissingTlbFlushBug,
    );
    assert!(!repro.passed);
    assert_eq!(
        repro.violation,
        Some(PreflightInvariantViolation::UnflushedTlbStaleRxExecution)
    );
    assert_eq!(repro.failure_code.as_deref(), Some(shrunk.failure_code.as_str()));
    assert_eq!(repro.trace_blake3, shrunk.minimal_schedule_trace_blake3);
    assert!(verify_schedule_replay_bit_identical(
        shrunk.seed,
        &shrunk.minimal_schedule,
        PreflightScenarioMode::PlantedMissingTlbFlushBug
    ));

    // Same shrunk schedule MUST pass cleanly under HonestProductionModel!
    let honest_repro = run_fault_schedule(
        shrunk.seed,
        &shrunk.minimal_schedule,
        PreflightScenarioMode::HonestProductionModel,
    );
    assert!(
        honest_repro.passed,
        "HonestProductionModel MUST survive the mid-hotswap counterexample cleanly"
    );
}

#[test]
fn schedule_generator_is_deterministic_and_handles_long_volume_rotations() {
    let sched_a = generate_fault_schedule(9001, 140);
    let sched_b = generate_fault_schedule(9001, 140);
    assert_eq!(sched_a, sched_b);
    assert_eq!(sched_a.len(), 140);

    // Long schedule forces deterministic CAFS volume rotation (> CAFS_MAX_ENTRIES = 64).
    let outcome = run_fault_schedule(9001, &sched_a, PreflightScenarioMode::HonestProductionModel);
    assert!(outcome.passed, "long 140-step schedule MUST pass cleanly: {outcome:?}");
    assert_eq!(outcome.ops_executed, 140);
    assert!(verify_schedule_replay_bit_identical(
        9001,
        &sched_a,
        PreflightScenarioMode::HonestProductionModel
    ));
}

#[test]
fn cli_smoke_preflight_dst_honest_and_planted_bug_json() {
    let ctl_bin = env!("CARGO_BIN_EXE_noble-dst-ctl");

    // 1. Clean honest production model CLI smoke test (`--seeds 64 --json`).
    let clean = Command::new(ctl_bin)
        .args(["preflight-dst", "--seeds", "64", "--json"])
        .output()
        .expect("spawn noble-dst-ctl preflight-dst");
    assert!(
        clean.status.success(),
        "clean preflight-dst CLI failed: stderr={}",
        String::from_utf8_lossy(&clean.stderr)
    );
    let clean_json: Value = serde_json::from_slice(&clean.stdout)
        .expect("clean preflight-dst stdout MUST be valid JSON");
    assert_eq!(
        clean_json.get("schema").and_then(Value::as_str),
        Some(PREFLIGHT_RECEIPT_SCHEMA)
    );
    assert_eq!(clean_json.get("passed").and_then(Value::as_bool), Some(true));
    assert_eq!(clean_json.get("runs_executed").and_then(Value::as_u64), Some(64));
    assert_eq!(
        clean_json.get("replay_bit_identical").and_then(Value::as_bool),
        Some(true)
    );
    assert_eq!(clean_json.get("exhaustive").and_then(Value::as_bool), Some(false));
    assert_eq!(
        clean_json.get("replaces_lean_proofs").and_then(Value::as_bool),
        Some(false)
    );
    assert_eq!(
        clean_json.get("replaces_verus_proofs").and_then(Value::as_bool),
        Some(false)
    );
    assert!(clean_json.get("first_failure").is_some_and(Value::is_null));

    // 2. Planted-bug negative control CLI smoke test: MUST exit non-zero and still emit valid
    //    JSON with shrunk counterexample.
    let neg = Command::new(ctl_bin)
        .args([
            "preflight-dst",
            "--seeds",
            "8",
            "--seed-start",
            "11",
            "--steps",
            "24",
            "--planted-bug",
            "unflushed-tlb",
            "--json",
        ])
        .output()
        .expect("spawn noble-dst-ctl preflight-dst neg control");
    assert!(
        !neg.status.success(),
        "planted-bug preflight-dst CLI MUST exit non-zero"
    );
    let neg_json: Value = serde_json::from_slice(&neg.stdout)
        .expect("planted-bug preflight-dst stdout MUST emit structured JSON receipt");
    assert_eq!(neg_json.get("passed").and_then(Value::as_bool), Some(false));
    assert_eq!(
        neg_json.get("replay_bit_identical").and_then(Value::as_bool),
        Some(true)
    );
    let fail_obj = neg_json
        .get("first_failure")
        .and_then(Value::as_object)
        .expect("planted-bug JSON MUST include first_failure object");
    assert_eq!(
        fail_obj.get("failure_code").and_then(Value::as_str),
        Some("E_DST_UNFLUSHED_TLB_STALE_RX")
    );
    let orig_len = fail_obj
        .get("original_len")
        .and_then(Value::as_u64)
        .unwrap_or(0);
    let shrunk_len = fail_obj
        .get("shrunk_len")
        .and_then(Value::as_u64)
        .unwrap_or(u64::MAX);
    assert!(
        shrunk_len < orig_len,
        "CLI planted bug MUST shrink strictly: {shrunk_len} < {orig_len}"
    );
}
