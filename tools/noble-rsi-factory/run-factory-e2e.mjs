#!/usr/bin/env bun
/**
 * Live End-to-End Lattice RSI Factory Campaign & Fail-Closed Negative Control Suite.
 *
 * Validates `workflows/noble-rsi-factory.ncl` with `nickel typecheck`, imports it
 * into a fresh Lattice data dir, runs `lattice authority inspect`, and executes
 * 4 LIVE `lattice run noble-rsi-factory --allow-local-effects` campaigns:
 *   1. Positive Promotion: Wave 16 `noble_poly1305_fast` over Wave 15 `noble_poly1305_mac`
 *   2. Negative Control 1: 1-bit buggy candidate -> killed in Stage 1 (`fast-kill`, <50 ms)
 *   3. Negative Control 2: 64 B alignment precondition -> killed in Stage 2 (`E_SUBSUMPTION_STRONGER_PRECONDITION`)
 *   4. Negative Control 3: Slower candidate -> killed in Stage 3 (`E_RSI_NO_SPEEDUP`)
 *
 * Usage:
 *   bun tools/noble-rsi-factory/run-factory-e2e.mjs [--record-ledger] [--out-json <PATH>]
 */

import assert from "node:assert/strict";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { spawnSync } from "node:child_process";

import { FACTORY_DIR, parseCliArgs, REPO_ROOT } from "./lib.mjs";

const args = parseCliArgs(process.argv.slice(2));
const recordLedger = Boolean(args["record-ledger"]);
const outJsonPath = args["out-json"] ? path.resolve(args["out-json"]) : null;

function resolveBin(name, envKey, fallbacks) {
  if (process.env[envKey] && fs.existsSync(process.env[envKey])) {
    return process.env[envKey];
  }
  const w = spawnSync("which", [name], { encoding: "utf8" });
  if (w.status === 0 && w.stdout.trim()) return w.stdout.trim();
  for (const fb of fallbacks) {
    if (fs.existsSync(fb)) return fb;
  }
  throw new Error(`Required binary '${name}' not found (checked ${envKey}, PATH, fallbacks)`);
}

const latticeBin = resolveBin("lattice", "NOBLE_LATTICE_BIN", [
  path.join(os.homedir(), ".local", "bin", "lattice"),
  "/run/current-system/sw/bin/lattice",
]);
const nickelBin = resolveBin("nickel", "NOBLE_NICKEL_BIN", [
  "/nix/store/pac5iqpjwzikq5gagg3vp3bcr6fj6ahh-nickel-1.18.0/bin/nickel",
  "/nix/store/ck3a4k9az87z5rjwgy8nmpcs34xp9cc5-nickel-lang-rev-fixup-1.17.0/bin/nickel",
  "/run/current-system/sw/bin/nickel",
]);
const bunBin = resolveBin("bun", "NOBLE_BUN_BIN", [
  "/nix/store/ffgyf7g2n4gbhi1zgbcphssivfah1c4s-bun-1.3.10/bin/bun",
  process.execPath,
]);

const workflowRel = "workflows/noble-rsi-factory.ncl";
const workflowAbs = path.join(REPO_ROOT, workflowRel);

// 1. Validate Nickel DAG schema & export
const tc = spawnSync(nickelBin, ["typecheck", workflowAbs], { encoding: "utf8" });
assert.equal(tc.status, 0, `nickel typecheck failed:\n${tc.stdout}\n${tc.stderr}`);
const exp = spawnSync(nickelBin, ["export", workflowAbs], { encoding: "utf8" });
assert.equal(exp.status, 0, `nickel export failed:\n${exp.stdout}\n${exp.stderr}`);
const workflowJson = JSON.parse(exp.stdout);
assert.equal(workflowJson.meta.name, "noble-rsi-factory");
assert.ok(workflowJson.configs.some((c) => c.kind === "condition"), "DAG must include native Condition nodes");
assert.ok(workflowJson.configs.some((c) => c.kind === "merge"), "DAG must include native Merge node");

const tmpRoot = fs.mkdtempSync(path.join(os.tmpdir(), "noble-rsi-factory-e2e-"));
try {
  const lConfig = path.join(tmpRoot, "lattice-config.ncl");
  const lData = path.join(tmpRoot, "lattice-data");

  const initRes = spawnSync(latticeBin, ["--config", lConfig, "--data-dir", lData, "--init"], {
    encoding: "utf8",
  });
  assert.equal(initRes.status, 0, `lattice --init failed: ${initRes.stdout}\n${initRes.stderr}`);

  const impRes = spawnSync(
    latticeBin,
    ["--config", lConfig, "--data-dir", lData, "import", workflowAbs],
    { encoding: "utf8" },
  );
  assert.equal(impRes.status, 0, `lattice import failed: ${impRes.stdout}\n${impRes.stderr}`);

  const authRes = spawnSync(
    latticeBin,
    ["--config", lConfig, "--data-dir", lData, "authority", "inspect", "noble-rsi-factory"],
    { encoding: "utf8" },
  );
  assert.equal(authRes.status, 0, `lattice authority inspect failed: ${authRes.stdout}\n${authRes.stderr}`);
  const authority = JSON.parse(authRes.stdout);
  assert.equal(authority.schema, "lattice.standalone-effect-authority.v1");

  function runCampaign(tag, { baseline, candidate, ledgerPath }) {
    const outDir = path.join(tmpRoot, `run-${tag}`, "out");
    const slotDir = path.join(tmpRoot, `run-${tag}`, "slot");
    fs.mkdirSync(outDir, { recursive: true });
    const runRes = spawnSync(
      latticeBin,
      [
        "--config", lConfig,
        "--data-dir", lData,
        "run", "noble-rsi-factory",
        "--allow-local-effects",
        "--output", "json",
      ],
      {
        cwd: REPO_ROOT,
        encoding: "utf8",
        env: {
          ...process.env,
          NOBLE_REPO_ROOT: REPO_ROOT,
          NOBLE_BUN_BIN: bunBin,
          NOBLE_RSI_OUT_DIR: outDir,
          NOBLE_RSI_SLOT_DIR: slotDir,
          NOBLE_RSI_LEDGER_PATH: ledgerPath,
          NOBLE_RSI_BASELINE: baseline,
          NOBLE_RSI_CANDIDATE: candidate,
        },
      },
    );
    const verdictPath = path.join(outDir, "verdict.json");
    assert.ok(fs.existsSync(verdictPath), `[${tag}] verdict.json missing (stdout=${runRes.stdout}, stderr=${runRes.stderr})`);
    const verdict = JSON.parse(fs.readFileSync(verdictPath, "utf8"));
    const slotInstalled = fs.existsSync(path.join(slotDir, "active", "noble_poly1305_mac.npkg"));
    return {
      tag,
      lattice_exit: runRes.status,
      lattice_stdout: runRes.stdout.trim(),
      slot_installed: slotInstalled,
      verdict,
    };
  }

  // Campaign 1: LIVE positive promotion (Wave 16 noble_poly1305_fast over Wave 15 noble_poly1305_mac)
  const trackedLedger = path.join(FACTORY_DIR, "ledger.jsonl");
  const posLedger = recordLedger ? trackedLedger : path.join(tmpRoot, "pos-ledger.jsonl");
  if (recordLedger && fs.existsSync(trackedLedger)) {
    fs.unlinkSync(trackedLedger);
  }
  const pos = runCampaign("positive-w16-promote", {
    baseline: "wave15_poly1305_mac",
    candidate: "wave16_poly1305_fast",
    ledgerPath: posLedger,
  });
  assert.equal(pos.lattice_exit, 0, `Positive promotion failed: ${JSON.stringify(pos, null, 2)}`);
  assert.equal(pos.verdict.promoted, true);
  assert.equal(pos.verdict.status, "PROMOTED");
  assert.equal(pos.verdict.code, "OK");
  assert.equal(pos.slot_installed, true);
  assert.equal(pos.verdict.stage1_fast_kill.passed, true);
  assert.equal(pos.verdict.stage1_fast_kill.mismatches, 0);
  assert.equal(pos.verdict.stage1_fast_kill.sigsegv, 0);
  assert.equal(pos.verdict.stage1_fast_kill.callee_saved_clobbers, 0);
  assert.equal(pos.verdict.stage1_fast_kill.canary_violations, 0);
  assert.ok(pos.verdict.stage1_fast_kill.fast_kill_elapsed_ms < 50.0, "Stage 1 fast-kill should complete in <50ms");
  assert.equal(pos.verdict.stage2_verify_and_subsume.passed, true);
  assert.equal(pos.verdict.stage2_verify_and_subsume.unverified_text_bytes, 0);
  assert.equal(pos.verdict.stage2_verify_and_subsume.wx_clean, true);
  assert.equal(pos.verdict.stage3_zen5_bench.speedup_ok, true);
  assert.equal(pos.verdict.stage3_zen5_bench.stack_ok, true);
  assert.equal(pos.verdict.stage3_zen5_bench.candidate_size_bytes, 454);
  assert.equal(pos.verdict.stage3_zen5_bench.baseline_size_bytes, 3198);
  assert.equal(pos.verdict.stage3_zen5_bench.candidate_stack_bytes, 72);
  assert.equal(pos.verdict.stage3_zen5_bench.baseline_stack_bytes, 256);
  assert.equal(pos.verdict.stage4_sqlite_catalog.sqlite3_executed, true);
  assert.match(pos.verdict.stage4_sqlite_catalog.query_output, /noble_poly1305_mac\s+454\s+72/);
  console.log(
    `[PASS 1/4] Positive Promotion (Wave 16 over Wave 15): promoted=true, ` +
      `fast_kill=${pos.verdict.stage1_fast_kill.fast_kill_elapsed_ms.toFixed(2)}ms, ` +
      `bench=${pos.verdict.stage3_zen5_bench.baseline_median_ns}ns -> ${pos.verdict.stage3_zen5_bench.candidate_median_ns}ns ` +
      `(${pos.verdict.stage3_zen5_bench.speedup_x.toFixed(2)}x), stack=256B->72B, size=3198B->454B`,
  );

  // Campaign 2: Negative Control 1 — 1-bit buggy candidate killed in Stage 1 (<50ms)
  const neg1Ledger = path.join(tmpRoot, "neg1-ledger.jsonl");
  const neg1 = runCampaign("neg1-1bit-bug", {
    baseline: "wave15_poly1305_mac",
    candidate: "neg_1bit_bug",
    ledgerPath: neg1Ledger,
  });
  assert.notEqual(neg1.lattice_exit, 0, "Negative Control 1 must fail closed");
  assert.equal(neg1.verdict.promoted, false);
  assert.equal(neg1.verdict.killed_at_stage, 1);
  assert.equal(neg1.verdict.code, "E_RSI_FAST_KILL_MISMATCH");
  assert.equal(neg1.verdict.stage2_verify_and_subsume, null, "Stage 2 must NOT run after Stage 1 fast-kill");
  assert.equal(neg1.verdict.stage3_zen5_bench, null, "Stage 3 must NOT run after Stage 1 fast-kill");
  assert.equal(neg1.slot_installed, false);
  assert.equal(fs.existsSync(neg1Ledger), false, "Ledger must NOT be written on Stage 1 kill");
  assert.ok(neg1.verdict.stage1_fast_kill.fast_kill_elapsed_ms < 50.0);
  console.log(
    `[PASS 2/4] Negative Control 1 (1-bit bug): killed_at_stage=1, code=${neg1.verdict.code}, ` +
      `elapsed=${neg1.verdict.stage1_fast_kill.fast_kill_elapsed_ms.toFixed(3)}ms, promoted=false`,
  );

  // Campaign 3: Negative Control 2 — Stronger precondition (64B alignment vs 1B) killed in Stage 2
  const neg2Ledger = path.join(tmpRoot, "neg2-ledger.jsonl");
  const neg2 = runCampaign("neg2-stronger-precond", {
    baseline: "wave15_poly1305_mac",
    candidate: "neg_stronger_precond_64b",
    ledgerPath: neg2Ledger,
  });
  assert.notEqual(neg2.lattice_exit, 0, "Negative Control 2 must fail closed");
  assert.equal(neg2.verdict.promoted, false);
  assert.equal(neg2.verdict.killed_at_stage, 2);
  assert.equal(neg2.verdict.code, "E_SUBSUMPTION_STRONGER_PRECONDITION");
  assert.equal(neg2.verdict.stage1_fast_kill.passed, true);
  assert.equal(neg2.verdict.stage2_verify_and_subsume.passed, false);
  assert.equal(neg2.verdict.stage3_zen5_bench.skipped, true);
  assert.equal(neg2.slot_installed, false);
  assert.equal(fs.existsSync(neg2Ledger), false, "Ledger must NOT be written on Stage 2 kill");
  console.log(
    `[PASS 3/4] Negative Control 2 (64B alignment): killed_at_stage=2, code=${neg2.verdict.code}, promoted=false`,
  );

  // Campaign 4: Negative Control 3 — Slower candidate (Wave 15 vs Wave 16 baseline) killed in Stage 3
  const neg3Ledger = path.join(tmpRoot, "neg3-ledger.jsonl");
  const neg3 = runCampaign("neg3-slower-candidate", {
    baseline: "wave16_poly1305_fast",
    candidate: "wave15_poly1305_mac",
    ledgerPath: neg3Ledger,
  });
  assert.notEqual(neg3.lattice_exit, 0, "Negative Control 3 must fail closed");
  assert.equal(neg3.verdict.promoted, false);
  assert.equal(neg3.verdict.killed_at_stage, 3);
  assert.equal(neg3.verdict.code, "E_RSI_NO_SPEEDUP");
  assert.equal(neg3.verdict.stage1_fast_kill.passed, true);
  assert.equal(neg3.verdict.stage2_verify_and_subsume.passed, true);
  assert.equal(neg3.verdict.stage3_zen5_bench.passed, false);
  assert.equal(neg3.verdict.stage3_zen5_bench.pareto.speedup_ok, false);
  assert.equal(neg3.slot_installed, false);
  assert.equal(fs.existsSync(neg3Ledger), false, "Ledger must NOT be written on Stage 3 kill");
  console.log(
    `[PASS 4/4] Negative Control 3 (slower candidate): killed_at_stage=3, code=${neg3.verdict.code}, ` +
      `bench=${neg3.verdict.stage3_zen5_bench.pareto.baseline_median_ns}ns -> ${neg3.verdict.stage3_zen5_bench.pareto.candidate_median_ns}ns, promoted=false`,
  );

  const summary = {
    schema: "noble-rsi-factory-e2e-receipt/v1",
    workflow: workflowRel,
    workflow_revision: authority.workflow_revision,
    all_passed: true,
    positive_promotion: pos.verdict,
    negative_controls: {
      neg1_1bit_bug: neg1.verdict,
      neg2_stronger_precond_64b: neg2.verdict,
      neg3_slower_candidate: neg3.verdict,
    },
  };

  if (outJsonPath) {
    fs.mkdirSync(path.dirname(outJsonPath), { recursive: true });
    fs.writeFileSync(outJsonPath, JSON.stringify(summary, null, 2) + "\n");
  }
  console.log("\n[ALL PASS] Noble RSI Factory Lattice DAG: 1/1 live promotion + 3/3 fail-closed negative controls PASSED.");
} finally {
  fs.rmSync(tmpRoot, { recursive: true, force: true });
}
