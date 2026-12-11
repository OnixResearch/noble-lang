#!/usr/bin/env bun
/**
 * Live End-to-End Autonomous Multi-Round RSI Campaign Runner (`workflows/noble-rsi-campaign.ncl`).
 *
 * Validates `workflows/noble-rsi-campaign.ncl` with `nickel typecheck` + `nickel export`,
 * imports it into a fresh Lattice data dir, runs `lattice authority inspect`, and executes
 * LIVE `lattice run noble-rsi-campaign --allow-local-effects --output json`:
 *   - Round 1: Proposes & establishes verified self-hosted `blake3_compress_v1` (473 B AVX2, 8 B stack)
 *              with Zen 5 PROT_NONE fast-kill, `noble-proof-oracle distill/scan`, `noble-witness-check verify-npkg`,
 *              SQLite export, and BLAKE3-chained ledger entry #1.
 *   - Round 2: Proposes & promotes `blake3_compress_v2` (427 B AVX2+EVEX vprord + row-1-fixed, 8 B stack)
 *              with M1 subsumption, `noble-witness-check verify-npkg` (0 unverified RX bytes), pinned CPU 2 Zen 5
 *              benchmark beating BOTH `v1` AND `clang 21.1.8 -O3 -march=native`, atomic slot swap, SQLite export,
 *              and BLAKE3-chained ledger entry #2.
 *   - Round 3: Proposes adversarial 1-bit tamper `blake3_neg_1bit_rot` -> killed in Stage 1 in <1ms
 *              (`E_RSI_FAST_KILL_MISMATCH`), routed via native Lattice `Condition` to live Lean 4.35
 *              `noble-proof-oracle diagnose` (Stages 2-4 skipped, active slot & ledger untouched).
 *   - Final Merge + Gate: Verifies all 3 rounds + BLAKE3 ledger hash chain integrity!
 *
 * Usage:
 *   bun tools/noble-rsi-factory/run-campaign-e2e.mjs [--record-ledger] [--out-json <PATH>]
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
  throw new Error(`Required binary '${name}' not found`);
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

const workflowRel = "workflows/noble-rsi-campaign.ncl";
const workflowAbs = path.join(REPO_ROOT, workflowRel);

// 1. Validate Nickel DAG schema & export
const tc = spawnSync(nickelBin, ["typecheck", workflowAbs], { encoding: "utf8" });
assert.equal(tc.status, 0, `nickel typecheck failed:\n${tc.stdout}\n${tc.stderr}`);
const exp = spawnSync(nickelBin, ["export", workflowAbs], { encoding: "utf8" });
assert.equal(exp.status, 0, `nickel export failed:\n${exp.stdout}\n${exp.stderr}`);
const workflowJson = JSON.parse(exp.stdout);
assert.equal(workflowJson.meta.name, "noble-rsi-campaign");
const conditionCount = workflowJson.configs.filter((c) => c.kind === "condition").length;
const mergeCount = workflowJson.configs.filter((c) => c.kind === "merge").length;
assert.ok(conditionCount >= 6, `expected >= 6 native Condition nodes, got ${conditionCount}`);
assert.ok(mergeCount >= 3, `expected >= 3 native Merge nodes, got ${mergeCount}`);

const tmpRoot = fs.mkdtempSync(path.join(os.tmpdir(), "noble-rsi-campaign-e2e-"));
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
    ["--config", lConfig, "--data-dir", lData, "authority", "inspect", "noble-rsi-campaign"],
    { encoding: "utf8" },
  );
  assert.equal(authRes.status, 0, `lattice authority inspect failed: ${authRes.stdout}\n${authRes.stderr}`);
  const authority = JSON.parse(authRes.stdout);
  assert.equal(authority.schema, "lattice.standalone-effect-authority.v1");

  const outDir = path.join(tmpRoot, "campaign-out");
  const slotDir = path.join(tmpRoot, "campaign-slot");
  const ledgerPath = recordLedger
    ? path.join(FACTORY_DIR, "campaign-ledger.jsonl")
    : path.join(tmpRoot, "campaign-ledger.jsonl");
  if (recordLedger && fs.existsSync(ledgerPath)) {
    fs.unlinkSync(ledgerPath);
  }
  fs.mkdirSync(outDir, { recursive: true });

  const runRes = spawnSync(
    latticeBin,
    [
      "--config", lConfig,
      "--data-dir", lData,
      "run", "noble-rsi-campaign",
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
        NOBLE_RSI_CAMPAIGN_OUT_DIR: outDir,
        NOBLE_RSI_CAMPAIGN_SLOT_DIR: slotDir,
        NOBLE_RSI_CAMPAIGN_LEDGER_PATH: ledgerPath,
      },
    },
  );
  assert.equal(
    runRes.status,
    0,
    `lattice run noble-rsi-campaign failed (exit=${runRes.status}):\nstdout: ${runRes.stdout}\nstderr: ${runRes.stderr}`,
  );

  const verdictPath = path.join(outDir, "campaign-verdict.json");
  assert.ok(fs.existsSync(verdictPath), "campaign-verdict.json missing");
  const verdict = JSON.parse(fs.readFileSync(verdictPath, "utf8"));

  assert.equal(verdict.status, "CAMPAIGN_PASSED");
  assert.equal(verdict.all_rounds_verified, true);
  assert.equal(verdict.ledger_chain_valid, true);
  assert.equal(verdict.ledger_entries_count, 2);
  assert.equal(verdict.active_slot.candidate_id, "blake3_compress_v2");

  const r1 = verdict.rounds.round1_baseline_v1;
  const r2 = verdict.rounds.round2_optimize_v2;
  const r3 = verdict.rounds.round3_anti_cheat_neg_control;

  assert.equal(r1.promoted, true);
  assert.equal(r1.stage2_verify_and_subsume.unverified_text_bytes, 0);
  assert.equal(r2.promoted, true);
  assert.equal(r2.stage2_verify_and_subsume.unverified_text_bytes, 0);
  assert.equal(r2.stage3_zen5_bench.speedup_ok, true);
  assert.equal(r2.stage3_zen5_bench.beats_clang_ok, true);
  assert.equal(r2.stage3_zen5_bench.candidate_size_bytes, 427);
  assert.equal(r2.stage3_zen5_bench.baseline_size_bytes, 473);
  assert.equal(r2.stage3_zen5_bench.candidate_stack_bytes, 8);
  assert.match(r2.stage4_sqlite_catalog.query_output, /noble_blake3_compress\s+427\s+8/);
  assert.equal(r3.promoted, false);
  assert.equal(r3.killed_at_stage, 1);
  assert.equal(r3.code, "E_RSI_FAST_KILL_MISMATCH");
  assert.ok(r3.stage1_fast_kill.fast_kill_elapsed_ms < 5.0);
  assert.equal(r3.oracle_diagnosis.oracle_ok, true);
  assert.ok(r3.oracle_diagnosis.diagnostic_count >= 1);

  console.log(
    `[PASS 1/3] Round 1 (blake3_compress_v1 baseline): promoted=true, 473 B, 8 B stack, ` +
      `median=${r1.stage3_zen5_bench.candidate_median_ns}ns, oracle_theorems=${r1.oracle_report.theorem_count}, unverified_rx=0`,
  );
  console.log(
    `[PASS 2/3] Round 2 (blake3_compress_v2 RSI winner): promoted=true, 427 B (-46 B), 8 B stack, ` +
      `median=${r2.stage3_zen5_bench.candidate_median_ns}ns vs v1=${r2.stage3_zen5_bench.baseline_median_ns}ns ` +
      `(${r2.stage3_zen5_bench.speedup_x.toFixed(2)}x) vs clang=${r2.stage3_zen5_bench.clang_o3_native_median_ns}ns ` +
      `(${r2.stage3_zen5_bench.speedup_vs_clang_x.toFixed(2)}x), SQLite OK, ledger chained`,
  );
  console.log(
    `[PASS 3/3] Round 3 (blake3_neg_1bit_rot negative control): killed_at_stage=1 in ` +
      `${r3.stage1_fast_kill.fast_kill_elapsed_ms.toFixed(3)}ms (${r3.code}), ` +
      `oracle_diagnosed=true (${r3.oracle_diagnosis.lean_elapsed_ms}ms, combinators=${r3.oracle_diagnosis.suggested_combinators.join(",")})`,
  );
  console.log(
    `\n[ALL PASS] Autonomous Multi-Round RSI Campaign DAG (${workflowJson.nodes.length} nodes, ` +
      `${conditionCount} Conditions, ${mergeCount} Merges) verified LIVE via lattice run!`,
  );

  if (outJsonPath) {
    fs.mkdirSync(path.dirname(outJsonPath), { recursive: true });
    fs.writeFileSync(outJsonPath, JSON.stringify(verdict, null, 2) + "\n");
  }
} finally {
  fs.rmSync(tmpRoot, { recursive: true, force: true });
}
