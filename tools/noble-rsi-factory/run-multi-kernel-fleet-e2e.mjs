#!/usr/bin/env bun
/**
 * Live End-to-End Autonomous Multi-Kernel Lattice RSI Superoptimizer Factory Suite
 * (`workflows/noble-rsi-multi-kernel-fleet.ncl`, Wave 26 Track 4).
 *
 * Validates `workflows/noble-rsi-multi-kernel-fleet.ncl` with `nickel typecheck` + `nickel export`,
 * imports it into a fresh Lattice data dir, runs `lattice authority inspect`, and executes
 * LIVE `lattice run noble-rsi-multi-kernel-fleet --allow-local-effects --output json`:
 *   - 5 flagship kernels (`blake3_compress`, `poly1305_mac`, `utf8_validate_simd`,
 *     `http1_req_parse`, `dns_wire_parse`) passing ALL 5 hard admission locks,
 *     atomically installed into isolated slots, logged in an immutable BLAKE3-chained
 *     `ledger.jsonl`, and projected into a unified queryable SQLite catalog.
 *   - 6 fail-closed anti-cheat negative controls (`neg_1bit_bug`, `neg_stronger_precond`,
 *     `neg_slower_regression`, `neg_tampered_npkg`, `neg_missing_dossier`,
 *     `neg_spec_write_forbidden`) rejected 100% with exact error codes and zero
 *     slot/ledger contamination.
 *
 * Usage:
 *   bun tools/noble-rsi-factory/run-multi-kernel-fleet-e2e.mjs [--record-ledger] [--out-json <PATH>]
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

const workflowRel = "workflows/noble-rsi-multi-kernel-fleet.ncl";
const workflowAbs = path.join(REPO_ROOT, workflowRel);

// 1. Static Nickel typecheck & export
const tc = spawnSync(nickelBin, ["typecheck", workflowAbs], { encoding: "utf8" });
assert.equal(tc.status, 0, `nickel typecheck failed:\n${tc.stdout}\n${tc.stderr}`);
const exp = spawnSync(nickelBin, ["export", workflowAbs], { encoding: "utf8" });
assert.equal(exp.status, 0, `nickel export failed:\n${exp.stdout}\n${exp.stderr}`);
const workflowJson = JSON.parse(exp.stdout);
assert.equal(workflowJson.meta.name, "noble-rsi-multi-kernel-fleet");
const nodeCount = workflowJson.nodes.length;
const edgeCount = workflowJson.edges.length;
const conditionCount = workflowJson.configs.filter((c) => c.kind === "condition").length;
const mergeCount = workflowJson.configs.filter((c) => c.kind === "merge").length;
assert.ok(conditionCount >= 22, `expected >= 22 native Condition nodes, got ${conditionCount}`);
assert.ok(mergeCount >= 6, `expected >= 6 native Merge nodes, got ${mergeCount}`);

const tmpRoot = fs.mkdtempSync(path.join(os.tmpdir(), "noble-rsi-multi-kernel-e2e-"));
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
    ["--config", lConfig, "--data-dir", lData, "authority", "inspect", "noble-rsi-multi-kernel-fleet"],
    { encoding: "utf8" },
  );
  assert.equal(authRes.status, 0, `lattice authority inspect failed: ${authRes.stdout}\n${authRes.stderr}`);
  const authority = JSON.parse(authRes.stdout);
  assert.equal(authority.schema, "lattice.standalone-effect-authority.v1");

  const outDir = path.join(tmpRoot, "fleet-out");
  const slotDir = path.join(tmpRoot, "fleet-slot");
  const ledgerPath = recordLedger
    ? path.join(FACTORY_DIR, "multi-kernel-fleet-ledger.jsonl")
    : path.join(tmpRoot, "multi-kernel-fleet-ledger.jsonl");
  if (recordLedger && fs.existsSync(ledgerPath)) {
    fs.unlinkSync(ledgerPath);
  }
  fs.mkdirSync(outDir, { recursive: true });

  const t0 = Date.now();
  const runRes = spawnSync(
    latticeBin,
    [
      "--config", lConfig,
      "--data-dir", lData,
      "run", "noble-rsi-multi-kernel-fleet",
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
        NOBLE_RSI_FLEET_OUT_DIR: outDir,
        NOBLE_RSI_FLEET_SLOT_DIR: slotDir,
        NOBLE_RSI_FLEET_LEDGER_PATH: ledgerPath,
      },
    },
  );
  const elapsedSec = ((Date.now() - t0) / 1000).toFixed(2);
  assert.equal(
    runRes.status,
    0,
    `lattice run noble-rsi-multi-kernel-fleet failed (exit=${runRes.status}):\nstdout: ${runRes.stdout}\nstderr: ${runRes.stderr}`,
  );

  const verdictPath = path.join(outDir, "fleet-verdict.json");
  assert.ok(fs.existsSync(verdictPath), "fleet-verdict.json missing");
  const verdict = JSON.parse(fs.readFileSync(verdictPath, "utf8"));

  assert.equal(verdict.status, "FLEET_PASSED");
  assert.equal(verdict.all_passed, true);
  assert.equal(verdict.promoted_kernels_count, 5);
  assert.equal(verdict.negative_controls_rejected_count, 6);
  assert.equal(verdict.ledger.valid, true);
  assert.equal(verdict.ledger.entries_count, 5);
  assert.equal(verdict.unified_sqlite_catalog.ok, true);

  const expectedKernels = [
    "blake3_compress",
    "poly1305_mac",
    "utf8_validate_simd",
    "http1_req_parse",
    "dns_wire_parse",
  ];
  for (const k of expectedKernels) {
    const kv = verdict.promoted_kernels[k];
    assert.ok(kv, `Missing verdict for kernel ${k}`);
    assert.equal(kv.promoted, true, `${k} must be promoted`);
    assert.equal(kv.lock1_dossier.passed, true);
    assert.equal(kv.lock1_dossier.mutation_kill_rate, 1);
    assert.equal(kv.lock1_dossier.spec_write_guard_armed, true);
    assert.equal(kv.lock2_subsumption.ok, true);
    assert.equal(kv.lock3_verify_npkg.unverified_text_bytes, 0);
    assert.equal(kv.lock3_verify_npkg.wx_clean, true);
    assert.equal(kv.lock3_verify_npkg.nanoda_stack_size_bytes, 8388608);
    assert.ok(kv.lock4_zen5_parity.calls_executed >= 5000, `${k} requires >= 5,000 live Zen 5 calls`);
    assert.equal(kv.lock4_zen5_parity.mismatches, 0);
    assert.equal(kv.lock4_zen5_parity.callee_saved_clobbers, 0);
    assert.equal(kv.lock4_zen5_parity.sigsegv, 0);
    assert.equal(kv.lock5_pareto.speedup_vs_baseline_ok, true);
    assert.equal(kv.lock5_pareto.clang_gate_ok, true);
    assert.equal(kv.lock5_pareto.stack_ok, true);
    assert.equal(kv.sqlite_catalog.sqlite3_executed, true);
  }

  const expectedNegs = {
    neg_1bit_bug: "E_RSI_FAST_KILL_MISMATCH",
    neg_stronger_precond: "E_SUBSUMPTION_STRONGER_PRECONDITION",
    neg_slower_regression: "E_RSI_NO_SPEEDUP",
    neg_tampered_npkg: "E_RSI_NPKG_VERIFY_FAILED",
    neg_missing_dossier: "E_SPEC_DOSSIER_MISSING",
    neg_spec_write_forbidden: "E_SPEC_WRITE_FORBIDDEN",
  };
  for (const [nc, code] of Object.entries(expectedNegs)) {
    const nv = verdict.negative_controls[nc];
    assert.ok(nv, `Missing negative control verdict for ${nc}`);
    assert.equal(nv.promoted, false);
    assert.equal(nv.status, "REJECTED");
    assert.equal(nv.code, code, `${nc} expected ${code}, got ${nv.code}`);
  }

  const paretoTableMd = fs.readFileSync(path.join(outDir, "fleet-pareto-table.md"), "utf8").trim();
  const summary = {
    schema: "noble-rsi-multi-kernel-fleet-e2e-receipt/v1",
    status: "OK",
    workflow: workflowRel,
    elapsed_sec: Number(elapsedSec),
    dag_topology: {
      nodes: nodeCount,
      edges: edgeCount,
      conditions: conditionCount,
      merges: mergeCount,
      authority_schema: authority.schema,
      workflow_revision: authority.workflow_revision,
    },
    ledger: verdict.ledger,
    unified_sqlite_catalog: verdict.unified_sqlite_catalog,
    observed_pareto_runs: verdict.observed_pareto_runs,
    negative_controls: Object.fromEntries(
      Object.entries(verdict.negative_controls).map(([k, v]) => [
        k,
        { status: v.status, killed_at_lock: v.killed_at_lock, code: v.code },
      ]),
    ),
  };

  if (outJsonPath) {
    fs.mkdirSync(path.dirname(outJsonPath), { recursive: true });
    fs.writeFileSync(outJsonPath, JSON.stringify(summary, null, 2) + "\n");
  }

  console.log("=== ObservedRun Multi-Kernel Pareto Table (Live AMD Zen 5 vs clang 21.1.8 -O3 -march=native) ===");
  console.log(paretoTableMd);
  console.log("\n=== Unified SQLite Catalog Query ===");
  console.log(verdict.unified_sqlite_catalog.query_output);
  console.log("\n=== Summary JSON ===");
  console.log(JSON.stringify(summary, null, 2));
} finally {
  fs.rmSync(tmpRoot, { recursive: true, force: true });
}
