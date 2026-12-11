#!/usr/bin/env bun
/**
 * Live End-to-End Multi-Target Verified RSI Synthesis Fleet Runner
 * (`workflows/noble-synth-rsi-fleet.ncl`).
 *
 * Validates `workflows/noble-synth-rsi-fleet.ncl` with `nickel typecheck` + `nickel export`,
 * imports it into a fresh Lattice data dir, runs `lattice authority inspect`, and executes
 * LIVE `lattice run noble-synth-rsi-fleet --allow-local-effects --output json`:
 *   - Track A (`utf8`): Frozen RFC 3629 Dual-Spec Dossier (100% mutation kill) -> live AMD Zen 5
 *     PROT_NONE + poisoned-stack (`0xA5A5A5A5DEADBEEF`) screening (`>= 5,000` calls, `0` errors) ->
 *     native Condition -> `noble-proof-oracle distill` + `libnoble_parse.npkg` (`0` unverified RX bytes,
 *     SP 800-208 LMS signed, `noble-witness-check verify-npkg` + SQLite export) + pinned CPU 2 Zen 5
 *     benchmark beating BOTH `utf8_validate_v1` AND `clang 21.1.8 -O3 -march=native` -> native Merge.
 *   - Track B (`utf8_neg_1bit_tamper`): 1-bit tamper at offset 0x037 -> killed in Stage 1 ->
 *     native Condition -> live Lean 4.35 `noble-proof-oracle diagnose` (cert/pack skipped!).
 *   - Track C (`blake3`): Live Zen 5 fast-kill -> native Condition -> `libnoble_blake3.npkg` +
 *     pinned CPU 2 Zen 5 benchmark beating BOTH `v1` AND `clang -O3 -march=native` -> native Merge.
 *   - Track D (`http1`): RFC 9112 anti-smuggling `.nssa` + frozen dossier (100% kill) + M1 subsumption.
 *   - Track E (`dns`): RFC 1035 anti-loop `.nssa` + frozen dossier (100% kill) + M1 subsumption.
 *   - Final Fleet Merge & Verdict Gate: asserts all 5 tracks verified cleanly!
 *
 * Usage:
 *   bun tools/noble-rsi-factory/run-synth-fleet-e2e.mjs [--out-json <PATH>]
 */

import assert from "node:assert/strict";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { spawnSync } from "node:child_process";

import { parseCliArgs, REPO_ROOT } from "./lib.mjs";

const args = parseCliArgs(process.argv.slice(2));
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

const workflowRel = "workflows/noble-synth-rsi-fleet.ncl";
const workflowAbs = path.join(REPO_ROOT, workflowRel);

// 1. Validate typed Nickel DAG & native Condition/Merge topology
const tc = spawnSync(nickelBin, ["typecheck", workflowAbs], { encoding: "utf8" });
assert.equal(tc.status, 0, `nickel typecheck failed:\n${tc.stdout}\n${tc.stderr}`);
const exp = spawnSync(nickelBin, ["export", workflowAbs], { encoding: "utf8" });
assert.equal(exp.status, 0, `nickel export failed:\n${exp.stdout}\n${exp.stderr}`);
const workflowJson = JSON.parse(exp.stdout);
assert.equal(workflowJson.meta.name, "noble-synth-rsi-fleet");
const nodeCount = workflowJson.nodes.length;
const conditionCount = workflowJson.configs.filter((c) => c.kind === "condition").length;
const mergeCount = workflowJson.configs.filter((c) => c.kind === "merge").length;
assert.ok(conditionCount >= 6, `expected >= 6 native Condition nodes, got ${conditionCount}`);
assert.ok(mergeCount >= 3, `expected >= 3 native Merge nodes, got ${mergeCount}`);

const tmpRoot = fs.mkdtempSync(path.join(os.tmpdir(), "noble-synth-fleet-e2e-"));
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
    ["--config", lConfig, "--data-dir", lData, "authority", "inspect", "noble-synth-rsi-fleet"],
    { encoding: "utf8" },
  );
  assert.equal(authRes.status, 0, `lattice authority inspect failed: ${authRes.stdout}\n${authRes.stderr}`);
  const authority = JSON.parse(authRes.stdout);
  assert.equal(authority.schema, "lattice.standalone-effect-authority.v1");

  const outDir = path.join(tmpRoot, "fleet-out");
  fs.mkdirSync(outDir, { recursive: true });

  const runRes = spawnSync(
    latticeBin,
    [
      "--config", lConfig,
      "--data-dir", lData,
      "run", "noble-synth-rsi-fleet",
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
        NOBLE_SYNTH_OUT_DIR: outDir,
      },
    },
  );
  assert.equal(
    runRes.status,
    0,
    `lattice run noble-synth-rsi-fleet failed (exit=${runRes.status}):\nstdout: ${runRes.stdout}\nstderr: ${runRes.stderr}`,
  );

  const verdictPath = path.join(outDir, "fleet-verdict.json");
  assert.ok(fs.existsSync(verdictPath), "fleet-verdict.json missing");
  const verdict = JSON.parse(fs.readFileSync(verdictPath, "utf8"));

  assert.equal(verdict.status, "FLEET_PASSED");
  assert.equal(verdict.all_targets_verified, true);

  // UTF-8 assertions
  const u = verdict.targets.utf8;
  assert.equal(u.dossier.dossier.behavioral_spec_verified, true);
  assert.equal(u.dossier.dossier.kill_rate, 1);
  assert.equal(u.fast_kill.passed, true);
  assert.ok(u.fast_kill.calls >= 5000, `expected >= 5000 UTF-8 Zen 5 calls, got ${u.fast_kill.calls}`);
  assert.equal(u.fast_kill.mismatches, 0);
  assert.equal(u.fast_kill.sigsegv, 0);
  assert.equal(u.fast_kill.callee_saved_clobbers, 0);
  assert.equal(u.fast_kill.canary_violations, 0);
  assert.equal(u.fast_kill.mutation_violations, 0);
  assert.equal(u.certify.passed, true);
  assert.equal(u.certify.package.unverified_text_bytes, 0);
  assert.equal(u.certify.package.wx_clean, true);
  assert.equal(u.certify.package.witness_check_ok, true);
  assert.equal(u.certify.package.nanoda_stack_size_bytes, 8388608);
  assert.equal(u.bench.pareto_ok, true);
  assert.equal(u.bench.speedup_ok, true);
  assert.equal(u.bench.beats_clang_ok, true);

  // UTF-8 negative control assertions
  const neg = verdict.targets.utf8_neg_1bit_tamper;
  assert.equal(neg.fast_kill.passed, false);
  assert.equal(neg.oracle_diagnosis.oracle_ok, true);

  // BLAKE3 assertions
  const b = verdict.targets.blake3;
  assert.equal(b.fast_kill.passed, true);
  assert.equal(b.certify.passed, true);
  assert.equal(b.certify.package.unverified_text_bytes, 0);
  assert.equal(b.bench.pareto_ok, true);

  // HTTP/1.1 & DNS assertions
  assert.equal(verdict.targets.http1.dossier.dossier.kill_rate, 1);
  assert.equal(verdict.targets.http1.fast_kill.passed, true);
  assert.equal(verdict.targets.http1.certify.passed, true);
  assert.equal(verdict.targets.dns.dossier.dossier.kill_rate, 1);
  assert.equal(verdict.targets.dns.fast_kill.passed, true);
  assert.equal(verdict.targets.dns.certify.passed, true);

  const summary = {
    status: "OK",
    workflow: workflowRel,
    dag_topology: {
      nodes: nodeCount,
      conditions: conditionCount,
      merges: mergeCount,
      authority_schema: authority.schema,
    },
    utf8: {
      calls: u.fast_kill.calls,
      mismatches: u.fast_kill.mismatches,
      sigsegv: u.fast_kill.sigsegv,
      fast_kill_ms: u.fast_kill.fast_kill_elapsed_ms,
      candidate_median_ns: u.bench.candidate_median_ns,
      candidate_mbps: u.bench.candidate_mbps,
      baseline_median_ns: u.bench.baseline_median_ns,
      baseline_mbps: u.bench.baseline_mbps,
      clang_o3_native_median_ns: u.bench.clang_o3_native_median_ns,
      clang_o3_native_mbps: u.bench.clang_o3_native_mbps,
      speedup_vs_baseline_x: u.bench.speedup_vs_baseline_x,
      speedup_vs_clang_x: u.bench.speedup_vs_clang_x,
      npkg_unverified_rx_bytes: u.certify.package.unverified_text_bytes,
      sqlite_catalog_ok: u.certify.package.sqlite_catalog_ok,
      dossier_kill_rate: u.dossier.dossier.kill_rate,
    },
    utf8_neg_1bit_tamper: {
      killed_code: neg.fast_kill.code,
      killed_ms: neg.fast_kill.fast_kill_elapsed_ms,
      oracle_ok: neg.oracle_diagnosis.oracle_ok,
    },
    blake3: {
      candidate_median_ns: b.bench.candidate.median_ns,
      candidate_mib_per_s: b.bench.candidate.mib_per_s,
      baseline_median_ns: b.bench.baseline.median_ns,
      clang_o3_native_median_ns: b.bench.clang_o3_native.median_ns,
      speedup_vs_baseline_x: b.bench.speedup_x,
      speedup_vs_clang_x: b.bench.speedup_vs_clang_x,
      npkg_unverified_rx_bytes: b.certify.package.unverified_text_bytes,
    },
    http1: {
      dossier_kill_rate: verdict.targets.http1.dossier.dossier.kill_rate,
      nssa_regalloc_text_len: verdict.targets.http1.dossier.nssa_regalloc_text_len,
      certify_passed: verdict.targets.http1.certify.passed,
    },
    dns: {
      dossier_kill_rate: verdict.targets.dns.dossier.dossier.kill_rate,
      nssa_regalloc_text_len: verdict.targets.dns.dossier.nssa_regalloc_text_len,
      certify_passed: verdict.targets.dns.certify.passed,
    },
  };

  if (outJsonPath) {
    fs.writeFileSync(outJsonPath, JSON.stringify(summary, null, 2) + "\n");
  }
  console.log(JSON.stringify(summary, null, 2));
} finally {
  fs.rmSync(tmpRoot, { recursive: true, force: true });
}
