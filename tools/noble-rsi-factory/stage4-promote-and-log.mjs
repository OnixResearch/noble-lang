#!/usr/bin/env bun
/**
 * Stage 4 (`promote-and-log`):
 * Executes ONLY when Stages 1-3 ALL passed (and re-verifies all 3 receipts fail-closed):
 *  1. Atomically installs the verified `.npkg` into an isolated local slot.
 *  2. Runs `noble-pack sql-export` to project the promoted `.npkg` into a queryable
 *     SQLite catalog (`promoted-catalog.sql` + `promoted-catalog.sqlite`) and executes
 *     a live SQL query on `symbols`.
 *  3. Appends a content-addressed JSONL promotion entry to the append-only ledger
 *     (`tools/noble-rsi-factory/ledger.jsonl` when configured, zero host-local paths).
 *  4. Emits `$OUT_ROOT/verdict.json` (`promoted: true`, `status: "PROMOTED"`).
 */

import fs from "node:fs";
import path from "node:path";
import { spawnSync } from "node:child_process";

import {
  blake3Hex,
  currentGitCommit,
  findNoblePackBin,
  findSqlite3Bin,
  parseCliArgs,
  toRepoRelativeOrBasename,
} from "./lib.mjs";

const args = parseCliArgs(process.argv.slice(2));
const outRoot = path.resolve(args["out-dir"] || process.env.NOBLE_RSI_OUT_DIR || "artifacts/noble-rsi-factory");
const slotDir = path.resolve(args["slot-dir"] || process.env.NOBLE_RSI_SLOT_DIR || path.join(outRoot, "slot"));
const ledgerPath = path.resolve(
  args["ledger-path"] || process.env.NOBLE_RSI_LEDGER_PATH || path.join(outRoot, "ledger.jsonl"),
);

const s1 = JSON.parse(fs.readFileSync(path.join(outRoot, "stage1-fast-kill.json"), "utf8"));
const s2 = JSON.parse(fs.readFileSync(path.join(outRoot, "stage2-verify-subsume.json"), "utf8"));
const s3 = JSON.parse(fs.readFileSync(path.join(outRoot, "stage3-zen5-bench.json"), "utf8"));

if (!s1.passed || !s2.passed || !s3.passed) {
  console.error("FAIL-CLOSED: Stage 4 promote-and-log refused to promote because Stages 1-3 did not all pass");
  process.exit(1);
}

const srcNpkg = s2.npkg.path;
const npkgBytes = fs.readFileSync(srcNpkg);
const actualBlake3 = blake3Hex(npkgBytes);
if (actualBlake3 !== s2.npkg.npkg_blake3) {
  console.error(`FAIL-CLOSED: Stage 4 .npkg digest drift (${actualBlake3} != ${s2.npkg.npkg_blake3})`);
  process.exit(1);
}

// 1. Atomic slot promotion (write temp + rename)
const activeDir = path.join(slotDir, "active");
fs.mkdirSync(activeDir, { recursive: true });
const promotedNpkgPath = path.join(activeDir, "noble_poly1305_mac.npkg");
const tmpNpkgPath = path.join(activeDir, `.noble_poly1305_mac.npkg.tmp.${process.pid}`);
fs.writeFileSync(tmpNpkgPath, npkgBytes);
fs.renameSync(tmpNpkgPath, promotedNpkgPath);

const slotManifest = {
  schema: "noble-rsi-slot-manifest/v1",
  symbol: "noble_poly1305_mac",
  baseline_id: s1.baseline.id,
  candidate_id: s1.candidate.id,
  npkg_filename: "noble_poly1305_mac.npkg",
  npkg_blake3: actualBlake3,
  npkg_size_bytes: npkgBytes.length,
  exec_text_bytes: s2.npkg.exec_text_bytes,
  stack_bound_bytes: s2.npkg.stack_bound_bytes,
  spec_id: s2.npkg.spec_id,
  contract_id: s2.npkg.contract_id,
  abi_id: s2.npkg.abi_id,
  subsumption_blake3: s2.subsumption.subsumption_blake3,
  median_ns: s3.pareto.candidate_median_ns,
  p10_ns: s3.pareto.candidate_p10_ns,
  speedup_x: s3.pareto.speedup_x,
};
fs.writeFileSync(path.join(slotDir, "slot-manifest.json"), JSON.stringify(slotManifest, null, 2) + "\n");

// 2. Project promoted .npkg to SQLite via `noble-pack sql-export`
const packBin = findNoblePackBin();
const sqlite3Bin = findSqlite3Bin();
const sqlOutPath = path.join(outRoot, "promoted-catalog.sql");
const dbOutPath = path.join(outRoot, "promoted-catalog.sqlite");
if (fs.existsSync(dbOutPath)) fs.unlinkSync(dbOutPath);

const sqlQuery =
  "SELECT symbol, size_bytes, stack_bound, isa, lean_proof FROM symbols ORDER BY exec_offset;";
const sqlEnv = { ...process.env };
if (sqlite3Bin) sqlEnv.SQLITE3_BIN = sqlite3Bin;

const sqlRun = spawnSync(
  packBin,
  [
    "sql-export",
    promotedNpkgPath,
    "--out-sql", sqlOutPath,
    "--db", dbOutPath,
    "--query", sqlQuery,
  ],
  { encoding: "utf8", env: sqlEnv },
);
if (sqlRun.status !== 0) {
  console.error(`FAIL-CLOSED: noble-pack sql-export failed: ${sqlRun.stdout}\n${sqlRun.stderr}`);
  process.exit(1);
}
const sqlExport = JSON.parse(sqlRun.stdout);
if (!sqlExport.sqlite3_executed || !fs.existsSync(dbOutPath)) {
  console.error(`FAIL-CLOSED: sqlite3 projection did not execute cleanly: ${sqlRun.stdout}`);
  process.exit(1);
}

// 3. Append-only ledger record (zero host-local paths!)
fs.mkdirSync(path.dirname(ledgerPath), { recursive: true });
const prevLines = fs.existsSync(ledgerPath)
  ? fs.readFileSync(ledgerPath, "utf8").split("\n").filter((l) => l.trim().length > 0)
  : [];
const prevEntryBlake3 =
  prevLines.length > 0 ? JSON.parse(prevLines[prevLines.length - 1]).entry_blake3 : "0".repeat(64);

const entryCore = {
  schema: "noble-rsi-factory-ledger-entry/v1",
  seq: prevLines.length + 1,
  prev_entry_blake3: prevEntryBlake3,
  git_commit: currentGitCommit(),
  symbol: "noble_poly1305_mac",
  baseline_id: s1.baseline.id,
  candidate_id: s1.candidate.id,
  candidate_lean_proof: s1.candidate.lean_proof,
  candidate_lean_def: s1.candidate.lean_def,
  frozen_spec_id: s2.frozen_spec_id,
  subsumption_blake3: s2.subsumption.subsumption_blake3,
  npkg_blake3: actualBlake3,
  npkg_size_bytes: npkgBytes.length,
  baseline_code_bytes: s3.pareto.baseline_size_bytes,
  candidate_code_bytes: s3.pareto.candidate_size_bytes,
  size_delta_bytes: s3.pareto.size_delta_bytes,
  baseline_stack_bytes: s3.pareto.baseline_stack_bytes,
  candidate_stack_bytes: s3.pareto.candidate_stack_bytes,
  stack_delta_bytes: s3.pareto.stack_delta_bytes,
  baseline_median_ns: s3.pareto.baseline_median_ns,
  candidate_median_ns: s3.pareto.candidate_median_ns,
  baseline_p10_ns: s3.pareto.baseline_p10_ns,
  candidate_p10_ns: s3.pareto.candidate_p10_ns,
  speedup_x: s3.pareto.speedup_x,
  candidate_mib_per_s: s3.bench.candidate.mib_per_s,
  fast_kill_calls: s1.screen.calls_executed,
  fast_kill_elapsed_ms: s1.screen.fast_kill_elapsed_ms,
  witness_check_status: s2.witness_check.status,
  unverified_text_bytes: s2.witness_check.unverified_text_bytes,
  sqlite_catalog_rows_query: sqlQuery,
  sqlite_catalog_output: (sqlExport.query_output || "").trim(),
  promoted: true,
};
const entry = {
  ...entryCore,
  entry_blake3: blake3Hex(Buffer.from(JSON.stringify(entryCore), "utf8")),
};
fs.appendFileSync(ledgerPath, JSON.stringify(entry) + "\n", "utf8");

// 4. Final promotion verdict
const verdict = {
  schema: "noble-rsi-factory-verdict/v1",
  trust_role: "lattice-dag-rsi-orchestration-verdict",
  status: "PROMOTED",
  promoted: true,
  code: "OK",
  killed_at_stage: null,
  baseline_id: s1.baseline.id,
  candidate_id: s1.candidate.id,
  promoted_slot_npkg: toRepoRelativeOrBasename(promotedNpkgPath),
  ledger_path: toRepoRelativeOrBasename(ledgerPath),
  ledger_seq: entry.seq,
  ledger_entry_blake3: entry.entry_blake3,
  stage1_fast_kill: {
    passed: s1.passed,
    calls_executed: s1.screen.calls_executed,
    mismatches: s1.screen.mismatches,
    sigsegv: s1.screen.sigsegv,
    callee_saved_clobbers: s1.screen.callee_saved_clobbers,
    canary_violations: s1.screen.canary_violations,
    fast_kill_elapsed_ms: s1.screen.fast_kill_elapsed_ms,
  },
  stage2_verify_and_subsume: {
    passed: s2.passed,
    frozen_spec_id: s2.frozen_spec_id,
    subsumption_blake3: s2.subsumption.subsumption_blake3,
    npkg_blake3: actualBlake3,
    witness_check_status: s2.witness_check.status,
    unverified_text_bytes: s2.witness_check.unverified_text_bytes,
    wx_clean: s2.witness_check.wx_clean,
  },
  stage3_zen5_bench: s3.pareto,
  stage4_sqlite_catalog: {
    sqlite3_executed: sqlExport.sqlite3_executed,
    symbol_count: sqlExport.symbol_count,
    sql_bytes: sqlExport.sql_bytes,
    query: sqlQuery,
    query_output: (sqlExport.query_output || "").trim(),
  },
};

fs.writeFileSync(path.join(outRoot, "verdict.json"), JSON.stringify(verdict, null, 2) + "\n");
console.log(JSON.stringify(verdict, null, 2));
console.log("noble-rsi-factory:PROMOTED");
