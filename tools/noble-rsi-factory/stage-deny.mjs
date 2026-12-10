#!/usr/bin/env bun
/**
 * Fail-closed denial handler for the Lattice RSI Factory DAG (`Condition` `denied`/`killed` branch).
 * Writes `$OUT_ROOT/verdict.json` (`promoted: false`, exact `killed_at_stage` & diagnostic code),
 * guarantees zero slot or ledger mutation, and exits 1.
 */

import fs from "node:fs";
import path from "node:path";

import { parseCliArgs } from "./lib.mjs";

const args = parseCliArgs(process.argv.slice(2));
const outRoot = path.resolve(args["out-dir"] || process.env.NOBLE_RSI_OUT_DIR || "artifacts/noble-rsi-factory");
const forcedStage = args.stage ? Number(args.stage) : null;

function readIfExists(rel) {
  const p = path.join(outRoot, rel);
  return fs.existsSync(p) ? JSON.parse(fs.readFileSync(p, "utf8")) : null;
}

const s1 = readIfExists("stage1-fast-kill.json");
const s2 = readIfExists("stage2-verify-subsume.json");
const s3 = readIfExists("stage3-zen5-bench.json");

let killedAtStage = forcedStage;
let code = "E_RSI_DENIED";
let detail = "Candidate rejected fail-closed by Noble RSI Factory";

if (s1 && !s1.passed) {
  killedAtStage = 1;
  code = s1.code || "E_RSI_FAST_KILL_FAILED";
  detail = s1.detail || "Killed in Stage 1 fast-kill";
} else if (s2 && !s2.passed) {
  killedAtStage = 2;
  code = s2.code || "E_SUBSUMPTION_VIOLATED";
  detail = s2.detail || "Killed in Stage 2 verify-and-subsume";
} else if (s3 && !s3.passed) {
  killedAtStage = 3;
  code = s3.code || "E_RSI_NO_SPEEDUP";
  detail = s3.detail || "Killed in Stage 3 zen5-bench";
}

const verdict = {
  schema: "noble-rsi-factory-verdict/v1",
  trust_role: "lattice-dag-rsi-orchestration-verdict",
  status: "REJECTED",
  promoted: false,
  code,
  detail,
  killed_at_stage: killedAtStage,
  baseline_id: s1?.baseline?.id || null,
  candidate_id: s1?.candidate?.id || null,
  stage1_fast_kill: s1
    ? {
        passed: s1.passed,
        code: s1.code,
        calls_executed: s1.screen?.calls_executed ?? 0,
        mismatches: s1.screen?.mismatches ?? 0,
        sigsegv: s1.screen?.sigsegv ?? 0,
        fast_kill_elapsed_ms: s1.screen?.fast_kill_elapsed_ms ?? 0,
      }
    : null,
  stage2_verify_and_subsume: s2
    ? {
        passed: s2.passed,
        code: s2.code,
        detail: s2.detail,
      }
    : null,
  stage3_zen5_bench: s3
    ? {
        passed: s3.passed,
        skipped: s3.skipped ?? false,
        code: s3.code,
        pareto: s3.pareto ?? null,
      }
    : null,
};

fs.writeFileSync(path.join(outRoot, "verdict.json"), JSON.stringify(verdict, null, 2) + "\n");
console.error(`FAIL-CLOSED: noble-rsi-factory:DENIED:${code} (killed_at_stage=${killedAtStage}): ${detail}`);
process.exit(1);
