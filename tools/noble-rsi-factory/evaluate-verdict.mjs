#!/usr/bin/env bun
/**
 * Verdict Evaluator (between native Lattice `Merge` and `Condition` `gate_promotion`):
 * Aggregates Stage 1 (`fast-kill`), Stage 2 (`verify-and-subsume`), and Stage 3 (`zen5-bench`),
 * writes `$OUT_ROOT/evaluation.json`, and prints `rsi-verdict:promote` or `rsi-verdict:denied`.
 */

import fs from "node:fs";
import path from "node:path";

import { parseCliArgs } from "./lib.mjs";

const args = parseCliArgs(process.argv.slice(2));
const outRoot = path.resolve(args["out-dir"] || process.env.NOBLE_RSI_OUT_DIR || "artifacts/noble-rsi-factory");

const s1 = JSON.parse(fs.readFileSync(path.join(outRoot, "stage1-fast-kill.json"), "utf8"));
const s2 = JSON.parse(fs.readFileSync(path.join(outRoot, "stage2-verify-subsume.json"), "utf8"));
const s3 = JSON.parse(fs.readFileSync(path.join(outRoot, "stage3-zen5-bench.json"), "utf8"));

const gates = {
  stage1_fast_kill: s1.passed === true,
  stage2_verify_and_subsume: s2.passed === true,
  stage3_zen5_bench: s3.passed === true,
};
const allPassed = Object.values(gates).every(Boolean);

let killedAtStage = null;
let code = "OK";
let detail = "All 3 RSI admission gates passed; cleared for atomic slot promotion";
if (!gates.stage1_fast_kill) {
  killedAtStage = 1;
  code = s1.code;
  detail = s1.detail;
} else if (!gates.stage2_verify_and_subsume) {
  killedAtStage = 2;
  code = s2.code;
  detail = s2.detail;
} else if (!gates.stage3_zen5_bench) {
  killedAtStage = 3;
  code = s3.code;
  detail = s3.detail;
}

const evaluation = {
  schema: "noble-rsi-evaluation/v1",
  all_gates_passed: allPassed,
  killed_at_stage: killedAtStage,
  code,
  detail,
  gates,
};

fs.writeFileSync(path.join(outRoot, "evaluation.json"), JSON.stringify(evaluation, null, 2) + "\n");
console.log(allPassed ? "rsi-verdict:promote" : `rsi-verdict:denied:${code}`);
