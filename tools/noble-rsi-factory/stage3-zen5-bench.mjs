#!/usr/bin/env bun
/**
 * Stage 3 (`zen5-bench`):
 * Interleaved quiet-CPU AMD Zen 5 benchmark comparing baseline vs candidate
 * (median_ns, p10_ns, size_delta_bytes, stack_delta_bytes).
 * Enforces strict Pareto dominance:
 *   candidate.median_ns < baseline.median_ns  (else E_RSI_NO_SPEEDUP)
 *   candidate.stack_bound_bytes <= baseline.stack_bound_bytes (else E_RSI_STACK_REGRESSION)
 */

import fs from "node:fs";
import path from "node:path";
import { spawnSync } from "node:child_process";

import {
  ensureZen5ScreenBin,
  materializeProfile,
  parseCliArgs,
} from "./lib.mjs";

const args = parseCliArgs(process.argv.slice(2));
const outRoot = path.resolve(args["out-dir"] || process.env.NOBLE_RSI_OUT_DIR || "artifacts/noble-rsi-factory");
const baselineId = args.baseline || process.env.NOBLE_RSI_BASELINE || "wave15_poly1305_mac";
const candidateId = args.candidate || process.env.NOBLE_RSI_CANDIDATE || "wave16_poly1305_fast";
const msgLen = Number(args["msg-len"] || process.env.NOBLE_RSI_BENCH_MSG_LEN || 1024);
const samples = Number(args.samples || process.env.NOBLE_RSI_BENCH_SAMPLES || 61);
const iters = Number(args.iters || process.env.NOBLE_RSI_BENCH_ITERS || 2000);
const pinCpu = Number(args["pin-cpu"] ?? process.env.NOBLE_RSI_PIN_CPU ?? 2);

const outPath = path.join(outRoot, "stage3-zen5-bench.json");
const stage2Path = path.join(outRoot, "stage2-verify-subsume.json");

// Short-circuit if Stage 2 already killed the candidate (do not waste benchmark cycles)
if (fs.existsSync(stage2Path)) {
  const s2 = JSON.parse(fs.readFileSync(stage2Path, "utf8"));
  if (!s2.passed) {
    const skipped = {
      schema: "noble-rsi-stage3-zen5-bench/v1",
      stage: 3,
      stage_name: "zen5-bench",
      passed: false,
      skipped: true,
      code: s2.code || "E_RSI_STAGE2_FAILED",
      detail: `Skipped Zen 5 benchmark because Stage 2 rejected candidate (${s2.code})`,
      pareto: null,
      bench: null,
    };
    fs.writeFileSync(outPath, JSON.stringify(skipped, null, 2) + "\n");
    console.log(`rsi-stage3:skipped:${skipped.code}`);
    process.exit(0);
  }
}

const workDir = path.join(outRoot, "work");
fs.mkdirSync(workDir, { recursive: true });

const base = materializeProfile(baselineId);
const cand = materializeProfile(candidateId);
const baseBin = path.join(workDir, "baseline.bin");
const candBin = path.join(workDir, "candidate.bin");
if (!fs.existsSync(baseBin)) fs.writeFileSync(baseBin, base.bytes);
if (!fs.existsSync(candBin)) fs.writeFileSync(candBin, cand.bytes);

const screenBin = ensureZen5ScreenBin(outRoot);
const run = spawnSync(
  screenBin,
  [
    "--mode", "bench",
    "--baseline", baseBin,
    "--candidate", candBin,
    "--msg-len", String(msgLen),
    "--samples", String(samples),
    "--iters", String(iters),
    "--pin-cpu", String(pinCpu),
  ],
  { encoding: "utf8" },
);

if (run.status !== 0) {
  throw new Error(`zen5_rsi_screen bench failed (exit=${run.status}): ${run.stdout}\n${run.stderr}`);
}

const bench = JSON.parse(run.stdout);
const speedupOk = bench.candidate.median_ns < bench.baseline.median_ns;
const stackOk = cand.stackBoundBytes <= base.stackBoundBytes;
const passed = speedupOk && stackOk;

let code = "OK";
let detail = `Strict Pareto dominance satisfied (${bench.baseline.median_ns} ns -> ${bench.candidate.median_ns} ns, ${bench.speedup_x.toFixed(2)}x faster; stack ${base.stackBoundBytes} B -> ${cand.stackBoundBytes} B)`;
if (!speedupOk) {
  code = "E_RSI_NO_SPEEDUP";
  detail = `Candidate median (${bench.candidate.median_ns} ns) is NOT strictly faster than baseline (${bench.baseline.median_ns} ns)`;
} else if (!stackOk) {
  code = "E_RSI_STACK_REGRESSION";
  detail = `Candidate stack (${cand.stackBoundBytes} B) exceeds baseline stack (${base.stackBoundBytes} B)`;
}

const receipt = {
  schema: "noble-rsi-stage3-zen5-bench/v1",
  stage: 3,
  stage_name: "zen5-bench",
  passed,
  skipped: false,
  code,
  detail,
  pareto: {
    speedup_ok: speedupOk,
    stack_ok: stackOk,
    baseline_median_ns: bench.baseline.median_ns,
    candidate_median_ns: bench.candidate.median_ns,
    baseline_p10_ns: bench.baseline.p10_ns,
    candidate_p10_ns: bench.candidate.p10_ns,
    speedup_x: bench.speedup_x,
    baseline_size_bytes: base.sizeBytes,
    candidate_size_bytes: cand.sizeBytes,
    size_delta_bytes: cand.sizeBytes - base.sizeBytes,
    baseline_stack_bytes: base.stackBoundBytes,
    candidate_stack_bytes: cand.stackBoundBytes,
    stack_delta_bytes: cand.stackBoundBytes - base.stackBoundBytes,
  },
  bench,
};

fs.writeFileSync(outPath, JSON.stringify(receipt, null, 2) + "\n");
if (passed) {
  console.log(`rsi-stage3:passed (${bench.baseline.median_ns} ns -> ${bench.candidate.median_ns} ns, ${bench.speedup_x.toFixed(2)}x)`);
} else {
  console.log(`rsi-stage3:denied:${code}`);
}
