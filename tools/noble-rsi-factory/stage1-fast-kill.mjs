#!/usr/bin/env bun
/**
 * Stage 1 (`fast-kill`, <50 ms):
 * Extracts baseline & candidate machine bytes from Lean proofs, compiles/reuses
 * `zen5_rsi_screen`, runs >= 1,000 live AMD Zen 5 PROT_NONE + poisoned-stack +
 * callee-saved canary differential checks + quick cycle/ns screen.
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
const trials = Number(args.trials || process.env.NOBLE_RSI_FAST_KILL_TRIALS || 1200);
const pinCpu = Number(args["pin-cpu"] ?? process.env.NOBLE_RSI_PIN_CPU ?? 2);

if (!Number.isInteger(trials) || trials < 1000) {
  throw new Error(`Stage 1 requires --trials >= 1000 (got ${trials})`);
}

const workDir = path.join(outRoot, "work");
fs.mkdirSync(workDir, { recursive: true });

const base = materializeProfile(baselineId);
const cand = materializeProfile(candidateId);

const baseBin = path.join(workDir, "baseline.bin");
const candBin = path.join(workDir, "candidate.bin");
fs.writeFileSync(baseBin, base.bytes);
fs.writeFileSync(candBin, cand.bytes);

const screenBin = ensureZen5ScreenBin(outRoot);
const run = spawnSync(
  screenBin,
  [
    "--mode", "fast-kill",
    "--baseline", baseBin,
    "--candidate", candBin,
    "--trials", String(trials),
    "--pin-cpu", String(pinCpu),
  ],
  { encoding: "utf8" },
);

if (run.status !== 0) {
  throw new Error(`zen5_rsi_screen fast-kill crashed (exit=${run.status}): ${run.stdout}\n${run.stderr}`);
}

const raw = JSON.parse(run.stdout);
const passed =
  raw.passed === true &&
  raw.code === "OK" &&
  raw.mismatches === 0 &&
  raw.sigsegv === 0 &&
  raw.callee_saved_clobbers === 0 &&
  raw.canary_violations === 0 &&
  raw.trials_run >= 1000;

const receipt = {
  schema: "noble-rsi-stage1-fast-kill/v1",
  stage: 1,
  stage_name: "fast-kill",
  passed,
  code: passed ? "OK" : (raw.code || "E_RSI_FAST_KILL_FAILED"),
  detail: raw.detail || "",
  baseline: {
    id: base.id,
    label: base.label,
    lean_proof: base.leanPath,
    lean_def: base.defName,
    size_bytes: base.sizeBytes,
    stack_bound_bytes: base.stackBoundBytes,
    artifact_blake3: base.artifactBlake3,
  },
  candidate: {
    id: cand.id,
    label: cand.label,
    lean_proof: cand.leanPath,
    lean_def: cand.defName,
    size_bytes: cand.sizeBytes,
    stack_bound_bytes: cand.stackBoundBytes,
    artifact_blake3: cand.artifactBlake3,
    mutation: cand.mutation,
  },
  screen: raw,
};

const outPath = path.join(outRoot, "stage1-fast-kill.json");
fs.writeFileSync(outPath, JSON.stringify(receipt, null, 2) + "\n");

if (passed) {
  console.log(`rsi-stage1:passed (${raw.calls_executed} calls, ${raw.fast_kill_elapsed_ms.toFixed(2)} ms)`);
} else {
  console.log(`rsi-stage1:killed:${receipt.code} (${raw.fast_kill_elapsed_ms.toFixed(2)} ms)`);
}
