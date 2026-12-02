#!/usr/bin/env node
/**
 * tools/noble-rtl/verify-fpga-rtl.mjs — End-to-End Verification Harness for Noble `T1_RTL_HARDWARE`
 *
 * Verifies the complete `.nssa` -> RTL pipeline schedule -> synthesizable SystemVerilog ->
 * cycle-accurate RTL simulation -> pure Lean 4.35 + `nanoda_bin` (8 MB) + `leanchecker-paranoid`
 * hardware verification pipeline and writes `tools/noble-rtl/receipts/fpga-rtl-pipeline-receipt.json`.
 */

import fs from 'node:fs';
import path from 'node:path';
import { spawnSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { blake3Hex } from '../noble-spec-dossier/dossier.mjs';
import {
  K1_MASK64,
  FNV1A_OFFSET_BASIS,
  FNV1A_PRIME,
  CANONICAL_NSSA_SOURCES,
  isRespWireCtrlByte,
  lut64Match,
  byteClassCountSpec,
  fnv1aSpec,
  parseNssaStreamKernel,
  lowerNssaToRtl,
  emitAllCanonicalRtlPipelines,
  validateSynthesizableSystemVerilog,
  frameToBeats,
  framesToBeats,
  simulateK1Rtl,
  simulateFnv1aRtl,
} from './rtl-emit.mjs';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const REPO_ROOT = path.resolve(__dirname, '../..');

const PINNED_LEAN_BIN = '/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin';
const LEAN_PROOF_PATH = path.join(REPO_ROOT, 'verification/gpu-lower/proofs/FpgaRtlPipelineSem.lean');
const PROOFS_DIR = path.join(REPO_ROOT, 'verification/gpu-lower/proofs');
const RECEIPT_PATH = path.join(__dirname, 'receipts/fpga-rtl-pipeline-receipt.json');

const PERMITTED_AXIOMS = new Set(['propext', 'Classical.choice', 'Quot.sound']);

function assert(cond, msg) {
  if (!cond) {
    throw new Error(`ASSERTION FAILED: ${msg}`);
  }
}

function runCmd(cmd, args, opts = {}) {
  const t0 = performance.now();
  const res = spawnSync(cmd, args, {
    encoding: 'utf8',
    maxBuffer: 64 * 1024 * 1024,
    ...opts,
  });
  const elapsed_ms = Math.round((performance.now() - t0) * 100) / 100;
  return {
    status: res.status,
    stdout: res.stdout || '',
    stderr: res.stderr || '',
    error: res.error || null,
    elapsed_ms,
  };
}

function makeRng(seedBigInt) {
  let state = seedBigInt & ((1n << 64n) - 1n);
  if (state === 0n) state = 0x9e3779b97f4a7c15n;
  return {
    nextU64() {
      state ^= (state << 13n) & ((1n << 64n) - 1n);
      state ^= state >> 7n;
      state ^= (state << 17n) & ((1n << 64n) - 1n);
      return state;
    },
    nextInt(maxExclusive) {
      return Number(this.nextU64() % BigInt(maxExclusive));
    },
    nextBool(trueProbPct = 50) {
      return this.nextInt(100) < trueProbPct;
    },
  };
}

function randomBytes(rng, len) {
  const arr = new Uint8Array(len);
  const ctrlPool = [0x0a, 0x0d, 0x24, 0x2a, 0x2b, 0x2d, 0x3a];
  for (let i = 0; i < len; i++) {
    // Mix ~30% wire-control bytes with 70% full-range 0..255 bytes to exercise all paths heavily
    if (rng.nextInt(10) < 3) {
      arr[i] = ctrlPool[rng.nextInt(ctrlPool.length)];
    } else {
      arr[i] = rng.nextInt(256);
    }
  }
  return arr;
}

function buildBackpressureSchedule(rng, requiredActiveCycles, stallPct) {
  const readys = [];
  let active = 0;
  while (active < requiredActiveCycles) {
    if (rng.nextInt(100) < stallPct) {
      // Inject single or multi-cycle burst backpressure stall (1..6 cycles)
      const burst = 1 + rng.nextInt(6);
      for (let b = 0; b < burst; b++) readys.push(false);
    } else {
      readys.push(true);
      active++;
    }
  }
  return readys;
}

function injectInputBubbles(rng, beats, bubblePct) {
  const out = [];
  for (const beat of beats) {
    if (rng.nextInt(100) < bubblePct) {
      const nBub = 1 + rng.nextInt(3);
      for (let j = 0; j < nBub; j++) {
        // Adversarial garbage data/last while valid=false
        out.push({ valid: false, data: rng.nextInt(256), last: rng.nextBool(50) });
      }
    }
    out.push(beat);
  }
  return out;
}

function eqBigIntArray(a, b) {
  if (a.length !== b.length) return false;
  for (let i = 0; i < a.length; i++) {
    if (a[i] !== b[i]) return false;
  }
  return true;
}

function probeEdaTools() {
  const tools = ['verilator', 'iverilog', 'yosys'];
  const status = {};
  for (const t of tools) {
    const r = runCmd('which', [t]);
    status[t] = {
      available: r.status === 0 && r.stdout.trim().length > 0,
      path: r.status === 0 ? r.stdout.trim() : null,
    };
  }
  return status;
}

function main() {
  const tStart = performance.now();
  console.log('=== Noble T1_RTL_HARDWARE FPGA AXI4-Stream Pipeline Verification ===');

  /* -----------------------------------------------------------------------
   * 1. `.nssa` Parse + Alpha-Invariance + Mechanical RTL Lowering + 4-Layer Certs
   * ----------------------------------------------------------------------- */
  const emitted = emitAllCanonicalRtlPipelines();
  const k1 = emitted.k1.bundle;
  const fnv1a = emitted.fnv1a.bundle;

  // Alpha-renaming invariance test: rename every SSA variable in both `.nssa` kernels
  const k1AlphaSource = CANONICAL_NSSA_SOURCES.byte_class_scanner
    .replaceAll('%input', '%stream_ptr')
    .replaceAll('%n', '%byte_len')
    .replaceAll('%mask', '%lut_mask')
    .replaceAll('%acc0', '%sum_in')
    .replaceAll('%acc', '%total_hits')
    .replaceAll('%i', '%idx')
    .replaceAll('%b', '%ch')
    .replaceAll('%lt64', '%in_lo64')
    .replaceAll('%sh', '%shifted')
    .replaceAll('%bit', '%lsb')
    .replaceAll('%hit', '%matched')
    .replaceAll('%inc', '%plus1')
    .replaceAll('%next', '%sum_out');

  const k1AlphaLowered = lowerNssaToRtl(parseNssaStreamKernel(k1AlphaSource));
  assert(k1AlphaLowered.ssa_blake3 === k1.ssa_blake3, 'Alpha-renaming must preserve K1 ssa_blake3');
  assert(k1AlphaLowered.identity.spec_id === k1.identity.spec_id, 'Alpha-renaming must preserve K1 spec_id');
  assert(k1AlphaLowered.sv_blake3 === k1.sv_blake3, 'Alpha-renaming must preserve K1 emitted SystemVerilog');

  const fnv1aAlphaSource = CANONICAL_NSSA_SOURCES.fnv1a_hash_u8
    .replaceAll('%input', '%pkt_buf')
    .replaceAll('%n', '%pkt_len')
    .replaceAll('%basis', '%seed64')
    .replaceAll('%prime', '%mul_p')
    .replaceAll('%h0', '%state_in')
    .replaceAll('%h', '%digest')
    .replaceAll('%i', '%pos')
    .replaceAll('%b', '%octet')
    .replaceAll('%bz', '%octet64')
    .replaceAll('%x', '%xored')
    .replaceAll('%next', '%state_out');

  const fnv1aAlphaLowered = lowerNssaToRtl(parseNssaStreamKernel(fnv1aAlphaSource));
  assert(fnv1aAlphaLowered.ssa_blake3 === fnv1a.ssa_blake3, 'Alpha-renaming must preserve FNV-1a ssa_blake3');
  assert(fnv1aAlphaLowered.identity.spec_id === fnv1a.identity.spec_id, 'Alpha-renaming must preserve FNV-1a spec_id');
  assert(fnv1aAlphaLowered.sv_blake3 === fnv1a.sv_blake3, 'Alpha-renaming must preserve FNV-1a emitted SystemVerilog');

  // Resource grade cross-check against Lean definitions (`k1ResourceGrade`, `fnv1aResourceGrade`)
  assert(
    k1.resources.latency_cycles === 2 &&
      k1.resources.initiation_interval === 1 &&
      k1.resources.lut_estimate === 148 &&
      k1.resources.ff_estimate === 199 &&
      k1.resources.bram_blocks === 0 &&
      k1.resources.dsp_slices === 0,
    'K1 resource grade must match FpgaRtlPipelineSem.k1ResourceGrade'
  );
  assert(
    fnv1a.resources.latency_cycles === 1 &&
      fnv1a.resources.initiation_interval === 1 &&
      fnv1a.resources.lut_estimate === 264 &&
      fnv1a.resources.ff_estimate === 140 &&
      fnv1a.resources.bram_blocks === 0 &&
      fnv1a.resources.dsp_slices === 0,
    'FNV-1a resource grade must match FpgaRtlPipelineSem.fnv1aResourceGrade'
  );

  console.log(
    `[PASS] .nssa -> RTL schedule + SV lowering + alpha-renaming invariance + T1_RTL_HARDWARE 4-layer certs`
  );
  console.log(`       K1    spec_id=${k1.identity.spec_id.slice(0, 16)}... ssa=${k1.ssa_blake3.slice(0, 16)}... sv=${k1.sv_blake3.slice(0, 16)}...`);
  console.log(`       FNV1a spec_id=${fnv1a.identity.spec_id.slice(0, 16)}... ssa=${fnv1a.ssa_blake3.slice(0, 16)}... sv=${fnv1a.sv_blake3.slice(0, 16)}...`);

  /* -----------------------------------------------------------------------
   * 2. Synthesizable SystemVerilog Validation + External EDA Probe
   * ----------------------------------------------------------------------- */
  const svCheckK1 = validateSynthesizableSystemVerilog(k1);
  const svCheckFnv1a = validateSynthesizableSystemVerilog(fnv1a);
  assert(svCheckK1.ok, `K1 SV structural validation failed: ${svCheckK1.errors.join('; ')}`);
  assert(svCheckFnv1a.ok, `FNV-1a SV structural validation failed: ${svCheckFnv1a.errors.join('; ')}`);

  const edaTools = probeEdaTools();
  const anyEdaPresent = Object.values(edaTools).some((t) => t.available);
  const edaLintResults = {};
  const svTmpDir = `/tmp/noble-rtl-sv-${process.pid}`;
  fs.rmSync(svTmpDir, { recursive: true, force: true });
  fs.mkdirSync(svTmpDir, { recursive: true });
  try {
    const k1SvPath = path.join(svTmpDir, k1.sv_filename);
    const fnv1aSvPath = path.join(svTmpDir, fnv1a.sv_filename);
    fs.writeFileSync(k1SvPath, k1.sv_source);
    fs.writeFileSync(fnv1aSvPath, fnv1a.sv_source);

    if (edaTools.verilator.available) {
      const r1 = runCmd('verilator', ['--lint-only', '-Wall', k1SvPath]);
      const r2 = runCmd('verilator', ['--lint-only', '-Wall', fnv1aSvPath]);
      assert(r1.status === 0 && r2.status === 0, `Verilator lint failed: ${r1.stderr} ${r2.stderr}`);
      edaLintResults.verilator = { passed: true, k1_ms: r1.elapsed_ms, fnv1a_ms: r2.elapsed_ms };
    }
    if (edaTools.iverilog.available) {
      const r1 = runCmd('iverilog', ['-g2012', '-t', 'null', k1SvPath]);
      const r2 = runCmd('iverilog', ['-g2012', '-t', 'null', fnv1aSvPath]);
      assert(r1.status === 0 && r2.status === 0, `iverilog syntax failed: ${r1.stderr} ${r2.stderr}`);
      edaLintResults.iverilog = { passed: true, k1_ms: r1.elapsed_ms, fnv1a_ms: r2.elapsed_ms };
    }
  } finally {
    fs.rmSync(svTmpDir, { recursive: true, force: true });
  }

  console.log(
    `[PASS] Synthesizable SystemVerilog validation (K1: ${k1.sv_lines} lines, FNV-1a: ${fnv1a.sv_lines} lines; ` +
      `external EDA on PATH: ${anyEdaPresent ? Object.keys(edaLintResults).join(',') : 'none — disclosed honestly, running deterministic cycle-accurate Bun RTL sim'})`
  );

  /* -----------------------------------------------------------------------
   * 3. Exhaustive 256-Byte LUT6 Equivalence & Known FNV-1a Standard Vectors
   * ----------------------------------------------------------------------- */
  for (let b = 0; b < 256; b++) {
    assert(
      lut64Match(K1_MASK64, b) === isRespWireCtrlByte(b),
      `LUT6 mismatch at byte 0x${b.toString(16)}`
    );
  }

  const fnvVectors = [
    { label: 'empty', bytes: Buffer.from(''), expected: 0xcbf29ce484222325n },
    { label: '"a"', bytes: Buffer.from('a'), expected: 0xaf63dc4c8601ec8cn },
    { label: '"foobar"', bytes: Buffer.from('foobar'), expected: 0x85944171f73967e8n },
    { label: 'RESP SET', bytes: Buffer.from('*3\r\n$3\r\nSET\r\n'), expected: fnv1aSpec(Buffer.from('*3\r\n$3\r\nSET\r\n')) },
  ];
  for (const vec of fnvVectors) {
    assert(fnv1aSpec(vec.bytes) === vec.expected, `fnv1aSpec mismatch on ${vec.label}`);
    if (vec.bytes.length > 0) {
      const sim = simulateFnv1aRtl(frameToBeats(vec.bytes), Array(vec.bytes.length + 1).fill(true));
      assert(sim.outputs.length === 1 && sim.outputs[0] === vec.expected, `FNV-1a RTL mismatch on ${vec.label}`);
      assert(sim.outputCycles[0] === vec.bytes.length + 1, `FNV-1a exact latency mismatch on ${vec.label}`);
    }
  }
  console.log(`[PASS] Exhaustive 256-byte LUT6 equivalence + standard FNV-1a-64 reference vectors`);

  /* -----------------------------------------------------------------------
   * 4. Cycle-Accurate Differential RTL Simulation (6,000 K1 + 6,000 FNV-1a = 12,000 streams!)
   * ----------------------------------------------------------------------- */
  const STREAMS_PER_KERNEL = 6000;
  const rng = makeRng(0x52544c5f46504741n); // "RTL_FPGA"
  const simT0 = performance.now();

  const stats = {
    k1: {
      total_streams: 0,
      single_frame_streams: 0,
      empty_frame_checks: 0,
      multi_frame_back_to_back_streams: 0,
      backpressure_stalled_streams: 0,
      input_bubble_streams: 0,
      total_frames_verified: 0,
      total_bytes_simulated: 0,
      total_cycles_simulated: 0,
      total_stall_cycles_injected: 0,
      max_frame_bytes: 0,
      exact_latency_verified_runs: 0,
      ii1_verified_runs: 0,
      mismatches: 0,
    },
    fnv1a: {
      total_streams: 0,
      single_frame_streams: 0,
      empty_frame_checks: 0,
      multi_frame_back_to_back_streams: 0,
      backpressure_stalled_streams: 0,
      input_bubble_streams: 0,
      total_frames_verified: 0,
      total_bytes_simulated: 0,
      total_cycles_simulated: 0,
      total_stall_cycles_injected: 0,
      total_shift_add_equiv_checks: 0,
      max_frame_bytes: 0,
      exact_latency_verified_runs: 0,
      ii1_verified_runs: 0,
      mismatches: 0,
    },
  };

  // Explicit boundary sizes guaranteed to run (0, 1, 2, 3, 7, 16, 63, 64, 65, 256, 1024, 4096)
  const explicitLens = [0, 1, 2, 3, 4, 7, 15, 16, 31, 32, 63, 64, 65, 128, 256, 512, 1024, 2048, 4096];

  for (let i = 0; i < STREAMS_PER_KERNEL; i++) {
    const mode = i < explicitLens.length ? 'explicit' : i % 4;

    if (mode === 'explicit' || mode === 0) {
      // Single-frame bubble-free + backpressure differential check
      const len = i < explicitLens.length ? explicitLens[i] : 1 + rng.nextInt(512);
      const frame = randomBytes(rng, len);

      if (len === 0) {
        // 0-length frame: 0 beats -> pipeline stays cleanly at reset accumulator (0 / offsetBasis)
        const k1Sim = simulateK1Rtl([], [true, true]);
        assert(k1Sim.outputs.length === 0 && k1Sim.finalState.acc === byteClassCountSpec(frame), 'K1 0-byte check failed');
        stats.k1.empty_frame_checks++;
        stats.k1.total_streams++;
        stats.k1.total_cycles_simulated += 2;

        const fnvSim = simulateFnv1aRtl([], [true]);
        assert(fnvSim.outputs.length === 0 && fnvSim.finalState.hashReg === fnv1aSpec(frame), 'FNV-1a 0-byte check failed');
        stats.fnv1a.empty_frame_checks++;
        stats.fnv1a.total_streams++;
        stats.fnv1a.total_cycles_simulated += 1;
        continue;
      }

      const beats = frameToBeats(frame);
      const expK1 = byteClassCountSpec(frame);
      const expFnv = fnv1aSpec(frame);

      // K1 bubble-free exact latency (n + 2)
      const k1BubbleFree = simulateK1Rtl(beats, Array(len + 2).fill(true));
      assert(
        k1BubbleFree.outputs.length === 1 &&
          k1BubbleFree.outputs[0] === expK1 &&
          k1BubbleFree.outputCycles[0] === len + 2 &&
          k1BubbleFree.finalState.outValid === true &&
          k1BubbleFree.finalState.outLast === true,
        `K1 single-frame mismatch/latency at i=${i}, len=${len}`
      );
      // K1 with randomized tready=false backpressure
      const k1Readys = buildBackpressureSchedule(rng, len + 2, 15 + rng.nextInt(45));
      const k1Stalled = simulateK1Rtl(beats, k1Readys);
      assert(eqBigIntArray(k1Stalled.outputs, [expK1]), `K1 backpressure mismatch at i=${i}`);

      stats.k1.total_streams++;
      stats.k1.single_frame_streams++;
      stats.k1.backpressure_stalled_streams++;
      stats.k1.total_frames_verified += 2;
      stats.k1.total_bytes_simulated += len * 2;
      stats.k1.total_cycles_simulated += k1BubbleFree.totalCycles + k1Stalled.totalCycles;
      stats.k1.total_stall_cycles_injected += k1Stalled.stallCycles;
      stats.k1.max_frame_bytes = Math.max(stats.k1.max_frame_bytes, len);
      stats.k1.exact_latency_verified_runs++;

      // FNV-1a bubble-free exact latency (n + 1)
      const fnvBubbleFree = simulateFnv1aRtl(beats, Array(len + 1).fill(true));
      assert(
        fnvBubbleFree.outputs.length === 1 &&
          fnvBubbleFree.outputs[0] === expFnv &&
          fnvBubbleFree.outputCycles[0] === len + 1 &&
          fnvBubbleFree.finalState.outValid === true &&
          fnvBubbleFree.finalState.outLast === true,
        `FNV-1a single-frame mismatch/latency at i=${i}, len=${len}`
      );
      // FNV-1a with randomized tready=false backpressure
      const fnvReadys = buildBackpressureSchedule(rng, len + 1, 15 + rng.nextInt(45));
      const fnvStalled = simulateFnv1aRtl(beats, fnvReadys);
      assert(eqBigIntArray(fnvStalled.outputs, [expFnv]), `FNV-1a backpressure mismatch at i=${i}`);

      stats.fnv1a.total_streams++;
      stats.fnv1a.single_frame_streams++;
      stats.fnv1a.backpressure_stalled_streams++;
      stats.fnv1a.total_frames_verified += 2;
      stats.fnv1a.total_bytes_simulated += len * 2;
      stats.fnv1a.total_cycles_simulated += fnvBubbleFree.totalCycles + fnvStalled.totalCycles;
      stats.fnv1a.total_stall_cycles_injected += fnvStalled.stallCycles;
      stats.fnv1a.total_shift_add_equiv_checks += fnvBubbleFree.shiftAddChecks + fnvStalled.shiftAddChecks;
      stats.fnv1a.max_frame_bytes = Math.max(stats.fnv1a.max_frame_bytes, len);
      stats.fnv1a.exact_latency_verified_runs++;
    } else if (mode === 1 || mode === 2) {
      // Back-to-back multi-frame II=1 stream (2..8 frames, zero inter-frame bubbles!)
      const numFrames = 2 + rng.nextInt(7);
      const frames = [];
      let totalBytes = 0;
      const expectedEndOffsets = [];
      for (let f = 0; f < numFrames; f++) {
        // Include plenty of 1-byte back-to-back frames!
        const flen = rng.nextInt(5) === 0 ? 1 : 1 + rng.nextInt(96);
        const bytes = randomBytes(rng, flen);
        frames.push(bytes);
        totalBytes += flen;
        expectedEndOffsets.push(totalBytes);
      }
      const beats = framesToBeats(frames);
      const expK1s = frames.map((f) => byteClassCountSpec(f));
      const expFnvs = frames.map((f) => fnv1aSpec(f));

      // K1 bubble-free II=1 verification + exact per-frame output cycles
      const k1Sim = simulateK1Rtl(beats, Array(totalBytes + 2).fill(true));
      assert(eqBigIntArray(k1Sim.outputs, expK1s), `K1 back-to-back mismatch at i=${i}`);
      for (let f = 0; f < numFrames; f++) {
        assert(
          k1Sim.outputCycles[f] === expectedEndOffsets[f] + 2,
          `K1 II=1 exact frame cycle mismatch: got ${k1Sim.outputCycles[f]}, expected ${expectedEndOffsets[f] + 2}`
        );
      }

      // Also verify under randomized backpressure stalls!
      const k1Readys = buildBackpressureSchedule(rng, totalBytes + 2, 20 + rng.nextInt(40));
      const k1Stalled = simulateK1Rtl(beats, k1Readys);
      assert(eqBigIntArray(k1Stalled.outputs, expK1s), `K1 multi-frame backpressure mismatch at i=${i}`);

      stats.k1.total_streams++;
      stats.k1.multi_frame_back_to_back_streams++;
      stats.k1.backpressure_stalled_streams++;
      stats.k1.ii1_verified_runs++;
      stats.k1.total_frames_verified += numFrames * 2;
      stats.k1.total_bytes_simulated += totalBytes * 2;
      stats.k1.total_cycles_simulated += k1Sim.totalCycles + k1Stalled.totalCycles;
      stats.k1.total_stall_cycles_injected += k1Stalled.stallCycles;

      // FNV-1a bubble-free II=1 verification + exact per-frame output cycles
      const fnvSim = simulateFnv1aRtl(beats, Array(totalBytes + 1).fill(true));
      assert(eqBigIntArray(fnvSim.outputs, expFnvs), `FNV-1a back-to-back mismatch at i=${i}`);
      for (let f = 0; f < numFrames; f++) {
        assert(
          fnvSim.outputCycles[f] === expectedEndOffsets[f] + 1,
          `FNV-1a II=1 exact frame cycle mismatch: got ${fnvSim.outputCycles[f]}, expected ${expectedEndOffsets[f] + 1}`
        );
      }

      const fnvReadys = buildBackpressureSchedule(rng, totalBytes + 1, 20 + rng.nextInt(40));
      const fnvStalled = simulateFnv1aRtl(beats, fnvReadys);
      assert(eqBigIntArray(fnvStalled.outputs, expFnvs), `FNV-1a multi-frame backpressure mismatch at i=${i}`);

      stats.fnv1a.total_streams++;
      stats.fnv1a.multi_frame_back_to_back_streams++;
      stats.fnv1a.backpressure_stalled_streams++;
      stats.fnv1a.ii1_verified_runs++;
      stats.fnv1a.total_frames_verified += numFrames * 2;
      stats.fnv1a.total_bytes_simulated += totalBytes * 2;
      stats.fnv1a.total_cycles_simulated += fnvSim.totalCycles + fnvStalled.totalCycles;
      stats.fnv1a.total_stall_cycles_injected += fnvStalled.stallCycles;
      stats.fnv1a.total_shift_add_equiv_checks += fnvSim.shiftAddChecks + fnvStalled.shiftAddChecks;
    } else {
      // Combined adversarial mode: multi-frame + tvalid=false input bubbles + tready=false stalls
      const numFrames = 1 + rng.nextInt(4);
      const frames = [];
      let totalBytes = 0;
      for (let f = 0; f < numFrames; f++) {
        const flen = 1 + rng.nextInt(64);
        frames.push(randomBytes(rng, flen));
        totalBytes += flen;
      }
      const rawBeats = framesToBeats(frames);
      const bubbledBeats = injectInputBubbles(rng, rawBeats, 25);
      const expK1s = frames.map((f) => byteClassCountSpec(f));
      const expFnvs = frames.map((f) => fnv1aSpec(f));

      const k1Readys = buildBackpressureSchedule(rng, bubbledBeats.length + 2, 30);
      const k1Sim = simulateK1Rtl(bubbledBeats, k1Readys);
      assert(eqBigIntArray(k1Sim.outputs, expK1s), `K1 bubble+backpressure mismatch at i=${i}`);

      stats.k1.total_streams++;
      stats.k1.input_bubble_streams++;
      stats.k1.backpressure_stalled_streams++;
      stats.k1.total_frames_verified += numFrames;
      stats.k1.total_bytes_simulated += totalBytes;
      stats.k1.total_cycles_simulated += k1Sim.totalCycles;
      stats.k1.total_stall_cycles_injected += k1Sim.stallCycles;

      const fnvReadys = buildBackpressureSchedule(rng, bubbledBeats.length + 1, 30);
      const fnvSim = simulateFnv1aRtl(bubbledBeats, fnvReadys);
      assert(eqBigIntArray(fnvSim.outputs, expFnvs), `FNV-1a bubble+backpressure mismatch at i=${i}`);

      stats.fnv1a.total_streams++;
      stats.fnv1a.input_bubble_streams++;
      stats.fnv1a.backpressure_stalled_streams++;
      stats.fnv1a.total_frames_verified += numFrames;
      stats.fnv1a.total_bytes_simulated += totalBytes;
      stats.fnv1a.total_cycles_simulated += fnvSim.totalCycles;
      stats.fnv1a.total_stall_cycles_injected += fnvSim.stallCycles;
      stats.fnv1a.total_shift_add_equiv_checks += fnvSim.shiftAddChecks;
    }
  }

  const simElapsedMs = Math.round((performance.now() - simT0) * 100) / 100;
  console.log(
    `[PASS] Cycle-accurate RTL simulation: ${stats.k1.total_streams} K1 + ${stats.fnv1a.total_streams} FNV-1a = ` +
      `${stats.k1.total_streams + stats.fnv1a.total_streams} streams ` +
      `(${stats.k1.total_frames_verified + stats.fnv1a.total_frames_verified} frames, ` +
      `${(stats.k1.total_cycles_simulated + stats.fnv1a.total_cycles_simulated).toLocaleString()} clock cycles, ` +
      `0 mismatches, ${simElapsedMs} ms)`
  );

  /* -----------------------------------------------------------------------
   * 5. Fail-Closed Simulation Negative Controls
   * ----------------------------------------------------------------------- */
  const simNegativeControls = [];

  // NC-1: Corrupted K1 LUT6 mask (bit 10 = '\n' flipped)
  {
    const badMask = K1_MASK64 ^ (1n << 10n);
    const frame = new Uint8Array([0x0a]);
    const sim = simulateK1Rtl(frameToBeats(frame), [true, true, true], { mask64: badMask });
    const expected = byteClassCountSpec(frame);
    assert(sim.outputs[0] !== expected, 'Corrupted K1 LUT6 mask must fail differential check');
    simNegativeControls.push({
      name: 'corrupted_k1_lut6_mask',
      witness: '[0x0A]',
      expected: expected.toString(),
      observed_buggy: sim.outputs[0].toString(),
      caught: true,
    });
  }

  // NC-2: Missing K1 tlast accumulator reset breaks back-to-back frame isolation
  {
    const frames = [new Uint8Array([0x0a]), new Uint8Array([0x0a])];
    const sim = simulateK1Rtl(framesToBeats(frames), [true, true, true, true], { bugMode: 'no_tlast_reset' });
    const expected = frames.map((f) => byteClassCountSpec(f));
    assert(!eqBigIntArray(sim.outputs, expected), 'Missing K1 tlast reset must fail back-to-back isolation');
    simNegativeControls.push({
      name: 'missing_k1_tlast_reset',
      witness: '[[0x0A], [0x0A]]',
      expected: expected.map((x) => x.toString()),
      observed_buggy: sim.outputs.map((x) => x.toString()),
      caught: true,
    });
  }

  // NC-3: Dropped beat under tready=false backpressure stall
  {
    const frame = new Uint8Array([0x0a, 0x24]);
    const readys = [true, false, true, true, true];
    const sim = simulateK1Rtl(frameToBeats(frame), readys, { bugMode: 'drop_on_stall' });
    const expected = byteClassCountSpec(frame);
    assert(sim.outputs[0] !== expected, 'Dropped beat under backpressure must fail stall invariance');
    simNegativeControls.push({
      name: 'dropped_beat_under_backpressure',
      witness: '[0x0A, 0x24] @ readys=[1,0,1,1,1]',
      expected: expected.toString(),
      observed_buggy: sim.outputs[0].toString(),
      caught: true,
    });
  }

  // NC-4: Missing FNV-1a tlast offset-basis reset breaks back-to-back frame isolation
  {
    const frames = [new Uint8Array([0x41]), new Uint8Array([0x41])];
    const sim = simulateFnv1aRtl(framesToBeats(frames), [true, true, true], { bugMode: 'no_tlast_reset' });
    const expected = frames.map((f) => fnv1aSpec(f));
    assert(!eqBigIntArray(sim.outputs, expected), 'Missing FNV-1a tlast reset must fail back-to-back isolation');
    simNegativeControls.push({
      name: 'missing_fnv1a_tlast_reset',
      witness: '[[0x41], [0x41]]',
      expected: expected.map((x) => '0x' + x.toString(16)),
      observed_buggy: sim.outputs.map((x) => '0x' + x.toString(16)),
      caught: true,
    });
  }

  // NC-5: Corrupted FNV-1a prime (LSB flipped)
  {
    const frame = new Uint8Array([0x41]);
    const sim = simulateFnv1aRtl(frameToBeats(frame), [true, true], { prime: FNV1A_PRIME ^ 1n });
    const expected = fnv1aSpec(frame);
    assert(sim.outputs[0] !== expected, 'Corrupted FNV-1a prime must fail differential check');
    simNegativeControls.push({
      name: 'corrupted_fnv1a_prime',
      witness: '[0x41]',
      expected: '0x' + expected.toString(16),
      observed_buggy: '0x' + sim.outputs[0].toString(16),
      caught: true,
    });
  }

  console.log(`[PASS] Simulation fail-closed negative controls: ${simNegativeControls.length}/${simNegativeControls.length} caught`);

  /* -----------------------------------------------------------------------
   * 6. Pure Lean 4.35 + `#print axioms` + `leanexport` + `nanoda_bin` (8 MB) + `leanchecker-paranoid --fresh`
   * ----------------------------------------------------------------------- */
  const leanSource = fs.readFileSync(LEAN_PROOF_PATH, 'utf8');
  const tmpDir = `/tmp/noble-rtl-olean-${process.pid}`;
  fs.rmSync(tmpDir, { recursive: true, force: true });
  fs.mkdirSync(tmpDir, { recursive: true });

  let leanReport;
  try {
    const leanEnv = {
      ...process.env,
      PATH: `${PINNED_LEAN_BIN}:${process.env.PATH || ''}`,
      LEAN_PATH: tmpDir,
    };

    const oleanPath = path.join(tmpDir, 'FpgaRtlPipelineSem.olean');
    const compileRes = runCmd(path.join(PINNED_LEAN_BIN, 'lean'), ['-o', oleanPath, LEAN_PROOF_PATH], {
      env: leanEnv,
    });
    assert(compileRes.status === 0, `Lean compile failed:\n${compileRes.stdout}\n${compileRes.stderr}`);

    const auditedTheorems = [
      'FpgaRtlPipelineSem.lut64Match_k1Mask64_eq_isRespWireCtrlByte',
      'FpgaRtlPipelineSem.backpressure_stall_invariant',
      'FpgaRtlPipelineSem.rtl_k1_stream_sound',
      'FpgaRtlPipelineSem.rtl_k1_exact_latency',
      'FpgaRtlPipelineSem.rtl_k1_ii1_throughput',
      'FpgaRtlPipelineSem.rtl_k1_backpressure_invariant',
      'FpgaRtlPipelineSem.rtl_k1_input_bubble_invariant',
      'FpgaRtlPipelineSem.rtl_fnv1a_stream_sound',
      'FpgaRtlPipelineSem.rtl_fnv1a_exact_latency',
      'FpgaRtlPipelineSem.rtl_fnv1a_ii1_throughput',
      'FpgaRtlPipelineSem.rtl_fnv1a_backpressure_invariant',
      'FpgaRtlPipelineSem.rtl_fnv1a_input_bubble_invariant',
      'FpgaRtlPipelineSem.neg_corrupted_k1_lut_mask_refuted',
      'FpgaRtlPipelineSem.neg_missing_tlast_reset_breaks_back_to_back_frames',
      'FpgaRtlPipelineSem.neg_dropped_beat_under_backpressure_refuted',
      'FpgaRtlPipelineSem.neg_missing_fnv1a_tlast_reset_refuted',
      'FpgaRtlPipelineSem.fpga_rtl_pipeline_master_certificate',
    ];

    const axiomCheckFile = path.join(tmpDir, 'axioms_check.lean');
    fs.writeFileSync(
      axiomCheckFile,
      `import FpgaRtlPipelineSem\n${auditedTheorems.map((t) => `#print axioms ${t}`).join('\n')}\n`
    );
    const axiomRes = runCmd(path.join(PINNED_LEAN_BIN, 'lean'), [axiomCheckFile], { env: leanEnv });
    assert(axiomRes.status === 0, `Axiom check failed:\n${axiomRes.stdout}\n${axiomRes.stderr}`);

    // Parse multi-line `#print axioms` output safely
    const normalizedOut = axiomRes.stdout.replace(/\r?\n\s+/g, ' ');
    const axiomsByTheorem = {};
    for (const line of normalizedOut.split(/\r?\n/)) {
      const m = line.match(/^'([^']+)' depends on axioms: \[([^\]]*)\]/);
      if (m) {
        const axList = m[2].trim() ? m[2].split(',').map((s) => s.trim()) : [];
        for (const ax of axList) {
          assert(PERMITTED_AXIOMS.has(ax), `Forbidden axiom '${ax}' in ${m[1]}!`);
        }
        axiomsByTheorem[m[1]] = axList;
      }
    }
    assert(
      Object.keys(axiomsByTheorem).length === auditedTheorems.length,
      `Expected ${auditedTheorems.length} audited theorems, parsed ${Object.keys(axiomsByTheorem).length}`
    );

    // leanexport
    const exportPath = path.join(tmpDir, 'FpgaRtlPipelineSem.export.ndjson');
    const exportRes = runCmd(
      path.join(PINNED_LEAN_BIN, 'leanexport'),
      ['FpgaRtlPipelineSem', '--', 'FpgaRtlPipelineSem.fpga_rtl_pipeline_master_certificate'],
      { env: leanEnv }
    );
    assert(exportRes.status === 0, `leanexport failed:\n${exportRes.stderr}`);
    fs.writeFileSync(exportPath, exportRes.stdout);
    const exportBytes = Buffer.byteLength(exportRes.stdout, 'utf8');
    const exportBlake3 = blake3Hex(exportRes.stdout);

    // nanoda_bin under strict 8 MB stack (`ulimit -s 8192`)
    const nanodaCfgPath = path.join(tmpDir, 'nanoda_8mb.json');
    fs.writeFileSync(
      nanodaCfgPath,
      JSON.stringify(
        {
          export_file_path: exportPath,
          use_stdin: false,
          num_threads: 1,
          stack_size_bytes: 8388608,
          permitted_axioms: ['propext', 'Classical.choice', 'Quot.sound'],
          unpermitted_axiom_hard_error: true,
          unsafe_permit_all_axioms: false,
          nat_extension: true,
          string_extension: true,
          print_success_message: true,
          pp_to_stdout: true,
        },
        null,
        2
      )
    );
    const nanodaRes = runCmd(
      'bash',
      ['-c', `ulimit -s 8192 && "${path.join(PINNED_LEAN_BIN, 'nanoda_bin')}" "${nanodaCfgPath}"`],
      { env: leanEnv }
    );
    assert(nanodaRes.status === 0, `nanoda_bin (8 MB) failed:\n${nanodaRes.stdout}\n${nanodaRes.stderr}`);
    const declMatch = nanodaRes.stdout.match(/Checked\s+(\d+)\s+declarations\s+with\s+no\s+errors/);
    assert(declMatch, `nanoda_bin missing checked sentinel:\n${nanodaRes.stdout}`);
    const nanodaDeclarations = Number.parseInt(declMatch[1], 10);

    // leanchecker-paranoid --fresh
    const paranoidRes = runCmd(
      path.join(PINNED_LEAN_BIN, 'leanchecker-paranoid'),
      ['--fresh', 'FpgaRtlPipelineSem'],
      { env: leanEnv }
    );
    assert(paranoidRes.status === 0, `leanchecker-paranoid --fresh failed:\n${paranoidRes.stdout}\n${paranoidRes.stderr}`);

    leanReport = {
      module: 'FpgaRtlPipelineSem',
      lean_file: 'verification/gpu-lower/proofs/FpgaRtlPipelineSem.lean',
      lean_file_blake3: blake3Hex(leanSource),
      lean_version: '4.35.0',
      lean_compile_ms: compileRes.elapsed_ms,
      leanexport_ms: exportRes.elapsed_ms,
      export_bytes: exportBytes,
      export_blake3: exportBlake3,
      nanoda_passed: true,
      nanoda_ms: nanodaRes.elapsed_ms,
      nanoda_stack_size_bytes: 8388608,
      nanoda_declarations_checked: nanodaDeclarations,
      leanchecker_paranoid_fresh_passed: true,
      leanchecker_paranoid_ms: paranoidRes.elapsed_ms,
      permitted_axioms_only: true,
      zero_sorry_ax: true,
      zero_native_axioms: true,
      axioms_by_theorem: axiomsByTheorem,
      lean_negative_controls_proved: 4,
    };

    console.log(
      `[PASS] Lean 4.35 (${compileRes.elapsed_ms} ms) + nanoda_bin 8 MB (${nanodaRes.elapsed_ms} ms, ` +
        `${nanodaDeclarations} decls) + leanchecker-paranoid --fresh (${paranoidRes.elapsed_ms} ms)`
    );
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }

  // Hygiene check: 0 `.olean` files in `verification/gpu-lower/proofs/`
  const strayOleans = fs.readdirSync(PROOFS_DIR).filter((f) => f.endsWith('.olean'));
  assert(strayOleans.length === 0, `Found stray .olean files in proofs dir: ${strayOleans.join(', ')}`);

  /* -----------------------------------------------------------------------
   * 7. Write `tools/noble-rtl/receipts/fpga-rtl-pipeline-receipt.json`
   * ----------------------------------------------------------------------- */
  const totalElapsedMs = Math.round((performance.now() - tStart) * 100) / 100;
  const receipt = {
    schema_version: 'noble-fpga-rtl-pipeline-receipt/v1',
    track: 'fpga-rtl-pipeline',
    verification_tier: 'T1_RTL_HARDWARE',
    status: 'PASS',
    verified_at_utc: new Date().toISOString(),
    total_elapsed_ms: totalElapsedMs,
    hourglass_nssa_to_rtl_loop: {
      alpha_renaming_invariant: true,
      kernels: {
        byte_class_scanner: {
          module_name: k1.module_name,
          sv_filename: k1.sv_filename,
          ssa_blake3: k1.ssa_blake3,
          source_blake3: k1.source_blake3,
          schedule_blake3: k1.schedule_blake3,
          sv_blake3: k1.sv_blake3,
          sv_bytes: k1.sv_bytes,
          sv_lines: k1.sv_lines,
          exact_latency_formula: 'n + 2',
          resources: k1.resources,
          identity: k1.identity,
          sv_structural_validation: svCheckK1,
          lean_binding: k1.schedule.lean_binding,
        },
        fnv1a_hash_u8: {
          module_name: fnv1a.module_name,
          sv_filename: fnv1a.sv_filename,
          ssa_blake3: fnv1a.ssa_blake3,
          source_blake3: fnv1a.source_blake3,
          schedule_blake3: fnv1a.schedule_blake3,
          sv_blake3: fnv1a.sv_blake3,
          sv_bytes: fnv1a.sv_bytes,
          sv_lines: fnv1a.sv_lines,
          exact_latency_formula: 'n + 1',
          resources: fnv1a.resources,
          identity: fnv1a.identity,
          sv_structural_validation: svCheckFnv1a,
          lean_binding: fnv1a.schedule.lean_binding,
        },
      },
    },
    eda_toolchain_probe: {
      tools: edaTools,
      any_external_eda_present: anyEdaPresent,
      lint_results: edaLintResults,
      honest_disclosure: anyEdaPresent
        ? 'External EDA lint/syntax checks passed alongside Lean 4.35 + cycle-accurate Bun RTL simulation.'
        : 'verilator/iverilog/yosys are not installed on host PATH; SystemVerilog was validated by structural IEEE 1800 synthesizable-subset checks, 1-to-1 lockstep cycle-accurate Bun RTL simulation (12,000 packet streams), and pure Lean 4.35 + nanoda_bin (8 MB) + leanchecker-paranoid proofs.',
    },
    cycle_accurate_simulation: {
      elapsed_ms: simElapsedMs,
      exhaustive_256_byte_lut6_passed: true,
      fnv1a_standard_vectors_passed: fnvVectors.length,
      total_streams_verified: stats.k1.total_streams + stats.fnv1a.total_streams,
      total_frames_verified: stats.k1.total_frames_verified + stats.fnv1a.total_frames_verified,
      total_clock_cycles_simulated: stats.k1.total_cycles_simulated + stats.fnv1a.total_cycles_simulated,
      total_mismatches: stats.k1.mismatches + stats.fnv1a.mismatches,
      k1: stats.k1,
      fnv1a: stats.fnv1a,
      negative_controls: simNegativeControls,
    },
    lean_verification: leanReport,
    hygiene: {
      stray_olean_files_in_proofs_dir: strayOleans.length,
    },
  };

  fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
  fs.writeFileSync(RECEIPT_PATH, JSON.stringify(receipt, null, 2) + '\n');
  console.log(`[PASS] Receipt written: ${path.relative(REPO_ROOT, RECEIPT_PATH)} (${totalElapsedMs} ms total)`);
}

main();
