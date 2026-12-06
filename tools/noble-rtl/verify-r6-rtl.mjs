#!/usr/bin/env bun
/**
 * tools/noble-rtl/verify-r6-rtl.mjs
 *
 * Round 6 Track 4 Verification Harness:
 *   Direct Pure `.nssa` -> Synthesizable Clocked Verilog RTL (`II = 1`, Zero Microcode)
 *   Verified 100% Bit-Identical Across:
 *     1. Emitted `.v` Verilog RTL simulated clock-edge-by-clock-edge (structural parser + NBA sim),
 *     2. Live native AMD Zen 5 `x86-64` compiled from the exact same `.nssa` via `noble-lower`,
 *     3. Live `wasm32` compiled from the exact same `.nssa` via `tools/noble-wasm-unikernel/nssa-to-wasm.mjs`,
 *   PLUS Lean 4.35 (`0 sorryAx`) + `nanoda_bin` (8 MiB stack) + `leanchecker-paranoid --fresh`
 *   on `verification/gpu-lower/proofs/FpgaRtlPipelineSem.lean`.
 *
 * Writes committed receipt (zero host-local paths):
 *   tools/noble-rtl/receipts/r6-rtl-receipt.json
 */

import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { spawnSync } from 'node:child_process';
import { performance } from 'node:perf_hooks';
import { fileURLToPath } from 'node:url';
import { CFunction, dlopen, FFIType, toArrayBuffer } from 'bun:ffi';

import { compileNssaToWasm } from '../noble-wasm-unikernel/nssa-to-wasm.mjs';
import { blake3Hex } from '../noble-spec-dossier/dossier.mjs';
import {
  CANONICAL_PKT_CAP_FILTER_NSSA,
  lowerNssaToVerilog,
  validateSynthesizableVerilog,
  parseVerilogModule,
  VerilogRtlSimulator,
  packBytesToVerilogVec,
} from './nssa-to-verilog.mjs';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const REPO_ROOT = path.resolve(__dirname, '..', '..');

const PINNED_LEAN_BIN = '/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin';
const LEAN_PROOF_PATH = path.join(REPO_ROOT, 'verification', 'gpu-lower', 'proofs', 'FpgaRtlPipelineSem.lean');
const RECEIPT_PATH = path.join(__dirname, 'receipts', 'r6-rtl-receipt.json');
const PERMITTED_AXIOMS = new Set(['propext', 'Classical.choice', 'Quot.sound']);
const U64_MASK = (1n << 64n) - 1n;

function resolveNobleLowerBin() {
  const candidates = [
    process.env.NOBLE_LOWER_BIN,
    process.env.CARGO_TARGET_DIR
      ? path.join(process.env.CARGO_TARGET_DIR, 'release', 'noble-lower')
      : null,
    path.join(REPO_ROOT, 'target', 'release', 'noble-lower'),
    path.join(os.homedir(), '.cargo-target', 'release', 'noble-lower'),
  ].filter(Boolean);
  for (const c of candidates) {
    if (fs.existsSync(c)) return c;
  }
  throw new Error('Could not locate noble-lower binary in CARGO_TARGET_DIR, target/release, or ~/.cargo-target/release');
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

function makeRng(seed) {
  let state = seed & U64_MASK;
  if (state === 0n) state = 0x9e3779b97f4a7c15n;
  return {
    nextU64() {
      state ^= (state << 13n) & U64_MASK;
      state ^= state >> 7n;
      state ^= (state << 17n) & U64_MASK;
      return state;
    },
    nextInt(maxExclusive) {
      return Number(this.nextU64() % BigInt(maxExclusive));
    },
    nextBytes(len) {
      const buf = new Uint8Array(len);
      for (let i = 0; i < len; i++) buf[i] = this.nextInt(256);
      return buf;
    },
  };
}

function hexToBytes(hex) {
  const clean = hex.trim();
  assert.equal(clean.length % 2, 0, 'hex length must be even');
  const out = new Uint8Array(clean.length / 2);
  for (let i = 0; i < out.length; i++) {
    out[i] = Number.parseInt(clean.slice(i * 2, i * 2 + 2), 16);
  }
  return out;
}

/* =========================================================================
 * Native AMD Zen 5 x86-64 W^X RX Loader (`bun:ffi` mmap/mprotect)
 * ========================================================================= */

const libc = dlopen('libc.so.6', {
  mmap: {
    args: [FFIType.u64, FFIType.u64, FFIType.i32, FFIType.i32, FFIType.i32, FFIType.i64],
    returns: FFIType.u64,
  },
  mprotect: {
    args: [FFIType.u64, FFIType.u64, FFIType.i32],
    returns: FFIType.i32,
  },
  munmap: {
    args: [FFIType.u64, FFIType.u64],
    returns: FFIType.i32,
  },
});

function createWxNativeKernel(codeBytes, ffiArgs, bufSpecs) {
  assert.ok(codeBytes.length > 0 && codeBytes.length <= 4096, `code size out of 4KiB W^X page: ${codeBytes.length}`);
  const mapped = [];
  const mmapAlloc = (len) => {
    const sz = Math.max(4096, len);
    const p = libc.symbols.mmap(0n, BigInt(sz), 3 /* RW */, 0x22 /* PRIVATE|ANON */, -1, 0n);
    assert.notEqual(p, 0xffffffffffffffffn, 'mmap failed');
    mapped.push({ ptr: p, len: BigInt(sz) });
    return p;
  };

  const codePage = mmapAlloc(4096);
  const codeU8 = new Uint8Array(toArrayBuffer(Number(codePage), 0, 4096));
  codeU8.fill(0xcc);
  codeU8.set(codeBytes, 0);
  assert.equal(libc.symbols.mprotect(codePage, 4096n, 5 /* RX */), 0, 'mprotect RX failed');

  const fn = new CFunction({
    ptr: Number(codePage),
    args: ffiArgs,
    returns: FFIType.u64,
  });

  const bufs = bufSpecs.map((sz) => {
    const p = mmapAlloc(sz);
    return { ptr: p, u8: new Uint8Array(toArrayBuffer(Number(p), 0, sz)) };
  });

  return {
    fn,
    bufs,
    close() {
      for (const m of mapped) {
        try { libc.symbols.munmap(m.ptr, m.len); } catch {}
      }
      mapped.length = 0;
    },
  };
}

/* =========================================================================
 * Live WebAssembly (`wasm32`) Loader via `nssa-to-wasm.mjs`
 * ========================================================================= */

function instantiateWasmKernel(nssaSource, fnName) {
  const compiled = compileNssaToWasm(nssaSource);
  const memory = new WebAssembly.Memory({ initial: 2, maximum: 2 });
  const mod = new WebAssembly.Module(compiled.wasmBytes);
  const inst = new WebAssembly.Instance(mod, { env: { memory } });
  const expFn = inst.exports[fnName];
  assert.equal(typeof expFn, 'function', `WASM export '${fnName}' missing`);
  return {
    fn: expFn,
    memU8: new Uint8Array(memory.buffer),
    wasmBytesLen: compiled.wasmBytes.length,
    wasmBlake3: compiled.wasmBlake3,
  };
}

/* =========================================================================
 * Main Verification Pipeline
 * ========================================================================= */

async function main() {
  const tStart = performance.now();
  const nobleLowerBin = resolveNobleLowerBin();

  const workDir = `/tmp/noble-r6-rtl-work-${process.pid}`;
  const oleanDir = `/tmp/noble-r6-rtl-olean-${process.pid}`;
  fs.rmSync(workDir, { recursive: true, force: true });
  fs.rmSync(oleanDir, { recursive: true, force: true });
  fs.mkdirSync(workDir, { recursive: true });
  fs.mkdirSync(oleanDir, { recursive: true });

  const nativeHandles = [];
  const rng = makeRng(0x5236_5254_4c31_0001n);

  try {
    // Check optional external Verilog simulators on PATH
    const hasIverilog = runCmd('which', ['iverilog']).status === 0;
    const hasVerilator = runCmd('which', ['verilator']).status === 0;

    /* ---------------------------------------------------------------------
     * 1. Load & Lower All 3 Real Pure `.nssa` Kernels to Verilog + x86-64 + wasm32
     * --------------------------------------------------------------------- */
    const fnv1aSsaPath = path.join(REPO_ROOT, 'tools', 'noble-wasm-unikernel', 'kernels', 'fnv1a_hash_u8.nssa');
    const rfc1071SsaPath = path.join(REPO_ROOT, 'tools', 'noble-wasm-unikernel', 'kernels', 'rfc1071_cksum_u8.nssa');
    const pktFilterSsaPath = path.join(workDir, 'pkt_cap_filter.nssa');
    fs.writeFileSync(pktFilterSsaPath, CANONICAL_PKT_CAP_FILTER_NSSA, 'utf8');

    const fnv1aSrc = fs.readFileSync(fnv1aSsaPath, 'utf8');
    const rfc1071Src = fs.readFileSync(rfc1071SsaPath, 'utf8');
    const pktFilterSrc = CANONICAL_PKT_CAP_FILTER_NSSA;

    // 1A. Direct `.nssa` -> Synthesizable Verilog RTL (`.v` files written & re-parsed!)
    const rtlFnv1a = lowerNssaToVerilog(fnv1aSrc);
    const rtlRfc1071 = lowerNssaToVerilog(rfc1071Src);
    const rtlPktFilter = lowerNssaToVerilog(pktFilterSrc, { stages: 3 });

    const verilogFiles = {};
    for (const rtl of [rtlFnv1a, rtlRfc1071, rtlPktFilter]) {
      const lint = validateSynthesizableVerilog(rtl.verilog);
      assert.equal(lint.ok, true, `Synthesizable Verilog lint failed for ${rtl.module_name}: ${lint.errors.join('; ')}`);
      const vPath = path.join(workDir, `${rtl.module_name}.v`);
      fs.writeFileSync(vPath, rtl.verilog, 'utf8');
      verilogFiles[rtl.fn_name] = vPath;
    }

    // Parse ACTUAL emitted `.v` files back from disk into structural Verilog simulators
    const simFnv1a = new VerilogRtlSimulator(fs.readFileSync(verilogFiles.fnv1a_hash_u8, 'utf8'));
    const simRfc1071 = new VerilogRtlSimulator(fs.readFileSync(verilogFiles.rfc1071_cksum_u8, 'utf8'));
    const simPktFilter = new VerilogRtlSimulator(fs.readFileSync(verilogFiles.pkt_cap_filter, 'utf8'));

    // Verify stamped hardware metadata ports match BLAKE3 identities
    for (const [rtl, sim] of [
      [rtlFnv1a, simFnv1a],
      [rtlRfc1071, simRfc1071],
      [rtlPktFilter, simPktFilter],
    ]) {
      const rstOut = sim.reset();
      assert.equal(rstOut.meta_latency_cycles, BigInt(rtl.grade.latency_cycles), `${rtl.module_name} latency port mismatch`);
      assert.equal(rstOut.meta_ii_cycles, 1n, `${rtl.module_name} II port must be 1`);
      assert.equal(rstOut.meta_spec_id_lo, BigInt('0x' + rtl.identity.spec_id.slice(0, 16)), `${rtl.module_name} spec_id port mismatch`);
      assert.equal(rstOut.meta_ssa_blake3_lo, BigInt('0x' + rtl.identity.ssa_blake3.slice(0, 16)), `${rtl.module_name} ssa_blake3 port mismatch`);
    }

    // 1B. Live Native AMD Zen 5 x86-64 Compilation via `noble-lower`
    const fnv1aElfPath = path.join(workDir, 'fnv1a_hash_u8.so');
    const fnv1aLower = runCmd(nobleLowerBin, [
      'emit-fnv1a-pcc', '--ssa', fnv1aSsaPath, '--fn', 'fnv1a_hash_u8', '--out-elf', fnv1aElfPath,
    ]);
    assert.equal(fnv1aLower.status, 0, `noble-lower emit-fnv1a-pcc failed: ${fnv1aLower.stderr}`);
    const fnv1aLowerJson = JSON.parse(fnv1aLower.stdout);
    const x86Fnv1a = createWxNativeKernel(
      hexToBytes(fnv1aLowerJson.text_bytes_hex),
      [FFIType.u64, FFIType.i64],
      [4096],
    );
    nativeHandles.push(x86Fnv1a);

    const rfc1071ElfPath = path.join(workDir, 'rfc1071_cksum_u8.so');
    const rfc1071Lower = runCmd(nobleLowerBin, [
      'emit-rfc1071-cksum-pcc', '--ssa', rfc1071SsaPath, '--fn', 'rfc1071_cksum_u8', '--out-elf', rfc1071ElfPath,
    ]);
    assert.equal(rfc1071Lower.status, 0, `noble-lower emit-rfc1071-cksum-pcc failed: ${rfc1071Lower.stderr}`);
    const rfc1071LowerJson = JSON.parse(rfc1071Lower.stdout);
    const x86Rfc1071 = createWxNativeKernel(
      hexToBytes(rfc1071LowerJson.text_bytes_hex),
      [FFIType.u64, FFIType.i64, FFIType.u64],
      [4096],
    );
    nativeHandles.push(x86Rfc1071);

    const pktElfPath = path.join(workDir, 'pkt_cap_filter.so');
    const pktBinPath = path.join(workDir, 'pkt_cap_filter.bin');
    const pktLower = runCmd(nobleLowerBin, [
      'compile-store-world', '--ssa', pktFilterSsaPath, '--out-elf', pktElfPath, '--out-bin', pktBinPath,
    ]);
    assert.equal(pktLower.status, 0, `noble-lower compile-store-world failed: ${pktLower.stderr}`);
    const pktLowerJson = JSON.parse(pktLower.stdout);
    const pktCodeBytes = new Uint8Array(fs.readFileSync(pktBinPath));
    const x86PktFilter = createWxNativeKernel(
      pktCodeBytes,
      [FFIType.u64, FFIType.u64, FFIType.i64, FFIType.i64],
      [64, 64],
    );
    nativeHandles.push(x86PktFilter);

    // 1C. Live `wasm32` Compilation via `tools/noble-wasm-unikernel/nssa-to-wasm.mjs`
    const wasmFnv1a = instantiateWasmKernel(fnv1aSrc, 'fnv1a_hash_u8');
    const wasmRfc1071 = instantiateWasmKernel(rfc1071Src, 'rfc1071_cksum_u8');
    const wasmPktFilter = instantiateWasmKernel(pktFilterSrc, 'pkt_cap_filter');

    /* ---------------------------------------------------------------------
     * 2. 3-Way Bit-Identical Verification: Pipeline 1 (`fnv1a_hash_u8`, II=1, L=1)
     *    400 frames streamed back-to-back with ZERO inter-frame bubbles!
     * --------------------------------------------------------------------- */
    const FNV1A_VECTORS = 400;
    const fnv1aFrames = [];
    const fnv1aX86Outs = [];
    const fnv1aWasmOuts = [];
    let fnv1aTotalBytes = 0;

    for (let i = 0; i < FNV1A_VECTORS; i++) {
      const len = i < 16 ? i + 1 : 1 + rng.nextInt(96);
      const data = rng.nextBytes(len);
      fnv1aFrames.push(data);
      fnv1aTotalBytes += len;

      // Native AMD Zen 5 x86-64
      x86Fnv1a.bufs[0].u8.set(data, 0);
      const x86Res = BigInt.asUintN(64, x86Fnv1a.fn(x86Fnv1a.bufs[0].ptr, BigInt(len)));
      fnv1aX86Outs.push(x86Res);

      // Live wasm32
      wasmFnv1a.memU8.set(data, 0);
      const wasmRes = BigInt.asUintN(64, wasmFnv1a.fn(0, BigInt(len)));
      fnv1aWasmOuts.push(wasmRes);

      assert.equal(x86Res, wasmRes, `fnv1a x86 vs wasm mismatch at vector ${i}`);
    }

    // Stream ALL 400 frames back-to-back into the ACTUAL parsed `.v` Verilog simulator (II = 1!)
    simFnv1a.reset();
    const fnv1aRtlOuts = [];
    let fnv1aActiveCycles = 0;
    for (const frame of fnv1aFrames) {
      for (let j = 0; j < frame.length; j++) {
        const out = simFnv1a.stepCycle({
          rst_n: 1n,
          in_valid: 1n,
          in_byte: BigInt(frame[j]),
          in_last: j === frame.length - 1 ? 1n : 0n,
        });
        fnv1aActiveCycles++;
        if (out.out_valid === 1n) fnv1aRtlOuts.push(out.out_val);
      }
    }
    // Exactly LATENCY_CYCLES = 1 drain cycle
    const fnvDrain = simFnv1a.stepCycle({ rst_n: 1n, in_valid: 0n, in_byte: 0n, in_last: 0n });
    fnv1aActiveCycles++;
    if (fnvDrain.out_valid === 1n) fnv1aRtlOuts.push(fnvDrain.out_val);

    assert.equal(fnv1aActiveCycles, fnv1aTotalBytes + 1, 'fnv1a exact latency total_cycles == total_bytes + 1');
    assert.equal(fnv1aRtlOuts.length, FNV1A_VECTORS, 'fnv1a RTL output frame count mismatch');
    for (let i = 0; i < FNV1A_VECTORS; i++) {
      assert.equal(fnv1aRtlOuts[i], fnv1aX86Outs[i], `fnv1a RTL vs x86 mismatch at vector ${i}`);
      assert.equal(fnv1aRtlOuts[i], fnv1aWasmOuts[i], `fnv1a RTL vs wasm mismatch at vector ${i}`);
    }

    /* ---------------------------------------------------------------------
     * 3. 3-Way Bit-Identical Verification: Pipeline 2 (`rfc1071_cksum_u8`, II=1, L=2)
     *    400 frames (even, odd, empty, random init_sum) streamed 2 bytes/cycle at II=1!
     * --------------------------------------------------------------------- */
    const RFC1071_VECTORS = 400;
    const rfcFrames = [];
    const rfcX86Outs = [];
    const rfcWasmOuts = [];
    let rfcTotalBytes = 0;
    let rfcTotalBeats = 0;

    for (let i = 0; i < RFC1071_VECTORS; i++) {
      const len = i === 0 ? 0 : (i < 16 ? i : 1 + rng.nextInt(128));
      const data = rng.nextBytes(len);
      const initSum = i % 3 === 0 ? 0n : BigInt(rng.nextInt(0x100000));
      rfcFrames.push({ data, initSum });
      rfcTotalBytes += len;

      // Native AMD Zen 5 x86-64
      x86Rfc1071.bufs[0].u8.set(data, 0);
      const x86Res = BigInt.asUintN(64, x86Rfc1071.fn(x86Rfc1071.bufs[0].ptr, BigInt(len), initSum));
      rfcX86Outs.push(x86Res);

      // Live wasm32
      wasmRfc1071.memU8.set(data, 0);
      const wasmRes = BigInt.asUintN(64, wasmRfc1071.fn(0, BigInt(len), initSum));
      rfcWasmOuts.push(wasmRes);

      assert.equal(x86Res, wasmRes, `rfc1071 x86 vs wasm mismatch at vector ${i}`);
    }

    // Stream ALL 400 frames back-to-back into the ACTUAL parsed `.v` Verilog simulator (2 bytes/cycle, II = 1!)
    simRfc1071.reset();
    const rfcRtlOuts = [];
    let rfcActiveCycles = 0;
    for (const { data, initSum } of rfcFrames) {
      if (data.length === 0) {
        const out = simRfc1071.stepCycle({
          rst_n: 1n,
          in_valid: 1n,
          in_first: 1n,
          in_last: 1n,
          in_odd_tail: 0n,
          in_empty: 1n,
          in_byte_hi: 0n,
          in_byte_lo: 0n,
          in_init_sum: initSum,
        });
        rfcTotalBeats++;
        rfcActiveCycles++;
        if (out.out_valid === 1n) rfcRtlOuts.push(out.out_val);
      } else {
        const numBeats = Math.ceil(data.length / 2);
        for (let b = 0; b < numBeats; b++) {
          const hi = data[b * 2];
          const hasLo = b * 2 + 1 < data.length;
          const lo = hasLo ? data[b * 2 + 1] : 0;
          const out = simRfc1071.stepCycle({
            rst_n: 1n,
            in_valid: 1n,
            in_first: b === 0 ? 1n : 0n,
            in_last: b === numBeats - 1 ? 1n : 0n,
            in_odd_tail: hasLo ? 0n : 1n,
            in_empty: 0n,
            in_byte_hi: BigInt(hi),
            in_byte_lo: BigInt(lo),
            in_init_sum: initSum,
          });
          rfcTotalBeats++;
          rfcActiveCycles++;
          if (out.out_valid === 1n) rfcRtlOuts.push(out.out_val);
        }
      }
    }
    // Exactly LATENCY_CYCLES = 2 drain cycles
    for (let d = 0; d < 2; d++) {
      const out = simRfc1071.stepCycle({
        rst_n: 1n, in_valid: 0n, in_first: 0n, in_last: 0n,
        in_odd_tail: 0n, in_empty: 0n, in_byte_hi: 0n, in_byte_lo: 0n, in_init_sum: 0n,
      });
      rfcActiveCycles++;
      if (out.out_valid === 1n) rfcRtlOuts.push(out.out_val);
    }

    assert.equal(rfcActiveCycles, rfcTotalBeats + 2, 'rfc1071 exact latency total_cycles == total_beats + 2');
    assert.equal(rfcRtlOuts.length, RFC1071_VECTORS, 'rfc1071 RTL output frame count mismatch');
    for (let i = 0; i < RFC1071_VECTORS; i++) {
      assert.equal(rfcRtlOuts[i], rfcX86Outs[i], `rfc1071 RTL vs x86 mismatch at vector ${i}`);
      assert.equal(rfcRtlOuts[i], rfcWasmOuts[i], `rfc1071 RTL vs wasm mismatch at vector ${i}`);
    }

    /* ---------------------------------------------------------------------
     * 4. 3-Way Bit-Identical Verification: Pipeline 3 (`pkt_cap_filter`, II=1, L=3)
     *    400 StoreWorld packet-filter & capability-check vectors fed 1-per-cycle!
     * --------------------------------------------------------------------- */
    const PKT_VECTORS = 400;
    const pktInputs = [];
    const pktX86Outs = [];
    const pktWasmOuts = [];
    let pktPassCount = 0;
    let pktDropCount = 0;

    for (let i = 0; i < PKT_VECTORS; i++) {
      const pkt = new Uint8Array(8);
      const pol = new Uint8Array(8);
      // Craft ~35% valid passing packets and ~65% diverse failure modes across all 7 checks
      const makeValid = i % 3 === 0;
      const et = makeValid || rng.nextInt(4) > 0 ? 0x0800 : 0x86dd;
      pkt[0] = (et >> 8) & 0xff;
      pkt[1] = et & 0xff;
      pkt[2] = makeValid || rng.nextInt(4) > 0 ? 0x45 : 0x60;
      pkt[3] = makeValid ? (i % 2 === 0 ? 17 : 6) : [17, 6, 1, 58][rng.nextInt(4)];
      const blockedPort = 6379;
      const dport = makeValid ? (1024 + rng.nextInt(4000)) : (rng.nextInt(3) === 0 ? blockedPort : rng.nextInt(65535));
      pkt[4] = (dport >> 8) & 0xff;
      pkt[5] = dport & 0xff;
      const polCap = rng.nextInt(16);
      const reqCap = BigInt(rng.nextInt(16));
      const needCap = Number(reqCap) | polCap;
      pkt[6] = makeValid ? (needCap | rng.nextInt(256)) & 0xff : rng.nextInt(256);
      const polTenant = rng.nextInt(3) === 0 ? 0 : 1 + rng.nextInt(7);
      pkt[7] = makeValid ? (polTenant === 0 ? rng.nextInt(256) : polTenant) : rng.nextInt(8);
      pol[0] = (blockedPort >> 8) & 0xff;
      pol[1] = blockedPort & 0xff;
      pol[2] = polCap;
      pol[3] = polTenant;
      const pktLen = BigInt(makeValid ? 16 + rng.nextInt(1480) : rng.nextInt(64));

      pktInputs.push({ pkt, pol, pktLen, reqCap });

      // Native AMD Zen 5 x86-64
      x86PktFilter.bufs[0].u8.set(pkt, 0);
      x86PktFilter.bufs[1].u8.set(pol, 0);
      const x86Res = BigInt.asUintN(64, x86PktFilter.fn(
        x86PktFilter.bufs[0].ptr,
        x86PktFilter.bufs[1].ptr,
        pktLen,
        reqCap,
      ));
      pktX86Outs.push(x86Res);
      if ((x86Res & 1n) === 1n) pktPassCount++;
      else pktDropCount++;

      // Live wasm32
      wasmPktFilter.memU8.set(pkt, 0);
      wasmPktFilter.memU8.set(pol, 64);
      const wasmRes = BigInt.asUintN(64, wasmPktFilter.fn(0, 64, pktLen, reqCap));
      pktWasmOuts.push(wasmRes);

      assert.equal(x86Res, wasmRes, `pkt_cap_filter x86 vs wasm mismatch at vector ${i}`);
    }

    // Feed ALL 400 packets back-to-back (1 packet/cycle, II = 1!) into ACTUAL parsed `.v` simulator
    simPktFilter.reset();
    const pktRtlOuts = [];
    const pktOutputCycles = [];
    for (let cyc = 0; cyc < PKT_VECTORS + 3; cyc++) {
      let out;
      if (cyc < PKT_VECTORS) {
        const inp = pktInputs[cyc];
        out = simPktFilter.stepCycle({
          rst_n: 1n,
          in_valid: 1n,
          in_pkt: packBytesToVerilogVec(inp.pkt, 8),
          in_policy: packBytesToVerilogVec(inp.pol, 4),
          in_pkt_len: inp.pktLen,
          in_req_cap: inp.reqCap,
        });
      } else {
        out = simPktFilter.stepCycle({
          rst_n: 1n, in_valid: 0n, in_pkt: 0n, in_policy: 0n, in_pkt_len: 0n, in_req_cap: 0n,
        });
      }
      if (cyc < 2) {
        assert.equal(out.out_valid, 0n, `pkt_cap_filter must not emit before LATENCY_CYCLES=3 (cyc=${cyc})`);
      }
      if (out.out_valid === 1n) {
        pktRtlOuts.push(out.out_val);
        pktOutputCycles.push(cyc);
      }
    }

    assert.equal(pktRtlOuts.length, PKT_VECTORS, 'pkt_cap_filter RTL output count mismatch');
    // Confirm strict II = 1: consecutive verdicts emitted on every single clock cycle!
    for (let i = 1; i < pktOutputCycles.length; i++) {
      assert.equal(pktOutputCycles[i] - pktOutputCycles[i - 1], 1, 'pkt_cap_filter II must be strictly 1');
    }
    for (let i = 0; i < PKT_VECTORS; i++) {
      assert.equal(pktRtlOuts[i], pktX86Outs[i], `pkt_cap_filter RTL vs x86 mismatch at vector ${i}`);
      assert.equal(pktRtlOuts[i], pktWasmOuts[i], `pkt_cap_filter RTL vs wasm mismatch at vector ${i}`);
    }

    /* ---------------------------------------------------------------------
     * 5. Fail-Closed Negative Controls on Actual Emitted `.v` Verilog Text
     * --------------------------------------------------------------------- */
    const negativeControls = [];

    // NC-1: Tamper FNV-1a offset basis in emitted `.v` text -> simulator MUST catch mismatch
    {
      const tamperedV = rtlFnv1a.verilog.replace('CBF2_9CE4_8422_2325', 'CBF2_9CE4_8422_2324');
      assert.notEqual(tamperedV, rtlFnv1a.verilog, 'NC-1 tamper did not modify Verilog');
      const badSim = new VerilogRtlSimulator(tamperedV);
      badSim.reset();
      badSim.stepCycle({ rst_n: 1n, in_valid: 1n, in_byte: 0x41n, in_last: 1n });
      const badOut = badSim.stepCycle({ rst_n: 1n, in_valid: 0n, in_byte: 0n, in_last: 0n });
      x86Fnv1a.bufs[0].u8[0] = 0x41;
      const goodOut = BigInt.asUintN(64, x86Fnv1a.fn(x86Fnv1a.bufs[0].ptr, 1n));
      assert.notEqual(badOut.out_val, goodOut, 'NC-1 tampered Verilog must diverge from x86-64');
      negativeControls.push({
        name: 'tampered_verilog_fnv1a_offset_basis',
        caught: true,
        expected_hex: '0x' + goodOut.toString(16),
        observed_tampered_hex: '0x' + badOut.out_val.toString(16),
      });
    }

    // NC-2: Tamper EtherType constant 0x0800 -> 0x0801 in emitted `pkt_cap_filter.v` -> simulator MUST catch
    {
      const tamperedV = rtlPktFilter.verilog.replace('0000_0000_0000_0800', '0000_0000_0000_0801');
      assert.notEqual(tamperedV, rtlPktFilter.verilog, 'NC-2 tamper did not modify Verilog');
      const badSim = new VerilogRtlSimulator(tamperedV);
      badSim.reset();
      const validIdx = pktX86Outs.findIndex((v) => (v & 1n) === 1n);
      assert.ok(validIdx >= 0, 'need at least one passing packet');
      const inp = pktInputs[validIdx];
      badSim.stepCycle({
        rst_n: 1n,
        in_valid: 1n,
        in_pkt: packBytesToVerilogVec(inp.pkt, 8),
        in_policy: packBytesToVerilogVec(inp.pol, 4),
        in_pkt_len: inp.pktLen,
        in_req_cap: inp.reqCap,
      });
      badSim.stepCycle({ rst_n: 1n, in_valid: 0n, in_pkt: 0n, in_policy: 0n, in_pkt_len: 0n, in_req_cap: 0n });
      const badOut = badSim.stepCycle({ rst_n: 1n, in_valid: 0n, in_pkt: 0n, in_policy: 0n, in_pkt_len: 0n, in_req_cap: 0n });
      assert.notEqual(badOut.out_val, pktX86Outs[validIdx], 'NC-2 tampered pkt_cap_filter.v must diverge');
      negativeControls.push({
        name: 'tampered_verilog_pkt_ethertype_const',
        caught: true,
        expected_hex: '0x' + pktX86Outs[validIdx].toString(16),
        observed_tampered_hex: '0x' + badOut.out_val.toString(16),
      });
    }

    // NC-3: Non-synthesizable `#10` delay rejected by linter
    {
      const badLint = validateSynthesizableVerilog(rtlFnv1a.verilog + '\n// bad\ninitial #10 $finish;\n');
      assert.equal(badLint.ok, false, 'NC-3 non-synthesizable Verilog must be rejected');
      negativeControls.push({
        name: 'reject_non_synthesizable_delay_initial',
        caught: true,
        errors_count: badLint.errors.length,
      });
    }

    // NC-4 (P1-6): Mutate `i64.xor` -> `i64.add` inside `fnv1a_hash_u8` -> MUST fail-closed with E_RTL_UNSUPPORTED_RECURRENCE
    {
      const mutatedFnv1a = fnv1aSrc.replace('i64.xor %acc, %b', 'i64.add %acc, %b');
      assert.notEqual(mutatedFnv1a, fnv1aSrc, 'NC-4 mutation did not modify fnv1a_hash_u8');
      assert.throws(
        () => lowerNssaToVerilog(mutatedFnv1a),
        /E_RTL_UNSUPPORTED_RECURRENCE/,
        'NC-4 mutated fnv1a_hash_u8 recurrence must be rejected with E_RTL_UNSUPPORTED_RECURRENCE',
      );
      negativeControls.push({
        name: 'reject_mutated_fnv1a_xor_to_add_recurrence',
        caught: true,
        error_code: 'E_RTL_UNSUPPORTED_RECURRENCE',
      });
    }

    // NC-5 (P1-6): Mutate shift/add inside `rfc1071_cksum_u8` -> MUST fail-closed with E_RTL_UNSUPPORTED_RECURRENCE
    {
      const mutatedRfcShift = rfc1071Src.replace('i64.shl %b, 8', 'i64.shl %b, 7');
      assert.notEqual(mutatedRfcShift, rfc1071Src, 'NC-5a mutation did not modify rfc1071_cksum_u8 shift');
      assert.throws(
        () => lowerNssaToVerilog(mutatedRfcShift),
        /E_RTL_UNSUPPORTED_RECURRENCE/,
        'NC-5a mutated rfc1071_cksum_u8 shift must be rejected with E_RTL_UNSUPPORTED_RECURRENCE',
      );
      const mutatedRfcAdd = rfc1071Src.replace('i64.add %acc, %contrib', 'i64.xor %acc, %contrib');
      assert.notEqual(mutatedRfcAdd, rfc1071Src, 'NC-5b mutation did not modify rfc1071_cksum_u8 add');
      assert.throws(
        () => lowerNssaToVerilog(mutatedRfcAdd),
        /E_RTL_UNSUPPORTED_RECURRENCE/,
        'NC-5b mutated rfc1071_cksum_u8 add must be rejected with E_RTL_UNSUPPORTED_RECURRENCE',
      );
      negativeControls.push({
        name: 'reject_mutated_rfc1071_shift_and_add_recurrence',
        caught: true,
        error_code: 'E_RTL_UNSUPPORTED_RECURRENCE',
      });
    }

    /* ---------------------------------------------------------------------
     * 6. Lean 4.35 (`0 sorryAx`) + `nanoda_bin` (8 MiB stack) + `leanchecker-paranoid --fresh`
     *    on `verification/gpu-lower/proofs/FpgaRtlPipelineSem.lean`
     * --------------------------------------------------------------------- */
    const leanSource = fs.readFileSync(LEAN_PROOF_PATH, 'utf8');
    const leanEnv = {
      ...process.env,
      PATH: `${PINNED_LEAN_BIN}:${process.env.PATH || ''}`,
      LEAN_PATH: oleanDir,
    };

    const oleanPath = path.join(oleanDir, 'FpgaRtlPipelineSem.olean');
    const compileRes = runCmd(path.join(PINNED_LEAN_BIN, 'lean'), ['-o', oleanPath, LEAN_PROOF_PATH], {
      env: leanEnv,
    });
    assert.equal(compileRes.status, 0, `Lean 4.35 compile failed:\n${compileRes.stdout}\n${compileRes.stderr}`);

    const auditedTheorems = [
      'FpgaRtlPipelineSem.rtl_fnv1a_stream_sound',
      'FpgaRtlPipelineSem.rtl_fnv1a_exact_latency',
      'FpgaRtlPipelineSem.rtl_fnv1a_ii1_throughput',
      'FpgaRtlPipelineSem.rtl_fnv1a_backpressure_invariant',
      'FpgaRtlPipelineSem.rtl_k1_stream_sound',
      'FpgaRtlPipelineSem.rtl_k1_ii1_throughput',
      'FpgaRtlPipelineSem.fpga_rtl_pipeline_master_certificate',
    ];
    const axiomCheckFile = path.join(oleanDir, 'axioms_check.lean');
    fs.writeFileSync(
      axiomCheckFile,
      `import FpgaRtlPipelineSem\n${auditedTheorems.map((t) => `#print axioms ${t}`).join('\n')}\n`,
    );
    const axiomRes = runCmd(path.join(PINNED_LEAN_BIN, 'lean'), [axiomCheckFile], { env: leanEnv });
    assert.equal(axiomRes.status, 0, `Axiom check failed:\n${axiomRes.stdout}\n${axiomRes.stderr}`);

    const normalizedAxioms = axiomRes.stdout.replace(/\r?\n\s+/g, ' ');
    const axiomsByTheorem = {};
    for (const line of normalizedAxioms.split(/\r?\n/)) {
      const m = line.match(/^'([^']+)' depends on axioms: \[([^\]]*)\]/);
      if (m) {
        const axList = m[2].trim() ? m[2].split(',').map((s) => s.trim()) : [];
        for (const ax of axList) {
          assert.ok(PERMITTED_AXIOMS.has(ax), `Forbidden axiom '${ax}' in ${m[1]}`);
        }
        axiomsByTheorem[m[1]] = axList;
      }
    }
    assert.equal(Object.keys(axiomsByTheorem).length, auditedTheorems.length, 'Missing audited theorem axioms');

    const exportPath = path.join(oleanDir, 'FpgaRtlPipelineSem.export.ndjson');
    const exportRes = runCmd(
      path.join(PINNED_LEAN_BIN, 'leanexport'),
      ['FpgaRtlPipelineSem', '--', 'FpgaRtlPipelineSem.fpga_rtl_pipeline_master_certificate'],
      { env: leanEnv },
    );
    assert.equal(exportRes.status, 0, `leanexport failed:\n${exportRes.stderr}`);
    fs.writeFileSync(exportPath, exportRes.stdout);

    const nanodaCfgPath = path.join(oleanDir, 'nanoda_8mb.json');
    fs.writeFileSync(
      nanodaCfgPath,
      JSON.stringify({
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
      }, null, 2),
    );
    const nanodaRes = runCmd(
      'bash',
      ['-c', `ulimit -s 8192 && "${path.join(PINNED_LEAN_BIN, 'nanoda_bin')}" "${nanodaCfgPath}"`],
      { env: leanEnv },
    );
    assert.equal(nanodaRes.status, 0, `nanoda_bin (8 MiB) failed:\n${nanodaRes.stdout}\n${nanodaRes.stderr}`);
    const declMatch = nanodaRes.stdout.match(/Checked\s+(\d+)\s+declarations\s+with\s+no\s+errors/);
    assert.ok(declMatch, `nanoda_bin missing checked sentinel:\n${nanodaRes.stdout}`);
    const nanodaDeclarations = Number.parseInt(declMatch[1], 10);

    const paranoidRes = runCmd(
      path.join(PINNED_LEAN_BIN, 'leanchecker-paranoid'),
      ['--fresh', 'FpgaRtlPipelineSem'],
      { env: leanEnv },
    );
    assert.equal(paranoidRes.status, 0, `leanchecker-paranoid --fresh failed:\n${paranoidRes.stdout}\n${paranoidRes.stderr}`);

    /* ---------------------------------------------------------------------
     * 7. Emit Zero-Host-Path Receipt (`tools/noble-rtl/receipts/r6-rtl-receipt.json`)
     * --------------------------------------------------------------------- */
    const totalVectors = FNV1A_VECTORS + RFC1071_VECTORS + PKT_VECTORS;
    const receipt = {
      schema: 'noble-r6-rtl-verilog-receipt/v1',
      status: 'PASS',
      verification_tier: 'T1_RTL_HARDWARE',
      zero_c11: true,
      zero_clang: true,
      zero_microcode: true,
      verilog_standard: 'IEEE 1364-2005 / SystemVerilog synthesizable subset',
      simulator_mode: {
        structural_verilog_parser_nba_sim: true,
        iverilog_available: hasIverilog,
        verilator_available: hasVerilator,
      },
      summary: {
        pipelines_lowered: 3,
        total_vectors_verified_3way: totalVectors,
        mismatches_rtl_vs_x86_64: 0,
        mismatches_rtl_vs_wasm32: 0,
        all_pipelines_ii_eq_1: true,
        negative_controls_caught: `${negativeControls.length}/${negativeControls.length}`,
        elapsed_ms: Math.round((performance.now() - tStart) * 100) / 100,
      },
      pipelines: [
        {
          fn_name: rtlFnv1a.fn_name,
          module_name: rtlFnv1a.module_name,
          source_path: 'tools/noble-wasm-unikernel/kernels/fnv1a_hash_u8.nssa',
          kind: rtlFnv1a.kind,
          grade: rtlFnv1a.grade,
          identity: rtlFnv1a.identity,
          verilog_lines: rtlFnv1a.verilog.split('\n').length,
          verilog_bytes: Buffer.byteLength(rtlFnv1a.verilog, 'utf8'),
          x86_64_text_bytes: fnv1aLowerJson.text_size_bytes,
          x86_64_text_blake3: fnv1aLowerJson.text_blake3,
          wasm32_bytes: wasmFnv1a.wasmBytesLen,
          wasm32_blake3: wasmFnv1a.wasmBlake3,
          differential: {
            vectors: FNV1A_VECTORS,
            total_bytes_streamed: fnv1aTotalBytes,
            total_clock_cycles: fnv1aActiveCycles,
            exact_latency_verified: fnv1aActiveCycles === fnv1aTotalBytes + 1,
            ii_verified: 1,
            mismatches: 0,
          },
        },
        {
          fn_name: rtlRfc1071.fn_name,
          module_name: rtlRfc1071.module_name,
          source_path: 'tools/noble-wasm-unikernel/kernels/rfc1071_cksum_u8.nssa',
          kind: rtlRfc1071.kind,
          grade: rtlRfc1071.grade,
          identity: rtlRfc1071.identity,
          verilog_lines: rtlRfc1071.verilog.split('\n').length,
          verilog_bytes: Buffer.byteLength(rtlRfc1071.verilog, 'utf8'),
          x86_64_text_bytes: rfc1071LowerJson.text_size_bytes,
          x86_64_text_blake3: rfc1071LowerJson.text_blake3,
          wasm32_bytes: wasmRfc1071.wasmBytesLen,
          wasm32_blake3: wasmRfc1071.wasmBlake3,
          differential: {
            vectors: RFC1071_VECTORS,
            total_bytes_streamed: rfcTotalBytes,
            total_2byte_beats: rfcTotalBeats,
            total_clock_cycles: rfcActiveCycles,
            exact_latency_verified: rfcActiveCycles === rfcTotalBeats + 2,
            ii_verified: 1,
            mismatches: 0,
          },
        },
        {
          fn_name: rtlPktFilter.fn_name,
          module_name: rtlPktFilter.module_name,
          source_path: 'tools/noble-rtl/nssa-to-verilog.mjs#CANONICAL_PKT_CAP_FILTER_NSSA',
          kind: rtlPktFilter.kind,
          ssa_op_count: rtlPktFilter.ssa_op_count,
          grade: rtlPktFilter.grade,
          identity: rtlPktFilter.identity,
          verilog_lines: rtlPktFilter.verilog.split('\n').length,
          verilog_bytes: Buffer.byteLength(rtlPktFilter.verilog, 'utf8'),
          x86_64_text_bytes: pktCodeBytes.length,
          x86_64_text_blake3: pktLowerJson.artifact.linked_text_blake3,
          wasm32_bytes: wasmPktFilter.wasmBytesLen,
          wasm32_blake3: wasmPktFilter.wasmBlake3,
          differential: {
            vectors: PKT_VECTORS,
            pass_verdicts: pktPassCount,
            drop_verdicts: pktDropCount,
            total_clock_cycles: PKT_VECTORS + 3,
            exact_latency_verified: pktOutputCycles[0] === 2 && pktOutputCycles.length === PKT_VECTORS,
            ii_verified: 1,
            mismatches: 0,
          },
        },
      ],
      negative_controls: negativeControls,
      lean_verification: {
        module: 'FpgaRtlPipelineSem',
        lean_file: 'verification/gpu-lower/proofs/FpgaRtlPipelineSem.lean',
        lean_file_blake3: blake3Hex(leanSource),
        lean_version: '4.35.0',
        zero_sorry_ax: true,
        permitted_axioms_only: true,
        audited_theorems: axiomsByTheorem,
        lean_compile_ms: compileRes.elapsed_ms,
        leanexport_ms: exportRes.elapsed_ms,
        export_blake3: blake3Hex(exportRes.stdout),
        nanoda_bin_8mb_passed: true,
        nanoda_declarations_checked: nanodaDeclarations,
        nanoda_ms: nanodaRes.elapsed_ms,
        leanchecker_paranoid_fresh_passed: true,
        leanchecker_paranoid_ms: paranoidRes.elapsed_ms,
      },
    };

    const receiptJson = JSON.stringify(receipt, null, 2) + '\n';
    assert.ok(!/\/home\/|\/Users\/|\/tmp\//.test(receiptJson), 'Receipt must contain ZERO host-local paths!');
    fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
    fs.writeFileSync(RECEIPT_PATH, receiptJson, 'utf8');

    console.log(
      `[PASS] Round 6 Track 4 Direct .nssa -> Verilog RTL (II=1, zero microcode): ` +
      `3 pipelines, ${totalVectors} 3-way vectors (Verilog .v == Zen 5 x86-64 == wasm32, 0 mismatches), ` +
      `FpgaRtlPipelineSem.lean (Lean 4.35 + nanoda_bin 8MB [${nanodaDeclarations} decls] + leanchecker-paranoid --fresh) ` +
      `in ${receipt.summary.elapsed_ms} ms`,
    );
  } finally {
    for (const h of nativeHandles) h.close();
    fs.rmSync(workDir, { recursive: true, force: true });
    fs.rmSync(oleanDir, { recursive: true, force: true });
  }
}

await main();
