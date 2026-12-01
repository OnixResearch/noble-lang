#!/usr/bin/env bun
/**
 * End-to-End Headless Bun WebAssembly Verification Suite (`GPU-HW-55E`)
 *
 * Verifies the Clean-Slate Direct Noble-SSA -> WebAssembly 1.0 Compiler (`nssa-to-wasm.mjs`)
 * AND its live direct WASM-to-WASM shared-memory integration inside the Noble Browser
 * WASM Unikernel Platform (`noble-resp.wasm`, `noble-http.wasm`, `noble-kernels.wasm`):
 *   1. Compiles ALL 5 REAL Noble-SSA `.nssa` kernels directly to WebAssembly 1.0
 *      (ZERO Clang/LLVM for Noble kernels!) and runs 1,250+ randomized + edge-case
 *      differential tests inside `WebAssembly.instantiate` (`0` mismatches!).
 *   2. Verifies `noble-http.wasm` (`< 32 KB`, `--import-memory`, ARP + ICMP + HTTP
 *      GET /, /health, /stats, POST /echo, 404 + Tamper + Stub).
 *   3. Verifies `noble-resp.wasm` (`< 64 KB`, `--import-memory`, importing `env.noble_k1_scan`
 *      DIRECTLY from Noble-SSA-compiled `noble-kernels.wasm` on shared `WebAssembly.Memory`):
 *      - sub-5ms cold boot, ICMP Echo, 13/13 live virtual Ethernet/TCP conformance
 *      - live single-op latency & pipelined P=64 req/s benchmark
 *      - BLAKE3 tamper fail-closed halt (BOTH `tamper: true` AND real 1-byte mutation of `noble-kernels.wasm`)
 *      - live in-process Noble-SSA compile & hot-swap -> 13/13 conformance PASS
 *      - causal stub ablation (`k1_calls == 1`, `k1_ctrl_bytes == 0`, `k1_fast_skips == 1`, `cmds_served == 0`)
 *   4. Verifies `serve.mjs` serves every asset (including `/nssa-to-wasm.mjs`, `/noble-kernels.wasm`,
 *      and all 5 `/kernels/*.nssa`) with `200 OK` and exact MIME types.
 *   5. Writes `tools/noble-wasm-unikernel/receipt.json`.
 */

import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

import { KERNEL_FILES, buildAllDefaultGuests } from './build-wasm-unikernel.mjs';
import { NobleUnikernel } from './noble-vm.mjs';
import { compileNssaToWasm } from './nssa-to-wasm.mjs';
import {
  encodeRespCommand,
  runRespBenchmark,
  runRespConformance,
} from './protocols/resp.mjs';
import { startDevServer } from './serve.mjs';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const RECEIPT_PATH = path.join(__dirname, 'receipt.json');

/* =========================================================================
 * Deterministic PRNG (xorshift64*) & Independent JS Reference Oracles
 * ========================================================================= */

function makeRng(seed = 0x55e0c0ffee123456n) {
  let x = BigInt.asUintN(64, seed);
  return {
    u64() {
      x ^= x >> 12n;
      x ^= BigInt.asUintN(64, x << 25n);
      x ^= x >> 27n;
      return BigInt.asUintN(64, x * 0x2545f4914f6cdd1dn);
    },
    u32(maxExclusive) {
      return Number(this.u64() % BigInt(maxExclusive));
    },
    bytes(len, biasCtrl = false) {
      const out = new Uint8Array(len);
      const ctrl = [36, 43, 58, 45, 42, 13, 10];
      for (let i = 0; i < len; i++) {
        if (biasCtrl && this.u32(4) === 0) {
          out[i] = ctrl[this.u32(ctrl.length)];
        } else {
          out[i] = this.u32(256);
        }
      }
      return out;
    },
  };
}

const RESP_CTRL = new Set([36, 43, 58, 45, 42, 13, 10]);

function oracleRespWireCtrlScan(bytes, n) {
  let cnt = 0n;
  for (let i = 0; i < n; i++) {
    if (RESP_CTRL.has(bytes[i])) cnt++;
  }
  return cnt;
}

function oracleRespIndexLf(bytes, n, maxOffsets) {
  const offsets = [];
  for (let i = 0; i < n; i++) {
    if (bytes[i] === 10 && offsets.length < maxOffsets) {
      offsets.push(BigInt(i));
    }
  }
  return offsets;
}

function oracleFnv1a64(bytes, n) {
  let h = 0xcbf29ce484222325n;
  for (let i = 0; i < n; i++) {
    h ^= BigInt(bytes[i]);
    h = BigInt.asUintN(64, h * 0x100000001b3n);
  }
  return BigInt.asIntN(64, h);
}

function oracleRfc1071(bytes, n, initSum) {
  let sum = BigInt.asUintN(64, initSum);
  for (let i = 0; i < n; i++) {
    sum = BigInt.asUintN(64, sum + ((i & 1) ? BigInt(bytes[i]) : (BigInt(bytes[i]) << 8n)));
  }
  while ((sum >> 16n) !== 0n) {
    sum = (sum & 0xffffn) + (sum >> 16n);
  }
  return (~sum) & 0xffffn;
}

function oracleBytesEq(a, b, n) {
  for (let i = 0; i < n; i++) {
    if (a[i] !== b[i]) return 0n;
  }
  return 1n;
}

/* =========================================================================
 * Stage 1: Verify Direct Noble-SSA -> WASM Compiler + 5-Kernel Diff Tests
 * ========================================================================= */

async function verifyNobleSsaKernels(kernelsBuild) {
  console.log('\n=== [1/4] Verifying Direct Noble-SSA -> WASM Compiler & All 5 Kernels ===');

  const rng = makeRng();
  const mem = new WebAssembly.Memory({ initial: 4 });
  const u8 = new Uint8Array(mem.buffer);
  const dv = new DataView(mem.buffer);

  // Instantiate combined multi-export `noble-kernels.wasm`
  const { instance: combinedInst } = await WebAssembly.instantiate(kernelsBuild.wasmBytes, {
    env: { memory: mem },
  });

  // Also instantiate each individual kernel `.wasm` to verify single-kernel compilation
  const indivExports = {};
  for (const k of kernelsBuild.individual) {
    assert.equal(k.wasmBytes[0], 0x00);
    assert.equal(k.wasmBytes[1], 0x61);
    assert.equal(k.wasmBytes[2], 0x73);
    assert.equal(k.wasmBytes[3], 0x6d);
    assert.equal(WebAssembly.validate(k.wasmBytes), true);
    assert.ok(k.wat.includes(`(export "${k.exportName}")`));
    const { instance } = await WebAssembly.instantiate(k.wasmBytes, { env: { memory: mem } });
    indivExports[k.exportName] = instance.exports[k.exportName];
  }

  const CASES_PER_KERNEL = 250;
  const kernelReports = {};

  // --- 1. resp_wire_ctrl_scan ---
  {
    const IN_PTR = 0x1000;
    const OUT_PTR = 0x4000;
    const fComb = combinedInst.exports.resp_wire_ctrl_scan;
    const fIndiv = indivExports.resp_wire_ctrl_scan;
    let mismatches = 0;

    const edgeCases = [
      { bytes: new Uint8Array(0), n: 0 },
      { bytes: new Uint8Array([36, 13, 10]), n: -1 },
      { bytes: Uint8Array.from({ length: 256 }, (_, i) => i), n: 256 },
      { bytes: new TextEncoder().encode('*3\r\n$3\r\nSET\r\n$3\r\nfoo\r\n$3\r\nbar\r\n'), n: 31 },
      { bytes: new TextEncoder().encode('abcdefghijklmnopqrstuvwxyz0123456789'), n: 36 },
      { bytes: new Uint8Array(1024).fill(10), n: 1024 },
    ];

    for (let t = 0; t < CASES_PER_KERNEL; t++) {
      let bytes;
      let n;
      if (t < edgeCases.length) {
        bytes = edgeCases[t].bytes;
        n = edgeCases[t].n;
      } else {
        n = rng.u32(1500);
        bytes = rng.bytes(n, t % 2 === 0);
      }
      u8.set(bytes, IN_PTR);
      const expected = n > 0 ? oracleRespWireCtrlScan(bytes, n) : 0n;

      for (const fn of [fComb, fIndiv]) {
        dv.setBigInt64(OUT_PTR, -999n, true);
        const got = fn(IN_PTR, OUT_PTR, BigInt(n));
        const stored = dv.getBigInt64(OUT_PTR, true);
        if (got !== expected || stored !== expected) mismatches++;
      }
    }
    assert.equal(mismatches, 0, `resp_wire_ctrl_scan had ${mismatches} differential mismatches`);
    const meta = kernelsBuild.individual.find((k) => k.exportName === 'resp_wire_ctrl_scan');
    kernelReports.resp_wire_ctrl_scan = {
      source: `kernels/${meta.file}`,
      wasm_bytes: meta.sizeBytes,
      blake3: meta.blake3,
      compile_ms: meta.compileMs,
      diff_cases: CASES_PER_KERNEL,
      mismatches,
    };
    console.log(
      `[PASS] resp_wire_ctrl_scan  | ${meta.sizeBytes}B WASM | ${CASES_PER_KERNEL}/${CASES_PER_KERNEL} diff cases (0 mismatches)`,
    );
  }

  // --- 2. resp_index_lf ---
  {
    const IN_PTR = 0x1000;
    const OUT_PTR = 0x4000;
    const fComb = combinedInst.exports.resp_index_lf;
    const fIndiv = indivExports.resp_index_lf;
    const CANARY = 0x55aa55aa11223344n;
    let mismatches = 0;

    const edgeCases = [
      { bytes: new Uint8Array(0), n: 0, maxOff: 16 },
      { bytes: new Uint8Array([10, 10, 10]), n: 3, maxOff: 0 },
      { bytes: new Uint8Array([10, 10, 10]), n: 3, maxOff: -4 },
      { bytes: new Uint8Array([10, 10, 10, 10]), n: 4, maxOff: 2 },
      { bytes: new TextEncoder().encode('+PONG\r\n$3\r\nfoo\r\n'), n: 16, maxOff: 8 },
      { bytes: new Uint8Array(256).fill(65), n: 256, maxOff: 32 },
    ];

    for (let t = 0; t < CASES_PER_KERNEL; t++) {
      let bytes;
      let n;
      let maxOff;
      if (t < edgeCases.length) {
        ({ bytes, n, maxOff } = edgeCases[t]);
      } else {
        n = rng.u32(1024);
        bytes = rng.bytes(n, true);
        maxOff = rng.u32(64);
      }
      u8.set(bytes, IN_PTR);
      const expected = oracleRespIndexLf(bytes, n, Math.max(0, maxOff));
      const canarySlot = Math.max(0, maxOff);

      for (const fn of [fComb, fIndiv]) {
        dv.setBigInt64(OUT_PTR + canarySlot * 8, CANARY, true);
        const gotCount = fn(IN_PTR, OUT_PTR, BigInt(n), BigInt(maxOff));
        if (gotCount !== BigInt(expected.length)) mismatches++;
        for (let i = 0; i < expected.length; i++) {
          if (dv.getBigInt64(OUT_PTR + i * 8, true) !== expected[i]) mismatches++;
        }
        // Verify zero out-of-bounds write into canary slot!
        if (dv.getBigInt64(OUT_PTR + canarySlot * 8, true) !== CANARY) mismatches++;
      }
    }
    assert.equal(mismatches, 0, `resp_index_lf had ${mismatches} differential mismatches`);
    const meta = kernelsBuild.individual.find((k) => k.exportName === 'resp_index_lf');
    kernelReports.resp_index_lf = {
      source: `kernels/${meta.file}`,
      wasm_bytes: meta.sizeBytes,
      blake3: meta.blake3,
      compile_ms: meta.compileMs,
      diff_cases: CASES_PER_KERNEL,
      mismatches,
    };
    console.log(
      `[PASS] resp_index_lf        | ${meta.sizeBytes}B WASM | ${CASES_PER_KERNEL}/${CASES_PER_KERNEL} diff cases (0 mismatches)`,
    );
  }

  // --- 3. fnv1a_hash_u8 ---
  {
    const IN_PTR = 0x1000;
    const fComb = combinedInst.exports.fnv1a_hash_u8;
    const fIndiv = indivExports.fnv1a_hash_u8;
    let mismatches = 0;

    // Official FNV-1a 64-bit test vectors
    const knownVectors = [
      ['', 0xcbf29ce484222325n],
      ['a', 0xaf63dc4c8601ec8cn],
      ['foobar', 0x85944171f73967e8n],
    ];
    for (const [str, expectedU64] of knownVectors) {
      const b = new TextEncoder().encode(str);
      u8.set(b, IN_PTR);
      const got = BigInt.asUintN(64, fComb(IN_PTR, BigInt(b.length)));
      assert.equal(got, expectedU64, `FNV-1a vector "${str}" mismatch`);
    }

    for (let t = 0; t < CASES_PER_KERNEL; t++) {
      const n = t === 0 ? 0 : t === 1 ? -1 : t === 2 ? 256 : rng.u32(1500);
      const bytes = t === 2 ? Uint8Array.from({ length: 256 }, (_, i) => i) : rng.bytes(Math.max(0, n));
      u8.set(bytes, IN_PTR);
      const expected = n > 0 ? oracleFnv1a64(bytes, n) : BigInt.asIntN(64, 0xcbf29ce484222325n);
      for (const fn of [fComb, fIndiv]) {
        const got = fn(IN_PTR, BigInt(n));
        if (got !== expected) mismatches++;
      }
    }
    assert.equal(mismatches, 0, `fnv1a_hash_u8 had ${mismatches} differential mismatches`);
    const meta = kernelsBuild.individual.find((k) => k.exportName === 'fnv1a_hash_u8');
    kernelReports.fnv1a_hash_u8 = {
      source: `kernels/${meta.file}`,
      wasm_bytes: meta.sizeBytes,
      blake3: meta.blake3,
      compile_ms: meta.compileMs,
      diff_cases: CASES_PER_KERNEL,
      mismatches,
    };
    console.log(
      `[PASS] fnv1a_hash_u8        | ${meta.sizeBytes}B WASM | ${CASES_PER_KERNEL}/${CASES_PER_KERNEL} diff cases + RFC vectors (0 mismatches)`,
    );
  }

  // --- 4. rfc1071_cksum_u8 ---
  {
    const IN_PTR = 0x1000;
    const fComb = combinedInst.exports.rfc1071_cksum_u8;
    const fIndiv = indivExports.rfc1071_cksum_u8;
    let mismatches = 0;

    // RFC 1071 Section 3 canonical test vector: 00 01 f2 03 f4 f5 f6 f7 -> sum 0xddf2, ~sum = 0x220d
    const rfcVec = new Uint8Array([0x00, 0x01, 0xf2, 0x03, 0xf4, 0xf5, 0xf6, 0xf7]);
    u8.set(rfcVec, IN_PTR);
    assert.equal(fComb(IN_PTR, 8n, 0n), 0x220dn, 'RFC 1071 Section 3 vector mismatch');

    // IPv4 header checksum self-check: inserting checksum yields 0x0000
    const ipv4 = new Uint8Array([
      0x45, 0x00, 0x00, 0x3c, 0x1c, 0x46, 0x40, 0x00,
      0x40, 0x06, 0x00, 0x00, 0xac, 0x10, 0x0a, 0x63,
      0xac, 0x10, 0x0a, 0x0c,
    ]);
    u8.set(ipv4, IN_PTR);
    const hdrCksum = Number(fComb(IN_PTR, 20n, 0n));
    ipv4[10] = (hdrCksum >>> 8) & 0xff;
    ipv4[11] = hdrCksum & 0xff;
    u8.set(ipv4, IN_PTR);
    assert.equal(fComb(IN_PTR, 20n, 0n), 0n, 'RFC 1071 IPv4 self-check must return 0');

    for (let t = 0; t < CASES_PER_KERNEL; t++) {
      const n = t === 0 ? 0 : t === 1 ? 1 : t === 2 ? 2 : rng.u32(1500);
      const bytes = rng.bytes(n);
      const initSum = t % 3 === 0 ? 0n : BigInt(rng.u32(0x100000));
      u8.set(bytes, IN_PTR);
      const expected = oracleRfc1071(bytes, n, initSum);
      for (const fn of [fComb, fIndiv]) {
        const got = fn(IN_PTR, BigInt(n), initSum);
        if (got !== expected) mismatches++;
      }
    }
    assert.equal(mismatches, 0, `rfc1071_cksum_u8 had ${mismatches} differential mismatches`);
    const meta = kernelsBuild.individual.find((k) => k.exportName === 'rfc1071_cksum_u8');
    kernelReports.rfc1071_cksum_u8 = {
      source: `kernels/${meta.file}`,
      wasm_bytes: meta.sizeBytes,
      blake3: meta.blake3,
      compile_ms: meta.compileMs,
      diff_cases: CASES_PER_KERNEL,
      mismatches,
    };
    console.log(
      `[PASS] rfc1071_cksum_u8     | ${meta.sizeBytes}B WASM | ${CASES_PER_KERNEL}/${CASES_PER_KERNEL} diff cases + RFC 1071 vector (0 mismatches)`,
    );
  }

  // --- 5. bytes_eq ---
  {
    const A_PTR = 0x1000;
    const B_PTR = 0x3000;
    const fComb = combinedInst.exports.bytes_eq;
    const fIndiv = indivExports.bytes_eq;
    let mismatches = 0;

    for (let t = 0; t < CASES_PER_KERNEL; t++) {
      const n = t === 0 ? 0 : t === 1 ? -1 : t === 2 ? 1 : rng.u32(1500);
      const a = rng.bytes(Math.max(0, n));
      const b = a.slice();
      if (n > 0 && t % 2 === 1) {
        // Flip 1 random bit at start, middle, or end
        const pos = t === 3 ? 0 : t === 5 ? n - 1 : rng.u32(n);
        b[pos] ^= 1 << rng.u32(8);
      }
      u8.set(a, A_PTR);
      u8.set(b, B_PTR);
      const expected = n > 0 ? oracleBytesEq(a, b, n) : 1n;
      for (const fn of [fComb, fIndiv]) {
        const got = fn(A_PTR, B_PTR, BigInt(n));
        if (got !== expected) mismatches++;
      }
    }
    assert.equal(mismatches, 0, `bytes_eq had ${mismatches} differential mismatches`);
    const meta = kernelsBuild.individual.find((k) => k.exportName === 'bytes_eq');
    kernelReports.bytes_eq = {
      source: `kernels/${meta.file}`,
      wasm_bytes: meta.sizeBytes,
      blake3: meta.blake3,
      compile_ms: meta.compileMs,
      diff_cases: CASES_PER_KERNEL,
      mismatches,
    };
    console.log(
      `[PASS] bytes_eq             | ${meta.sizeBytes}B WASM | ${CASES_PER_KERNEL}/${CASES_PER_KERNEL} diff cases (0 mismatches)`,
    );
  }

  // --- Extra compiler grammar coverage: `for`, `slice.*`, `i64.neg`, `buf.store.u8`, `le`/`gt`/`ge`/`ne` ---
  {
    const extraSsa = `
      fn slice_copy_and_sum(buf.u8 %src, buf.u8 %dst, %n: i64) -> i64 {
        %s = slice.view.u8 %src, 0, %n
        %d = slice.view.u8 %dst, 0, %n
        %slen = slice.len.u8 %s
        for %i = 0 .. %slen {
          %v = slice.load.u8 %s, %i
          slice.store.u8 %d, %i, %v
        }
        %oob = slice.load.u8 %s, %slen
        %neg = i64.neg %oob
        %check = i64.ge %slen, 0
        %res = i64.add %neg, %check
        ret %res
      }
    `;
    const compiled = compileNssaToWasm(extraSsa);
    assert.equal(WebAssembly.validate(compiled.wasmBytes), true);
    const { instance } = await WebAssembly.instantiate(compiled.wasmBytes, { env: { memory: mem } });
    const src = new TextEncoder().encode('NobleSSA->WASM32!');
    u8.set(src, 0x5000);
    u8.fill(0, 0x5100, 0x5100 + src.length);
    const rc = instance.exports.slice_copy_and_sum(0x5000, 0x5100, BigInt(src.length));
    assert.equal(rc, 1n);
    assert.deepEqual(u8.slice(0x5100, 0x5100 + src.length), src);
  }

  return {
    combined_wasm_path: path.relative(__dirname, kernelsBuild.outPath),
    combined_wasm_bytes: kernelsBuild.sizeBytes,
    combined_blake3: kernelsBuild.blake3,
    combined_sha256: kernelsBuild.sha256,
    combined_compile_ms: kernelsBuild.compileMs,
    exports: kernelsBuild.exports,
    total_diff_cases: CASES_PER_KERNEL * 5,
    total_mismatches: 0,
    kernels: kernelReports,
  };
}

/* =========================================================================
 * Stage 2: Verify Pluggable HTTP/1.1 Guest (`noble-http.wasm`)
 * ========================================================================= */

async function verifyHttpGuest(buildInfo) {
  console.log('\n=== [2/4] Verifying Pluggable HTTP/1.1 Guest (`noble-http.wasm`) ===');
  const wasmBytes = fs.readFileSync(buildInfo.outPath);
  assert.ok(wasmBytes.length < 32768, `noble-http.wasm must be < 32 KB (got ${wasmBytes.length})`);

  const vm = await NobleUnikernel.boot(wasmBytes);
  assert.equal(vm.bootOk, true, 'noble-http.wasm failed to boot');
  assert.equal(vm.appName, 'noble-http');
  assert.equal(vm.defaultPort, 8080);
  assert.ok(vm.bootMs < 5.0, `Expected sub-5ms boot, got ${vm.bootMs} ms`);
  assert.equal(vm.readyEvent?.blake3, buildInfo.manifestBlake3);

  const arp = await vm.arpResolve();
  assert.equal(arp.mac, '52:54:00:4e:4f:42');
  const icmp = await vm.ping('noble-http-icmp-echo-v1');
  assert.equal(icmp.ok, true);
  assert.equal(icmp.text, 'noble-http-icmp-echo-v1');

  const rRoot = await vm.fetch('/');
  assert.equal(rRoot.status, 200);
  assert.ok(rRoot.text().includes('Noble Freestanding WASM32 HTTP/1.1 Unikernel'));

  const rHealth = await vm.fetch('/health');
  assert.equal(rHealth.status, 200);
  assert.deepEqual(rHealth.json(), {
    status: 'ok',
    app: 'noble-http',
    port: 8080,
    arch: 'wasm32-simd128',
  });

  const echoPayload = 'Hello Noble WASM Unikernel over real RFC 793 Ethernet/TCP! \x00\x01\x02';
  const echoBytes = new TextEncoder().encode(echoPayload);
  const rEcho = await vm.fetch('/echo', { method: 'POST', body: echoBytes });
  assert.equal(rEcho.status, 200);
  assert.equal(rEcho.body.length, echoBytes.length);
  assert.ok(rEcho.body.every((b, i) => b === echoBytes[i]), 'POST /echo binary body mismatch');

  const rStats = await vm.fetch('/stats');
  assert.equal(rStats.status, 200);
  const statsJson = rStats.json();
  assert.equal(statsJson.app, 'noble-http');
  assert.ok(statsJson.requests_served >= 4);
  assert.ok(statsJson.kernel_calls >= 4);
  assert.ok(statsJson.kernel_delim_bytes > 0);
  assert.equal(statsJson.echo_bytes, echoBytes.length);

  const r404 = await vm.fetch('/does-not-exist');
  assert.equal(r404.status, 404);
  assert.deepEqual(r404.json(), { error: 'not_found' });

  const finalStats = vm.getStats();
  assert.equal(finalStats.rx_bad_frames, 0);
  assert.ok(finalStats.rx_frames > 0 && finalStats.tx_frames > 0);

  // Tamper Hash fail-closed verification
  const tamperedVm = await NobleUnikernel.boot(wasmBytes, { tamper: true });
  assert.equal(tamperedVm.bootRc, -1);
  assert.equal(tamperedVm.bootOk, false);
  assert.equal(tamperedVm.tampered, true);
  assert.ok(tamperedVm.tamperEvent && tamperedVm.tamperEvent.status === 'FAIL_CLOSED');
  const tamperRxRc = tamperedVm.injectRawFrame(new Uint8Array(64));
  assert.equal(tamperRxRc, -1);

  // Stub Kernel causal ablation verification
  const stubVm = await NobleUnikernel.boot(wasmBytes, { stub: true });
  assert.equal(stubVm.bootOk, true);
  assert.equal(stubVm.stubbed, true);
  const stubSock = await stubVm.connect(8080);
  stubSock.send('GET /health HTTP/1.1\r\nHost: 10.0.2.15\r\nConnection: close\r\n\r\n');
  assert.equal(stubSock.drainBuffered().length, 0);
  const stubStats = stubVm.getStats();
  assert.equal(stubStats.kernel_calls, 1);
  assert.equal(stubStats.kernel_bytes, 0);
  assert.equal(stubStats.fast_skips, 1);
  assert.equal(stubStats.ops_served, 0);
  await stubSock.close();

  console.log(
    `[PASS] noble-http.wasm | ${buildInfo.sizeBytes}B (${buildInfo.sizeKiB} KiB) | boot=${vm.bootMs}ms | ARP+ICMP+HTTP + Tamper + Stub OK`,
  );

  return {
    wasm_path: path.relative(__dirname, buildInfo.outPath),
    size_bytes: buildInfo.sizeBytes,
    size_kib: buildInfo.sizeKiB,
    sha256: buildInfo.sha256,
    blake3: buildInfo.blake3,
    manifest_blake3: buildInfo.manifestBlake3,
    imports: buildInfo.imports,
    boot_ms: vm.bootMs,
    instantiate_ms: vm.instantiateMs,
    arp_mac: arp.mac,
    icmp_ping: { ok: icmp.ok, rtt_us: icmp.rttUs, bytes: icmp.bytes },
    http_checks: {
      root_status: rRoot.status,
      health_status: rHealth.status,
      echo_status: rEcho.status,
      echo_bytes_matched: rEcho.body.length,
      stats_requests_served: statsJson.requests_served,
      not_found_status: r404.status,
    },
    tamper_fail_closed: {
      passed: true,
      boot_rc: tamperedVm.bootRc,
      rx_frame_rc: tamperRxRc,
      actual_blake3: tamperedVm.tamperEvent.actual_blake3,
      expected_blake3: tamperedVm.tamperEvent.expected_blake3,
    },
    stub_ablation: {
      passed: true,
      kernel_calls: stubStats.kernel_calls,
      kernel_bytes: stubStats.kernel_bytes,
      fast_skips: stubStats.fast_skips,
      ops_served: stubStats.ops_served,
    },
  };
}

/* =========================================================================
 * Stage 3: Verify `noble-resp.wasm` Running REAL Noble-SSA-Compiled WASM!
 * ========================================================================= */

async function verifyRespGuest(buildInfo, kernelsBuild) {
  console.log('\n=== [3/4] Verifying `noble-resp.wasm` + Direct Noble-SSA-Compiled WASM K1 ===');
  const wasmBytes = fs.readFileSync(buildInfo.outPath);
  const kernelsBytes = fs.readFileSync(kernelsBuild.outPath);
  assert.ok(wasmBytes.length < 65536, `noble-resp.wasm must be < 64 KB (got ${wasmBytes.length})`);
  assert.ok(buildInfo.imports.includes('env.noble_k1_scan'), 'noble-resp.wasm MUST import env.noble_k1_scan');
  assert.ok(buildInfo.imports.includes('env.memory'), 'noble-resp.wasm MUST import env.memory');

  const vm = await NobleUnikernel.boot(wasmBytes, { kernelsWasm: kernelsBytes });
  assert.equal(vm.bootOk, true, 'noble-resp.wasm failed to boot');
  assert.equal(vm.directWasmToWasm, true, 'Expected direct WASM-to-WASM shared-memory wiring');
  assert.equal(vm.appName, 'noble-resp2');
  assert.equal(vm.defaultPort, 6379);
  assert.ok(vm.bootMs < 5.0, `Expected sub-5ms boot, got ${vm.bootMs} ms`);
  assert.equal(vm.readyEvent?.blake3, buildInfo.manifestBlake3);
  assert.equal(vm.readyEvent?.kernel_wasm_bytes, kernelsBytes.length);
  assert.ok(
    vm.serialLog.some((l) => l.includes('kernel=NOBLE_SSA_WASM:resp_wire_ctrl_scan')),
    'Serial log must prove live NOBLE_SSA_WASM:resp_wire_ctrl_scan kernel binding',
  );

  // ICMP Echo check
  const icmp = await vm.ping('noble-resp-icmp-echo-v1');
  assert.equal(icmp.ok, true);

  // 13/13 RESP2 Conformance running REAL Noble-SSA-compiled WASM K1!
  const conformance = await runRespConformance(vm, { port: 6379 });
  assert.equal(conformance.ok, true);
  assert.equal(conformance.passed, 13);
  assert.equal(conformance.total, 13);

  // Clean in-place reset check (< 5 ms)
  const resetRes = await vm.reset();
  assert.equal(resetRes.bootOk, true);
  assert.ok(resetRes.bootMs < 5.0);

  // Live Benchmark (single-op PING + SET/GET + Pipelined P=64)
  const bench = await runRespBenchmark(vm, {
    port: 6379,
    singleOps: 500,
    pipelineDepth: 64,
    pipelineBatches: 100,
  });
  assert.ok(bench.pipeline_p64.req_per_sec > 1000, 'Expected high in-WASM P=64 req/s');
  assert.equal(bench.stats_after.k1_precond_rejects, 0);
  assert.ok(bench.stats_after.k1_calls > 0 && bench.stats_after.k1_ctrl_bytes > 0);
  assert.equal(bench.stats_after.rx_bad_frames, 0);

  // Tamper Hash fail-closed verification #1: `tamper: true`
  const tamperedVm = await NobleUnikernel.boot(wasmBytes, { kernelsWasm: kernelsBytes, tamper: true });
  assert.equal(tamperedVm.bootRc, -1);
  assert.equal(tamperedVm.bootOk, false);
  assert.equal(tamperedVm.tampered, true);
  assert.ok(tamperedVm.tamperEvent && tamperedVm.tamperEvent.status === 'FAIL_CLOSED');
  assert.notEqual(tamperedVm.tamperEvent.actual_blake3, tamperedVm.tamperEvent.expected_blake3);
  const tamperRxRc = tamperedVm.injectRawFrame(new Uint8Array(64));
  assert.equal(tamperRxRc, -1);

  // Tamper Hash fail-closed verification #2: real 1-byte mutation of Noble-SSA compiled `.wasm`!
  // Compile a structurally valid but differently ordered Noble-SSA K1 kernel (different `.wasm` bytes & BLAKE3)
  // and attempt to boot WITHOUT hotswap mode -> MUST FAIL CLOSED!
  const mutatedSsa = fs
    .readFileSync(path.join(__dirname, 'kernels', 'k1_resp_ctrl_scan.nssa'), 'utf8')
    .replace('%o1 = i64.or %c0, %c1', '%o1 = i64.or %c1, %c0');
  const mutatedCompiled = compileNssaToWasm(mutatedSsa);
  assert.notEqual(mutatedCompiled.blake3, kernelsBuild.blake3);
  const realMutatedVm = await NobleUnikernel.boot(wasmBytes, {
    kernelsWasm: mutatedCompiled.wasmBytes,
    tamper: false,
    hotswap: false,
  });
  assert.equal(realMutatedVm.bootRc, -1, 'Mutated Noble-SSA kernel .wasm MUST fail closed!');
  assert.equal(realMutatedVm.bootOk, false);
  assert.equal(realMutatedVm.tampered, true);
  assert.equal(realMutatedVm.injectRawFrame(new Uint8Array(64)), -1);

  // Live Hot-Swap Verification: boot with the freshly compiled mutated Noble-SSA kernel + explicit hotswap!
  const hotVm = await NobleUnikernel.boot(wasmBytes, {
    kernelsWasm: mutatedCompiled.wasmBytes,
    hotswap: true,
  });
  assert.equal(hotVm.bootOk, true, 'Hot-swapped Noble-SSA kernel should boot cleanly');
  assert.equal(hotVm.hotswap, true);
  const hotConf = await runRespConformance(hotVm, { port: 6379 });
  assert.equal(hotConf.passed, 13);
  assert.equal(hotConf.total, 13);

  // Stub Kernel causal ablation verification
  const stubVm = await NobleUnikernel.boot(wasmBytes, { kernelsWasm: kernelsBytes, stub: true });
  assert.equal(stubVm.bootOk, true);
  assert.equal(stubVm.stubbed, true);
  const stubSock = await stubVm.connect(6379);
  stubSock.send(encodeRespCommand('PING'));
  assert.equal(stubSock.drainBuffered().length, 0);
  const stubStats = stubVm.getStats();
  assert.equal(stubStats.k1_calls, 1);
  assert.equal(stubStats.k1_ctrl_bytes, 0);
  assert.equal(stubStats.k1_fast_skips, 1);
  assert.equal(stubStats.cmds_served, 0);
  await stubSock.close();

  console.log(
    `[PASS] noble-resp.wasm | ${buildInfo.sizeBytes}B (${buildInfo.sizeKiB} KiB) + ${kernelsBytes.length}B NSSA-WASM | boot=${vm.bootMs}ms | 13/13 Conformance | PING p50=${bench.single_ping.p50_us}µs | P=64 ${bench.pipeline_p64.req_per_sec} req/s | Hot-Swap 13/13 + Tamper (flag + real kernel mutation) + Stub OK`,
  );

  return {
    wasm_path: path.relative(__dirname, buildInfo.outPath),
    size_bytes: buildInfo.sizeBytes,
    size_kib: buildInfo.sizeKiB,
    sha256: buildInfo.sha256,
    blake3: buildInfo.blake3,
    manifest_blake3: buildInfo.manifestBlake3,
    kernel_wasm_bytes: kernelsBytes.length,
    kernel_wasm_blake3: kernelsBuild.blake3,
    direct_wasm_to_wasm: true,
    imports: buildInfo.imports,
    boot_ms: vm.bootMs,
    instantiate_ms: vm.instantiateMs,
    reset_ms: resetRes.bootMs,
    icmp_ping: { ok: icmp.ok, rtt_us: icmp.rttUs, bytes: icmp.bytes },
    conformance: {
      passed: conformance.passed,
      total: conformance.total,
      elapsed_ms: conformance.elapsedMs,
      checks: conformance.checks,
    },
    benchmark: bench,
    hotswap_live_compile: {
      passed: true,
      wasm_bytes: mutatedCompiled.wasmBytes.length,
      blake3: mutatedCompiled.blake3,
      compile_ms: mutatedCompiled.compileMs,
      conformance_passed: hotConf.passed,
      conformance_total: hotConf.total,
    },
    tamper_fail_closed: {
      passed: true,
      boot_rc: tamperedVm.bootRc,
      rx_frame_rc: tamperRxRc,
      actual_blake3: tamperedVm.tamperEvent.actual_blake3,
      expected_blake3: tamperedVm.tamperEvent.expected_blake3,
      mutated_kernel_wasm_rejected: true,
      mutated_kernel_boot_rc: realMutatedVm.bootRc,
    },
    stub_ablation: {
      passed: true,
      k1_calls: stubStats.k1_calls,
      k1_ctrl_bytes: stubStats.k1_ctrl_bytes,
      k1_fast_skips: stubStats.k1_fast_skips,
      cmds_served: stubStats.cmds_served,
    },
  };
}

/* =========================================================================
 * Stage 4: Verify Zero-Dep HTTP Server (`serve.mjs`)
 * ========================================================================= */

async function verifyDevServer(kernelsBuild, respBuild, httpBuild) {
  console.log('\n=== [4/4] Verifying Zero-Dep HTTP Server (`serve.mjs`) ===');
  const server = startDevServer({ host: '127.0.0.1', port: 0, rootDir: __dirname });
  const baseUrl = `http://${server.hostname}:${server.port}`;
  const results = {};

  try {
    const checks = [
      { path: '/', mime: 'text/html', minBytes: 1000 },
      { path: '/noble-vm.mjs', mime: 'text/javascript', minBytes: 1000 },
      { path: '/nssa-to-wasm.mjs', mime: 'text/javascript', minBytes: 1000 },
      { path: '/protocols/resp.mjs', mime: 'text/javascript', minBytes: 1000 },
      { path: '/noble-kernels.wasm', mime: 'application/wasm', exactBytes: kernelsBuild.sizeBytes },
      { path: '/noble-resp.wasm', mime: 'application/wasm', exactBytes: respBuild.sizeBytes },
      { path: '/noble-http.wasm', mime: 'application/wasm', exactBytes: httpBuild.sizeBytes },
      ...KERNEL_FILES.map((f) => ({
        path: `/kernels/${f}`,
        mime: 'text/plain',
        minBytes: 100,
      })),
    ];

    for (const c of checks) {
      const res = await fetch(`${baseUrl}${c.path}`);
      assert.equal(res.status, 200, `GET ${c.path} returned ${res.status}`);
      const ct = res.headers.get('content-type') || '';
      assert.ok(ct.includes(c.mime), `GET ${c.path} content-type "${ct}" missing "${c.mime}"`);
      const body = new Uint8Array(await res.arrayBuffer());
      if (c.exactBytes !== undefined) {
        assert.equal(body.length, c.exactBytes, `GET ${c.path} length mismatch`);
      } else {
        assert.ok(body.length >= c.minBytes, `GET ${c.path} unexpectedly small (${body.length}B)`);
      }
      results[c.path] = { status: res.status, content_type: ct, bytes: body.length };
      console.log(`[PASS] GET ${c.path} -> 200 (${ct}, ${body.length} bytes)`);
    }
  } finally {
    server.stop(true);
  }
  return results;
}

async function main() {
  const tStart = performance.now();
  const { kernels, resp, http } = await buildAllDefaultGuests();
  const kernelsReport = await verifyNobleSsaKernels(kernels);
  const httpReport = await verifyHttpGuest(http);
  const respReport = await verifyRespGuest(resp, kernels);
  const serverReport = await verifyDevServer(kernels, resp, http);

  const receipt = {
    schema: 'noble-wasm-unikernel-receipt/v2',
    milestone: 'GPU-HW-55E',
    timestamp_utc: new Date().toISOString(),
    status: 'PASS',
    total_wall_ms: Number((performance.now() - tStart).toFixed(2)),
    architecture: {
      nssa_wasm_compiler: 'nssa-to-wasm.mjs (clean-slate direct Noble-SSA -> WebAssembly 1.0 binary, 0 LLVM, 0 deps, live in-browser)',
      platform: 'wasm_platform.c + wasm_app.h + real unikernel_net.c (--import-memory shared linear memory)',
      kernel_wiring: 'Direct WASM-to-WASM call: noble-kernels.wasm::resp_wire_ctrl_scan -> noble-resp.wasm::env.noble_k1_scan (0 JS trampoline)',
      runtime_sdk: 'noble-vm.mjs (protocol-agnostic: boot, arpResolve, ping, connect, fetch)',
      optional_plugins: ['protocols/resp.mjs'],
      zero_external_deps: true,
      zero_libc_imports: true,
    },
    noble_ssa_kernels: kernelsReport,
    guests: {
      http: httpReport,
      resp: respReport,
    },
    dev_server: serverReport,
    launch_command: 'bun tools/noble-wasm-unikernel/serve.mjs --port 8088',
  };

  fs.writeFileSync(RECEIPT_PATH, JSON.stringify(receipt, null, 2) + '\n', 'utf8');
  console.log(`\n=== ALL CHECKS PASSED (${receipt.total_wall_ms} ms) ===`);
  console.log(`Receipt written to ${RECEIPT_PATH}`);
}

await main();
