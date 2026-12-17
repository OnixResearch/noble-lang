#!/usr/bin/env bun
/**
 * Automated Verification Suite for Pure Noble SSA Browser Studio
 *
 * Verifies:
 *   1. `serve.mjs` serves `/` (Pure Noble Studio), `/studio.mjs`, `/unikernel.html`
 *      (preserved legacy hybrid unikernel console), `/blake3.mjs`, all 5 `/kernels/*.nssa` + `*.wasm`,
 *      and content-addressed `/store` + `/store/<blake3>` with exact MIME types and 200 OK.
 *   2. `index.html` contains ZERO external CDN URLs (`http://` / `https://`) and ZERO legacy C-shell clutter.
 *   3. All 5 `.nssa` kernels load Rust-compiled `.wasm` via `compileAndAnalyze`, decode cleanly via `decodeWasmSections`,
 *      pass `WebAssembly.validate`, and execute cleanly in `WebAssembly.instantiate` with exact results.
 *   4. Canonical alpha-normalized BLAKE3 stays IDENTICAL under SSA variable renaming (`%i -> %idx`, etc.)
 *      while raw source BLAKE3 changes, AND mutating an opcode/constant changes the canonical hash.
 *   5. Client-side `/store/<blake3>` verification passes for all 5 kernels and FAILS CLOSED on tampered source.
 *   6. All 5 proved x86_64/AVX-512 counterpart entries match exact receipt byte lengths & SHA-256 hashes.
 */

import assert from 'node:assert/strict';
import crypto from 'node:crypto';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

import { buildContentStore, startDevServer } from './serve.mjs';
import {
  PROGRAMS,
  applyRenameInvarianceDemo,
  benchmarkKernelWasm,
  compileAndAnalyze,
  computeAlphaNormalizedBlake3,
  executeKernelWasm,
  fetchVerifiedStoreEntry,
  verifyStoreEntry,
} from './studio.mjs';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);

async function main() {
  const tStart = performance.now();
  console.log('=== Pure Noble SSA Studio Verification Suite ===\n');

  // -------------------------------------------------------------------------
  // 1. Offline / Zero-CDN & Separation Audit (`index.html`, `studio.html`, `demos/index.html`, `unikernel.html`)
  // -------------------------------------------------------------------------
  const indexHtml = fs.readFileSync(path.join(__dirname, 'index.html'), 'utf8');
  const studioHtml = fs.readFileSync(path.join(__dirname, 'studio.html'), 'utf8');
  const demosIndexHtml = fs.readFileSync(path.join(__dirname, 'demos', 'index.html'), 'utf8');
  const unikernelHtml = fs.readFileSync(path.join(__dirname, 'unikernel.html'), 'utf8');

  assert.ok(!/https?:\/\//i.test(indexHtml), 'index.html must contain ZERO external http:// or https:// URLs');
  assert.ok(indexHtml.includes('NOBLE'), 'index.html must be the NOBLE Overview');
  assert.ok(indexHtml.includes('./studio.mjs'), 'index.html must import ./studio.mjs for the live pipeline stage');
  assert.ok(indexHtml.includes('./studio.html'), 'index.html must link to ./studio.html');
  assert.ok(indexHtml.includes('./pure-noble-mvp/index.html'), 'index.html must link to ./pure-noble-mvp/index.html');
  assert.ok(indexHtml.includes('./demos/index.html'), 'index.html must link to ./demos/index.html');
  assert.ok(!indexHtml.includes('noble-resp.wasm'), 'index.html must NOT load legacy C-shell noble-resp.wasm');
  assert.ok(!indexHtml.includes('noble-http.wasm'), 'index.html must NOT load legacy C-shell noble-http.wasm');
  assert.ok(!/\.ncore|Noble Core/i.test(indexHtml), 'index.html must NOT mention retired .ncore or Noble Core');

  assert.ok(!/https?:\/\//i.test(studioHtml), 'studio.html must contain ZERO external http:// or https:// URLs');
  assert.ok(studioHtml.includes('NOBLE Studio'), 'studio.html must be the NOBLE Studio');
  assert.ok(studioHtml.includes('./studio.mjs'), 'studio.html must import ./studio.mjs');
  assert.ok(studioHtml.includes('./index.html'), 'studio.html must link to ./index.html');
  assert.ok(studioHtml.includes('bootFromLocation'), 'studio.html must auto-boot from URL params');
  assert.ok(studioHtml.includes('fetchVerifiedStoreEntry'), 'studio.html must verify /store/<hash> client-side');
  assert.ok(!studioHtml.includes('noble-resp.wasm'), 'studio.html must NOT load legacy C-shell noble-resp.wasm');
  assert.ok(!studioHtml.includes('noble-http.wasm'), 'studio.html must NOT load legacy C-shell noble-http.wasm');

  assert.ok(!/https?:\/\//i.test(demosIndexHtml), 'demos/index.html must contain ZERO external http:// or https:// URLs');
  assert.ok(demosIndexHtml.includes('./rwkv/index.html'), 'demos/index.html must link to ./rwkv/index.html');
  assert.ok(demosIndexHtml.includes('./game/index.html'), 'demos/index.html must link to ./game/index.html');
  assert.ok(demosIndexHtml.includes('./dashboard/index.html'), 'demos/index.html must link to ./dashboard/index.html');
  assert.ok(demosIndexHtml.includes('../unikernel.html'), 'demos/index.html must link to ../unikernel.html');

  assert.ok(unikernelHtml.includes('noble-resp.wasm'), 'unikernel.html must preserve legacy noble-resp.wasm');
  assert.ok(unikernelHtml.includes('noble-http.wasm'), 'unikernel.html must preserve legacy noble-http.wasm');
  assert.ok(unikernelHtml.includes('./noble-vm.mjs'), 'unikernel.html must preserve ./noble-vm.mjs');
  console.log('[PASS] 1/5 Offline zero-CDN check & Overview / Studio / Demos / Legacy Unikernel separation');

  // -------------------------------------------------------------------------
  // 2. HTTP Routes & Content-Addressed `/store/<blake3>` Checks
  // -------------------------------------------------------------------------
  const server = startDevServer({ host: '127.0.0.1', port: 0, rootDir: __dirname });
  const baseUrl = `http://${server.hostname}:${server.port}`;

  try {
    const store = buildContentStore(__dirname);
    assert.equal(store.items.length, 5, 'Content store must index all 5 Noble SSA kernels');

    const routes = [
      ['/', 'text/html'],
      ['/studio.html', 'text/html'],
      ['/demos/index.html', 'text/html'],
      ['/studio.mjs', 'text/javascript'],
      ['/unikernel.html', 'text/html'],
      ['/blake3.mjs', 'text/javascript'],
      ['/store', 'application/json'],
      ...PROGRAMS.map((p) => [`/kernels/${p.kernelFile}`, 'text/plain']),
    ];

    for (const [ep, expectedMime] of routes) {
      const res = await fetch(`${baseUrl}${ep}`);
      assert.equal(res.status, 200, `GET ${ep} returned ${res.status}`);
      const ct = res.headers.get('content-type') || '';
      assert.ok(ct.includes(expectedMime), `GET ${ep} MIME "${ct}" missing "${expectedMime}"`);
      const buf = await res.arrayBuffer();
      assert.ok(buf.byteLength > 0, `GET ${ep} returned empty body`);
    }

    // Negative fail-closed store route checks
    const badFmt = await fetch(`${baseUrl}/store/not-a-valid-hash`);
    assert.equal(badFmt.status, 400, 'Invalid store hash must fail closed with 400');
    const missing = await fetch(`${baseUrl}/store/${'0'.repeat(64)}`);
    assert.equal(missing.status, 404, 'Unknown store hash must return 404');

    // Client-side verified `/store/<blake3>` fetch for ALL 5 kernels + tamper control
    for (const item of store.items) {
      const verified = await fetchVerifiedStoreEntry(baseUrl, item.canonicalBlake3);
      assert.equal(verified.verified, true);
      assert.equal(verified.matchKind, 'canonical');
      assert.equal(verified.identity.canonicalBlake3, item.canonicalBlake3);

      // Tamper negative control: semantically valid 1-line tamper MUST fail closed on BLAKE3!
      assert.throws(
        () =>
          verifyStoreEntry(item.canonicalBlake3, {
            source: verified.source.replace(/ret\s+%[A-Za-z0-9_]+/, 'ret 0'),
          }),
        /BLAKE3 verification FAILED/i,
        `Tampered store entry for ${item.programId} must fail closed`,
      );
    }
    console.log(`[PASS] 2/5 HTTP server & client-verified /store/<blake3> (${routes.length} routes + 5 store hashes + tamper fail-closed)`);

    // -----------------------------------------------------------------------
    // 3. Compile, Section-Decode, Execute & Benchmark All 5 Kernels in WASM
    // -----------------------------------------------------------------------
    for (const prog of PROGRAMS) {
      const srcRes = await fetch(`${baseUrl}/kernels/${prog.kernelFile}`);
      const src = await srcRes.text();
      const analysis = await compileAndAnalyze(src);

      assert.equal(WebAssembly.validate(analysis.compiled.wasmBytes), true, `${prog.id} WASM must validate`);
      assert.ok(analysis.compiled.wat.includes(`(export "${prog.exportName}")`), `${prog.id} WAT missing export`);

      // Section coverage check
      const secSum = analysis.sections.sections.reduce((acc, s) => acc + s.length, 0);
      assert.equal(secSum, analysis.compiled.wasmBytes.length, `${prog.id} WASM section sum mismatch`);

      // Execute default inputs & verify exact oracle answers
      const exec = await executeKernelWasm(analysis.compiled, prog.id, prog.defaultInputs);
      if (prog.id === 'resp_index_lf') {
        assert.equal(exec.returnValue, 7n);
        assert.deepEqual(exec.memoryView.offsets, [3, 7, 12, 16, 21, 25, 30]);
        // Cap bound test
        const capped = await executeKernelWasm(analysis.compiled, prog.id, {
          text: prog.defaultInputs.text,
          maxOffsets: 3,
        });
        assert.equal(capped.returnValue, 3n);
        assert.deepEqual(capped.memoryView.offsets, [3, 7, 12]);
        assert.equal(capped.memoryView.truncated, true);
      } else if (prog.id === 'bytes_eq') {
        assert.equal(exec.returnValue, 1n);
        assert.equal(exec.memoryView.diffCount, 0);
        const diffExec = await executeKernelWasm(analysis.compiled, prog.id, {
          a: 'noble-pcc-verified-kernel-v1',
          b: 'noble-pcc-verified-kernel-v0',
        });
        assert.equal(diffExec.returnValue, 0n);
        assert.equal(diffExec.memoryView.diffCount, 1);
      } else if (prog.id === 'rfc1071_cksum_u8') {
        assert.equal(exec.returnValue, 0x220dn);
        const ipv4 = await executeKernelWasm(analysis.compiled, prog.id, {
          mode: 'hex',
          hex: '45 00 00 73 00 00 40 00 40 11 00 00 c0 a8 00 01 c0 a8 00 c7',
          initSum: 0,
        });
        assert.equal(ipv4.returnValue, 0xb861n);
        const ipv4Verify = await executeKernelWasm(analysis.compiled, prog.id, {
          mode: 'hex',
          hex: '45 00 00 73 00 00 40 00 40 11 b8 61 c0 a8 00 01 c0 a8 00 c7',
          initSum: 0,
        });
        assert.equal(ipv4Verify.returnValue, 0x0000n);
      } else if (prog.id === 'fnv1a_hash_u8') {
        assert.equal(BigInt.asUintN(64, exec.returnValue), 0xaf63dc4c8601ec8cn);
        const empty = await executeKernelWasm(analysis.compiled, prog.id, { text: '' });
        assert.equal(BigInt.asUintN(64, empty.returnValue), 0xcbf29ce484222325n);
        const foobar = await executeKernelWasm(analysis.compiled, prog.id, { text: 'foobar' });
        assert.equal(BigInt.asUintN(64, foobar.returnValue), 0x85944171f73967e8n);
      } else if (prog.id === 'k1_resp_ctrl_scan') {
        assert.equal(exec.returnValue, 18n);
        assert.equal(exec.memoryView.storedStat, 18);
      }

      // Benchmark sanity check
      const bench = await benchmarkKernelWasm(analysis.compiled, prog.id, prog.defaultInputs, 2000);
      assert.ok(bench.perCallUs > 0 && Number.isFinite(bench.perCallUs));
      assert.ok(bench.opsPerSec > 0);

      console.log(
        `  [OK] ${prog.id.padEnd(18)} | ${String(analysis.compiled.wasmBytes.length).padStart(3)} B WASM | ` +
          `${analysis.compiled.compileMs.toFixed(2)} ms | result=${exec.primaryValue} | ${bench.opsPerSec.toLocaleString()} ops/s`,
      );
    }
    console.log('[PASS] 3/5 All 5 Noble SSA kernels compiled, section-decoded, executed & benchmarked live in WASM');

    // -----------------------------------------------------------------------
    // 4. Canonical Alpha-Normalized BLAKE3 Invariance + Fail-Closed Checks
    // -----------------------------------------------------------------------
    for (const prog of PROGRAMS) {
      const src = fs.readFileSync(path.join(__dirname, 'kernels', prog.kernelFile), 'utf8');
      const idOrig = computeAlphaNormalizedBlake3(src);

      // Rename local SSA variables (`%i -> %idx`, `%acc -> %total`, `%next -> %step`, ...)
      const demo = applyRenameInvarianceDemo(src);
      assert.ok(demo.renamesApplied.length > 0, `${prog.id} rename demo must apply >= 1 rename`);
      assert.notEqual(demo.renamedSource, src);

      const idRenamed = computeAlphaNormalizedBlake3(demo.renamedSource);
      assert.equal(
        idRenamed.canonicalBlake3,
        idOrig.canonicalBlake3,
        `${prog.id} canonical BLAKE3 MUST remain identical under variable renaming!`,
      );
      assert.notEqual(
        idRenamed.rawSourceBlake3,
        idOrig.rawSourceBlake3,
        `${prog.id} raw source BLAKE3 MUST change under variable renaming`,
      );

      // Toggle back restores original names & keeps canonical BLAKE3 identical
      const restored = applyRenameInvarianceDemo(demo.renamedSource);
      const idRestored = computeAlphaNormalizedBlake3(restored.renamedSource);
      assert.equal(idRestored.canonicalBlake3, idOrig.canonicalBlake3);

      // Compiled renamed kernel executes identically!
      const renamedCompiled = await compileAndAnalyze(demo.renamedSource);
      const origExec = await executeKernelWasm((await compileAndAnalyze(src)).compiled, prog.id, prog.defaultInputs);
      const renExec = await executeKernelWasm(renamedCompiled.compiled, prog.id, prog.defaultInputs);
      assert.equal(renExec.returnValue, origExec.returnValue, `${prog.id} renamed execution mismatch`);

      // Mutating a semantic constant or opcode MUST change canonical BLAKE3!
      let mutated = src;
      if (prog.id === 'resp_index_lf') mutated = src.replace('i64.eq %b, 10', 'i64.eq %b, 13');
      else if (prog.id === 'bytes_eq') mutated = src.replace('i64.xor %va, %vb', 'i64.sub %va, %vb');
      else if (prog.id === 'rfc1071_cksum_u8') mutated = src.replace('i64.shl %b, 8', 'i64.shl %b, 7');
      else if (prog.id === 'fnv1a_hash_u8')
        mutated = src.replace('i64.mul %x, 0x100000001b3', 'i64.mul %x, 0x100000001b5');
      else if (prog.id === 'k1_resp_ctrl_scan') mutated = src.replace('i64.eq %b, 36', 'i64.eq %b, 37');
      assert.notEqual(mutated, src);
      const idMutated = computeAlphaNormalizedBlake3(mutated);
      assert.notEqual(
        idMutated.canonicalBlake3,
        idOrig.canonicalBlake3,
        `${prog.id} semantic mutation MUST change canonical BLAKE3!`,
      );
    }

    // Undeclared variable & syntax error fail-closed checks
    await assert.rejects(
      () => compileAndAnalyze('fn bad(%n: i64) -> i64 { ret %undeclared }'),
      Error,
      'Undeclared SSA variable must fail closed',
    );
    await assert.rejects(
      () => compileAndAnalyze('fn bad(%n: i64) -> i64 { %x = i64.bogus %n, 1\n ret %x }'),
      Error,
      'Unsupported Noble SSA opcode must fail closed',
    );
    console.log('[PASS] 4/5 Unison canonical BLAKE3 rename invariance (5/5) + semantic sensitivity + fail-closed errors');

    // -----------------------------------------------------------------------
    // 5. Proved x86_64 / AVX-512 Counterpart Metadata Integrity
    // -----------------------------------------------------------------------
    const expectedSizes = {
      resp_index_lf: 191,
      bytes_eq: 134,
      rfc1071_cksum_u8: 215,
      fnv1a_hash_u8: 47,
      k1_resp_ctrl_scan: 283,
    };
    for (const prog of PROGRAMS) {
      const x = prog.x86Counterpart;
      const buf = Buffer.from(x.hex, 'hex');
      assert.equal(buf.length, expectedSizes[prog.id], `${prog.id} x86 byte length mismatch`);
      assert.equal(x.sizeBytes, expectedSizes[prog.id]);
      const sha = crypto.createHash('sha256').update(buf).digest('hex');
      assert.equal(sha, x.sha256, `${prog.id} x86 SHA-256 mismatch`);
      assert.equal(x.nativeAxioms, 0);
      assert.equal(x.sorryAx, 0);
      assert.ok(x.zen5FuzzChecks >= 5000);
      assert.ok(x.disasm.length >= 10);
    }
    console.log('[PASS] 5/5 Proved x86_64/AVX-512 counterpart bytes & SHA-256 hashes verified (191B/134B/215B/47B/283B)');

    const wallMs = Number((performance.now() - tStart).toFixed(2));
    console.log(`\n=== ALL PURE NOBLE STUDIO CHECKS PASSED (${wallMs} ms) ===`);
  } finally {
    server.stop(true);
  }
}

await main();
