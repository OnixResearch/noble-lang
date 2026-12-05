#!/usr/bin/env bun
/**
 * Automated Verification Suite for Noble Browser-Tab Mesh Peer (`/join/`)
 *
 * Verifies:
 *   1. Offline zero-CDN, zero em-dash, zero retired `.ncore`/`Noble Core` hygiene on
 *      `join/index.html` and `join/tab-mesh.mjs`, plus `demos/index.html` link.
 *   2. Client-side BLAKE3 `/store/<blake3>` verification passes for all 5 kernels and
 *      fails closed on 1-bit tamper BEFORE WebAssembly instantiation.
 *   3. Live `os_cont_suspend.nssa -> wasm32` compilation, 64-byte POD token suspend,
 *      cross-instance (cross-tab) 64-byte token import, bit-identical serialize checksum,
 *      forged ticket rejection (-30), single-use resume, and double-resume rejection (-64).
 */

import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

import {
  CONT_ERRORS,
  CONT_SLOT_BYTES,
  CONT_TAGS,
  ContinuationWasmEngine,
  fetchAndCompileVerifiedStoreKernel,
  generatePeerEndpointId,
  verifyKernelStoreEntry,
} from './join/tab-mesh.mjs';
import { buildContentStore, startDevServer } from './serve.mjs';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const REPO_ROOT = path.resolve(__dirname, '..', '..');

async function main() {
  const t0 = performance.now();
  console.log('=== Noble Browser-Tab Mesh (/join/) Verification Suite ===\n');

  // 1. Offline, zero-CDN, zero em-dash, and nav hygiene
  const joinHtml = fs.readFileSync(path.join(__dirname, 'join', 'index.html'), 'utf8');
  const joinMjs = fs.readFileSync(path.join(__dirname, 'join', 'tab-mesh.mjs'), 'utf8');
  const demosHtml = fs.readFileSync(path.join(__dirname, 'demos', 'index.html'), 'utf8');

  assert.ok(!/https?:\/\//i.test(joinHtml), 'join/index.html must contain ZERO external http:// or https:// URLs');
  assert.ok(!/https?:\/\//i.test(joinMjs), 'join/tab-mesh.mjs must contain ZERO external http:// or https:// URLs');
  assert.ok(!joinHtml.includes('\u2014'), 'join/index.html must contain ZERO em-dashes');
  assert.ok(!joinMjs.includes('\u2014'), 'join/tab-mesh.mjs must contain ZERO em-dashes');
  assert.ok(!/\.ncore|Noble Core/i.test(joinHtml), 'join/index.html must NOT mention retired .ncore or Noble Core');
  assert.ok(!/\.ncore|Noble Core/i.test(joinMjs), 'join/tab-mesh.mjs must NOT mention retired .ncore or Noble Core');
  assert.ok(joinHtml.includes('./tab-mesh.mjs'), 'join/index.html must import ./tab-mesh.mjs');
  assert.ok(joinHtml.includes('Overview') && joinHtml.includes('Studio') && joinHtml.includes('Pure OS') && joinHtml.includes('Demos'),
    'join/index.html must include unified 4-link top bar');
  assert.ok(demosHtml.includes('../join/index.html'), 'demos/index.html must link to ../join/index.html');
  assert.ok(demosHtml.includes('Join browser mesh'), 'demos/index.html must include Join browser mesh action');
  console.log('[PASS] 1/4 Offline zero-CDN, zero em-dash, and unified top bar hygiene');

  // 2. Peer EndpointId generation
  const peerA = generatePeerEndpointId(new Uint8Array([1, 2, 3, 4]));
  const peerB = generatePeerEndpointId(new Uint8Array([5, 6, 7, 8]));
  assert.match(peerA.endpointId, /^[0-9a-f]{64}$/);
  assert.equal(peerA.shortId.length, 12);
  assert.notEqual(peerA.endpointId, peerB.endpointId);
  console.log(`[PASS] 2/4 BLAKE3 Peer EndpointId generation (${peerA.shortId} != ${peerB.shortId})`);

  // 3. Client-side BLAKE3 /store/<blake3> verification + tamper rejection BEFORE WASM instantiation
  const server = startDevServer({ host: '127.0.0.1', port: 0, rootDir: __dirname });
  const baseUrl = `http://${server.hostname}:${server.port}`;
  try {
    const store = buildContentStore(__dirname);
    assert.ok(store.items.length >= 5, 'Content store must index at least 5 kernels');

    for (const item of store.items) {
      const verified = await fetchAndCompileVerifiedStoreKernel(baseUrl, item.canonicalBlake3);
      assert.equal(verified.verified, true);
      assert.equal(verified.canonicalBlake3, item.canonicalBlake3);
      assert.ok(verified.wasmBytes.length > 0);
    }

    // 1-bit tamper negative control
    const first = store.items[0];
    const firstRes = await fetch(`${baseUrl}/store/${first.canonicalBlake3}`);
    assert.equal(firstRes.status, 200);
    const firstEntry = await firstRes.json();
    const tamperedEntry = {
      ...firstEntry,
      source: firstEntry.source.includes('i64.add')
        ? firstEntry.source.replace('i64.add', 'i64.sub')
        : `${firstEntry.source}\nret 999\n`,
    };
    const tamperRes = verifyKernelStoreEntry(tamperedEntry, first.canonicalBlake3);
    assert.equal(tamperRes.ok, false, 'Tampered kernel entry MUST fail closed');
    assert.ok(tamperRes.error.includes('E_STORE_TAMPER_DETECTED'));
  } finally {
    server.stop(true);
  }
  console.log('[PASS] 3/4 Client-side BLAKE3 /store/<blake3> verification + fail-closed tamper control');

  // 4. Live os_cont_suspend.nssa -> wasm32 64-byte POD token suspend -> teleport -> single-use resume -> -64
  const contSrc = fs.readFileSync(path.join(REPO_ROOT, 'kernels', 'os', 'os_cont_suspend.nssa'), 'utf8');
  const tabA = await ContinuationWasmEngine.fromSource(contSrc);
  const tabB = await ContinuationWasmEngine.fromSource(contSrc);

  const cases = [
    {
      name: 'AFTER_IPC',
      tag: CONT_TAGS.AFTER_IPC,
      state0: 100n,
      state1: 55n,
      replyVal: 23n,
      expected: (100n + 23n) ^ 55n,
    },
    {
      name: 'AFTER_NVME',
      tag: CONT_TAGS.AFTER_NVME,
      state0: 12n,
      state1: 7n,
      replyVal: 9n,
      expected: (12n * 31n + 7n) + 9n,
    },
    {
      name: 'AFTER_TIMER',
      tag: CONT_TAGS.AFTER_TIMER,
      state0: 42n,
      state1: 5n,
      replyVal: 11n,
      expected: (42n ^ (5n << 3n)) + 11n,
    },
    {
      name: 'AFTER_MIGRATE',
      tag: CONT_TAGS.AFTER_MIGRATE,
      state0: 42n,
      state1: 100n,
      replyVal: 7n,
      expectedWithGen: (gen) => ((42n + 100n) ^ (7n * 17n)) + gen,
    },
  ];

  for (let i = 0; i < cases.length; i++) {
    const tc = cases[i];
    const ticket = 0x90b1ec00n + BigInt(i);
    const sus = tabA.suspend({
      ownerSip: 7n,
      tag: tc.tag,
      capTicket: ticket,
      state0: tc.state0,
      state1: tc.state1,
    });
    assert.equal(sus.ok, true, `suspend ${tc.name} failed`);
    assert.equal(sus.tokenBytes.length, CONT_SLOT_BYTES, 'POD token must be exactly 64 bytes');
    assert.equal(sus.tokenHex.length, 128, 'POD token hex must be exactly 128 chars');

    // Teleport ONLY the 64-byte POD token hex to tabB
    const slotB = tabB.importTokenBytes(sus.tokenHex, i);
    const checkB = tabB.serializeCheck(slotB);
    assert.equal(checkB, sus.checksum, `serialize checksum mismatch across tabs for ${tc.name}`);

    // Forged capability ticket must fail closed with -30 without consuming the token
    const forged = tabB.resume({ tokenId: slotB, capTicket: ticket ^ 1n, replyVal: tc.replyVal });
    assert.equal(forged.capDenied, true);
    assert.equal(forged.result, CONT_ERRORS.CAP_DENIED);

    // Single-use resume must succeed with exact expected result
    const resumed = tabB.resume({ tokenId: slotB, capTicket: ticket, replyVal: tc.replyVal });
    const expected = tc.expectedWithGen ? tc.expectedWithGen(sus.generation) : tc.expected;
    assert.equal(resumed.ok, true, `resume ${tc.name} failed`);
    assert.equal(resumed.result, expected, `resume ${tc.name} result mismatch`);

    // Second resume MUST fail closed with -64 (ERR_CONT_ALREADY_CONSUMED)
    const doubled = tabB.resume({ tokenId: slotB, capTicket: ticket, replyVal: tc.replyVal });
    assert.equal(doubled.alreadyConsumed, true);
    assert.equal(doubled.result, CONT_ERRORS.ALREADY_CONSUMED);
  }

  const ms = (performance.now() - t0).toFixed(1);
  console.log(`[PASS] 4/4 Live wasm32 64-byte POD continuation suspend -> teleport -> resume -> double-resume (-64) (${tabA.wasmBytes.length} B wasm32)`);
  console.log(`\nALL 4 CHECKS PASSED in ${ms} ms.`);
}

main().catch((err) => {
  console.error('[FAIL]', err);
  process.exit(1);
});
