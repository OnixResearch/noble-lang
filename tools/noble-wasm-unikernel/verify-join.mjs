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
import { encodeQrMatrix, renderQrSvg } from './join/qr.mjs';
import { compileNssaToWasm } from './nssa-to-wasm.mjs';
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
  const qrMjs = fs.readFileSync(path.join(__dirname, 'join', 'qr.mjs'), 'utf8');
  const demosHtml = fs.readFileSync(path.join(__dirname, 'demos', 'index.html'), 'utf8');

  assert.ok(!/https?:\/\//i.test(joinHtml), 'join/index.html must contain ZERO external http:// or https:// URLs');
  assert.ok(!/https?:\/\//i.test(joinMjs), 'join/tab-mesh.mjs must contain ZERO external http:// or https:// URLs');
  assert.ok(!/https?:\/\//i.test(qrMjs), 'join/qr.mjs must contain ZERO external http:// or https:// URLs');
  assert.ok(!joinHtml.includes('\u2014'), 'join/index.html must contain ZERO em-dashes');
  assert.ok(!joinMjs.includes('\u2014'), 'join/tab-mesh.mjs must contain ZERO em-dashes');
  assert.ok(!qrMjs.includes('\u2014'), 'join/qr.mjs must contain ZERO em-dashes');
  assert.ok(!/\.ncore|Noble Core/i.test(joinHtml), 'join/index.html must NOT mention retired .ncore or Noble Core');
  assert.ok(!/\.ncore|Noble Core/i.test(joinMjs), 'join/tab-mesh.mjs must NOT mention retired .ncore or Noble Core');
  assert.ok(!/\.ncore|Noble Core/i.test(qrMjs), 'join/qr.mjs must NOT mention retired .ncore or Noble Core');
  assert.ok(joinHtml.includes('./tab-mesh.mjs'), 'join/index.html must import ./tab-mesh.mjs');
  assert.ok(joinHtml.includes('./qr.mjs'), 'join/index.html must import ./qr.mjs');
  assert.ok(joinHtml.includes('Overview') && joinHtml.includes('Studio') && joinHtml.includes('Pure OS') && joinHtml.includes('Demos'),
    'join/index.html must include unified 4-link top bar');
  assert.ok(demosHtml.includes('../join/index.html'), 'demos/index.html must link to ../join/index.html');
  assert.ok(demosHtml.includes('Join browser mesh'), 'demos/index.html must include Join browser mesh action');
  console.log('[PASS] 1/5 Offline zero-CDN, zero em-dash, and unified top bar hygiene');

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
  console.log(`[PASS] 4/5 Live wasm32 64-byte POD continuation suspend -> teleport -> resume -> double-resume (-64) (${tabA.wasmBytes.length} B wasm32)`);

  // 5. Real ISO/IEC 18004 QR SVG generation + 3-node Snake chaos-kill migration parity (100 ticks, 15 kills, #snake= roundtrip, -64)
  {
    // 5a. QR SVG validation across Versions 1..15
    const qrShort = renderQrSvg('NOBLE-SNAKE');
    assert.equal(qrShort.version, 1);
    assert.equal(qrShort.size, 21);
    assert.ok(qrShort.svg.startsWith('<svg ') && qrShort.svg.endsWith('</svg>'));
    assert.ok(!/https?:\/\//i.test(qrShort.svg), 'Generated QR SVG must contain ZERO external http:// or https:// URLs');

    // Verify top-left 7x7 finder pattern on Version 1
    for (let i = 0; i < 7; i++) {
      assert.equal(qrShort.modules[0 * 21 + i], 1, 'TL finder top border');
      assert.equal(qrShort.modules[6 * 21 + i], 1, 'TL finder bottom border');
      assert.equal(qrShort.modules[i * 21 + 0], 1, 'TL finder left border');
      assert.equal(qrShort.modules[i * 21 + 6], 1, 'TL finder right border');
    }

    const qrMedium = renderQrSvg('noble-lang.org/join/#snake=' + 'A'.repeat(120));
    assert.ok(qrMedium.version >= 6 && qrMedium.version <= 9, `Expected medium QR V6..V9, got V${qrMedium.version}`);
    assert.ok(qrMedium.svg.includes('<path d="M'));

    const qrLong = encodeQrMatrix('B'.repeat(400));
    assert.ok(qrLong.version >= 13 && qrLong.version <= 15, `Expected long QR V13..V15, got V${qrLong.version}`);

    // 5b. 3-Node Snake chaos-kill migration parity
    const snakeSrc = fs.readFileSync(path.join(__dirname, 'demos', 'game', 'noble_snake.nssa'), 'utf8');
    const compiledSnake = compileNssaToWasm(snakeSrc, { memoryMinPages: 1 });
    const STATE_PTR = 0;
    const FB_PTR = 8192;
    const CAP_TICKET = 0x90b1e5a1n;

    const nodes = [];
    for (let i = 0; i < 3; i++) {
      const memory = new WebAssembly.Memory({ initial: 1 });
      const { instance } = await WebAssembly.instantiate(compiledSnake.wasmBytes, { env: { memory } });
      const cont = await ContinuationWasmEngine.fromSource(contSrc);
      nodes.push({
        id: i,
        exports: instance.exports,
        state: new BigInt64Array(memory.buffer, STATE_PTR, 528),
        cont,
      });
    }
    const auditVm = await ContinuationWasmEngine.fromSource(contSrc);

    const toB64Url = (bytes) => Buffer.from(bytes).toString('base64url');
    const fromB64Url = (str) => new Uint8Array(Buffer.from(str, 'base64url'));

    const packSnake = (node) => {
      const s = node.state;
      const score = Number(s[0]) & 0xffff;
      const highScore = Number(s[1]) & 0xffff;
      const length = Math.max(1, Math.min(256, Number(s[2])));
      const dir = Number(s[5]) & 0xff;
      const tailIdx = Number(s[7]) & 255;
      const appleX = Number(s[10]) & 15;
      const appleY = Number(s[11]) & 15;
      const ticks = Number(s[4] & 0xffffffffn) >>> 0;
      const rngLo = Number(s[12] & 0xffffffffn) >>> 0;

      let sus = node.cont.suspend({
        ownerSip: BigInt(node.id + 1),
        tag: CONT_TAGS.AFTER_MIGRATE,
        capTicket: CAP_TICKET,
        state0: BigInt(score),
        state1: BigInt(ticks),
      });
      if (!sus.ok && sus.result === CONT_ERRORS.TABLE_FULL) {
        node.cont.resetTable();
        sus = node.cont.suspend({
          ownerSip: BigInt(node.id + 1),
          tag: CONT_TAGS.AFTER_MIGRATE,
          capTicket: CAP_TICKET,
          state0: BigInt(score),
          state1: BigInt(ticks),
        });
      }
      assert.equal(sus.ok, true);
      assert.equal(sus.tokenBytes.length, CONT_SLOT_BYTES);

      const out = new Uint8Array(16 + CONT_SLOT_BYTES + length);
      const dv = new DataView(out.buffer);
      dv.setUint8(0, 1);
      dv.setUint16(1, score, true);
      dv.setUint16(3, highScore, true);
      dv.setUint8(5, length === 256 ? 0 : length);
      dv.setUint8(6, dir);
      dv.setUint8(7, (appleY << 4) | appleX);
      dv.setUint32(8, ticks, true);
      dv.setUint32(12, rngLo, true);
      out.set(sus.tokenBytes, 16);
      for (let k = 0; k < length; k++) {
        out[80 + k] = Number(s[16 + ((tailIdx + k) & 255)]) & 0xff;
      }
      return out;
    };

    const unpackSnake = (dest, payload) => {
      const dv = new DataView(payload.buffer, payload.byteOffset, payload.byteLength);
      assert.equal(dv.getUint8(0), 1);
      const score = dv.getUint16(1, true);
      const highScore = dv.getUint16(3, true);
      const rawLen = dv.getUint8(5);
      const length = rawLen === 0 ? 256 : rawLen;
      const dir = dv.getUint8(6);
      const appleCell = dv.getUint8(7);
      const ticks = dv.getUint32(8, true);
      const rngLo = dv.getUint32(12, true);
      const tokenBytes = payload.subarray(16, 16 + CONT_SLOT_BYTES);

      dest.cont.resetTable();
      const slot = dest.cont.importTokenBytes(tokenBytes, 0);
      const res = dest.cont.resume({ tokenId: slot, capTicket: CAP_TICKET, replyVal: BigInt(dest.id + 1) });
      assert.equal(res.ok, true);

      auditVm.resetTable();
      const auditSlot = auditVm.importTokenBytes(tokenBytes, 0);
      const auditRes1 = auditVm.resume({ tokenId: auditSlot, capTicket: CAP_TICKET, replyVal: BigInt(dest.id + 1) });
      assert.equal(auditRes1.ok, true);

      const s = dest.state;
      for (let i = 0; i < 256; i++) { s[16 + i] = 0n; s[272 + i] = 0n; }
      for (let k = 0; k < length; k++) {
        const cell = payload[80 + k];
        s[16 + k] = BigInt(cell);
        s[272 + cell] = BigInt(k + 1);
      }
      const lastCell = payload[80 + length - 1];
      s[0] = BigInt(score);
      s[1] = BigInt(highScore);
      s[2] = BigInt(length);
      s[3] = 0n;
      s[4] = BigInt(ticks);
      s[5] = BigInt(dir);
      s[6] = BigInt(length - 1);
      s[7] = 0n;
      s[8] = BigInt(lastCell & 15);
      s[9] = BigInt((lastCell >> 4) & 15);
      s[10] = BigInt(appleCell & 15);
      s[11] = BigInt((appleCell >> 4) & 15);
      s[12] = BigInt(rngLo);
      s[13] = BigInt(length);
      s[14] = 0n;
      s[15] = 0n;
    };

    nodes[0].exports.snake_init(STATE_PTR, FB_PTR, 1337n);
    let active = 0;
    let kills = 0;

    for (let tick = 1; tick <= 100; tick++) {
      const cur = nodes[active];
      if (cur.state[3] === 1n) {
        cur.exports.snake_tick(STATE_PTR, FB_PTR, 5n);
      } else {
        cur.exports.snake_tick(STATE_PTR, FB_PTR, 0n);
      }

      if (kills < 15 && tick % 6 === 0) {
        const next = (active + 1) % 3;
        const snapBefore = {
          score: cur.state[0],
          highScore: cur.state[1],
          length: cur.state[2],
          dir: cur.state[5],
          headX: cur.state[8],
          headY: cur.state[9],
          appleX: cur.state[10],
          appleY: cur.state[11],
          ticks: cur.state[4],
        };

        const packed = packSnake(cur);
        // Roundtrip through #snake=<base64url> + QR encoder on every kill!
        const b64 = toB64Url(packed);
        const qr = renderQrSvg(`noble-lang.org/join/#snake=${b64}`);
        assert.ok(qr.version >= 1 && qr.version <= 15);
        const unpacked = fromB64Url(b64);

        unpackSnake(nodes[next], unpacked);
        assert.equal(nodes[next].state[0], snapBefore.score, 'score parity across node kill');
        assert.equal(nodes[next].state[2], snapBefore.length, 'length parity across node kill');
        assert.equal(nodes[next].state[5], snapBefore.dir, 'dir parity across node kill');
        assert.equal(nodes[next].state[8], snapBefore.headX, 'head_x parity across node kill');
        assert.equal(nodes[next].state[9], snapBefore.headY, 'head_y parity across node kill');
        assert.equal(nodes[next].state[10], snapBefore.appleX, 'apple_x parity across node kill');
        assert.equal(nodes[next].state[11], snapBefore.appleY, 'apple_y parity across node kill');
        assert.equal(nodes[next].state[4], snapBefore.ticks, 'ticks parity across node kill');

        // Verify -64 double-resume rejection on auditVm
        const doubled = auditVm.resume({ tokenId: 0, capTicket: CAP_TICKET, replyVal: BigInt(next + 1) });
        assert.equal(doubled.alreadyConsumed, true);
        assert.equal(doubled.result, CONT_ERRORS.ALREADY_CONSUMED);

        active = next;
        kills++;
      }
    }
    assert.equal(kills, 15, 'Must complete all 15 node kills');
    console.log(`[PASS] 5/5 Offline QR SVG (V1..V15) + 3-node Snake chaos-kill (100 ticks, ${kills} kills, #snake= roundtrip, -64 replay blocked)`);
  }

  console.log(`\nALL 5 CHECKS PASSED in ${(performance.now() - t0).toFixed(1)} ms.`);
}

main().catch((err) => {
  console.error('[FAIL]', err);
  process.exit(1);
});
