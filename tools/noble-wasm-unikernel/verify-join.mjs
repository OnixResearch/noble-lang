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
  console.log(`[PASS] 2/5 BLAKE3 Peer EndpointId generation (${peerA.shortId} != ${peerB.shortId})`);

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
  console.log('[PASS] 3/5 Client-side BLAKE3 /store/<blake3> verification + fail-closed tamper control');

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

  // 5. Real ISO/IEC 18004 QR SVG generation + 3-node RWKV chaos-kill parity across all 8 presets (#rwkv= roundtrip, -64)
  {
    // 5a. QR SVG validation across Versions 1..15
    const qrShort = renderQrSvg('NOBLE-RWKV');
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

    const qrMedium = renderQrSvg('noble-lang.org/join/#rwkv=' + 'A'.repeat(263));
    assert.ok(qrMedium.version >= 10 && qrMedium.version <= 13, `Expected RWKV QR V10..V13, got V${qrMedium.version}`);
    assert.ok(qrMedium.svg.includes('<path d="M'));

    const qrLong = encodeQrMatrix('B'.repeat(400));
    assert.ok(qrLong.version >= 13 && qrLong.version <= 15, `Expected long QR V13..V15, got V${qrLong.version}`);

    // 5b. 3-Node RWKV chaos-kill migration parity across all 8 presets
    const rwkvSrc = fs.readFileSync(path.join(__dirname, 'demos', 'rwkv', 'rwkv_tiny.nssa'), 'utf8');
    const weightsJson = JSON.parse(fs.readFileSync(path.join(__dirname, 'demos', 'rwkv', 'rwkv-weights.json'), 'utf8'));
    const compiledRwkv = compileNssaToWasm(rwkvSrc, { memoryMinPages: 4 });

    const STATE_BYTE_OFF = 0;
    const WEIGHTS_BYTE_OFF = 4096;
    const CAP_TICKET = 0x90b1e777n;
    const HEADER_BYTES = 5;
    const BRAIN_SLOTS = 64;
    const BRAIN_BYTES = BRAIN_SLOTS * 2; // 128 B Int16
    const dim = weightsJson.dim;
    const vocab = weightsJson.vocab;
    const charToId = new Map(weightsJson.vocabChars.map((c, idx) => [c, idx]));

    const makeRwkvNode = async (id) => {
      const memory = new WebAssembly.Memory({ initial: 4 });
      const { instance } = await WebAssembly.instantiate(compiledRwkv.wasmBytes, { env: { memory } });
      const wView = new BigInt64Array(memory.buffer, WEIGHTS_BYTE_OFF, weightsJson.weights.length);
      for (let k = 0; k < weightsJson.weights.length; k++) wView[k] = BigInt(weightsJson.weights[k]);
      const cont = await ContinuationWasmEngine.fromSource(contSrc);
      return {
        id,
        memory,
        rwkvReset: instance.exports.rwkv_reset,
        rwkvStep: instance.exports.rwkv_step,
        cont,
      };
    };

    const baselineNode = await makeRwkvNode(99);
    const nodes = [await makeRwkvNode(0), await makeRwkvNode(1), await makeRwkvNode(2)];
    const auditVm = await ContinuationWasmEngine.fromSource(contSrc);

    const toB64Url = (bytes) => Buffer.from(bytes).toString('base64url');
    const fromB64Url = (str) => new Uint8Array(Buffer.from(str, 'base64url'));

    const encodePrompt = (text) => {
      const lower = String(text).toLowerCase();
      return Array.from(lower, (ch) => charToId.get(ch) ?? 1);
    };

    const packRwkv = (srcNode, presetIdx, generatedLen, nextToken, stepCount) => {
      let sus = srcNode.cont.suspend({
        ownerSip: BigInt(srcNode.id + 1),
        tag: CONT_TAGS.AFTER_MIGRATE,
        capTicket: CAP_TICKET,
        state0: BigInt(stepCount),
        state1: BigInt(nextToken),
      });
      if (!sus.ok && sus.result === CONT_ERRORS.TABLE_FULL) {
        srcNode.cont.resetTable();
        sus = srcNode.cont.suspend({
          ownerSip: BigInt(srcNode.id + 1),
          tag: CONT_TAGS.AFTER_MIGRATE,
          capTicket: CAP_TICKET,
          state0: BigInt(stepCount),
          state1: BigInt(nextToken),
        });
      }
      assert.equal(sus.ok, true);
      assert.equal(sus.tokenBytes.length, CONT_SLOT_BYTES);
      srcNode.cont.cancel({ tokenId: sus.tokenId, callerSip: BigInt(srcNode.id + 1) });

      const out = new Uint8Array(HEADER_BYTES + CONT_SLOT_BYTES + BRAIN_BYTES);
      out[0] = 1;
      out[1] = presetIdx & 0xff;
      out[2] = generatedLen & 0xff;
      out[3] = nextToken & 0xff;
      out[4] = srcNode.id & 0xff;
      out.set(sus.tokenBytes, HEADER_BYTES);

      const srcState = new BigInt64Array(srcNode.memory.buffer, STATE_BYTE_OFF, BRAIN_SLOTS);
      const dv = new DataView(out.buffer, out.byteOffset + HEADER_BYTES + CONT_SLOT_BYTES, BRAIN_BYTES);
      for (let i = 0; i < BRAIN_SLOTS; i++) {
        const val = Number(srcState[i]);
        assert.ok(val >= -32768 && val <= 32767, `RWKV state slot ${i} out of Int16 range: ${val}`);
        dv.setInt16(i * 2, val, true);
      }
      return out;
    };

    const unpackRwkv = (dstNode, payload) => {
      assert.equal(payload.length, HEADER_BYTES + CONT_SLOT_BYTES + BRAIN_BYTES);
      assert.equal(payload[0], 1);
      const tokenBytes = payload.subarray(HEADER_BYTES, HEADER_BYTES + CONT_SLOT_BYTES);

      dstNode.cont.resetTable();
      const slot = dstNode.cont.importTokenBytes(tokenBytes, 0);
      const res = dstNode.cont.resume({ tokenId: slot, capTicket: CAP_TICKET, replyVal: BigInt(dstNode.id + 1) });
      assert.equal(res.ok, true);

      auditVm.resetTable();
      const auditSlot = auditVm.importTokenBytes(tokenBytes, 0);
      const auditRes1 = auditVm.resume({ tokenId: auditSlot, capTicket: CAP_TICKET, replyVal: BigInt(dstNode.id + 1) });
      assert.equal(auditRes1.ok, true);

      dstNode.rwkvReset(STATE_BYTE_OFF, BigInt(dim), BigInt(vocab));
      const dstState = new BigInt64Array(dstNode.memory.buffer, STATE_BYTE_OFF, BRAIN_SLOTS);
      const dv = new DataView(payload.buffer, payload.byteOffset + HEADER_BYTES + CONT_SLOT_BYTES, BRAIN_BYTES);
      for (let i = 0; i < BRAIN_SLOTS; i++) {
        dstState[i] = BigInt(dv.getInt16(i * 2, true));
      }
      return { presetIdx: payload[1], generatedLen: payload[2], nextToken: payload[3] };
    };

    let totalKills = 0;
    for (let pIdx = 0; pIdx < weightsJson.presets.length; pIdx++) {
      const preset = weightsJson.presets[pIdx];
      const promptIds = encodePrompt(preset.prompt);

      // Uninterrupted single-node baseline
      baselineNode.rwkvReset(STATE_BYTE_OFF, BigInt(dim), BigInt(vocab));
      let baseTok = 0;
      for (const id of promptIds) {
        baseTok = Number(baselineNode.rwkvStep(WEIGHTS_BYTE_OFF, STATE_BYTE_OFF, BigInt(id), BigInt(dim), BigInt(vocab)));
      }
      let baseGenerated = '';
      for (let s = 0; s < 64 && baseTok !== 0; s++) {
        baseGenerated += weightsJson.vocabChars[baseTok];
        baseTok = Number(baselineNode.rwkvStep(WEIGHTS_BYTE_OFF, STATE_BYTE_OFF, BigInt(baseTok), BigInt(dim), BigInt(vocab)));
      }
      const baseFull = preset.prompt + baseGenerated;
      assert.equal(baseFull, preset.expected, `Baseline preset ${pIdx} must match expected`);

      // 3-node chaos-kill generation (kill active node every 5 tokens mid-word!)
      let active = 0;
      nodes[active].rwkvReset(STATE_BYTE_OFF, BigInt(dim), BigInt(vocab));
      let tok = 0;
      for (const id of promptIds) {
        tok = Number(nodes[active].rwkvStep(WEIGHTS_BYTE_OFF, STATE_BYTE_OFF, BigInt(id), BigInt(dim), BigInt(vocab)));
      }
      let chaosGenerated = '';
      for (let s = 0; s < 64 && tok !== 0; s++) {
        chaosGenerated += weightsJson.vocabChars[tok];
        tok = Number(nodes[active].rwkvStep(WEIGHTS_BYTE_OFF, STATE_BYTE_OFF, BigInt(tok), BigInt(dim), BigInt(vocab)));

        if (tok !== 0 && (s + 1) % 5 === 0) {
          const next = (active + 1) % 3;
          const packed = packRwkv(nodes[active], pIdx, s + 1, tok, promptIds.length + s + 1);
          const b64 = toB64Url(packed);
          const qrUrl = `noble-lang.org/join/#rwkv=${b64}`;
          const qr = renderQrSvg(qrUrl);
          assert.ok(qr.version >= 1 && qr.version <= 13, `QR version out of scannable range: V${qr.version}`);
          assert.ok(qr.svg.startsWith('<svg ') && qr.svg.endsWith('</svg>'));

          const unpacked = unpackRwkv(nodes[next], fromB64Url(b64));
          assert.equal(unpacked.presetIdx, pIdx);
          assert.equal(unpacked.generatedLen, s + 1);
          assert.equal(unpacked.nextToken, tok);

          // Verify -64 double-resume rejection on auditVm
          const doubled = auditVm.resume({ tokenId: 0, capTicket: CAP_TICKET, replyVal: BigInt(next + 1) });
          assert.equal(doubled.alreadyConsumed, true);
          assert.equal(doubled.result, CONT_ERRORS.ALREADY_CONSUMED);

          active = next;
          totalKills++;
        }
      }
      const chaosFull = preset.prompt + chaosGenerated;
      assert.equal(chaosFull, baseFull, `Chaos-kill output mismatch for preset "${preset.prompt}"`);
    }

    assert.ok(totalKills >= 40, `Expected >= 40 mid-word kills across 8 presets, got ${totalKills}`);
    console.log(`[PASS] 5/5 Offline QR SVG (V1..V15) + 3-node RWKV chaos-kill (8/8 presets 100% bit-identical, ${totalKills} mid-word kills, #rwkv= roundtrip, -64 replay blocked)`);
  }

  console.log(`\nALL 5 CHECKS PASSED in ${(performance.now() - t0).toFixed(1)} ms.`);
}

main().catch((err) => {
  console.error('[FAIL]', err);
  process.exit(1);
});
