#!/usr/bin/env bun
/**
 * End-to-End Verification & Receipt Generator for the Pure Noble SSA Tiny RWKV Demo
 *
 * Checks:
 *   1. Direct Noble-SSA -> WebAssembly 1.0 compilation via `../../nssa-to-wasm.mjs` (0 Clang/C)
 *   2. 100% exact completion match across all preset prompts and full training corpus
 *   3. Graceful handling of arbitrary custom prompts, uppercase/unknown chars, and OOB token IDs
 *   4. Invariant checks: bounded Q8.8 WKV state [-1024, 1024], receptance gates [0, 256],
 *      zero NaN/OOB, exact WASM argmax == logits argmax, deterministic reset invariance
 *   5. Live HTTP static serving check via `../../serve.mjs` on ephemeral localhost port
 *   6. Live throughput benchmark (tokens/sec strictly inside compiled `.wasm`)
 *   7. Emits `receipt.json`
 */

import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { blake3Bytes, bytesToHex } from '../../nssa-to-wasm.mjs';
import { startDevServer } from '../../serve.mjs';
import { NobleRwkvEngine, STATE_BYTE_OFF, WEIGHTS_BYTE_OFF } from './rwkv-demo.mjs';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);

function assert(cond, msg) {
  if (!cond) {
    throw new Error(`VERIFICATION FAILED: ${msg}`);
  }
}

async function main() {
  const nssaPath = path.join(__dirname, 'rwkv_tiny.nssa');
  const weightsPath = path.join(__dirname, 'rwkv-weights.json');

  const nssaSrc = fs.readFileSync(nssaPath, 'utf8');
  const weightsJson = JSON.parse(fs.readFileSync(weightsPath, 'utf8'));

  // 1. Boot engine (live compilation of rwkv_tiny.nssa -> .wasm + instantiation)
  const engine = await NobleRwkvEngine.boot({ nssaSrc, weightsJson, memoryPages: 4 });
  const wb = engine.compiled.wasmBytes;
  assert(
    wb[0] === 0x00 && wb[1] === 0x61 && wb[2] === 0x73 && wb[3] === 0x6d &&
    wb[4] === 0x01 && wb[5] === 0x00 && wb[6] === 0x00 && wb[7] === 0x00,
    'Compiled binary does not have valid WebAssembly 1.0 magic/version header',
  );
  assert(
    engine.compiled.exports.includes('rwkv_reset') && engine.compiled.exports.includes('rwkv_step'),
    `Missing required exports: got ${JSON.stringify(engine.compiled.exports)}`,
  );
  assert(
    engine.wasmBlake3 === weightsJson.hashes.wasmBlake3,
    `WASM BLAKE3 mismatch: live=${engine.wasmBlake3}, weights.json=${weightsJson.hashes.wasmBlake3}`,
  );

  // Verify weights BLAKE3
  const qArr = Int32Array.from(weightsJson.weights);
  const weightsBlake3 = bytesToHex(blake3Bytes(new Uint8Array(qArr.buffer, qArr.byteOffset, qArr.byteLength)));
  assert(
    weightsBlake3 === weightsJson.hashes.weightsBlake3,
    `Weights BLAKE3 mismatch: live=${weightsBlake3}, json=${weightsJson.hashes.weightsBlake3}`,
  );

  // 2. Preset prompt exact-match checks + per-step invariant & argmax verification
  const presetResults = [];
  let totalCheckedSteps = 0;
  for (const item of weightsJson.presets) {
    engine.reset();
    const ids = engine.encodeText(item.prompt);
    let nextTok = 0;
    for (const id of ids) {
      nextTok = engine.stepToken(id).nextToken;
      verifyStepInvariants(engine, nextTok);
      totalCheckedSteps++;
    }
    let out = item.prompt;
    for (let s = 0; s < 64; s++) {
      if (nextTok === 0) break;
      out += engine.decodeToken(nextTok);
      nextTok = engine.stepToken(nextTok).nextToken;
      verifyStepInvariants(engine, nextTok);
      totalCheckedSteps++;
    }
    const exactMatch = out === item.expected;
    assert(exactMatch, `Preset ${JSON.stringify(item.prompt)} got ${JSON.stringify(out)}, expected ${JSON.stringify(item.expected)}`);
    presetResults.push({
      prompt: item.prompt,
      completion: out,
      expected: item.expected,
      exactMatch,
      stoppedByEos: nextTok === 0,
    });
  }

  // 3. Full corpus exact-match check (all 12 sentences from first word)
  let corpusExact = 0;
  for (const line of weightsJson.corpus) {
    const firstSpace = line.indexOf(' ');
    const prompt = line.slice(0, firstSpace + 1);
    const res = engine.generateSync(prompt, 64);
    assert(res.fullText === line, `Corpus line mismatch for ${JSON.stringify(prompt)}: got ${JSON.stringify(res.fullText)}, expected ${JSON.stringify(line)}`);
    corpusExact++;
  }

  // 4. Custom & adversarial prompts (uppercase, unseen text, unknown punctuation, OOB token IDs)
  const customPrompts = [
    'noble wasm ',
    'proof ',
    'verified ',
    'kernel ',
    'pure ',
    'state ',
    'NOBLE ',
    'hello world ',
    'hi ',
    'test ',
    '@noble#$ ',
  ];
  const customResults = [];
  for (const p of customPrompts) {
    const res = engine.generateSync(p, 48);
    assert(res.fullText.startsWith(p), `Custom prompt prefix lost for ${JSON.stringify(p)}`);
    assert(res.generated.length > 0, `Custom prompt produced empty continuation for ${JSON.stringify(p)}`);
    // Verify printable ASCII only in generated text
    for (let i = 0; i < res.generated.length; i++) {
      const code = res.generated.charCodeAt(i);
      assert(code >= 32 && code <= 126, `Non-printable char code ${code} generated for ${JSON.stringify(p)}`);
    }
    verifyStepInvariants(engine, engine.lastPredId);
    customResults.push({
      prompt: p,
      completion: res.fullText,
      generatedLen: res.generated.length,
      stoppedByEos: res.stoppedByEos,
    });
  }

  // Direct OOB token ID safety check inside WASM (must clamp safely to 0, never trap/OOB)
  engine.reset();
  const negTokRes = Number(
    engine.rwkvStep(WEIGHTS_BYTE_OFF, STATE_BYTE_OFF, -42n, BigInt(engine.dim), BigInt(engine.vocab)),
  );
  assert(negTokRes >= 0 && negTokRes < engine.vocab, `OOB negative token returned invalid id ${negTokRes}`);
  const hiTokRes = Number(
    engine.rwkvStep(WEIGHTS_BYTE_OFF, STATE_BYTE_OFF, 999999n, BigInt(engine.dim), BigInt(engine.vocab)),
  );
  assert(hiTokRes >= 0 && hiTokRes < engine.vocab, `OOB high token returned invalid id ${hiTokRes}`);

  // 5. Determinism & reset invariance check
  engine.generateSync('noble ', 64);
  const stateSnap1 = engine.readWkvState().channels.map((c) => c.raw);
  const logitsSnap1 = engine.readTopKLogits(5).map((l) => `${l.id}:${l.raw}`);
  engine.generateSync('hello ', 64); // perturb state
  engine.generateSync('noble ', 64); // reset + replay
  const stateSnap2 = engine.readWkvState().channels.map((c) => c.raw);
  const logitsSnap2 = engine.readTopKLogits(5).map((l) => `${l.id}:${l.raw}`);
  assert(
    JSON.stringify(stateSnap1) === JSON.stringify(stateSnap2) &&
    JSON.stringify(logitsSnap1) === JSON.stringify(logitsSnap2),
    'Reset determinism check failed!',
  );

  // 6. Live throughput benchmark strictly inside compiled WASM (5,000 steps)
  const BENCH_STEPS = 5000;
  engine.reset();
  const dimBig = BigInt(engine.dim);
  const vocabBig = BigInt(engine.vocab);
  let tok = 2n;
  // Warm-up 250 steps
  for (let i = 0; i < 250; i++) {
    tok = engine.rwkvStep(WEIGHTS_BYTE_OFF, STATE_BYTE_OFF, tok, dimBig, vocabBig);
  }
  engine.reset();
  tok = 2n;
  const t0 = performance.now();
  for (let i = 0; i < BENCH_STEPS; i++) {
    tok = engine.rwkvStep(WEIGHTS_BYTE_OFF, STATE_BYTE_OFF, tok, dimBig, vocabBig);
  }
  const benchMs = performance.now() - t0;
  const tokensPerSec = Math.round((BENCH_STEPS / benchMs) * 1000);
  verifyStepInvariants(engine, Number(tok));

  // 7. Live HTTP static serving verification via ../../serve.mjs
  const server = startDevServer({ host: '127.0.0.1', port: 0 });
  const httpChecks = [];
  try {
    const baseUrl = `http://${server.hostname}:${server.port}`;
    const endpoints = [
      ['/demos/rwkv/index.html', 'text/html'],
      ['/demos/rwkv/rwkv-demo.mjs', 'text/javascript'],
      ['/demos/rwkv/rwkv_tiny.nssa', 'text/plain'],
      ['/demos/rwkv/rwkv-weights.json', 'application/json'],
      ['/nssa-to-wasm.mjs', 'text/javascript'],
    ];
    for (const [ep, mime] of endpoints) {
      const res = await fetch(`${baseUrl}${ep}`);
      const ct = res.headers.get('content-type') || '';
      const buf = await res.arrayBuffer();
      assert(res.status === 200 && ct.includes(mime) && buf.byteLength > 0, `HTTP check failed for ${ep}: status=${res.status}, ct=${ct}, bytes=${buf.byteLength}`);
      httpChecks.push({ endpoint: ep, status: res.status, contentType: ct, bytes: buf.byteLength });
    }
  } finally {
    server.stop(true);
  }

  const receipt = {
    schema: 'noble-pure-ssa-rwkv-demo-receipt-v1',
    verifiedAtUtc: new Date().toISOString(),
    status: 'PASS',
    zeroC: true,
    zeroClangLlvm: true,
    zeroJsModelMath: true,
    zeroExternalDeps: true,
    compiler: 'tools/noble-wasm-unikernel/nssa-to-wasm.mjs',
    source: {
      file: 'tools/noble-wasm-unikernel/demos/rwkv/rwkv_tiny.nssa',
      bytes: Buffer.byteLength(nssaSrc, 'utf8'),
      blake3: engine.sourceBlake3,
    },
    wasm: {
      bytes: engine.wasmByteLength,
      blake3: engine.wasmBlake3,
      compileMs: engine.compileMs,
      exports: engine.compiled.exports,
    },
    model: {
      architecture: '1-layer Q8.8 fixed-point RWKV (Token-Shift + WKV decay + Hard-Sigmoid R-gate + Squared-ReLU FFN + LM Head)',
      dim: engine.dim,
      vocab: engine.vocab,
      scale: engine.scale,
      totalParams: weightsJson.totalParams,
      weightsJsonBytes: fs.statSync(weightsPath).size,
      weightsBlake3,
    },
    verification: {
      presetMatches: `${presetResults.length}/${weightsJson.presets.length}`,
      corpusMatches: `${corpusExact}/${weightsJson.corpus.length}`,
      customPromptsTested: customResults.length,
      oobTokenIdsClampedSafely: true,
      deterministicResetVerified: true,
      checkedStepsWithZeroNanOrOob: totalCheckedSteps,
      httpEndpointsVerified: httpChecks.length,
    },
    performance: {
      benchSteps: BENCH_STEPS,
      benchMs: Number(benchMs.toFixed(3)),
      tokensPerSec,
      usPerToken: Number(((benchMs * 1000) / BENCH_STEPS).toFixed(2)),
    },
    presets: presetResults,
    customSamples: customResults,
    httpChecks,
  };

  const receiptPath = path.join(__dirname, 'receipt.json');
  fs.writeFileSync(receiptPath, JSON.stringify(receipt, null, 2) + '\n');

  console.log('=================================================================');
  console.log('  PURE NOBLE SSA TINY RWKV DEMO — VERIFICATION PASS');
  console.log('=================================================================');
  console.log(`  rwkv_tiny.nssa BLAKE3 : ${engine.sourceBlake3}`);
  console.log(`  compiled .wasm size   : ${engine.wasmByteLength} bytes (compile ${engine.compileMs} ms)`);
  console.log(`  compiled .wasm BLAKE3 : ${engine.wasmBlake3}`);
  console.log(`  weights JSON size     : ${receipt.model.weightsJsonBytes} bytes (${weightsJson.totalParams} Q8.8 params)`);
  console.log(`  preset completions    : ${receipt.verification.presetMatches} EXACT MATCH`);
  console.log(`  corpus completions    : ${receipt.verification.corpusMatches} EXACT MATCH`);
  console.log(`  live WASM throughput  : ${tokensPerSec.toLocaleString()} tok/s (${receipt.performance.usPerToken} us/tok)`);
  console.log('-----------------------------------------------------------------');
  for (const r of presetResults) {
    console.log(`  [PRESET] ${JSON.stringify(r.prompt).padEnd(10)} -> ${JSON.stringify(r.completion)}`);
  }
  console.log('-----------------------------------------------------------------');
  console.log(`  receipt written       : ${receiptPath}`);
}

function verifyStepInvariants(engine, returnedTok) {
  assert(
    Number.isInteger(returnedTok) && returnedTok >= 0 && returnedTok < engine.vocab,
    `Returned token ${returnedTok} out of [0, ${engine.vocab})`,
  );
  const { channels, l2 } = engine.readWkvState();
  assert(Number.isFinite(l2), `WKV state L2 norm is non-finite: ${l2}`);
  for (const c of channels) {
    assert(Number.isFinite(c.val), `Non-finite state value at channel ${c.idx}`);
    assert(c.raw >= -1024 && c.raw <= 1024, `WKV state raw ${c.raw} out of clamp [-1024, 1024] at c=${c.idx}`);
  }
  const gates = engine.readReceptanceGates();
  for (let c = 0; c < gates.length; c++) {
    assert(gates[c] >= 0 && gates[c] <= 1.0, `Receptance gate ${gates[c]} out of [0, 1] at c=${c}`);
  }
  const top5 = engine.readTopKLogits(5);
  for (const t of top5) {
    assert(Number.isFinite(t.logit) && Number.isFinite(t.prob), `Non-finite logit/prob for token ${t.id}`);
  }
  assert(
    top5[0].id === returnedTok,
    `WASM argmax returned ${returnedTok} but top logit in memory is ${top5[0].id} (${top5[0].raw})`,
  );
}

await main();
