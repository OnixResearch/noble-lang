/**
 * Pure Noble SSA Tiny RWKV Browser & Bun Runtime Controller
 *
 * ZERO model math in JavaScript:
 *   - Compiles `rwkv_tiny.nssa` directly to WebAssembly 1.0 via `../../nssa-to-wasm.mjs`
 *   - Loads Q8.8 integer weights from `rwkv-weights.json` into WASM linear memory
 *   - Runs every token forward pass exclusively inside `wasm.rwkv_step(...)`
 *   - Reads `wkv_state[0..dim]` and `logits[0..vocab]` directly from WASM memory for visualization
 */

import { blake3Bytes, bytesToHex } from '../../blake3.mjs';
import { loadPrecompiledWasm } from '../../studio.mjs';

export const STATE_BYTE_OFF = 0;
export const WEIGHTS_BYTE_OFF = 4096;
const textEncoder = new TextEncoder();

export function formatCharLabel(ch) {
  if (ch === '\n') return '↵ EOS';
  if (ch === ' ') return '␠ SPC';
  return `'${ch}'`;
}

export class NobleRwkvEngine {
  constructor({ nssaSrc, weightsJson, compiled, memory, instance, sourceBlake3, benchTokPerSec }) {
    this.nssaSrc = nssaSrc;
    this.weightsJson = weightsJson;
    this.dim = weightsJson.dim;
    this.vocab = weightsJson.vocab;
    this.scale = weightsJson.scale || 256;
    this.vocabChars = weightsJson.vocabChars;
    this.charToId = new Map(this.vocabChars.map((c, idx) => [c, idx]));

    this.compiled = compiled;
    this.sourceBlake3 = sourceBlake3;
    this.wasmBlake3 = compiled.blake3;
    this.wasmByteLength = compiled.wasmBytes.byteLength;
    this.compileMs = compiled.compileMs;
    this.wat = compiled.wat;
    this.memory = memory;
    this.instance = instance;
    this.rwkvReset = instance.exports.rwkv_reset;
    this.rwkvStep = instance.exports.rwkv_step;
    this.benchTokPerSec = benchTokPerSec;

    this.stepCount = 0;
    this.lastTokenId = null;
    this.lastPredId = null;
    this.totalWasmMs = 0;
  }

  static async boot({ nssaSrc, weightsJson, memoryPages = 4 }) {
    const sourceBlake3 = bytesToHex(blake3Bytes(textEncoder.encode(nssaSrc)));
    const compiled = await loadPrecompiledWasm('demos/rwkv/rwkv_tiny.wasm');
    const memory = new WebAssembly.Memory({ initial: memoryPages });
    const { instance } = await WebAssembly.instantiate(compiled.wasmBytes, {
      env: { memory },
    });

    const wArr = weightsJson.weights;
    const weightView = new BigInt64Array(memory.buffer, WEIGHTS_BYTE_OFF, wArr.length);
    for (let i = 0; i < wArr.length; i++) {
      weightView[i] = BigInt(wArr[i]);
    }

    const dimBig = BigInt(weightsJson.dim);
    const vocabBig = BigInt(weightsJson.vocab);
    const { rwkv_reset, rwkv_step } = instance.exports;

    // Warm-up + live tokens/sec measurement strictly inside compiled WASM
    rwkv_reset(STATE_BYTE_OFF, dimBig, vocabBig);
    let warmTok = 2n;
    for (let i = 0; i < 40; i++) {
      warmTok = rwkv_step(WEIGHTS_BYTE_OFF, STATE_BYTE_OFF, warmTok, dimBig, vocabBig);
    }
    rwkv_reset(STATE_BYTE_OFF, dimBig, vocabBig);
    const BENCH_STEPS = 400;
    const t0 = performance.now();
    let benchTok = 2n;
    for (let i = 0; i < BENCH_STEPS; i++) {
      benchTok = rwkv_step(WEIGHTS_BYTE_OFF, STATE_BYTE_OFF, benchTok, dimBig, vocabBig);
    }
    const benchMs = Math.max(0.01, performance.now() - t0);
    const benchTokPerSec = Math.round((BENCH_STEPS / benchMs) * 1000);

    // Leave state cleanly zeroed
    rwkv_reset(STATE_BYTE_OFF, dimBig, vocabBig);

    return new NobleRwkvEngine({
      nssaSrc,
      weightsJson,
      compiled,
      memory,
      instance,
      sourceBlake3,
      benchTokPerSec,
    });
  }

  encodeText(text) {
    const lower = String(text).toLowerCase();
    const ids = [];
    for (let i = 0; i < lower.length; i++) {
      const id = this.charToId.get(lower[i]);
      ids.push(id !== undefined ? id : 1);
    }
    return ids;
  }

  decodeToken(id) {
    return this.vocabChars[id] ?? '?';
  }

  reset() {
    this.rwkvReset(STATE_BYTE_OFF, BigInt(this.dim), BigInt(this.vocab));
    this.stepCount = 0;
    this.lastTokenId = null;
    this.lastPredId = null;
    this.totalWasmMs = 0;
  }

  stepToken(tokenId) {
    const t0 = performance.now();
    const predBig = this.rwkvStep(
      WEIGHTS_BYTE_OFF,
      STATE_BYTE_OFF,
      BigInt(tokenId),
      BigInt(this.dim),
      BigInt(this.vocab),
    );
    const elapsedMs = performance.now() - t0;
    const nextToken = Number(predBig);
    this.stepCount += 1;
    this.lastTokenId = tokenId;
    this.lastPredId = nextToken;
    this.totalWasmMs += elapsedMs;
    return { nextToken, elapsedMs };
  }

  feedPrompt(promptText) {
    this.reset();
    const ids = this.encodeText(promptText);
    let nextToken = 0;
    let totalMs = 0;
    for (let i = 0; i < ids.length; i++) {
      const res = this.stepToken(ids[i]);
      nextToken = res.nextToken;
      totalMs += res.elapsedMs;
    }
    return { ids, nextToken, totalMs };
  }

  generateSync(promptText, maxNewTokens = 64) {
    const { ids, nextToken: firstPred } = this.feedPrompt(promptText);
    let tok = firstPred;
    let generated = '';
    const genIds = [];
    for (let i = 0; i < maxNewTokens; i++) {
      if (ids.length === 0) break;
      if (tok === 0) break; // EOS '\n'
      generated += this.decodeToken(tok);
      genIds.push(tok);
      const res = this.stepToken(tok);
      tok = res.nextToken;
    }
    return {
      prompt: promptText,
      generated,
      fullText: promptText + generated,
      genIds,
      stoppedByEos: tok === 0,
      steps: this.stepCount,
      wasmMs: this.totalWasmMs,
    };
  }

  readWkvState() {
    const view = new BigInt64Array(this.memory.buffer, STATE_BYTE_OFF + this.dim * 8, this.dim);
    const out = new Array(this.dim);
    let sumSq = 0;
    let maxAbs = 0;
    for (let c = 0; c < this.dim; c++) {
      const raw = Number(view[c]);
      const val = raw / this.scale;
      sumSq += val * val;
      const a = Math.abs(val);
      if (a > maxAbs) maxAbs = a;
      out[c] = { idx: c, raw, val };
    }
    return { channels: out, l2: Math.sqrt(sumSq), maxAbs };
  }

  readReceptanceGates() {
    const view = new BigInt64Array(this.memory.buffer, STATE_BYTE_OFF + 3 * this.dim * 8, this.dim);
    const out = new Array(this.dim);
    for (let c = 0; c < this.dim; c++) {
      const raw = Number(view[c]);
      out[c] = raw / this.scale;
    }
    return out;
  }

  readTopKLogits(k = 5) {
    const view = new BigInt64Array(this.memory.buffer, STATE_BYTE_OFF + 8 * this.dim * 8, this.vocab);
    const entries = new Array(this.vocab);
    let maxLogit = -Infinity;
    for (let v = 0; v < this.vocab; v++) {
      const raw = Number(view[v]);
      const logit = raw / this.scale;
      if (logit > maxLogit) maxLogit = logit;
      entries[v] = { id: v, raw, logit };
    }
    let sumExp = 0;
    for (let v = 0; v < this.vocab; v++) {
      const e = Math.exp(entries[v].logit - maxLogit);
      entries[v].exp = e;
      sumExp += e;
    }
    // Exact same deterministic ordering as WASM argmax: higher raw Q8.8 first, then lower id
    entries.sort((a, b) => (b.raw !== a.raw ? b.raw - a.raw : a.id - b.id));
    return entries.slice(0, k).map((e, rank) => {
      const ch = this.decodeToken(e.id);
      return {
        rank: rank + 1,
        id: e.id,
        char: ch,
        label: formatCharLabel(ch),
        raw: e.raw,
        logit: e.logit,
        prob: sumExp > 0 ? e.exp / sumExp : 0,
      };
    });
  }
}

/* =========================================================================
 * Browser Console UI Controller (auto-boots when loaded in a DOM document)
 * ========================================================================= */

function stateColor(val) {
  // Diverging dark-precision palette for Q8.8 WKV state in [-4.0, +4.0]
  const norm = Math.max(-1, Math.min(1, val / 2.2));
  const mag = Math.abs(norm);
  if (mag < 0.03) {
    return { bg: 'rgba(30, 41, 59, 0.55)', border: '#1e293b', text: '#64748b' };
  }
  if (norm > 0) {
    const alpha = (0.14 + 0.72 * mag).toFixed(3);
    const glow = mag > 0.65 ? `0 0 10px rgba(52, 211, 153, ${(0.35 * mag).toFixed(2)})` : 'none';
    return {
      bg: `rgba(16, 185, 129, ${alpha})`,
      border: `rgba(52, 211, 153, ${(0.35 + 0.6 * mag).toFixed(2)})`,
      text: mag > 0.45 ? '#ecfdf5' : '#a7f3d0',
      glow,
    };
  }
  const alpha = (0.14 + 0.72 * mag).toFixed(3);
  const glow = mag > 0.65 ? `0 0 10px rgba(56, 189, 248, ${(0.35 * mag).toFixed(2)})` : 'none';
  return {
    bg: `rgba(14, 165, 233, ${alpha})`,
    border: `rgba(56, 189, 248, ${(0.35 + 0.6 * mag).toFixed(2)})`,
    text: mag > 0.45 ? '#f0f9ff' : '#bae6fd',
    glow,
  };
}

function escapeHtml(s) {
  return String(s)
    .replace(/&/g, '&amp;')
    .replace(/</g, '&lt;')
    .replace(/>/g, '&gt;');
}

function formatWithLineNumbers(text) {
  const lines = text.split('\n');
  const pad = String(lines.length).length;
  return lines
    .map((line, i) => `<span class="ln">${String(i + 1).padStart(pad, ' ')}</span> ${escapeHtml(line)}`)
    .join('\n');
}

async function mountBrowserConsole() {
  const $ = (id) => document.getElementById(id);

  const statusPill = $('status-pill');
  const wasmSizeEl = $('metric-wasm-size');
  const nssaHashEl = $('metric-nssa-hash');
  const speedEl = $('metric-speed');
  const compileEl = $('metric-compile');

  const promptInput = $('prompt-input');
  const presetRow = $('preset-row');
  const btnGenerate = $('btn-generate');
  const btnStep = $('btn-step');
  const btnReset = $('btn-reset');
  const btnInspect = $('btn-inspect');
  const speedSelect = $('stream-delay');

  const outPromptSpan = $('out-prompt');
  const outGenSpan = $('out-gen');
  const outCursor = $('out-cursor');
  const outMeta = $('out-meta');

  const stateGrid = $('state-grid');
  const stateL2El = $('state-l2');
  const stateStepsEl = $('state-steps');
  const logitsList = $('logits-list');
  const pipelineHashes = $('pipeline-hashes');

  const inspectorModal = $('inspector-modal');
  const inspectorClose = $('inspector-close');
  const inspectorTabs = document.querySelectorAll('[data-tab]');
  const inspectorCode = $('inspector-code');
  const btnCopyCode = $('btn-copy-code');

  let engine = null;
  let streamTimer = null;
  let activePrompt = '';
  let generatedText = '';
  let isPrimed = false;
  let reachedEos = false;
  let currentTab = 'nssa';

  const stopStream = () => {
    if (streamTimer !== null) {
      clearTimeout(streamTimer);
      streamTimer = null;
    }
    outCursor.classList.remove('active');
  };

  const renderStateAndLogits = () => {
    if (!engine) return;
    const { channels, l2 } = engine.readWkvState();
    const gates = engine.readReceptanceGates();
    stateL2El.textContent = `‖s‖₂ = ${l2.toFixed(2)}`;
    stateStepsEl.textContent = `${engine.stepCount} step${engine.stepCount === 1 ? '' : 's'}`;

    for (let c = 0; c < channels.length; c++) {
      const cell = stateGrid.children[c];
      if (!cell) continue;
      const ch = channels[c];
      const col = stateColor(ch.val);
      cell.style.background = col.bg;
      cell.style.borderColor = col.border;
      cell.style.boxShadow = col.glow || 'none';
      const valEl = cell.querySelector('.cell-val');
      const gateBar = cell.querySelector('.cell-gate-fill');
      valEl.style.color = col.text;
      valEl.textContent = (ch.val >= 0 ? '+' : '') + ch.val.toFixed(2);
      gateBar.style.width = `${Math.round(gates[c] * 100)}%`;
      cell.title = `wkv_state[${c}] = ${ch.val.toFixed(3)} (Q8.8: ${ch.raw}) | r_gate[${c}] = ${(gates[c] * 100).toFixed(0)}%`;
    }

    if (engine.stepCount === 0) {
      logitsList.innerHTML = `<div class="empty-note">State zeroed. Click a preset chip, Generate, or Step 1 Token to run <code>rwkv_step</code> in WASM.</div>`;
      return;
    }

    const top5 = engine.readTopKLogits(5);
    logitsList.innerHTML = top5
      .map((item) => {
        const pct = (item.prob * 100).toFixed(1);
        const isBest = item.rank === 1;
        return `
          <div class="logit-row ${isBest ? 'is-best' : ''}">
            <div class="logit-tok">
              <span class="logit-rank">#${item.rank}</span>
              <span class="logit-glyph">${escapeHtml(item.label)}</span>
              ${isBest ? '<span class="argmax-tag">ARGMAX</span>' : ''}
            </div>
            <div class="logit-bar-track">
              <div class="logit-bar-fill" style="width:${Math.max(2, item.prob * 100).toFixed(1)}%"></div>
            </div>
            <div class="logit-nums">
              <span class="logit-pct">${pct}%</span>
              <span class="logit-q8" title="Raw Q8.8 i64 logit in WASM memory">${item.logit.toFixed(2)} (${item.raw})</span>
            </div>
          </div>
        `;
      })
      .join('');
  };

  const renderOutput = (statusNote = '') => {
    outPromptSpan.textContent = activePrompt;
    outGenSpan.textContent = generatedText;
    const avgTokPerSec =
      engine && engine.totalWasmMs > 0
        ? Math.round((engine.stepCount / engine.totalWasmMs) * 1000)
        : engine?.benchTokPerSec || 0;
    const parts = [
      `steps: ${engine ? engine.stepCount : 0}`,
      `generated: ${generatedText.length} chars`,
      `wasm compute: ${engine ? engine.totalWasmMs.toFixed(3) : '0.000'} ms`,
      `rate: ${avgTokPerSec.toLocaleString()} tok/s`,
    ];
    if (statusNote) parts.push(statusNote);
    outMeta.textContent = parts.join('  ·  ');
  };

  const renderInspectorTab = (tab) => {
    currentTab = tab;
    inspectorTabs.forEach((btn) => {
      btn.classList.toggle('active', btn.dataset.tab === tab);
    });
    if (!engine) return;
    if (tab === 'nssa') {
      inspectorCode.innerHTML = formatWithLineNumbers(engine.nssaSrc);
    } else if (tab === 'wat') {
      inspectorCode.innerHTML = formatWithLineNumbers(engine.wat);
    } else {
      const memInfo = [
        `// Pure Noble SSA RWKV-Tiny Memory & Verification Map`,
        `// Zero C, Zero Clang/LLVM, Zero JS model math`,
        ``,
        `Architecture:      1-Layer Q8.8 Fixed-Point RWKV (Time-Mix WKV + Channel-Mix Squared-ReLU FFN)`,
        `Dimensions:        dim=${engine.dim}, vocab=${engine.vocab}, scale=256 (Q8.8 signed i64)`,
        `Parameters:        ${engine.weightsJson.totalParams.toLocaleString()} Q8.8 weights (${(engine.weightsJson.totalParams * 8).toLocaleString()} bytes in WASM linear memory)`,
        `WASM Binary Size:  ${engine.wasmByteLength.toLocaleString()} bytes (compiled live in ${engine.compileMs} ms)`,
        `WASM Exports:      ${engine.compiled.exports.join(', ')}`,
        ``,
        `BLAKE3 Hashes:`,
        `  rwkv_tiny.nssa:     ${engine.sourceBlake3}`,
        `  compiled .wasm:     ${engine.wasmBlake3}`,
        `  rwkv-weights.json:  ${engine.weightsJson.hashes?.weightsBlake3 || 'n/a'}`,
        ``,
        `WASM Linear Memory Layout (${engine.memory.buffer.byteLength.toLocaleString()} bytes / ${engine.memory.buffer.byteLength / 65536} pages):`,
        `  0x0000 .. 0x097F  buf %state   (${engine.weightsJson.stateSlots} x i64 = ${engine.weightsJson.stateSlots * 8} bytes)`,
        `    [0..32)    prev_x     (token-shift previous embedding)`,
        `    [32..64)   wkv_state  (persistent recurrent WKV state — live heatmap)`,
        `    [64..96)   mix_x      (token-shifted Time-Mix input)`,
        `    [96..128)  r_gate     (hard-sigmoid receptance gate in [0, 256])`,
        `    [128..160) gated_wkv  (r_gate * wkv_state)`,
        `    [160..192) tm_out     (post-Time-Mix residual hidden vector)`,
        `    [192..224) ffn_sq     (Squared-ReLU FFN hidden activations)`,
        `    [224..256) out        (post-Channel-Mix residual hidden vector)`,
        `    [256..304) logits     (vocab=48 Q8.8 output logits — live Top-5 bars)`,
        `  0x1000 .. 0x1387F buf %weights (${engine.weightsJson.totalParams} x i64 = ${engine.weightsJson.totalParams * 8} bytes)`,
      ].join('\n');
      inspectorCode.innerHTML = formatWithLineNumbers(memInfo);
    }
  };

  const resetAll = () => {
    stopStream();
    if (!engine) return;
    engine.reset();
    activePrompt = '';
    generatedText = '';
    isPrimed = false;
    reachedEos = false;
    renderOutput('state reset');
    renderStateAndLogits();
  };

  const primePrompt = (promptText) => {
    const clean = promptText.length > 0 ? promptText : 'noble ';
    activePrompt = clean;
    generatedText = '';
    reachedEos = false;
    engine.feedPrompt(clean);
    isPrimed = true;
    renderOutput('prompt encoded');
    renderStateAndLogits();
  };

  const stepOne = () => {
    stopStream();
    if (!engine) return;
    const rawPrompt = promptInput.value || 'noble ';
    if (!isPrimed || activePrompt !== rawPrompt) {
      primePrompt(rawPrompt);
      return;
    }
    if (reachedEos) {
      renderOutput('EOS reached (reset or edit prompt)');
      return;
    }
    const nextTok = engine.lastPredId;
    if (nextTok === 0) {
      reachedEos = true;
      renderOutput('EOS ↵');
      renderStateAndLogits();
      return;
    }
    generatedText += engine.decodeToken(nextTok);
    engine.stepToken(nextTok);
    if (engine.lastPredId === 0) {
      reachedEos = true;
    }
    renderOutput(reachedEos ? 'EOS ↵ next' : `stepped ${formatCharLabel(engine.decodeToken(nextTok))}`);
    renderStateAndLogits();
  };

  const runGenerate = (overridePrompt = null) => {
    stopStream();
    if (!engine) return;
    const promptText = overridePrompt !== null ? overridePrompt : (promptInput.value || 'noble ');
    promptInput.value = promptText;

    // Highlight active chip if matching
    presetRow.querySelectorAll('.chip').forEach((c) => {
      c.classList.toggle('active', c.dataset.prompt === promptText);
    });

    const delayMs = Number(speedSelect.value);
    const maxNew = 72;

    if (delayMs === 0) {
      // Instant full generation inside WASM
      const res = engine.generateSync(promptText, maxNew);
      activePrompt = promptText;
      generatedText = res.generated;
      isPrimed = true;
      reachedEos = res.stoppedByEos;
      renderOutput(res.stoppedByEos ? 'complete (EOS ↵)' : 'complete (max len)');
      renderStateAndLogits();
      return;
    }

    // Stream prompt encoding + autoregressive decoding token-by-token so WKV state evolves live!
    engine.reset();
    activePrompt = '';
    generatedText = '';
    isPrimed = false;
    reachedEos = false;
    outCursor.classList.add('active');

    const promptIds = engine.encodeText(promptText);
    let pIdx = 0;
    let genCount = 0;

    const tick = () => {
      if (pIdx < promptIds.length) {
        engine.stepToken(promptIds[pIdx]);
        activePrompt += promptText[pIdx];
        pIdx++;
        if (pIdx === promptIds.length) isPrimed = true;
        renderOutput('encoding prompt…');
        renderStateAndLogits();
        streamTimer = setTimeout(tick, Math.max(12, Math.floor(delayMs * 0.6)));
        return;
      }

      const nextTok = engine.lastPredId;
      if (nextTok === 0 || genCount >= maxNew) {
        reachedEos = nextTok === 0;
        stopStream();
        renderOutput(reachedEos ? 'complete (EOS ↵)' : 'complete (max len)');
        renderStateAndLogits();
        return;
      }

      generatedText += engine.decodeToken(nextTok);
      engine.stepToken(nextTok);
      genCount++;
      renderOutput('streaming pure WASM…');
      renderStateAndLogits();
      streamTimer = setTimeout(tick, delayMs);
    };

    tick();
  };

  // Wire UI event listeners
  btnGenerate.addEventListener('click', () => runGenerate());
  btnStep.addEventListener('click', () => stepOne());
  btnReset.addEventListener('click', () => resetAll());
  promptInput.addEventListener('keydown', (ev) => {
    if (ev.key === 'Enter') {
      ev.preventDefault();
      runGenerate();
    }
  });
  btnInspect.addEventListener('click', () => {
    renderInspectorTab(currentTab);
    inspectorModal.classList.add('open');
  });
  inspectorClose.addEventListener('click', () => inspectorModal.classList.remove('open'));
  inspectorModal.addEventListener('click', (ev) => {
    if (ev.target === inspectorModal) inspectorModal.classList.remove('open');
  });
  inspectorTabs.forEach((btn) => {
    btn.addEventListener('click', () => renderInspectorTab(btn.dataset.tab));
  });
  btnCopyCode.addEventListener('click', async () => {
    if (!engine) return;
    const raw = currentTab === 'nssa' ? engine.nssaSrc : currentTab === 'wat' ? engine.wat : inspectorCode.textContent;
    try {
      await navigator.clipboard.writeText(raw);
      btnCopyCode.textContent = 'Copied!';
      setTimeout(() => (btnCopyCode.textContent = 'Copy'), 1200);
    } catch {
      btnCopyCode.textContent = 'Copy failed';
      setTimeout(() => (btnCopyCode.textContent = 'Copy'), 1200);
    }
  });

  // Auto-boot pipeline: fetch .nssa + weights -> compile live -> instantiate -> ready!
  try {
    statusPill.textContent = 'COMPILING .NSSA…';
    const [nssaRes, weightsRes] = await Promise.all([
      fetch('./rwkv_tiny.nssa', { cache: 'no-store' }),
      fetch('./rwkv-weights.json', { cache: 'no-store' }),
    ]);
    if (!nssaRes.ok) throw new Error(`Failed to fetch rwkv_tiny.nssa (${nssaRes.status})`);
    if (!weightsRes.ok) throw new Error(`Failed to fetch rwkv-weights.json (${weightsRes.status})`);

    const [nssaSrc, weightsJson] = await Promise.all([nssaRes.text(), weightsRes.json()]);
    engine = await NobleRwkvEngine.boot({ nssaSrc, weightsJson, memoryPages: 4 });

    // Populate 32 state heatmap cells
    stateGrid.innerHTML = '';
    for (let c = 0; c < engine.dim; c++) {
      const cell = document.createElement('div');
      cell.className = 'state-cell';
      cell.innerHTML = `
        <div class="cell-head">c${String(c).padStart(2, '0')}</div>
        <div class="cell-val">+0.00</div>
        <div class="cell-gate-track"><div class="cell-gate-fill"></div></div>
      `;
      stateGrid.appendChild(cell);
    }

    // Populate preset chips
    const presets = weightsJson.presets || [
      { prompt: 'noble ' },
      { prompt: 'hello ' },
      { prompt: 'rwkv ' },
      { prompt: 'ping ' },
      { prompt: 'wasm ' },
    ];
    presetRow.innerHTML = '';
    for (const p of presets) {
      const btn = document.createElement('button');
      btn.type = 'button';
      btn.className = 'chip';
      btn.dataset.prompt = p.prompt;
      btn.textContent = p.prompt.trim();
      btn.title = `Run prompt "${p.prompt}"`;
      btn.addEventListener('click', () => runGenerate(p.prompt));
      presetRow.appendChild(btn);
    }

    // Update Pure Noble header metrics
    statusPill.textContent = 'PURE NOBLE WASM · LIVE';
    statusPill.className = 'pill state-booted';
    wasmSizeEl.textContent = `${engine.wasmByteLength.toLocaleString()} B`;
    nssaHashEl.textContent = engine.sourceBlake3.slice(0, 12);
    nssaHashEl.parentElement.title = `Canonical BLAKE3(rwkv_tiny.nssa):\n${engine.sourceBlake3}`;
    speedEl.textContent = `${(engine.benchTokPerSec / 1000).toFixed(1)}k tok/s`;
    compileEl.textContent = `${engine.compileMs.toFixed(2)} ms`;

    pipelineHashes.innerHTML = `
      <div><span>NSSA SRC BLAKE3</span><code>${engine.sourceBlake3}</code></div>
      <div><span>WASM BIN BLAKE3</span><code>${engine.wasmBlake3}</code></div>
      <div><span>WEIGHTS  BLAKE3</span><code>${engine.weightsJson.hashes?.weightsBlake3 || 'n/a'}</code></div>
    `;

    btnGenerate.disabled = false;
    btnStep.disabled = false;
    btnReset.disabled = false;
    btnInspect.disabled = false;

    // Auto-run hero prompt on boot so users immediately see live streaming & state evolution
    runGenerate('noble ');
  } catch (err) {
    statusPill.textContent = 'BOOT ERROR';
    statusPill.className = 'pill state-error';
    outMeta.textContent = String(err?.message || err);
    console.error('[noble-rwkv] boot failed:', err);
  }
}

if (typeof document !== 'undefined') {
  if (document.readyState === 'loading') {
    document.addEventListener('DOMContentLoaded', () => mountBrowserConsole());
  } else {
    mountBrowserConsole();
  }
}
