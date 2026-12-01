#!/usr/bin/env bun
/**
 * Deterministic Fixed-Point (Q8.8) RWKV Trainer for Pure Noble SSA (`rwkv_tiny.nssa`)
 *
 * Trains a tiny character-level RWKV model (D=32, V=48, 9,488 parameters) using
 * exact BPTT + Adam + Quantization-Aware Straight-Through Estimation (QAT-STE),
 * then verifies the quantized Q8.8 weights directly inside the compiled
 * `rwkv_tiny.nssa` -> WebAssembly 1.0 module before emitting `rwkv-weights.json`.
 *
 * Zero external dependencies. Runs in < 5 seconds under Bun.
 */

import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { compileNssaToWasm, blake3Bytes, bytesToHex } from '../../nssa-to-wasm.mjs';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);

export const DIM = 32;
export const SCALE = 256;
export const VOCAB_CHARS = [
  '\n', ' ',
  'a', 'b', 'c', 'd', 'e', 'f', 'g', 'h', 'i', 'j', 'k', 'l', 'm',
  'n', 'o', 'p', 'q', 'r', 's', 't', 'u', 'v', 'w', 'x', 'y', 'z',
  '0', '1', '2', '3', '4', '5', '6', '7', '8', '9',
  '.', ',', '!', '?', '-', '_', ':', '/', '(', ')',
];
export const VOCAB = VOCAB_CHARS.length; // 48

export const CORPUS = [
  'noble ssa compiles to verified bare metal.\n',
  'hello from pure noble wasm in your browser!\n',
  'ping pong verified by nanoda.\n',
  'rwkv runs in pure noble ssa with zero c.\n',
  'wasm executes noble directly in the tab.\n',
  'lean 4 checks every proof with zero sorry.\n',
  'blake3 hashes every function by content.\n',
  'zero clang, zero llvm, zero js math.\n',
  'verified kernels run at native speed.\n',
  'kernel memory stays safe and bounded.\n',
  'pure ssa lowers straight to wasm bytes.\n',
  'state decays across tokens in fixed point.\n',
];

export const PRESET_PROMPTS = [
  { prompt: 'noble ', expected: 'noble ssa compiles to verified bare metal.' },
  { prompt: 'hello ', expected: 'hello from pure noble wasm in your browser!' },
  { prompt: 'ping ', expected: 'ping pong verified by nanoda.' },
  { prompt: 'rwkv ', expected: 'rwkv runs in pure noble ssa with zero c.' },
  { prompt: 'wasm ', expected: 'wasm executes noble directly in the tab.' },
  { prompt: 'lean ', expected: 'lean 4 checks every proof with zero sorry.' },
  { prompt: 'blake3 ', expected: 'blake3 hashes every function by content.' },
  { prompt: 'zero ', expected: 'zero clang, zero llvm, zero js math.' },
];

const CHAR_TO_ID = new Map(VOCAB_CHARS.map((ch, idx) => [ch, idx]));

export function encodeText(text) {
  const lower = String(text).toLowerCase();
  const ids = [];
  for (let i = 0; i < lower.length; i++) {
    const id = CHAR_TO_ID.get(lower[i]);
    ids.push(id !== undefined ? id : 1); // fallback unknown char -> space
  }
  return ids;
}

export function decodeToken(id) {
  return VOCAB_CHARS[id] ?? '?';
}

export function computeLayout(dim = DIM, vocab = VOCAB) {
  const d2 = dim * dim;
  const vd = vocab * dim;
  let off = 0;
  const alloc = (len) => {
    const start = off;
    off += len;
    return start;
  };
  const layout = {
    dim,
    vocab,
    emb: alloc(vd),
    mu: alloc(dim),
    wdec: alloc(dim),
    wr: alloc(d2),
    br: alloc(dim),
    wk: alloc(d2),
    bk: alloc(dim),
    wv: alloc(d2),
    bv: alloc(dim),
    wo: alloc(d2),
    wffk: alloc(d2),
    bffk: alloc(dim),
    wffv: alloc(d2),
    bffv: alloc(dim),
    whead: alloc(vd),
    bhead: alloc(vocab),
    totalParams: off,
    stateSlots: 8 * dim + vocab,
  };
  return layout;
}

// Deterministic mulberry32 PRNG + Box-Muller Gaussian
function makeRng(seed) {
  let a = seed >>> 0;
  const nextU32 = () => {
    a = (a + 0x6d2b79f5) >>> 0;
    let t = Math.imul(a ^ (a >>> 15), 1 | a);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0);
  };
  const next = () => nextU32() / 4294967296;
  const normal = (std = 1) => {
    const u1 = Math.max(1e-12, next());
    const u2 = next();
    return std * Math.sqrt(-2 * Math.log(u1)) * Math.cos(2 * Math.PI * u2);
  };
  return { next, normal };
}

function quantizeWeights(params, layout) {
  const q = new Int32Array(layout.totalParams);
  for (let i = 0; i < layout.totalParams; i++) {
    let v = Math.round(params[i] * SCALE);
    if (v < -1024) v = -1024;
    if (v > 1024) v = 1024;
    q[i] = v;
  }
  // Constrain mu in [16, 240] and w_dec in [32, 248]
  for (let c = 0; c < layout.dim; c++) {
    let m = Math.round(params[layout.mu + c] * SCALE);
    if (m < 16) m = 16;
    if (m > 240) m = 240;
    q[layout.mu + c] = m;

    let d = Math.round(params[layout.wdec + c] * SCALE);
    if (d < 32) d = 32;
    if (d > 248) d = 248;
    q[layout.wdec + c] = d;
  }
  return q;
}

function clamp(x, lo, hi) {
  return x < lo ? lo : x > hi ? hi : x;
}

function train() {
  const t0 = performance.now();
  const layout = computeLayout(DIM, VOCAB);
  const D = layout.dim;
  const V = layout.vocab;
  const N = layout.totalParams;

  const rng = makeRng(0x4e4f424c); // "NOBL"
  const params = new Float64Array(N);

  const initBlock = (off, len, std) => {
    for (let i = 0; i < len; i++) params[off + i] = rng.normal(std);
  };

  initBlock(layout.emb, V * D, 0.45);
  for (let c = 0; c < D; c++) {
    params[layout.mu + c] = 0.55 + 0.25 * (c / D);
    // Multi-timescale recurrent decays from fast (0.35) to slow memory (0.94)
    params[layout.wdec + c] = 0.35 + 0.59 * (c / (D - 1));
  }
  const matStd = 0.22;
  initBlock(layout.wr, D * D, matStd);
  initBlock(layout.br, D, 0.05);
  initBlock(layout.wk, D * D, matStd);
  initBlock(layout.bk, D, 0.05);
  initBlock(layout.wv, D * D, matStd);
  initBlock(layout.bv, D, 0.05);
  initBlock(layout.wo, D * D, matStd);
  initBlock(layout.wffk, D * D, matStd);
  initBlock(layout.bffk, D, 0.05);
  initBlock(layout.wffv, D * D, matStd);
  initBlock(layout.bffv, D, 0.05);
  initBlock(layout.whead, V * D, 0.25);
  initBlock(layout.bhead, V, 0.0);

  const grad = new Float64Array(N);
  const adamM = new Float64Array(N);
  const adamV = new Float64Array(N);
  const wFwd = new Float64Array(N);

  const sequences = CORPUS.map((line) => encodeText(line));
  const totalTokens = sequences.reduce((acc, s) => acc + (s.length - 1), 0);

  const EPOCHS = 320;
  const QAT_START = 210;
  const BASE_LR = 0.022;
  const BETA1 = 0.9;
  const BETA2 = 0.999;
  const EPS = 1e-8;
  const WD = 1e-4;

  // Reusable per-step backward scratch
  const d_out = new Float64Array(D);
  const d_out_pre = new Float64Array(D);
  const d_tm_out = new Float64Array(D);
  const d_ffn_sq = new Float64Array(D);
  const d_ffk_pre = new Float64Array(D);
  const d_tm_pre = new Float64Array(D);
  const d_gated = new Float64Array(D);
  const d_r_gate = new Float64Array(D);
  const d_r_pre = new Float64Array(D);
  const d_wkv_cur = new Float64Array(D);
  const d_wkv_raw = new Float64Array(D);
  const d_k_pre = new Float64Array(D);
  const d_v_pre = new Float64Array(D);
  const d_mix = new Float64Array(D);
  const d_x_cur = new Float64Array(D);
  const d_prev_x_next = new Float64Array(D);
  const d_wkv_next = new Float64Array(D);
  const probs = new Float64Array(V);

  let finalLoss = 0;
  let finalAcc = 0;

  for (let epoch = 1; epoch <= EPOCHS; epoch++) {
    grad.fill(0);
    const useQat = epoch >= QAT_START;

    if (useQat) {
      const q = quantizeWeights(params, layout);
      for (let i = 0; i < N; i++) wFwd[i] = q[i] / SCALE;
    } else {
      for (let i = 0; i < N; i++) wFwd[i] = clamp(params[i], -4.0, 4.0);
      for (let c = 0; c < D; c++) {
        wFwd[layout.mu + c] = clamp(params[layout.mu + c], 16 / SCALE, 240 / SCALE);
        wFwd[layout.wdec + c] = clamp(params[layout.wdec + c], 32 / SCALE, 248 / SCALE);
      }
    }

    let epochLoss = 0;
    let correct = 0;

    for (let sIdx = 0; sIdx < sequences.length; sIdx++) {
      const seq = sequences[sIdx];
      const T = seq.length - 1;

      // Allocate step cache for BPTT
      const prevXCache = [];
      const xCache = [];
      const mixCache = [];
      const rPreCache = [];
      const rGateCache = [];
      const kPreCache = [];
      const kCache = [];
      const vPreCache = [];
      const vCache = [];
      const wkvOldCache = [];
      const wkvRawCache = [];
      const wkvNewCache = [];
      const gatedCache = [];
      const tmPreCache = [];
      const tmOutCache = [];
      const ffkPreCache = [];
      const ffkHCache = [];
      const ffnSqCache = [];
      const outPreCache = [];
      const outCache = [];
      const logitsCache = [];

      let prevX = new Float64Array(D);
      let wkv = new Float64Array(D);

      // Forward pass through sequence
      for (let t = 0; t < T; t++) {
        const tok = seq[t];
        const target = seq[t + 1];

        const x = new Float64Array(D);
        const mix = new Float64Array(D);
        const embOff = layout.emb + tok * D;
        for (let c = 0; c < D; c++) {
          const xv = wFwd[embOff + c];
          x[c] = xv;
          const m = wFwd[layout.mu + c];
          mix[c] = m * xv + (1 - m) * prevX[c];
        }

        const rPre = new Float64Array(D);
        const rGate = new Float64Array(D);
        const kPre = new Float64Array(D);
        const kVal = new Float64Array(D);
        const vPre = new Float64Array(D);
        const vVal = new Float64Array(D);
        const wkvRaw = new Float64Array(D);
        const wkvNew = new Float64Array(D);
        const gated = new Float64Array(D);

        for (let c = 0; c < D; c++) {
          const row = c * D;
          let rs = wFwd[layout.br + c];
          let ks = wFwd[layout.bk + c];
          let vs = wFwd[layout.bv + c];
          const wrRow = layout.wr + row;
          const wkRow = layout.wk + row;
          const wvRow = layout.wv + row;
          for (let j = 0; j < D; j++) {
            const mj = mix[j];
            rs += wFwd[wrRow + j] * mj;
            ks += wFwd[wkRow + j] * mj;
            vs += wFwd[wvRow + j] * mj;
          }
          rPre[c] = rs;
          const rg = clamp(0.25 * rs + 0.5, 0.0, 1.0);
          rGate[c] = rg;

          kPre[c] = ks;
          const kc = clamp(ks, -2.0, 2.0);
          kVal[c] = kc;

          vPre[c] = vs;
          const vc = clamp(vs, -2.0, 2.0);
          vVal[c] = vc;

          const dec = wFwd[layout.wdec + c];
          const wr = dec * wkv[c] + kc * vc;
          wkvRaw[c] = wr;
          const wn = clamp(wr, -4.0, 4.0);
          wkvNew[c] = wn;
          gated[c] = rg * wn;
        }

        const tmPre = new Float64Array(D);
        const tmOut = new Float64Array(D);
        for (let c = 0; c < D; c++) {
          const woRow = layout.wo + c * D;
          let os = 0;
          for (let j = 0; j < D; j++) os += wFwd[woRow + j] * gated[j];
          const tp = x[c] + os;
          tmPre[c] = tp;
          tmOut[c] = clamp(tp, -4.0, 4.0);
        }

        const ffkPre = new Float64Array(D);
        const ffkH = new Float64Array(D);
        const ffnSq = new Float64Array(D);
        for (let c = 0; c < D; c++) {
          const fkRow = layout.wffk + c * D;
          let fs = wFwd[layout.bffk + c];
          for (let j = 0; j < D; j++) fs += wFwd[fkRow + j] * tmOut[j];
          ffkPre[c] = fs;
          const h = clamp(fs, 0.0, 2.0);
          ffkH[c] = h;
          ffnSq[c] = h * h;
        }

        const outPre = new Float64Array(D);
        const out = new Float64Array(D);
        for (let c = 0; c < D; c++) {
          const fvRow = layout.wffv + c * D;
          let fs = wFwd[layout.bffv + c];
          for (let j = 0; j < D; j++) fs += wFwd[fvRow + j] * ffnSq[j];
          const op = tmOut[c] + fs;
          outPre[c] = op;
          out[c] = clamp(op, -4.0, 4.0);
        }

        const logits = new Float64Array(V);
        let maxL = -Infinity;
        let bestV = 0;
        for (let v = 0; v < V; v++) {
          const hdRow = layout.whead + v * D;
          let ls = wFwd[layout.bhead + v];
          for (let c = 0; c < D; c++) ls += wFwd[hdRow + c] * out[c];
          logits[v] = ls;
          if (ls > maxL) {
            maxL = ls;
            bestV = v;
          }
        }
        if (bestV === target) correct++;

        let sumExp = 0;
        for (let v = 0; v < V; v++) sumExp += Math.exp(logits[v] - maxL);
        const logZ = maxL + Math.log(sumExp);
        epochLoss += -(logits[target] - logZ);

        prevXCache.push(prevX);
        xCache.push(x);
        mixCache.push(mix);
        rPreCache.push(rPre);
        rGateCache.push(rGate);
        kPreCache.push(kPre);
        kCache.push(kVal);
        vPreCache.push(vPre);
        vCache.push(vVal);
        wkvOldCache.push(wkv);
        wkvRawCache.push(wkvRaw);
        wkvNewCache.push(wkvNew);
        gatedCache.push(gated);
        tmPreCache.push(tmPre);
        tmOutCache.push(tmOut);
        ffkPreCache.push(ffkPre);
        ffkHCache.push(ffkH);
        ffnSqCache.push(ffnSq);
        outPreCache.push(outPre);
        outCache.push(out);
        logitsCache.push(logits);

        prevX = x;
        wkv = wkvNew;
      }

      // Backward pass through time
      d_prev_x_next.fill(0);
      d_wkv_next.fill(0);

      for (let t = T - 1; t >= 0; t--) {
        const tok = seq[t];
        const target = seq[t + 1];
        const logits = logitsCache[t];
        const out = outCache[t];
        const outPre = outPreCache[t];
        const ffnSq = ffnSqCache[t];
        const ffkH = ffkHCache[t];
        const ffkPre = ffkPreCache[t];
        const tmOut = tmOutCache[t];
        const tmPre = tmPreCache[t];
        const gated = gatedCache[t];
        const wkvNew = wkvNewCache[t];
        const wkvRaw = wkvRawCache[t];
        const wkvOld = wkvOldCache[t];
        const rGate = rGateCache[t];
        const rPre = rPreCache[t];
        const kVal = kCache[t];
        const kPre = kPreCache[t];
        const vVal = vCache[t];
        const vPre = vPreCache[t];
        const mix = mixCache[t];
        const x = xCache[t];
        const prevX = prevXCache[t];

        // Softmax + cross-entropy gradient
        let maxL = -Infinity;
        for (let v = 0; v < V; v++) if (logits[v] > maxL) maxL = logits[v];
        let sumExp = 0;
        for (let v = 0; v < V; v++) {
          const e = Math.exp(logits[v] - maxL);
          probs[v] = e;
          sumExp += e;
        }
        const invSum = 1 / sumExp;
        const scaleLoss = 1 / totalTokens;
        d_out.fill(0);
        for (let v = 0; v < V; v++) {
          const dl = (probs[v] * invSum - (v === target ? 1 : 0)) * scaleLoss;
          grad[layout.bhead + v] += dl;
          const hdRow = layout.whead + v * D;
          for (let c = 0; c < D; c++) {
            grad[hdRow + c] += dl * out[c];
            d_out[c] += dl * wFwd[hdRow + c];
          }
        }

        // Backprop Stage 2B: out = clamp(tmOut + W_ffv @ ffnSq + b_ffv, -4, 4)
        d_ffn_sq.fill(0);
        for (let c = 0; c < D; c++) {
          const dop = (outPre[c] > -4.0 && outPre[c] < 4.0) ? d_out[c] : 0;
          d_out_pre[c] = dop;
          d_tm_out[c] = dop;
          grad[layout.bffv + c] += dop;
          const fvRow = layout.wffv + c * D;
          for (let j = 0; j < D; j++) {
            grad[fvRow + j] += dop * ffnSq[j];
            d_ffn_sq[j] += dop * wFwd[fvRow + j];
          }
        }

        // Backprop Stage 2A: ffnSq = h^2, h = clamp(W_ffk @ tmOut + b_ffk, 0, 2)
        for (let c = 0; c < D; c++) {
          const dh = d_ffn_sq[c] * 2 * ffkH[c];
          const dfk = (ffkPre[c] > 0.0 && ffkPre[c] < 2.0) ? dh : 0;
          d_ffk_pre[c] = dfk;
          grad[layout.bffk + c] += dfk;
          const fkRow = layout.wffk + c * D;
          for (let j = 0; j < D; j++) {
            grad[fkRow + j] += dfk * tmOut[j];
            d_tm_out[j] += dfk * wFwd[fkRow + j];
          }
        }

        // Backprop Stage 1C: tmOut = clamp(x + W_o @ gated, -4, 4)
        d_gated.fill(0);
        for (let c = 0; c < D; c++) {
          const dtp = (tmPre[c] > -4.0 && tmPre[c] < 4.0) ? d_tm_out[c] : 0;
          d_tm_pre[c] = dtp;
          d_x_cur[c] = dtp + d_prev_x_next[c];
          const woRow = layout.wo + c * D;
          for (let j = 0; j < D; j++) {
            grad[woRow + j] += dtp * gated[j];
            d_gated[j] += dtp * wFwd[woRow + j];
          }
        }

        // Backprop Stage 1B: gated = rGate * wkvNew; wkvNew = clamp(w_dec * wkvOld + k * v, -4, 4)
        d_mix.fill(0);
        for (let c = 0; c < D; c++) {
          d_r_gate[c] = d_gated[c] * wkvNew[c];
          d_wkv_cur[c] = d_gated[c] * rGate[c] + d_wkv_next[c];

          const dwr = (wkvRaw[c] > -4.0 && wkvRaw[c] < 4.0) ? d_wkv_cur[c] : 0;
          d_wkv_raw[c] = dwr;

          grad[layout.wdec + c] += dwr * wkvOld[c];
          d_wkv_next[c] = dwr * wFwd[layout.wdec + c];

          const dk = dwr * vVal[c];
          const dv = dwr * kVal[c];
          d_k_pre[c] = (kPre[c] > -2.0 && kPre[c] < 2.0) ? dk : 0;
          d_v_pre[c] = (vPre[c] > -2.0 && vPre[c] < 2.0) ? dv : 0;
          d_r_pre[c] = (rPre[c] > -2.0 && rPre[c] < 2.0) ? (0.25 * d_r_gate[c]) : 0;

          grad[layout.br + c] += d_r_pre[c];
          grad[layout.bk + c] += d_k_pre[c];
          grad[layout.bv + c] += d_v_pre[c];

          const row = c * D;
          const wrRow = layout.wr + row;
          const wkRow = layout.wk + row;
          const wvRow = layout.wv + row;
          const drp = d_r_pre[c];
          const dkp = d_k_pre[c];
          const dvp = d_v_pre[c];
          for (let j = 0; j < D; j++) {
            const mj = mix[j];
            grad[wrRow + j] += drp * mj;
            grad[wkRow + j] += dkp * mj;
            grad[wvRow + j] += dvp * mj;
            d_mix[j] += drp * wFwd[wrRow + j] + dkp * wFwd[wkRow + j] + dvp * wFwd[wvRow + j];
          }
        }

        // Backprop Stage 1A: mix = mu * x + (1 - mu) * prevX
        const embOff = layout.emb + tok * D;
        for (let c = 0; c < D; c++) {
          const dm = d_mix[c];
          const m = wFwd[layout.mu + c];
          grad[layout.mu + c] += dm * (x[c] - prevX[c]);
          d_prev_x_next[c] = dm * (1 - m);
          grad[embOff + c] += d_x_cur[c] + dm * m;
        }
      }
    }

    // Cosine learning rate schedule
    const progress = (epoch - 1) / EPOCHS;
    const lr = BASE_LR * (0.1 + 0.9 * 0.5 * (1 + Math.cos(Math.PI * progress)));

    // Gradient clipping (global L2 norm <= 5.0)
    let gNormSq = 0;
    for (let i = 0; i < N; i++) gNormSq += grad[i] * grad[i];
    const gNorm = Math.sqrt(gNormSq);
    const clipScale = gNorm > 5.0 ? 5.0 / gNorm : 1.0;

    const bc1 = 1 - Math.pow(BETA1, epoch);
    const bc2 = 1 - Math.pow(BETA2, epoch);

    for (let i = 0; i < N; i++) {
      const g = grad[i] * clipScale;
      adamM[i] = BETA1 * adamM[i] + (1 - BETA1) * g;
      adamV[i] = BETA2 * adamV[i] + (1 - BETA2) * g * g;
      const mHat = adamM[i] / bc1;
      const vHat = adamV[i] / bc2;
      params[i] -= lr * (mHat / (Math.sqrt(vHat) + EPS) + WD * params[i]);
      params[i] = clamp(params[i], -4.0, 4.0);
    }
    for (let c = 0; c < D; c++) {
      params[layout.mu + c] = clamp(params[layout.mu + c], 16 / SCALE, 240 / SCALE);
      params[layout.wdec + c] = clamp(params[layout.wdec + c], 32 / SCALE, 248 / SCALE);
    }

    finalLoss = epochLoss / totalTokens;
    finalAcc = correct / totalTokens;
    if (epoch === 1 || epoch % 50 === 0 || epoch === QAT_START || epoch === EPOCHS) {
      console.log(
        `[train] epoch ${String(epoch).padStart(3)}/${EPOCHS} ${useQat ? '(QAT)' : '     '} ` +
        `loss=${finalLoss.toFixed(4)} acc=${(finalAcc * 100).toFixed(2)}% lr=${lr.toFixed(4)}`,
      );
    }
  }

  const qWeights = quantizeWeights(params, layout);
  const trainMs = Number((performance.now() - t0).toFixed(1));
  return { layout, qWeights, finalLoss, finalAcc, trainMs };
}

async function verifyInWasm(qWeights, layout) {
  const nssaPath = path.join(__dirname, 'rwkv_tiny.nssa');
  const nssaSrc = fs.readFileSync(nssaPath, 'utf8');
  const compiled = compileNssaToWasm(nssaSrc, { memoryMinPages: 4 });
  const memory = new WebAssembly.Memory({ initial: 4 });
  const { instance } = await WebAssembly.instantiate(compiled.wasmBytes, { env: { memory } });
  const { rwkv_reset, rwkv_step } = instance.exports;

  const STATE_BYTE_OFF = 0;
  const WEIGHTS_BYTE_OFF = 4096;
  const weightView = new BigInt64Array(memory.buffer, WEIGHTS_BYTE_OFF, layout.totalParams);
  for (let i = 0; i < layout.totalParams; i++) {
    weightView[i] = BigInt(qWeights[i]);
  }

  const generate = (prompt, maxNew = 64) => {
    rwkv_reset(STATE_BYTE_OFF, BigInt(layout.dim), BigInt(layout.vocab));
    const ids = encodeText(prompt);
    let nextTok = 0;
    for (let i = 0; i < ids.length; i++) {
      nextTok = Number(rwkv_step(WEIGHTS_BYTE_OFF, STATE_BYTE_OFF, BigInt(ids[i]), BigInt(layout.dim), BigInt(layout.vocab)));
    }
    let out = prompt;
    for (let step = 0; step < maxNew; step++) {
      if (nextTok === 0) break; // EOS '\n'
      out += decodeToken(nextTok);
      nextTok = Number(rwkv_step(WEIGHTS_BYTE_OFF, STATE_BYTE_OFF, BigInt(nextTok), BigInt(layout.dim), BigInt(layout.vocab)));
    }
    return out;
  };

  let exactMatches = 0;
  for (const item of PRESET_PROMPTS) {
    const got = generate(item.prompt, 64);
    const ok = got === item.expected;
    if (ok) exactMatches++;
    console.log(`[wasm-check] ${ok ? 'PASS' : 'FAIL'} ${JSON.stringify(item.prompt)} -> ${JSON.stringify(got)}`);
    if (!ok) {
      console.log(`             expected: ${JSON.stringify(item.expected)}`);
    }
  }

  // Also check full corpus exact match from first word
  let corpusExact = 0;
  for (const line of CORPUS) {
    const clean = line.slice(0, -1);
    const spaceIdx = clean.indexOf(' ');
    const prompt = clean.slice(0, spaceIdx + 1);
    const got = generate(prompt, 64);
    if (got === clean) corpusExact++;
  }
  console.log(`[wasm-check] preset exact: ${exactMatches}/${PRESET_PROMPTS.length}, corpus exact: ${corpusExact}/${CORPUS.length}`);
  if (exactMatches !== PRESET_PROMPTS.length || corpusExact !== CORPUS.length) {
    throw new Error(`Quantized WASM forward pass mismatch: preset=${exactMatches}/${PRESET_PROMPTS.length}, corpus=${corpusExact}/${CORPUS.length}`);
  }
  return { compiled, exactMatches, corpusExact };
}

if (import.meta.main) {
  const { layout, qWeights, finalLoss, finalAcc, trainMs } = train();
  const { compiled } = await verifyInWasm(qWeights, layout);

  const weightsArray = Array.from(qWeights);
  const weightBytes = new Uint8Array(qWeights.buffer, qWeights.byteOffset, qWeights.byteLength);
  const weightsBlake3 = bytesToHex(blake3Bytes(weightBytes));

  const payload = {
    format: 'noble-rwkv-q8.8-v1',
    dim: layout.dim,
    vocab: layout.vocab,
    scale: SCALE,
    totalParams: layout.totalParams,
    stateSlots: layout.stateSlots,
    vocabChars: VOCAB_CHARS,
    presets: PRESET_PROMPTS,
    corpus: CORPUS.map((s) => s.slice(0, -1)),
    training: {
      seed: '0x4e4f424c',
      finalLoss: Number(finalLoss.toFixed(6)),
      finalTokenAcc: Number(finalAcc.toFixed(6)),
      trainMs,
    },
    hashes: {
      weightsBlake3,
      wasmBlake3: compiled.blake3,
      wasmBytes: compiled.wasmBytes.byteLength,
    },
    weights: weightsArray,
  };

  const outPath = path.join(__dirname, 'rwkv-weights.json');
  fs.writeFileSync(outPath, JSON.stringify(payload));
  const stat = fs.statSync(outPath);
  console.log(`[done] wrote ${outPath} (${stat.size} bytes, train=${trainMs}ms, weightsBlake3=${weightsBlake3.slice(0, 16)}...)`);
}
