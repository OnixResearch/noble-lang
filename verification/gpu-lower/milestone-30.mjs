#!/usr/bin/env bun
/**
 * GPU-HW-30: Closed-Loop Live Constrained `noble-ssa/0` Generation Inside Real 1.5B RWKV-7
 * on NVIDIA GB10 (`spark-e442`).
 *
 * End-to-end closed loop on live hardware:
 * 1. `noble-gpu-lower emit-rwkv7-constrained --out-dir <DIR>` emits 15 pure Noble PTX 8.0 kernels
 *    (14 RWKV-7 1.5B BF16 kernels + `noble_apply_logit_mask_f32`) + interactive CUDA Driver API
 *    runner (`rwkv7_constrained_runner.c`).
 * 2. Compiles and launches `rwkv7_constrained_runner` on `spark-e442` (NVIDIA GB10) against real
 *    3.05 GB `RWKV7-G1j-1.5B-20260831/model.safetensors` in `/tmp/noble_hw30_constrained`.
 * 3. Runs on-GPU `SELFTEST_MASK` verifying `noble_apply_logit_mask_f32` writes `-1e30f` to
 *    disallowed vocab IDs before `noble_argmax_f32`.
 * 4. For TWO real `noble-ssa/0` synthesis tasks (`rwkv_poly` scalar polynomial + `rwkv_buf_scale`
 *    linear buffer transform):
 *    - Runs unconstrained 1.5B RWKV-7 (`STEP_FREE`) on GB10 and verifies it fails/drifts when
 *      checked by `noble-gpu-lower` (`lower-noble-ssa`).
 *    - Runs closed-loop `SSA-MASK-01` (`noble-stepper mask-ssa-batch`) + 65,536-vocab BPE
 *      prefix-trie -> full 65,536-bit GPU logit mask (`STEP_MASK_HEX`) -> `noble_apply_logit_mask_f32`
 *      -> `noble_argmax_f32` on GB10, generating 100% scope-, type-, and linearity-valid
 *      `noble-ssa/0` on the FIRST try!
 * 5. Compiles each exact GPU-synthesized `noble-ssa/0` program straight through:
 *    `noble-gpu-lower (lower-noble-ssa)` -> `opt -O3` -> Alive2 v21.0 self-refinement check ->
 *    `llc -O3` x86_64 ELF `.o` -> Clang 21 link -> live native execution on test vectors!
 */

import { spawn, spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import readline from 'node:readline';

const WORKSPACE = path.resolve(import.meta.dir, '../..');
const TARGET_DIR = process.env.CARGO_TARGET_DIR || '/home/brittonr/.cargo-target-hw30';
const LOWER_BIN = `${TARGET_DIR}/release/noble-gpu-lower`;
const STEPPER_BIN = `${TARGET_DIR}/release/noble-stepper`;

const LLVM21_BIN =
  process.env.NOBLE_LLVM21_BIN_DIR ||
  '/nix/store/344zmxispaqv91c7wlsfqyf7gvpv3wj2-llvm-21.1.8/bin';
const CLANG_BIN =
  process.env.NOBLE_CLANG_BIN ||
  '/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang';
const ALIVE2_BIN =
  process.env.NOBLE_ALIVE2_BIN ||
  '/nix/store/cmd2szycwm1v9y3fd5qb9xbyzzjcq18a-compiler-lab-alive2-llvm21-913e1556032ee70a9ebf147b5a0c7e10086b7490/bin/alive-tv';

const SPARK_HOST = 'spark-e442';
const SPARK_GCC = '/nix/store/z2qkl46kv87zcs2sfwfjgc75nq0hbzhf-gcc-wrapper-15.3.0/bin/gcc';
const REMOTE_DIR = '/tmp/noble_hw30_constrained';
const MODEL_DIR = '/home/brittonr/rwkv-clm-data/models/hf/fla-hub/RWKV7-G1j-1.5B-20260831';
const VOCAB_SIZE = 65536;
const MASK_WORDS = VOCAB_SIZE / 32;

function assert(cond, msg) {
  if (!cond) throw new Error(`ASSERTION FAILED: ${msg}`);
}

function runCmd(cmd, args, opts = {}) {
  const res = spawnSync(cmd, args, {
    encoding: 'utf8',
    maxBuffer: 64 * 1024 * 1024,
    ...opts,
  });
  return {
    status: res.status ?? -1,
    stdout: res.stdout || '',
    stderr: res.stderr || '',
    error: res.error,
  };
}

function runJson(bin, payload) {
  const r = runCmd(bin, [], { input: JSON.stringify(payload) });
  if (r.status !== 0) {
    throw new Error(`${bin} failed (${r.status}): ${r.stdout}\n${r.stderr}`);
  }
  return JSON.parse(r.stdout);
}

// ---------------------------------------------------------------------------
// Exact GPT-2 ByteLevel tokenizer over real RWKV7-G1j-1.5B 65,536-vocab tokenizer.json
// ---------------------------------------------------------------------------
function buildByteUnicodeMaps() {
  const bs = [];
  for (let b = 33; b <= 126; ++b) bs.push(b);
  for (let b = 161; b <= 172; ++b) bs.push(b);
  for (let b = 174; b <= 255; ++b) bs.push(b);
  const cs = bs.slice();
  let n = 0;
  for (let b = 0; b < 256; ++b) {
    if (!bs.includes(b)) {
      bs.push(b);
      cs.push(256 + n);
      n += 1;
    }
  }
  const b2u = new Array(256);
  const u2b = new Map();
  for (let i = 0; i < bs.length; ++i) {
    const ch = String.fromCodePoint(cs[i]);
    b2u[bs[i]] = ch;
    u2b.set(ch, bs[i]);
  }
  return { b2u, u2b };
}

function loadTokenizer(tokenizerJsonPath) {
  const raw = JSON.parse(fs.readFileSync(tokenizerJsonPath, 'utf8'));
  const vocabObj = raw.model.vocab;
  const vocab = new Map();
  const id2tok = new Array(VOCAB_SIZE).fill('');
  let maxTokLen = 0;
  for (const [k, v] of Object.entries(vocabObj)) {
    vocab.set(k, v);
    if (v >= 0 && v < VOCAB_SIZE) id2tok[v] = k;
    if (k.length > maxTokLen) maxTokLen = k.length;
  }
  const { b2u, u2b } = buildByteUnicodeMaps();

  function encodeText(text) {
    const bytes = Buffer.from(text, 'utf8');
    let u = '';
    for (let i = 0; i < bytes.length; ++i) u += b2u[bytes[i]];
    const ids = [];
    let i = 0;
    const cap = Math.min(24, maxTokLen);
    while (i < u.length) {
      let matchedId = -1;
      let matchedLen = 0;
      for (let L = Math.min(cap, u.length - i); L >= 1; --L) {
        const sub = u.slice(i, i + L);
        const id = vocab.get(sub);
        if (id !== undefined) {
          matchedId = id;
          matchedLen = L;
          break;
        }
      }
      if (matchedId < 0) {
        throw new Error(`unmatched byte-unicode char at ${i}: ${JSON.stringify(u[i])}`);
      }
      ids.push(matchedId);
      i += matchedLen;
    }
    return ids;
  }

  function decodeIds(ids) {
    const bytes = [];
    for (const tid of ids) {
      const s = id2tok[tid] || '';
      if (s === '<|endoftext|>') continue;
      for (const ch of s) {
        const b = u2b.get(ch);
        if (b !== undefined) bytes.push(b);
      }
    }
    return Buffer.from(bytes).toString('utf8');
  }

  return { vocabSize: vocab.size, encodeText, decodeIds };
}

function buildMaskHex(allowedIds) {
  const words = new Uint32Array(MASK_WORDS);
  for (const id of allowedIds) {
    assert(id >= 0 && id < VOCAB_SIZE, `vocab id out of range: ${id}`);
    words[id >>> 5] = (words[id >>> 5] | (1 << (id & 31))) >>> 0;
  }
  const parts = new Array(MASK_WORDS);
  for (let w = 0; w < MASK_WORDS; ++w) {
    parts[w] = words[w].toString(16).padStart(8, '0');
  }
  return parts.join('');
}

// ---------------------------------------------------------------------------
// Interactive GB10 Runner Session over SSH stdio
// ---------------------------------------------------------------------------
class Gb10RunnerSession {
  constructor(child) {
    this.child = child;
    this.stderrChunks = [];
    child.stderr.on('data', (d) => this.stderrChunks.push(d.toString('utf8')));
    this.rl = readline.createInterface({ input: child.stdout });
    this.queue = [];
    this.waiters = [];
    this.closed = false;

    this.rl.on('line', (line) => {
      const trimmed = line.trim();
      if (!trimmed) return;
      if (this.waiters.length > 0) {
        const { resolve } = this.waiters.shift();
        resolve(trimmed);
      } else {
        this.queue.push(trimmed);
      }
    });
    this.child.on('exit', (code) => {
      this.closed = true;
      while (this.waiters.length > 0) {
        const { reject } = this.waiters.shift();
        reject(
          new Error(
            `GB10 runner exited unexpectedly (code=${code}): ${this.stderrChunks.join('')}`
          )
        );
      }
    });
  }

  nextJson() {
    if (this.queue.length > 0) {
      return Promise.resolve(JSON.parse(this.queue.shift()));
    }
    if (this.closed) {
      return Promise.reject(
        new Error(`GB10 runner already closed: ${this.stderrChunks.join('')}`)
      );
    }
    return new Promise((resolve, reject) => {
      this.waiters.push({
        resolve: (line) => {
          try {
            resolve(JSON.parse(line));
          } catch (e) {
            reject(new Error(`invalid JSON from GB10 runner: ${line}\n${e}`));
          }
        },
        reject,
      });
    });
  }

  async send(cmdLine) {
    this.child.stdin.write(`${cmdLine}\n`);
    const resp = await this.nextJson();
    if (resp.event === 'error') {
      throw new Error(`GB10 runner error for command: ${resp.error}`);
    }
    return resp;
  }

  async close() {
    if (!this.closed) {
      try {
        await this.send('QUIT');
      } catch {
        // ignore if already closing
      }
    }
    this.rl.close();
    this.child.kill();
  }
}

// ---------------------------------------------------------------------------
// BPE Prefix-Trie over legal `SSA-MASK-01` grammar items
// ---------------------------------------------------------------------------
function surfaceForGrammarToken(phase, tok, inIterate) {
  const indent = inIterate ? '    ' : '  ';
  if (phase === 'ExpectStmtStart') {
    if (tok === 'ret') return inIterate ? '  }\n  ret' : '  ret';
    return `${indent}${tok}`;
  }
  if (typeof phase === 'object' && phase.ExpectEq) {
    return ' =';
  }
  if (typeof phase === 'object' && phase.ExpectOp) {
    return ` ${tok}`;
  }
  if (typeof phase === 'object' && phase.ExpectArg) {
    const { expected, chosen } = phase.ExpectArg;
    const isLast = chosen.length + 1 === expected.length;
    return isLast ? ` ${tok}\n` : ` ${tok},`;
  }
  if (typeof phase === 'object' && phase.ExpectStmtOpArg) {
    const { expected, chosen } = phase.ExpectStmtOpArg;
    const isLast = chosen.length + 1 === expected.length;
    return isLast ? ` ${tok}\n` : ` ${tok},`;
  }
  if (phase === 'ExpectRetArg') {
    return ` ${tok}\n}`;
  }
  throw new Error(`unexpected SSA phase for surface formatting: ${JSON.stringify(phase)}`);
}

function buildBpePrefixTrie(phase, legalTokens, inIterate, tokenizer) {
  const root = { children: new Map(), leaf: null };
  for (const gtok of legalTokens) {
    const surface = surfaceForGrammarToken(phase, gtok, inIterate);
    const ids = tokenizer.encodeText(surface);
    assert(ids.length > 0, `empty BPE encoding for ${JSON.stringify(surface)}`);
    let cur = root;
    for (const id of ids) {
      assert(cur.leaf === null, `prefix collision in BPE trie on token ${gtok} (${surface})`);
      if (!cur.children.has(id)) {
        cur.children.set(id, { children: new Map(), leaf: null });
      }
      cur = cur.children.get(id);
    }
    assert(
      cur.children.size === 0 && cur.leaf === null,
      `non-prefix-free BPE trie collision on token ${gtok} (${surface})`
    );
    cur.leaf = { grammarToken: gtok, surface, ids };
  }
  return root;
}

async function runUnconstrained(session, promptIds, maxSteps, tokenizer) {
  const pre = await session.send(`PREFILL ${promptIds.length} ${promptIds.join(' ')}`);
  const ids = [];
  const steps = [];
  for (let s = 0; s < maxSteps; ++s) {
    const st = await session.send('STEP_FREE');
    ids.push(st.chosen_id);
    steps.push(st);
    const text = tokenizer.decodeIds(ids);
    if (text.includes('\n}') && s >= 6) break;
  }
  return {
    prefill_ms: pre.prefill_ms,
    generated_ids: ids,
    generated_text: tokenizer.decodeIds(ids),
    steps_count: steps.length,
  };
}

async function runConstrainedClosedLoop(session, task, promptIds, tokenizer) {
  const pre = await session.send(`PREFILL ${promptIds.length} ${promptIds.join(' ')}`);
  const grammarTokens = [];
  const allBpeIds = [];
  const bpeTrace = [];
  const ssaMaskChecks = [];
  let generatedBody = '';

  const maxGrammarTokens = 64;
  const probeVocab = [...task.grammarVocab, '%ghost'];
  for (let gStep = 0; gStep < maxGrammarTokens; ++gStep) {
    const maskResp = runJson(STEPPER_BIN, {
      mode: 'mask-ssa-batch',
      params: task.params,
      return_ty: task.returnTy,
      iterate_idx: task.iterateIdx ?? null,
      prefixes: [grammarTokens],
      vocab: probeVocab,
      max_steps: 64,
    });
    assert(
      maskResp.prefix_errors[0].error === null,
      `SSA-MASK-01 rejected prefix: ${maskResp.prefix_errors[0].error}`
    );
    const phase = maskResp.phases[0];
    const phaseName = typeof phase === 'string' ? phase : Object.keys(phase)[0];
    const maskBools = maskResp.masks[0];
    const ghostIdx = probeVocab.length - 1;
    if (
      phaseName === 'ExpectArg' ||
      phaseName === 'ExpectStmtOpArg' ||
      phaseName === 'ExpectRetArg'
    ) {
      assert(
        maskBools[ghostIdx] === false,
        `%ghost (E_UNDEF_VAR) must ALWAYS be masked out in ${phaseName}`
      );
    }
    if (phaseName === 'ExpectStmtStart') {
      for (const [pname] of task.params) {
        const pi = task.grammarVocab.indexOf(pname);
        if (pi >= 0) {
          assert(
            maskBools[pi] === false,
            `${pname} (E_SSA_REDEF) must ALWAYS be masked out in ExpectStmtStart`
          );
        }
      }
    }

    const legalGrammar = task.grammarVocab.filter((_, i) => maskBools[i]);
    const maskedOutGrammar = task.grammarVocab.filter((_, i) => !maskBools[i]);

    if (phase === 'Done') {
      assert(
        legalGrammar.length === 1 && legalGrammar[0] === '<EOS>',
        `Done phase must allow ONLY <EOS>, got ${JSON.stringify(legalGrammar)}`
      );
      break;
    }

    assert(
      legalGrammar.length > 0,
      `SSA-MASK-01 produced empty legal grammar set at step ${gStep}, phase=${JSON.stringify(phase)}`
    );

    ssaMaskChecks.push({
      grammar_step: gStep,
      phase: typeof phase === 'string' ? phase : Object.keys(phase)[0],
      legal_grammar_count: legalGrammar.length,
      masked_grammar_count: maskedOutGrammar.length,
      legal_grammar_sample: legalGrammar.slice(0, 8),
    });

    const trie = buildBpePrefixTrie(phase, legalGrammar, Boolean(task.iterateIdx), tokenizer);
    let node = trie;
    while (node.leaf === null) {
      const allowedIds = Array.from(node.children.keys()).sort((a, b) => a - b);
      const maskHex = buildMaskHex(allowedIds);
      const stepResp = await session.send(`STEP_MASK_HEX ${maskHex}`);
      assert(
        node.children.has(stepResp.chosen_id),
        `GB10 chose disallowed BPE id ${stepResp.chosen_id}; allowed=${JSON.stringify(allowedIds)}`
      );
      assert(
        stepResp.allowed_count === allowedIds.length,
        `mask popcount mismatch: gpu=${stepResp.allowed_count} host=${allowedIds.length}`
      );
      allBpeIds.push(stepResp.chosen_id);
      bpeTrace.push({
        bpe_step: allBpeIds.length - 1,
        grammar_step: gStep,
        allowed_bpe_count: allowedIds.length,
        chosen_id: stepResp.chosen_id,
        chosen_piece: tokenizer.decodeIds([stepResp.chosen_id]),
        masked_logit: stepResp.masked_logit,
        unmasked_id: stepResp.unmasked_id,
        unmasked_piece: tokenizer.decodeIds([stepResp.unmasked_id]),
        unmasked_logit: stepResp.unmasked_logit,
        mask_override: stepResp.mask_override,
        mask_us: stepResp.mask_us,
        step_ms: stepResp.step_ms,
      });
      node = node.children.get(stepResp.chosen_id);
    }

    grammarTokens.push(node.leaf.grammarToken);
    generatedBody += node.leaf.surface;
  }

  const decodedFromIds = tokenizer.decodeIds(allBpeIds);
  assert(
    decodedFromIds === generatedBody,
    `BPE decode mismatch:\n  ids:  ${JSON.stringify(decodedFromIds)}\n  surf: ${JSON.stringify(generatedBody)}`
  );

  const overrides = bpeTrace.filter((s) => s.mask_override).length;
  const totalStepMs = bpeTrace.reduce((acc, s) => acc + s.step_ms, 0);
  const avgMaskUs =
    bpeTrace.length > 0
      ? bpeTrace.reduce((acc, s) => acc + s.mask_us, 0) / bpeTrace.length
      : 0;

  return {
    prefill_ms: pre.prefill_ms,
    grammar_tokens: grammarTokens,
    bpe_token_count: allBpeIds.length,
    bpe_ids: allBpeIds,
    mask_overrides: overrides,
    mask_override_rate: Number((overrides / Math.max(1, bpeTrace.length)).toFixed(3)),
    avg_gpu_mask_us: Number(avgMaskUs.toFixed(1)),
    decode_tok_s: Number(((allBpeIds.length * 1000) / Math.max(1e-3, totalStepMs)).toFixed(2)),
    generated_body: generatedBody,
    full_ssa_source: `${task.fnHeader}${generatedBody}\n`,
    ssa_mask_checks: ssaMaskChecks,
    bpe_trace_sample: bpeTrace.slice(0, 12),
  };
}

// ---------------------------------------------------------------------------
// Independent BigInt Reference Interpreter for synthesized `noble-ssa/0`
// ---------------------------------------------------------------------------
const MASK64 = (1n << 64n) - 1n;
function toI64(x) {
  const u = x & MASK64;
  return u >= 1n << 63n ? u - (1n << 64n) : u;
}

function evalScalarSsa(source, argsObj) {
  const env = new Map();
  for (const [k, v] of Object.entries(argsObj)) env.set(k, toI64(BigInt(v)));
  const resolve = (tok) => (tok.startsWith('%') ? env.get(tok) : toI64(BigInt(tok)));
  for (const rawLine of source.split('\n')) {
    const line = rawLine.trim();
    if (!line || line.startsWith('fn ') || line === '{' || line === '}') continue;
    if (line.startsWith('ret ')) {
      return resolve(line.slice(4).trim());
    }
    const m = line.match(/^(%\w+)\s*=\s*(i64\.\w+)\s+([^,]+),\s*(.+)$/);
    assert(m, `reference interpreter could not parse scalar stmt: ${line}`);
    const [, dst, op, aTok, bTok] = m;
    const a = resolve(aTok.trim());
    const b = resolve(bTok.trim());
    let r;
    if (op === 'i64.add') r = toI64(a + b);
    else if (op === 'i64.sub') r = toI64(a - b);
    else if (op === 'i64.mul') r = toI64(a * b);
    else throw new Error(`unsupported op in scalar ref: ${op}`);
    env.set(dst, r);
  }
  throw new Error('no ret in scalar SSA');
}

function evalBufLoopSsa(source, bufIn) {
  const buf = bufIn.map((v) => toI64(BigInt(v)));
  const n = BigInt(buf.length);
  const lines = source.split('\n').map((l) => l.trim());
  const bodyLines = [];
  let retTok = null;
  let inLoop = false;
  for (const line of lines) {
    if (!line || line.startsWith('fn ')) continue;
    if (line.startsWith('iterate ')) {
      inLoop = true;
      continue;
    }
    if (inLoop && line === '}') {
      inLoop = false;
      continue;
    }
    if (inLoop) {
      bodyLines.push(line);
    } else if (line.startsWith('ret ')) {
      retTok = line.slice(4).trim();
    }
  }
  assert(retTok !== null, 'missing ret in buffer SSA');
  for (let i = 0; i < buf.length; ++i) {
    const env = new Map([
      ['%n', n],
      ['%i', BigInt(i)],
    ]);
    const resolve = (tok) => (tok.startsWith('%') ? env.get(tok) : toI64(BigInt(tok)));
    for (const line of bodyLines) {
      let m = line.match(/^(%\w+)\s*=\s*buf\.load\s+(%\w+),\s*(.+)$/);
      if (m) {
        const idx = Number(resolve(m[3].trim()));
        env.set(m[1], buf[idx]);
        continue;
      }
      m = line.match(/^buf\.store\s+(%\w+),\s*([^,]+),\s*(.+)$/);
      if (m) {
        const idx = Number(resolve(m[2].trim()));
        buf[idx] = resolve(m[3].trim());
        continue;
      }
      m = line.match(/^(%\w+)\s*=\s*(i64\.\w+)\s+([^,]+),\s*(.+)$/);
      assert(m, `reference interpreter could not parse loop stmt: ${line}`);
      const [, dst, op, aTok, bTok] = m;
      const a = resolve(aTok.trim());
      const b = resolve(bTok.trim());
      let r;
      if (op === 'i64.add') r = toI64(a + b);
      else if (op === 'i64.sub') r = toI64(a - b);
      else if (op === 'i64.mul') r = toI64(a * b);
      else throw new Error(`unsupported op in loop ref: ${op}`);
      env.set(dst, r);
    }
  }
  const retVal = retTok === '%n' ? n : toI64(BigInt(retTok));
  return { retVal, bufOut: buf };
}

// ---------------------------------------------------------------------------
// Downstream Pipeline: lower-noble-ssa -> opt -O3 -> Alive2 v21.0 -> llc -> link & exec
// ---------------------------------------------------------------------------
function compileVerifyAndExecute(tmpDir, task, ssaSource) {
  const work = path.join(tmpDir, `compile_${task.id}`);
  fs.mkdirSync(work, { recursive: true });

  // 1. lower-noble-ssa
  const lowRes = runCmd(LOWER_BIN, [], {
    input: JSON.stringify({ mode: 'lower-noble-ssa', ssa_source: ssaSource }),
  });
  assert(
    lowRes.status === 0,
    `lower-noble-ssa failed on GPU-synthesized ${task.id}:\n${ssaSource}\n${lowRes.stdout}\n${lowRes.stderr}`
  );
  const art = JSON.parse(lowRes.stdout);
  assert(art.fn_name === task.fnName, `fn_name mismatch: ${art.fn_name} != ${task.fnName}`);
  assert(art.affine_cert.proven_disjoint_buffers === true, 'affine_check failed');
  assert(art.llvm_audit.passed === true, 'llvm_audit failed');

  const rawLl = path.join(work, `${task.id}_raw.ll`);
  const o3Ll = path.join(work, `${task.id}_o3.ll`);
  const objPath = path.join(work, `${task.id}.o`);
  fs.writeFileSync(rawLl, art.llvm_x86_64_ir);

  // 2. opt -O3
  const optRes = runCmd(`${LLVM21_BIN}/opt`, ['-passes=default<O3>', '-S', rawLl, '-o', o3Ll]);
  assert(optRes.status === 0, `opt -O3 failed:\n${optRes.stderr}`);

  // 3. Alive2 v21.0 formal self-refinement check
  // Note: Alive2 does not translate the `noalias` parameter attribute (justified upstream by
  // Noble's `affine_check` + Lean 4.35 `AffineNoAliasSound.lean`), so for buffer-loop functions
  // we verify the lowered loop IR via Alive2 with `noalias` stripped and `--src-unroll=2 --tgt-unroll=2`,
  // while keeping the full `ptr noalias noundef align 8` IR for `opt -O3` -> `llc -O3`!
  let aliveRes;
  let aliveScope;
  if (!task.iterateIdx) {
    aliveScope = 'raw_to_o3_exact';
    aliveRes = runCmd(
      ALIVE2_BIN,
      ['--disable-poison-input', '--disable-undef-input', rawLl, o3Ll],
      { timeout: 60_000 }
    );
  } else {
    aliveScope = 'raw_to_scalar_opt_unroll2_plus_affine_noalias_cert';
    const aliveRawLl = path.join(work, `${task.id}_alive_raw.ll`);
    const aliveOptLl = path.join(work, `${task.id}_alive_opt.ll`);
    fs.writeFileSync(
      aliveRawLl,
      art.llvm_x86_64_ir.replace(/\bnoalias\s+/g, '').replace(/, !llvm\.loop !0/g, '')
    );
    const aOpt = runCmd(`${LLVM21_BIN}/opt`, [
      '-passes=mem2reg,instcombine,gvn,simplifycfg,dce',
      '-S',
      aliveRawLl,
      '-o',
      aliveOptLl,
    ]);
    assert(aOpt.status === 0, `opt scalar passes for Alive2 failed:\n${aOpt.stderr}`);
    aliveRes = runCmd(
      ALIVE2_BIN,
      [
        '--disable-poison-input',
        '--disable-undef-input',
        '--src-unroll=2',
        '--tgt-unroll=2',
        aliveRawLl,
        aliveOptLl,
      ],
      { timeout: 60_000 }
    );
  }
  const aliveSound =
    aliveRes.status === 0 && aliveRes.stdout.includes('Transformation seems to be correct!');
  assert(
    aliveSound,
    `Alive2 v21.0 failed on ${task.id}:\n${aliveRes.stdout}\n${aliveRes.stderr}`
  );

  // 4. llc -O3 x86_64 ELF .o
  const llcRes = runCmd(`${LLVM21_BIN}/llc`, ['-O3', '-filetype=obj', o3Ll, '-o', objPath]);
  assert(llcRes.status === 0, `llc failed:\n${llcRes.stderr}`);

  // 5. Link & execute live on test vectors
  const cPath = path.join(work, 'harness.c');
  const binPath = path.join(work, 'test_bin');
  const execResults = [];

  if (!task.iterateIdx) {
    const vectors = [
      [0n, 0n],
      [1n, 2n],
      [7n, -3n],
      [100n, 5n],
      [-42n, 19n],
    ];
    fs.writeFileSync(
      cPath,
      `#include <stdint.h>
#include <stdio.h>
extern int64_t ${task.fnName}(int64_t a, int64_t b);
int main(void) {
  int64_t vs[5][2] = {{0,0},{1,2},{7,-3},{100,5},{-42,19}};
  for (int i = 0; i < 5; ++i) {
    printf("%lld\\n", (long long)${task.fnName}(vs[i][0], vs[i][1]));
  }
  return 0;
}
`
    );
    const cc = runCmd(CLANG_BIN, ['-O2', cPath, objPath, '-o', binPath]);
    assert(cc.status === 0, `clang link failed:\n${cc.stderr}`);
    const run = runCmd(binPath, []);
    assert(run.status === 0, `native test_bin failed:\n${run.stderr}`);
    const gotLines = run.stdout.trim().split('\n').map((s) => BigInt(s.trim()));
    assert(gotLines.length === vectors.length, 'wrong output vector count');
    for (let i = 0; i < vectors.length; ++i) {
      const [a, b] = vectors[i];
      const exp = evalScalarSsa(ssaSource, { '%a': a, '%b': b });
      const targetFormula = toI64(toI64(a + toI64(b * 26n)) * 65536n);
      assert(
        gotLines[i] === exp,
        `native mismatch on (${a},${b}): got ${gotLines[i]} != exp ${exp}`
      );
      assert(
        gotLines[i] === targetFormula,
        `rwkv_poly target formula mismatch on (${a},${b}): got ${gotLines[i]} != target ${targetFormula}`
      );
      execResults.push({ a: a.toString(), b: b.toString(), out: gotLines[i].toString() });
    }
  } else {
    assert(
      art.llvm_x86_64_ir.includes('ptr noalias noundef align 8 %buf_0'),
      'missing noalias on %buf_0'
    );
    assert(art.llvm_x86_64_ir.includes('!llvm.loop !0'), 'missing !llvm.loop metadata');
    const initBuf = [0n, 1n, -2n, 10n, 42n, -7n, 100n, 255n];
    const exp = evalBufLoopSsa(ssaSource, initBuf);
    fs.writeFileSync(
      cPath,
      `#include <stdint.h>
#include <stdio.h>
extern int64_t ${task.fnName}(int64_t* buf, int64_t n);
int main(void) {
  int64_t b[8] = {0, 1, -2, 10, 42, -7, 100, 255};
  int64_t r = ${task.fnName}(b, 8);
  printf("%lld", (long long)r);
  for (int i = 0; i < 8; ++i) printf(" %lld", (long long)b[i]);
  printf("\\n");
  return 0;
}
`
    );
    const cc = runCmd(CLANG_BIN, ['-O2', cPath, objPath, '-o', binPath]);
    assert(cc.status === 0, `clang link failed:\n${cc.stderr}`);
    const run = runCmd(binPath, []);
    assert(run.status === 0, `native test_bin failed:\n${run.stderr}`);
    const parts = run.stdout.trim().split(/\s+/).map((s) => BigInt(s));
    assert(parts.length === 9, 'expected ret + 8 buffer elements');
    assert(parts[0] === exp.retVal, `ret mismatch: got ${parts[0]} != exp ${exp.retVal}`);
    for (let i = 0; i < 8; ++i) {
      const targetElem = toI64(toI64(initBuf[i] * 3n) + 7n);
      assert(
        parts[i + 1] === exp.bufOut[i],
        `buf[${i}] mismatch: got ${parts[i + 1]} != exp ${exp.bufOut[i]}`
      );
      assert(
        parts[i + 1] === targetElem,
        `rwkv_buf_scale target formula mismatch at [${i}]: got ${parts[i + 1]} != target ${targetElem}`
      );
    }
    execResults.push({
      ret: parts[0].toString(),
      buf_in: initBuf.map((x) => x.toString()),
      buf_out: parts.slice(1).map((x) => x.toString()),
    });
  }

  return {
    lower_passed: true,
    alpha_normalized_blake3: art.alpha_normalized_blake3,
    ngraph_ir_elaborated: Boolean(art.ngraph_ir_elaboration),
    affine_proven_disjoint: art.affine_cert.proven_disjoint_buffers,
    llvm_audit_passed: art.llvm_audit.passed,
    alive2_self_refinement: 'sound',
    alive2_scope: aliveScope,
    elf_obj_bytes: fs.statSync(objPath).size,
    native_exec_verified: true,
    vectors: execResults,
  };
}

// ---------------------------------------------------------------------------
// Main
// ---------------------------------------------------------------------------
async function main() {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble_hw30_'));
  let session = null;
  try {
    console.log('=== GPU-HW-30: Closed-Loop Live Constrained noble-ssa/0 on Real 1.5B RWKV-7 (GB10) ===');

    // 1. Emit PTX + interactive C runner via CLI subcommand `emit-rwkv7-constrained`
    const emitDir = path.join(tmpDir, 'emit');
    const emitRes = runCmd(LOWER_BIN, ['emit-rwkv7-constrained', '--out-dir', emitDir]);
    assert(
      emitRes.status === 0,
      `emit-rwkv7-constrained failed:\n${emitRes.stdout}\n${emitRes.stderr}`
    );
    const emitJson = JSON.parse(emitRes.stdout);
    assert(emitJson.kernel_names.length === 15, `expected 15 kernels, got ${emitJson.kernel_names.length}`);
    assert(
      emitJson.kernel_names.includes('noble_apply_logit_mask_f32'),
      'missing noble_apply_logit_mask_f32 kernel'
    );
    console.log(
      `  [1/5] Emitted 15 PTX 8.0 kernels (ptx_blake3=${emitJson.ptx_blake3.slice(0, 16)}...) + interactive C runner`
    );

    // 2. Deploy to spark-e442:/tmp/noble_hw30_constrained, compile C runner, fetch real tokenizer.json
    assert(
      runCmd('ssh', [SPARK_HOST, `mkdir -p ${REMOTE_DIR}`]).status === 0,
      'ssh mkdir on spark-e442 failed'
    );
    assert(
      runCmd('scp', [
        '-q',
        emitJson.ptx_path,
        emitJson.runner_c_path,
        `${SPARK_HOST}:${REMOTE_DIR}/`,
      ]).status === 0,
      'scp to spark-e442 failed'
    );
    const compileRes = runCmd('ssh', [
      SPARK_HOST,
      `${SPARK_GCC} -O3 ${REMOTE_DIR}/rwkv7_constrained_runner.c -lm -ldl -o ${REMOTE_DIR}/rwkv7_constrained_runner`,
    ]);
    assert(
      compileRes.status === 0,
      `gcc compile on spark-e442 failed:\n${compileRes.stdout}\n${compileRes.stderr}`
    );

    const localTokPath = path.join(tmpDir, 'tokenizer.json');
    assert(
      runCmd('scp', ['-q', `${SPARK_HOST}:${MODEL_DIR}/tokenizer.json`, localTokPath]).status === 0,
      'scp tokenizer.json from spark-e442 failed'
    );
    const tokenizer = loadTokenizer(localTokPath);
    assert(tokenizer.vocabSize === VOCAB_SIZE, `expected 65536 vocab, got ${tokenizer.vocabSize}`);
    console.log(
      `  [2/5] Compiled runner on ${SPARK_HOST}:${REMOTE_DIR} and loaded real ${tokenizer.vocabSize}-vocab tokenizer.json`
    );

    // 3. Launch persistent interactive 1.5B RWKV-7 GB10 session over SSH stdio
    const child = spawn(
      'ssh',
      [
        '-T',
        SPARK_HOST,
        `${REMOTE_DIR}/rwkv7_constrained_runner ${REMOTE_DIR}/rwkv7_constrained_noble.ptx ${MODEL_DIR}/model.safetensors`,
      ],
      { stdio: ['pipe', 'pipe', 'pipe'] }
    );
    session = new Gb10RunnerSession(child);
    const ready = await session.nextJson();
    assert(ready.event === 'ready', `expected ready event, got ${JSON.stringify(ready)}`);
    assert(ready.kernels === 15 && ready.vocab_size === VOCAB_SIZE, 'runner metadata mismatch');

    const selftest = await session.send('SELFTEST_MASK');
    assert(
      selftest.event === 'selftest_mask' && selftest.passed === true,
      `on-GPU SELFTEST_MASK failed: ${JSON.stringify(selftest)}`
    );
    console.log(
      `  [3/5] Live ${ready.device}: loaded ${(ready.weights_bytes / 1e9).toFixed(2)} GB BF16 weights in ${ready.load_ms}ms; on-GPU SELFTEST_MASK PASS (unmasked=${selftest.unmasked_id} -> masked=${selftest.masked_id}, disallowed=${selftest.disallowed_logit})`
    );

    // 4. Define TWO real noble-ssa/0 synthesis tasks
    const tasks = [
      {
        id: 'rwkv_poly',
        fnName: 'rwkv_poly',
        params: [
          ['%a', 'i64'],
          ['%b', 'i64'],
        ],
        returnTy: 'i64',
        iterateIdx: null,
        grammarVocab: [
          '%t0',
          '%t1',
          '%out',
          '%a',
          '%b',
          '=',
          'i64.mul',
          'i64.add',
          'i64.sub',
          'f64.add',
          'buf.load',
          'buf.store',
          '26',
          '65536',
          'ret',
          '<EOS>',
        ],
        fnHeader: 'fn rwkv_poly(%a: i64, %b: i64) -> i64 {\n',
        prompt:
          'Task: Implement rwkv_poly(%a: i64, %b: i64) -> i64 in noble-ssa/0 SSA form.\n' +
          'Steps: multiply %b by 26 into %t0, add %a and %t0 into %t1, multiply %t1 by 65536 into %out, then return %out.\n' +
          'fn rwkv_poly(%a: i64, %b: i64) -> i64 {\n',
      },
      {
        id: 'rwkv_buf_scale',
        fnName: 'rwkv_buf_scale',
        params: [
          ['%b0', 'buffer'],
          ['%n', 'i64'],
        ],
        returnTy: 'i64',
        iterateIdx: '%i',
        grammarVocab: [
          '%x',
          '%t0',
          '%t1',
          '%b0',
          '%n',
          '%i',
          '=',
          'buf.load',
          'buf.store',
          'i64.mul',
          'i64.add',
          'i64.sub',
          'f64.add',
          '3',
          '7',
          'ret',
          '<EOS>',
        ],
        fnHeader: 'fn rwkv_buf_scale(buf %b0, %n: i64) -> i64 {\n  iterate %n (%i) {\n',
        prompt:
          'Task: Complete the loop body of rwkv_buf_scale(buf %b0, %n: i64) -> i64 in noble-ssa/0 SSA form.\n' +
          'Steps: load %b0 at %i into %x using buf.load, compute %t0 using i64.mul on %x and 3, compute %t1 using i64.add on %t0 and 7, store %t1 to %b0 at %i using buf.store, then return %n.\n' +
          'fn rwkv_buf_scale(buf %b0, %n: i64) -> i64 {\n' +
          '  iterate %n (%i) {\n',
      },
    ];

    const taskReports = [];
    for (const task of tasks) {
      const promptIds = tokenizer.encodeText(task.prompt);

      // (a) Unconstrained baseline on GB10
      const unc = await runUnconstrained(session, promptIds, 44, tokenizer);
      const uncCandidate = `${task.fnHeader}${unc.generated_text}`;
      const uncLower = runCmd(LOWER_BIN, [], {
        input: JSON.stringify({ mode: 'lower-noble-ssa', ssa_source: uncCandidate }),
      });
      const uncValid = uncLower.status === 0;
      const uncError = uncValid
        ? null
        : (JSON.parse(uncLower.stdout || '{"error":"lower failed"}').error || uncLower.stdout).slice(
            0,
            200
          );

      // (b) Constrained SSA-MASK-01 + GPU logit mask on GB10
      const con = await runConstrainedClosedLoop(session, task, promptIds, tokenizer);

      // (c) Full downstream compilation + Alive2 v21.0 + live x86_64 native execution
      const compiled = compileVerifyAndExecute(tmpDir, task, con.full_ssa_source);

      console.log(`  [4/5] Task ${task.id}:`);
      console.log(
        `        Unconstrained 1.5B RWKV-7 -> valid=${uncValid}${uncValid ? '' : ` (${uncError})`}`
      );
      console.log(
        `        SSA-MASK-01 GPU-Masked    -> valid=true (${con.bpe_token_count} BPE toks, ${con.mask_overrides} GPU mask overrides, avg mask kernel ${con.avg_gpu_mask_us}us, ${con.decode_tok_s} tok/s)`
      );
      console.log(
        `        Downstream LLVM21+Alive2  -> affine=${compiled.affine_proven_disjoint}, audit=${compiled.llvm_audit_passed}, alive2=${compiled.alive2_self_refinement}, native_exec=${compiled.native_exec_verified}`
      );
      console.log(`        Synthesized noble-ssa/0:\n${con.full_ssa_source.trim().split('\n').map((l) => '          ' + l).join('\n')}`);

      taskReports.push({
        id: task.id,
        fn_name: task.fnName,
        prompt_bpe_len: promptIds.length,
        unconstrained: {
          valid_noble_ssa: uncValid,
          lower_error: uncError,
          steps_count: unc.steps_count,
          generated_preview: unc.generated_text.slice(0, 200),
        },
        constrained: {
          valid_noble_ssa: true,
          bpe_token_count: con.bpe_token_count,
          grammar_token_count: con.grammar_tokens.length,
          mask_overrides: con.mask_overrides,
          mask_override_rate: con.mask_override_rate,
          avg_gpu_mask_us: con.avg_gpu_mask_us,
          decode_tok_s: con.decode_tok_s,
          synthesized_source: con.full_ssa_source,
          ssa_mask_checks_count: con.ssa_mask_checks.length,
          bpe_trace_sample: con.bpe_trace_sample,
        },
        downstream_verification: compiled,
      });
    }

    await session.close();
    session = null;

    // Require that constrained succeeded 2/2, BOTH unconstrained baselines failed/drifted,
    // and both constrained tasks had live GPU logit masking + Alive2 + native execution!
    assert(taskReports.length === 2, 'expected 2 synthesis tasks');
    for (const tr of taskReports) {
      assert(
        tr.unconstrained.valid_noble_ssa === false,
        `${tr.id} unconstrained baseline unexpectedly passed`
      );
      assert(tr.constrained.valid_noble_ssa === true, `${tr.id} constrained must be valid`);
      assert(tr.constrained.mask_overrides > 0, `${tr.id} must exercise GPU logit mask overrides`);
      assert(
        tr.downstream_verification.alive2_self_refinement === 'sound',
        `${tr.id} Alive2 must be sound`
      );
      assert(
        tr.downstream_verification.native_exec_verified === true,
        `${tr.id} native exec must pass`
      );
    }

    const report = {
      schema: 'noble-milestone-30/v1',
      status: 'pass',
      gpu_hw_30: {
        model_name: emitJson.model_name,
        device: ready.device,
        weights_bytes: ready.weights_bytes,
        load_ms: ready.load_ms,
        vocab_size: VOCAB_SIZE,
        mask_words_u32: MASK_WORDS,
        kernel_count: emitJson.kernel_names.length,
        ptx_blake3: emitJson.ptx_blake3,
        runner_c_blake3: emitJson.runner_c_blake3,
        gpu_mask_selftest: selftest,
        tasks: taskReports,
      },
    };

    const outArgIdx = process.argv.indexOf('--out');
    if (outArgIdx >= 0 && process.argv[outArgIdx + 1]) {
      fs.writeFileSync(process.argv[outArgIdx + 1], JSON.stringify(report, null, 2));
    }
    console.log('\n=== GPU-HW-30 CLOSED-LOOP CONSTRAINED GENERATION PASSED ===');
    console.log(JSON.stringify(report, null, 2));
  } finally {
    if (session) await session.close();
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

await main();
