#!/usr/bin/env bun
/**
 * GPU-HW-42C: Strictly Neutral Non-Hinted 4-Condition Ablation + Non-LLM Enumerative Baseline
 * on Live NVIDIA GB10 (`spark-e442`).
 *
 * Addresses Audit Defect 3:
 * - 6 unseen, strictly non-hinted tasks (pure mathematical specification ONLY — NO algebraic
 *   rewrite hints, NO step-by-step instructions, NO solution templates).
 * - Equal BPE token budget (64 BPE tokens) across 3 LLM conditions on real 3.05 GB
 *   `RWKV7-G1j-1.5B-20260831` running on live NVIDIA GB10 (`spark-e442`):
 *     1. `unconstrained_rwkv7_1b5`: raw greedy `STEP_FREE` decoding (NEVER asserts failure!)
 *     2. `syntax_only_rwkv7_1b5`: context-free SSA grammar masking ONLY (no scope/type/linearity)
 *     3. `ssa_mask_01_rwkv7_1b5`: full `SSA-MASK-01` scope + type + linearity GPU logit masking
 * - Head-to-head against a 4th condition:
 *     4. `enumerative_baseline`: non-LLM bottom-up observational-equivalence (OE) enumerative
 *        synthesizer over the EXACT same small grammar & constant pool, scored by the EXACT same
 *        `lower-noble-ssa` + Alive2 v21.0 + native x86_64 verifier and timed end-to-end.
 * - Retains EVERY attempt (successes, failures, error classes, exact generated text, Alive2
 *   verdict, native execution verdict, useful tok/s, wall-clock cost, verified programs/sec) and
 *   writes an immutable provenance-tagged receipt JSON.
 */

import { spawn, spawnSync } from 'node:child_process';
import crypto from 'node:crypto';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { performance } from 'node:perf_hooks';
import readline from 'node:readline';

const WORKSPACE = path.resolve(import.meta.dir, '../..');
const TARGET_DIR = process.env.CARGO_TARGET_DIR || '/home/brittonr/.cargo-target';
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
const REMOTE_DIR = '/tmp/noble_hw42c_neutral';
const MODEL_DIR = '/home/brittonr/rwkv-clm-data/models/hf/fla-hub/RWKV7-G1j-1.5B-20260831';
const VOCAB_SIZE = 65536;
const BPE_BUDGET = 64;

const STANDARD_OPS = [
  'i64.add',
  'i64.sub',
  'i64.mul',
  'i64.shl',
  'i64.shr',
  'i64.neg',
  'i64.xor',
  'i64.lt',
  'f64.add',
  'buf.load',
];

const OP_ARITY = {
  'i64.add': 2,
  'i64.sub': 2,
  'i64.mul': 2,
  'i64.shl': 2,
  'i64.shr': 2,
  'i64.neg': 1,
  'i64.xor': 2,
  'i64.lt': 2,
  'f64.add': 2,
  'buf.load': 2,
  'buf.store': 3,
};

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

// ---------------------------------------------------------------------------
// Interactive GB10 Runner Session over SSH stdio (`rwkv7_constrained_runner`)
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
          new Error(`GB10 runner exited unexpectedly (code=${code}): ${this.stderrChunks.join('')}`)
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
      throw new Error(`GB10 runner error: ${resp.error}`);
    }
    return resp;
  }

  async close() {
    if (!this.closed) {
      try {
        await this.send('QUIT');
      } catch {
        // ignore
      }
    }
    this.rl.close();
    this.child.kill();
  }
}

// ---------------------------------------------------------------------------
// 6 Unseen Strictly Non-Hinted Tasks (Pure Mathematical Specification ONLY)
// ---------------------------------------------------------------------------
function toI64(x) {
  return BigInt.asIntN(64, BigInt(x));
}

function buildNeutralTasks() {
  const mkPrompt = (spec, fnHeader) =>
    `Language: noble-ssa/0\nSpecification: ${spec}\n${fnHeader}`;

  const tasks = [
    {
      id: 't1_affine_shift',
      fnName: 't1_affine_shift',
      kind: 'scalar2',
      spec: 'Compute (a + b * 12) * 1024 for 64-bit signed integers a, b.',
      fnHeader: 'fn t1_affine_shift(%a: i64, %b: i64) -> i64 {\n',
      openBracesInHeader: 1,
      params: [
        ['%a', 'i64'],
        ['%b', 'i64'],
      ],
      returnTy: 'i64',
      iterateIdx: null,
      yieldLoop: false,
      tempVars: ['%t0', '%t1', '%t2', '%t3', '%out'],
      constants: ['0', '1', '2', '12', '1024'],
      aliveFlags: [],
      refSsa: `fn t1_affine_shift(%a: i64, %b: i64) -> i64 {
  %t0 = i64.mul %b, 12
  %t1 = i64.add %a, %t0
  %out = i64.mul %t1, 1024
  ret %out
}
`,
      evalExpected: (a, b) => toI64((toI64(a) + toI64(b) * 12n) * 1024n),
      testVectors: [
        [0n, 0n],
        [1n, 2n],
        [-7n, 3n],
        [100n, -5n],
        [-42n, 19n],
        [12345n, -6789n],
      ],
    },
    {
      id: 't2_diff_sq',
      fnName: 't2_diff_sq',
      kind: 'scalar2',
      spec: 'Compute (a + b) * (a - b) for 64-bit signed integers a, b.',
      fnHeader: 'fn t2_diff_sq(%a: i64, %b: i64) -> i64 {\n',
      openBracesInHeader: 1,
      params: [
        ['%a', 'i64'],
        ['%b', 'i64'],
      ],
      returnTy: 'i64',
      iterateIdx: null,
      yieldLoop: false,
      tempVars: ['%t0', '%t1', '%t2', '%t3', '%out'],
      constants: ['0', '1', '2'],
      aliveFlags: [],
      refSsa: `fn t2_diff_sq(%a: i64, %b: i64) -> i64 {
  %t0 = i64.add %a, %b
  %t1 = i64.sub %a, %b
  %out = i64.mul %t0, %t1
  ret %out
}
`,
      evalExpected: (a, b) => toI64((toI64(a) + toI64(b)) * (toI64(a) - toI64(b))),
      testVectors: [
        [0n, 0n],
        [5n, 3n],
        [3n, 5n],
        [-7n, 4n],
        [1000n, 999n],
        [-13n, -29n],
      ],
    },
    {
      id: 't3_piecewise_abs',
      fnName: 't3_piecewise_abs',
      kind: 'scalar1',
      spec: 'Compute if x < 0 then -x else x for 64-bit signed integer x.',
      fnHeader: 'fn t3_piecewise_abs(%x: i64) -> i64 {\n',
      openBracesInHeader: 1,
      params: [['%x', 'i64']],
      returnTy: 'i64',
      iterateIdx: null,
      yieldLoop: false,
      tempVars: ['%t0', '%t1', '%t2', '%t3', '%out'],
      constants: ['0', '1', '2'],
      aliveFlags: [],
      refSsa: `fn t3_piecewise_abs(%x: i64) -> i64 {
  %c = i64.lt %x, 0
  %out = if %c {
    %nx = i64.neg %x
    yield %nx
  } else {
    yield %x
  }
  ret %out
}
`,
      evalExpected: (x) => {
        const vx = toI64(x);
        return vx < 0n ? toI64(-vx) : vx;
      },
      testVectors: [[0n], [1n], [-1n], [42n], [-42n], [1000000n], [-987654321n]],
    },
    {
      id: 't4_bounded_sum',
      fnName: 't4_bounded_sum',
      kind: 'loop_sum',
      spec: 'Compute sum_{i=0}^{n-1} (i * 3 + 1) for 64-bit signed integer n.',
      fnHeader: 'fn t4_bounded_sum(%n: i64) -> i64 {\n  %out = iterate %n (%i, %acc = 0) {\n',
      openBracesInHeader: 2,
      params: [
        ['%n', 'i64'],
        ['%i', 'i64'],
        ['%acc', 'i64'],
      ],
      returnTy: 'i64',
      iterateIdx: null,
      yieldLoop: true,
      tempVars: ['%t0', '%t1', '%t2', '%t3', '%next'],
      constants: ['0', '1', '2', '3'],
      aliveFlags: ['--src-unroll=4', '--tgt-unroll=4'],
      refSsa: `fn t4_bounded_sum(%n: i64) -> i64 {
  %out = iterate %n (%i, %acc = 0) {
    %t0 = i64.mul %i, 3
    %t1 = i64.add %t0, 1
    %next = i64.add %acc, %t1
    yield %next
  }
  ret %out
}
`,
      evalExpected: (n) => {
        let acc = 0n;
        const vn = Number(n);
        for (let i = 0; i < vn; ++i) {
          acc = toI64(acc + toI64(BigInt(i) * 3n + 1n));
        }
        return acc;
      },
      // Body spec for enumerator: next_acc(n, i, acc) = acc + i * 3 + 1
      evalLoopStepExpected: (_n, i, acc) => toI64(toI64(acc) + toI64(toI64(i) * 3n + 1n)),
      loopStepVectors: [
        [5n, 0n, 0n],
        [5n, 1n, 1n],
        [5n, 2n, 5n],
        [10n, 3n, 12n],
        [10n, 7n, -4n],
        [20n, 11n, 100n],
      ],
      testVectors: [[0n], [1n], [2n], [5n], [10n], [50n]],
    },
    {
      id: 't5_buf_scale_bias',
      fnName: 't5_buf_scale_bias',
      kind: 'buf_loop',
      spec: 'For i in 0..n, update b0[i] = b0[i] * 5 + 3, then return n.',
      fnHeader: 'fn t5_buf_scale_bias(buf %b0, %n: i64) -> i64 {\n  iterate %n (%i) {\n',
      openBracesInHeader: 2,
      params: [
        ['%b0', 'buffer'],
        ['%n', 'i64'],
      ],
      returnTy: 'i64',
      iterateIdx: '%i',
      yieldLoop: false,
      tempVars: ['%x', '%t0', '%t1', '%t2', '%t3'],
      constants: ['0', '1', '2', '3', '5'],
      aliveFlags: ['--src-unroll=2', '--tgt-unroll=2'],
      refSsa: `fn t5_buf_scale_bias(buf %b0, %n: i64) -> i64 {
  iterate %n (%i) {
    %x = buf.load %b0, %i
    %t0 = i64.mul %x, 5
    %t1 = i64.add %t0, 3
    buf.store %b0, %i, %t1
  }
  ret %n
}
`,
      evalBufElemExpected: (x) => toI64(toI64(x) * 5n + 3n),
      bufStepVectors: [
        [0n, 4n, 0n],
        [1n, 4n, 1n],
        [-2n, 4n, 2n],
        [7n, 4n, 3n],
        [42n, 10n, 5n],
        [-100n, 10n, 9n],
      ],
      testVectors: [[], [0n], [1n, -2n, 7n, 10n], [-100n, 0n, 42n, -1n, 9n]],
    },
    {
      id: 't6_poly_quad',
      fnName: 't6_poly_quad',
      kind: 'scalar1',
      spec: 'Compute x * x + 4 * x + 4 for 64-bit signed integer x.',
      fnHeader: 'fn t6_poly_quad(%x: i64) -> i64 {\n',
      openBracesInHeader: 1,
      params: [['%x', 'i64']],
      returnTy: 'i64',
      iterateIdx: null,
      yieldLoop: false,
      tempVars: ['%t0', '%t1', '%t2', '%t3', '%out'],
      constants: ['0', '1', '2', '4'],
      aliveFlags: [],
      refSsa: `fn t6_poly_quad(%x: i64) -> i64 {
  %t0 = i64.mul %x, %x
  %t1 = i64.mul %x, 4
  %t2 = i64.add %t0, %t1
  %out = i64.add %t2, 4
  ret %out
}
`,
      evalExpected: (x) => {
        const vx = toI64(x);
        return toI64(vx * vx + 4n * vx + 4n);
      },
      testVectors: [[0n], [1n], [-1n], [-2n], [5n], [-7n], [100n]],
    },
  ];

  return tasks.map((t) => {
    const paramNames = t.params.map(([name]) => name);
    if (t.iterateIdx && !paramNames.includes(t.iterateIdx)) paramNames.push(t.iterateIdx);
    const allVars = [...t.tempVars, ...paramNames];
    const grammarVocab = [
      ...allVars,
      '=',
      ...STANDARD_OPS,
      'buf.store',
      ...t.constants,
      'ret',
      '<EOS>',
    ];
    return {
      ...t,
      allVars,
      grammarVocab,
      prompt: mkPrompt(t.spec, t.fnHeader),
    };
  });
}

// ---------------------------------------------------------------------------
// Surface Formatting & BPE Prefix-Trie (shared by Syntax-only & SSA-MASK-01)
// ---------------------------------------------------------------------------
function surfaceForGrammarToken(phase, tok, task) {
  const inBodyIndent = task.iterateIdx || task.yieldLoop ? '    ' : '  ';
  if (phase === 'ExpectStmtStart') {
    if (tok === 'ret') {
      if (task.yieldLoop) return '    yield';
      if (task.iterateIdx) return '  }\n  ret';
      return '  ret';
    }
    return `${inBodyIndent}${tok}`;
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
    if (task.yieldLoop) return ` ${tok}\n  }\n  ret %out\n}`;
    return ` ${tok}\n}`;
  }
  throw new Error(`unexpected SSA phase: ${JSON.stringify(phase)}`);
}

function buildBpePrefixTrie(phase, legalTokens, task, tokenizer) {
  const root = { children: new Map(), leaf: null };
  for (const gtok of legalTokens) {
    const surface = surfaceForGrammarToken(phase, gtok, task);
    const ids = tokenizer.encodeText(surface);
    assert(ids.length > 0, `empty BPE encoding for ${JSON.stringify(surface)}`);
    let cur = root;
    for (const id of ids) {
      assert(
        cur.leaf === null,
        `prefix collision in BPE trie on ${gtok} (${JSON.stringify(surface)})`
      );
      if (!cur.children.has(id)) {
        cur.children.set(id, { children: new Map(), leaf: null });
      }
      cur = cur.children.get(id);
    }
    assert(
      cur.children.size === 0 && cur.leaf === null,
      `non-prefix-free BPE trie collision on ${gtok} (${JSON.stringify(surface)})`
    );
    cur.leaf = { grammarToken: gtok, surface, ids };
  }
  return root;
}

// ---------------------------------------------------------------------------
// Condition 1: Unconstrained 1.5B RWKV-7 (equal 64-BPE-token budget, NO forced failure!)
// ---------------------------------------------------------------------------
async function runConditionUnconstrained(session, task, promptIds, tokenizer) {
  const t0 = performance.now();
  const pre = await session.send(`PREFILL ${promptIds.length} ${promptIds.join(' ')}`);
  const ids = [];
  let gpuStepMs = 0;
  let closedFn = false;

  for (let s = 0; s < BPE_BUDGET; ++s) {
    const st = await session.send('STEP_FREE');
    ids.push(st.chosen_id);
    gpuStepMs += st.step_ms;
    const text = tokenizer.decodeIds(ids);
    let depth = task.openBracesInHeader;
    for (const ch of text) {
      if (ch === '{') depth += 1;
      else if (ch === '}') depth -= 1;
      if (depth <= 0) {
        closedFn = true;
        break;
      }
    }
    if (closedFn) break;
  }

  const decodeWallMs = performance.now() - t0;
  const generatedText = tokenizer.decodeIds(ids);
  return {
    condition: 'unconstrained_rwkv7_1b5',
    prefill_ms: pre.prefill_ms,
    gpu_step_ms: Number(gpuStepMs.toFixed(2)),
    decode_wall_ms: Number(decodeWallMs.toFixed(2)),
    bpe_token_count: ids.length,
    budget_exhausted: !closedFn && ids.length >= BPE_BUDGET,
    mask_overrides: 0,
    avg_gpu_mask_us: 0,
    useful_code_tok_s: Number(((ids.length * 1000) / Math.max(1e-3, gpuStepMs)).toFixed(2)),
    generated_body: generatedText,
    full_ssa_source: `${task.fnHeader}${generatedText}`,
  };
}

// ---------------------------------------------------------------------------
// Condition 2: Syntax-Only Constrained 1.5B RWKV-7 (CFG grammar ONLY, no scope/type/linearity)
// ---------------------------------------------------------------------------
function syntaxOnlyNextLegal(phase, task) {
  if (phase === 'ExpectStmtStart') {
    return [...task.allVars, 'buf.store', 'ret'];
  }
  if (typeof phase === 'object' && phase.ExpectEq) {
    return ['='];
  }
  if (typeof phase === 'object' && phase.ExpectOp) {
    return [...STANDARD_OPS];
  }
  if (typeof phase === 'object' && (phase.ExpectArg || phase.ExpectStmtOpArg)) {
    return [...task.allVars, ...task.constants];
  }
  if (phase === 'ExpectRetArg') {
    return [...task.allVars];
  }
  return [];
}

function syntaxOnlyStepPhase(phase, tok) {
  if (phase === 'ExpectStmtStart') {
    if (tok === 'ret') return 'ExpectRetArg';
    if (tok === 'buf.store') {
      return {
        ExpectStmtOpArg: { op: 'buf.store', expected: ['any', 'any', 'any'], chosen: [] },
      };
    }
    return { ExpectEq: { lhs: tok } };
  }
  if (typeof phase === 'object' && phase.ExpectEq) {
    return { ExpectOp: { lhs: phase.ExpectEq.lhs } };
  }
  if (typeof phase === 'object' && phase.ExpectOp) {
    const arity = OP_ARITY[tok] ?? 2;
    return {
      ExpectArg: {
        lhs: phase.ExpectOp.lhs,
        op: tok,
        expected: new Array(arity).fill('any'),
        chosen: [],
      },
    };
  }
  if (typeof phase === 'object' && phase.ExpectArg) {
    const nextChosen = [...phase.ExpectArg.chosen, tok];
    if (nextChosen.length >= phase.ExpectArg.expected.length) return 'ExpectStmtStart';
    return { ExpectArg: { ...phase.ExpectArg, chosen: nextChosen } };
  }
  if (typeof phase === 'object' && phase.ExpectStmtOpArg) {
    const nextChosen = [...phase.ExpectStmtOpArg.chosen, tok];
    if (nextChosen.length >= phase.ExpectStmtOpArg.expected.length) return 'ExpectStmtStart';
    return { ExpectStmtOpArg: { ...phase.ExpectStmtOpArg, chosen: nextChosen } };
  }
  if (phase === 'ExpectRetArg') {
    return 'Done';
  }
  return 'Done';
}

async function runConditionSyntaxOnly(session, task, promptIds, tokenizer) {
  const t0 = performance.now();
  const pre = await session.send(`PREFILL ${promptIds.length} ${promptIds.join(' ')}`);
  let phase = 'ExpectStmtStart';
  const grammarTokens = [];
  const bpeIds = [];
  let generatedBody = '';
  let gpuStepMs = 0;
  let totalMaskUs = 0;
  let overrides = 0;

  while (phase !== 'Done' && bpeIds.length < BPE_BUDGET) {
    const legalGrammar = syntaxOnlyNextLegal(phase, task);
    const trie = buildBpePrefixTrie(phase, legalGrammar, task, tokenizer);
    let node = trie;
    let hitBudget = false;
    while (node.leaf === null) {
      if (bpeIds.length >= BPE_BUDGET) {
        hitBudget = true;
        break;
      }
      const allowedIds = Array.from(node.children.keys()).sort((a, b) => a - b);
      const stepResp = await session.send(`STEP_ALLOW ${allowedIds.length} ${allowedIds.join(' ')}`);
      assert(
        node.children.has(stepResp.chosen_id),
        `syntax-only runner chose disallowed BPE id ${stepResp.chosen_id}`
      );
      bpeIds.push(stepResp.chosen_id);
      gpuStepMs += stepResp.step_ms;
      totalMaskUs += stepResp.mask_us;
      if (stepResp.mask_override) overrides += 1;
      node = node.children.get(stepResp.chosen_id);
    }
    if (hitBudget) {
      generatedBody = tokenizer.decodeIds(bpeIds);
      break;
    }
    grammarTokens.push(node.leaf.grammarToken);
    generatedBody += node.leaf.surface;
    phase = syntaxOnlyStepPhase(phase, node.leaf.grammarToken);
  }

  const decodeWallMs = performance.now() - t0;
  const completed = phase === 'Done';
  if (completed) {
    assert(
      tokenizer.decodeIds(bpeIds) === generatedBody,
      `syntax-only BPE decode mismatch on ${task.id}`
    );
  }
  return {
    condition: 'syntax_only_rwkv7_1b5',
    prefill_ms: pre.prefill_ms,
    gpu_step_ms: Number(gpuStepMs.toFixed(2)),
    decode_wall_ms: Number(decodeWallMs.toFixed(2)),
    bpe_token_count: bpeIds.length,
    grammar_token_count: grammarTokens.length,
    budget_exhausted: !completed,
    mask_overrides: overrides,
    avg_gpu_mask_us: Number((totalMaskUs / Math.max(1, bpeIds.length)).toFixed(1)),
    useful_code_tok_s: Number(((bpeIds.length * 1000) / Math.max(1e-3, gpuStepMs)).toFixed(2)),
    generated_body: generatedBody,
    full_ssa_source: `${task.fnHeader}${generatedBody}${completed ? '\n' : ''}`,
  };
}

// ---------------------------------------------------------------------------
// Condition 3: Scope + Type + Linearity (`SSA-MASK-01`) Constrained 1.5B RWKV-7
// ---------------------------------------------------------------------------
async function runConditionSsaMask01(session, task, promptIds, tokenizer) {
  const t0 = performance.now();
  const pre = await session.send(`PREFILL ${promptIds.length} ${promptIds.join(' ')}`);
  const grammarTokens = [];
  const bpeIds = [];
  let generatedBody = '';
  let gpuStepMs = 0;
  let hostStepperMs = 0;
  let totalMaskUs = 0;
  let overrides = 0;
  let completed = false;

  while (bpeIds.length < BPE_BUDGET) {
    const stT0 = performance.now();
    const maskResp = runJson(STEPPER_BIN, {
      mode: 'mask-ssa-batch',
      params: task.params,
      return_ty: task.returnTy,
      iterate_idx: task.iterateIdx,
      prefixes: [grammarTokens],
      vocab: task.grammarVocab,
      max_steps: 64,
    });
    hostStepperMs += performance.now() - stT0;
    assert(
      maskResp.prefix_errors[0].error === null,
      `SSA-MASK-01 rejected prefix on ${task.id}: ${maskResp.prefix_errors[0].error}`
    );
    const phase = maskResp.phases[0];
    if (phase === 'Done') {
      completed = true;
      break;
    }
    const maskBools = maskResp.masks[0];
    const legalGrammar = task.grammarVocab.filter((_, idx) => maskBools[idx]);
    assert(legalGrammar.length > 0, `empty SSA-MASK-01 legal set on ${task.id}`);

    const trie = buildBpePrefixTrie(phase, legalGrammar, task, tokenizer);
    let node = trie;
    let hitBudget = false;
    while (node.leaf === null) {
      if (bpeIds.length >= BPE_BUDGET) {
        hitBudget = true;
        break;
      }
      const allowedIds = Array.from(node.children.keys()).sort((a, b) => a - b);
      const stepResp = await session.send(`STEP_ALLOW ${allowedIds.length} ${allowedIds.join(' ')}`);
      assert(
        node.children.has(stepResp.chosen_id),
        `SSA-MASK-01 runner chose disallowed BPE id ${stepResp.chosen_id}`
      );
      bpeIds.push(stepResp.chosen_id);
      gpuStepMs += stepResp.step_ms;
      totalMaskUs += stepResp.mask_us;
      if (stepResp.mask_override) overrides += 1;
      node = node.children.get(stepResp.chosen_id);
    }
    if (hitBudget) {
      generatedBody = tokenizer.decodeIds(bpeIds);
      break;
    }
    grammarTokens.push(node.leaf.grammarToken);
    generatedBody += node.leaf.surface;
  }

  // Final check if we just finished `ExpectRetArg` right at BPE_BUDGET
  if (!completed && grammarTokens.length >= 2 && grammarTokens[grammarTokens.length - 2] === 'ret') {
    const maskResp = runJson(STEPPER_BIN, {
      mode: 'mask-ssa-batch',
      params: task.params,
      return_ty: task.returnTy,
      iterate_idx: task.iterateIdx,
      prefixes: [grammarTokens],
      vocab: task.grammarVocab,
      max_steps: 64,
    });
    if (maskResp.phases[0] === 'Done') completed = true;
  }

  const decodeWallMs = performance.now() - t0;
  if (completed) {
    assert(
      tokenizer.decodeIds(bpeIds) === generatedBody,
      `SSA-MASK-01 BPE decode mismatch on ${task.id}`
    );
  }
  return {
    condition: 'ssa_mask_01_rwkv7_1b5',
    prefill_ms: pre.prefill_ms,
    gpu_step_ms: Number(gpuStepMs.toFixed(2)),
    host_stepper_ms: Number(hostStepperMs.toFixed(2)),
    decode_wall_ms: Number(decodeWallMs.toFixed(2)),
    bpe_token_count: bpeIds.length,
    grammar_token_count: grammarTokens.length,
    budget_exhausted: !completed,
    mask_overrides: overrides,
    avg_gpu_mask_us: Number((totalMaskUs / Math.max(1, bpeIds.length)).toFixed(1)),
    useful_code_tok_s: Number(((bpeIds.length * 1000) / Math.max(1e-3, gpuStepMs)).toFixed(2)),
    generated_body: generatedBody,
    full_ssa_source: `${task.fnHeader}${generatedBody}${completed ? '\n' : ''}`,
  };
}

// ---------------------------------------------------------------------------
// Downstream Verifier: lower-noble-ssa -> Alive2 v21.0 vs ref -> LLVM21 native exec
// ---------------------------------------------------------------------------
function classifyError(budgetExhausted, lowerError, affineOk, aliveEquiv, nativeOk) {
  if (lowerError) {
    const e = lowerError.toLowerCase();
    if (e.includes('e_ssa_redef') || e.includes('already defined')) return 'E_SSA_REDEF';
    if (e.includes('e_ssa_undef') || e.includes('undefined ssa')) return 'E_SSA_UNDEF';
    if (
      e.includes('unknown buffer') ||
      e.includes('expected i64') ||
      e.includes('expected f64') ||
      e.includes('type mismatch')
    ) {
      return 'E_TYPE_MISMATCH';
    }
    if (e.includes('linear') || e.includes('consumed') || e.includes('escape')) {
      return 'E_LINEAR_VIOLATION';
    }
    if (
      budgetExhausted &&
      (e.includes('unexpected end of noble-ssa/0') || e.includes('block: none'))
    ) {
      return 'E_BUDGET_EXHAUSTED_INCOMPLETE';
    }
    if (
      e.includes('expected ') ||
      e.includes('unexpected ') ||
      e.includes('invalid operand') ||
      e.includes('unsupported ')
    ) {
      return 'E_PARSE_SYNTAX';
    }
    return budgetExhausted ? 'E_BUDGET_EXHAUSTED_INCOMPLETE' : 'E_OTHER_LOWER';
  }
  if (!affineOk) return 'E_LINEAR_VIOLATION';
  if (!aliveEquiv || !nativeOk) return 'E_SEMANTIC_MISMATCH';
  return 'NONE';
}

function stripNoaliasForAlive2(ir) {
  return ir.replace(/\bnoalias\s+/g, '').replace(/, !llvm\.loop !0/g, '');
}

function runNativeParityCheck(workDir, tag, task, objPath) {
  const cPath = path.join(workDir, `verify_${tag}.c`);
  const binPath = path.join(workDir, `verify_${tag}`);
  let cSrc = '';

  if (task.kind === 'scalar2') {
    const cases = task.testVectors
      .map(([a, b]) => `  {${a}LL, ${b}LL, ${task.evalExpected(a, b)}LL}`)
      .join(',\n');
    cSrc = `#include <stdint.h>
#include <stdio.h>
extern int64_t ${task.fnName}(int64_t, int64_t);
int main(void) {
  struct { int64_t a, b, exp; } vs[] = {\n${cases}\n  };
  for (int i = 0; i < ${task.testVectors.length}; ++i) {
    int64_t got = ${task.fnName}(vs[i].a, vs[i].b);
    if (got != vs[i].exp) {
      fprintf(stderr, "mismatch %d: got=%lld exp=%lld\\n", i, (long long)got, (long long)vs[i].exp);
      return 3;
    }
  }
  return 0;
}
`;
  } else if (task.kind === 'scalar1' || task.kind === 'loop_sum') {
    const cases = task.testVectors
      .map(([x]) => `  {${x}LL, ${task.evalExpected(x)}LL}`)
      .join(',\n');
    cSrc = `#include <stdint.h>
#include <stdio.h>
extern int64_t ${task.fnName}(int64_t);
int main(void) {
  struct { int64_t x, exp; } vs[] = {\n${cases}\n  };
  for (int i = 0; i < ${task.testVectors.length}; ++i) {
    int64_t got = ${task.fnName}(vs[i].x);
    if (got != vs[i].exp) {
      fprintf(stderr, "mismatch %d: got=%lld exp=%lld\\n", i, (long long)got, (long long)vs[i].exp);
      return 3;
    }
  }
  return 0;
}
`;
  } else if (task.kind === 'buf_loop') {
    const blocks = task.testVectors
      .map((arr, idx) => {
        const n = arr.length;
        if (n === 0) {
          return `  { int64_t dummy = 0; int64_t r = ${task.fnName}(&dummy, 0); if (r != 0) return 3; }`;
        }
        const init = arr.map((v) => `${v}LL`).join(', ');
        const exp = arr.map((v) => `${task.evalBufElemExpected(v)}LL`).join(', ');
        return `  {
    int64_t buf_${idx}[${n}] = {${init}};
    int64_t exp_${idx}[${n}] = {${exp}};
    int64_t r = ${task.fnName}(buf_${idx}, ${n});
    if (r != ${n}) { fprintf(stderr, "ret mismatch\\n"); return 3; }
    for (int j = 0; j < ${n}; ++j) {
      if (buf_${idx}[j] != exp_${idx}[j]) {
        fprintf(stderr, "buf mismatch %d[%d]: got=%lld exp=%lld\\n", ${idx}, j, (long long)buf_${idx}[j], (long long)exp_${idx}[j]);
        return 4;
      }
    }
  }`;
      })
      .join('\n');
    cSrc = `#include <stdint.h>
#include <stdio.h>
extern int64_t ${task.fnName}(int64_t*, int64_t);
int main(void) {\n${blocks}\n  return 0;\n}\n`;
  }

  fs.writeFileSync(cPath, cSrc);
  const linkRes = runCmd(CLANG_BIN, ['-O3', '-march=native', cPath, objPath, '-o', binPath]);
  if (linkRes.status !== 0) return { ok: false, error: linkRes.stderr.slice(0, 240) };
  const execRes = runCmd(binPath, [], { timeout: 10_000 });
  if (execRes.status !== 0) return { ok: false, error: execRes.stderr.slice(0, 240) };
  return { ok: true, error: null };
}

function verifyCandidate(workDir, tag, task, refAliveLl, ssaSource, budgetExhausted = false) {
  const t0 = performance.now();
  const lowRes = runCmd(LOWER_BIN, [], {
    input: JSON.stringify({ mode: 'lower-noble-ssa', ssa_source: ssaSource }),
  });

  if (lowRes.status !== 0) {
    let errText = lowRes.stderr || lowRes.stdout || 'lower-noble-ssa failed';
    try {
      const parsed = JSON.parse(lowRes.stdout);
      if (parsed.error) errText = parsed.error;
    } catch {
      // keep raw
    }
    errText = errText.trim().slice(0, 260);
    return {
      verify_ms: Number((performance.now() - t0).toFixed(2)),
      compiled_ok: false,
      lower_error: errText,
      affine_ok: false,
      llvm_audit_ok: false,
      alive2_verdict: 'not_run_compile_failed',
      alive2_equivalent: false,
      native_exec_verified: false,
      error_class: classifyError(budgetExhausted, errText, false, false, false),
    };
  }

  const art = JSON.parse(lowRes.stdout);
  const affineOk = art.affine_cert?.proven_disjoint_buffers === true;
  const auditOk = art.llvm_audit?.passed === true;
  const fnNameOk = art.fn_name === task.fnName;

  const rawLl = path.join(workDir, `${tag}_raw.ll`);
  const aliveCandLl = path.join(workDir, `${tag}_alive.ll`);
  fs.writeFileSync(rawLl, art.llvm_x86_64_ir);
  fs.writeFileSync(
    aliveCandLl,
    task.aliveFlags.length > 0 ? stripNoaliasForAlive2(art.llvm_x86_64_ir) : art.llvm_x86_64_ir
  );

  // Formal Alive2 v21.0 equivalence check vs reference spec!
  let aliveEquiv = false;
  let aliveVerdict = 'rejected';
  if (fnNameOk && affineOk && auditOk) {
    const aliveRes = runCmd(
      ALIVE2_BIN,
      ['--disable-poison-input', '--disable-undef-input', ...task.aliveFlags, refAliveLl, aliveCandLl],
      { timeout: 30_000 }
    );
    if (aliveRes.status === 0 && aliveRes.stdout.includes('Transformation seems to be correct!')) {
      aliveEquiv = true;
      aliveVerdict =
        task.aliveFlags.length > 0 ? 'proved_bounded_unroll' : 'proved_exact_acyclic';
    } else if (
      aliveRes.stdout.includes("Transformation doesn't verify!") ||
      aliveRes.stdout.includes('ERROR: Value mismatch') ||
      aliveRes.stdout.includes('ERROR: Memory mismatch') ||
      aliveRes.stdout.includes('ERROR: Mismatch in memory')
    ) {
      aliveVerdict = 'counterexample_found';
    } else {
      aliveVerdict = `failed_or_timeout: ${(aliveRes.stdout || aliveRes.stderr).trim().slice(0, 140)}`;
    }
  } else {
    aliveVerdict = `skipped_metadata_mismatch(fn=${art.fn_name},affine=${affineOk},audit=${auditOk})`;
  }

  // Native x86_64 compilation & test-vector check (run on ALL compiled candidates for honest diagnostics!)
  let nativeOk = false;
  let nativeErr = null;
  if (fnNameOk) {
    const o3Ll = path.join(workDir, `${tag}_o3.ll`);
    const objPath = path.join(workDir, `${tag}.o`);
    const optRes = runCmd(`${LLVM21_BIN}/opt`, ['-passes=default<O3>', '-S', rawLl, '-o', o3Ll]);
    const llcRes =
      optRes.status === 0
        ? runCmd(`${LLVM21_BIN}/llc`, ['-O3', '-mcpu=native', '-filetype=obj', o3Ll, '-o', objPath])
        : { status: 1, stderr: optRes.stderr };
    if (llcRes.status === 0) {
      const nat = runNativeParityCheck(workDir, tag, task, objPath);
      nativeOk = nat.ok;
      nativeErr = nat.error;
    } else {
      nativeErr = (llcRes.stderr || 'llc failed').slice(0, 200);
    }
  }

  return {
    verify_ms: Number((performance.now() - t0).toFixed(2)),
    compiled_ok: true,
    lower_error: null,
    alpha_normalized_blake3: art.alpha_normalized_blake3,
    affine_ok: affineOk,
    llvm_audit_ok: auditOk,
    alive2_verdict: aliveVerdict,
    alive2_equivalent: aliveEquiv,
    native_exec_verified: nativeOk,
    native_error: nativeErr,
    error_class: classifyError(false, null, affineOk && auditOk && fnNameOk, aliveEquiv, nativeOk),
  };
}

// ---------------------------------------------------------------------------
// Condition 4: Non-LLM Bottom-Up Observational-Equivalence Enumerative Baseline
// ---------------------------------------------------------------------------
function emitSsaFromAst(rootNode, task) {
  const lines = [];
  const memo = new Map();
  let nextTmp = 0;
  const indent = task.iterateIdx || task.yieldLoop ? '    ' : '  ';

  if (task.kind === 'buf_loop') {
    lines.push(`${indent}%x = buf.load %b0, %i`);
  }

  function emit(node) {
    if (node.kind === 'leaf') return node.token;
    if (memo.has(node.id)) return memo.get(node.id);
    const argTokens = node.args.map(emit);
    const dst = `%e${nextTmp++}`;
    lines.push(`${indent}${dst} = ${node.op} ${argTokens.join(', ')}`);
    memo.set(node.id, dst);
    return dst;
  }

  const finalTok = emit(rootNode);
  if (task.kind === 'buf_loop') {
    lines.push(`${indent}buf.store %b0, %i, ${finalTok}`);
    lines.push('  }');
    lines.push('  ret %n');
    lines.push('}');
  } else if (task.yieldLoop) {
    lines.push(`${indent}yield ${finalTok}`);
    lines.push('  }');
    lines.push('  ret %out');
    lines.push('}');
  } else {
    lines.push(`${indent}ret ${finalTok}`);
    lines.push('}');
  }
  return `${task.fnHeader}${lines.join('\n')}\n`;
}

function runConditionEnumerative(task, workDir, refAliveLl) {
  const t0 = performance.now();

  // Build evaluation matrix over the task's exact input vectors (and constants from the exact same grammar!)
  let inputs = [];
  let targetVals = [];
  let initLeaves = [];

  if (task.kind === 'scalar2') {
    inputs = task.testVectors;
    targetVals = inputs.map(([a, b]) => task.evalExpected(a, b));
    initLeaves = [
      { token: '%a', vals: inputs.map(([a]) => toI64(a)) },
      { token: '%b', vals: inputs.map(([, b]) => toI64(b)) },
    ];
  } else if (task.kind === 'scalar1') {
    inputs = task.testVectors;
    targetVals = inputs.map(([x]) => task.evalExpected(x));
    initLeaves = [{ token: '%x', vals: inputs.map(([x]) => toI64(x)) }];
  } else if (task.kind === 'loop_sum') {
    inputs = task.loopStepVectors;
    targetVals = inputs.map(([n, i, acc]) => task.evalLoopStepExpected(n, i, acc));
    initLeaves = [
      { token: '%n', vals: inputs.map(([n]) => toI64(n)) },
      { token: '%i', vals: inputs.map(([, i]) => toI64(i)) },
      { token: '%acc', vals: inputs.map(([, , acc]) => toI64(acc)) },
    ];
  } else if (task.kind === 'buf_loop') {
    inputs = task.bufStepVectors;
    targetVals = inputs.map(([x]) => task.evalBufElemExpected(x));
    initLeaves = [
      { token: '%x', vals: inputs.map(([x]) => toI64(x)) },
      { token: '%n', vals: inputs.map(([, n]) => toI64(n)) },
      { token: '%i', vals: inputs.map(([, , i]) => toI64(i)) },
    ];
  }

  for (const cStr of task.constants) {
    const cv = toI64(BigInt(cStr));
    initLeaves.push({ token: cStr, vals: inputs.map(() => cv) });
  }

  const targetSig = targetVals.map((v) => v.toString()).join(',');
  const seenSigs = new Set();
  const bank = [];
  let nextId = 0;
  let exprsEnumerated = 0;
  let aliveChecks = 0;
  const MAX_EXPRS = 150_000;
  const MAX_TIME_MS = 8_000;
  const MAX_OPS = 4;

  const evalUnary = (op, a) => {
    if (op === 'i64.neg') return toI64(-a);
    throw new Error(`unknown unary op ${op}`);
  };
  const evalBinary = (op, a, b) => {
    if (op === 'i64.add') return toI64(a + b);
    if (op === 'i64.sub') return toI64(a - b);
    if (op === 'i64.mul') return toI64(a * b);
    if (op === 'i64.xor') return toI64(a ^ b);
    if (op === 'i64.lt') return a < b ? 1n : 0n;
    if (op === 'i64.shl') return toI64(a << (b & 63n));
    throw new Error(`unknown binary op ${op}`);
  };

  let winnerSsa = null;
  let winnerVerify = null;

  function tryRegister(node) {
    exprsEnumerated += 1;
    const sig = node.vals.map((v) => v.toString()).join(',');
    if (sig === targetSig) {
      const ssa = emitSsaFromAst(node, task);
      aliveChecks += 1;
      const ver = verifyCandidate(
        workDir,
        `enum_${task.id}_${aliveChecks}`,
        task,
        refAliveLl,
        ssa,
        false
      );
      if (ver.alive2_equivalent && ver.native_exec_verified) {
        winnerSsa = ssa;
        winnerVerify = ver;
        return true;
      }
    }
    if (!seenSigs.has(sig)) {
      seenSigs.add(sig);
      bank.push(node);
    }
    return false;
  }

  for (const lf of initLeaves) {
    if (
      tryRegister({
        id: nextId++,
        kind: 'leaf',
        token: lf.token,
        size: 0,
        vals: lf.vals,
      })
    ) {
      break;
    }
  }

  // Bottom-up size-ordered OE enumeration over the exact same ops:
  // Commutative ops: i64.add, i64.mul, i64.xor; Non-commutative: i64.sub, i64.lt, i64.shl; Unary: i64.neg
  const commOps = ['i64.add', 'i64.mul', 'i64.xor'];
  const nonCommOps = ['i64.sub', 'i64.lt', 'i64.shl'];
  const unaryOps = ['i64.neg'];

  outer: for (let targetSize = 1; targetSize <= MAX_OPS && !winnerSsa; ++targetSize) {
    const snapLen = bank.length;

    // Unary ops: child of size (targetSize - 1)
    for (let i = 0; i < snapLen; ++i) {
      if (exprsEnumerated >= MAX_EXPRS || performance.now() - t0 > MAX_TIME_MS) break outer;
      const a = bank[i];
      if (a.size !== targetSize - 1) continue;
      for (const op of unaryOps) {
        const vals = a.vals.map((v) => evalUnary(op, v));
        if (
          tryRegister({
            id: nextId++,
            kind: 'op',
            op,
            args: [a],
            size: targetSize,
            vals,
          })
        ) {
          break outer;
        }
      }
    }

    // Binary ops: left.size + right.size + 1 === targetSize
    for (let i = 0; i < snapLen; ++i) {
      const a = bank[i];
      if (a.size >= targetSize) continue;
      for (let j = 0; j < snapLen; ++j) {
        if (exprsEnumerated >= MAX_EXPRS || performance.now() - t0 > MAX_TIME_MS) break outer;
        const b = bank[j];
        if (a.size + b.size + 1 !== targetSize) continue;
        // Skip constant-folding two literals (already trivial / redundant)
        if (a.kind === 'leaf' && b.kind === 'leaf' && !a.token.startsWith('%') && !b.token.startsWith('%')) {
          continue;
        }

        if (j >= i) {
          for (const op of commOps) {
            const vals = a.vals.map((v, k) => evalBinary(op, v, b.vals[k]));
            if (
              tryRegister({
                id: nextId++,
                kind: 'op',
                op,
                args: [a, b],
                size: targetSize,
                vals,
              })
            ) {
              break outer;
            }
          }
        }
        for (const op of nonCommOps) {
          const vals = a.vals.map((v, k) => evalBinary(op, v, b.vals[k]));
          if (
            tryRegister({
              id: nextId++,
              kind: 'op',
              op,
              args: [a, b],
              size: targetSize,
              vals,
            })
          ) {
            break outer;
          }
        }
      }
    }
  }

  const totalWallMs = performance.now() - t0;
  return {
    condition: 'enumerative_baseline',
    expressions_enumerated: exprsEnumerated,
    unique_oe_classes: seenSigs.size,
    alive2_checks: aliveChecks,
    total_wall_ms: Number(totalWallMs.toFixed(2)),
    full_ssa_source: winnerSsa,
    verification: winnerVerify || {
      verify_ms: 0,
      compiled_ok: false,
      lower_error: 'enumeration_budget_exhausted',
      affine_ok: false,
      llvm_audit_ok: false,
      alive2_verdict: 'not_found_within_budget',
      alive2_equivalent: false,
      native_exec_verified: false,
      error_class: 'E_ENUM_BUDGET_EXHAUSTED',
    },
  };
}

// ---------------------------------------------------------------------------
// Immutable Provenance Collection
// ---------------------------------------------------------------------------
function sha256File(filePath) {
  const hash = crypto.createHash('sha256');
  const buf = fs.readFileSync(filePath);
  hash.update(buf);
  return { sha256: hash.digest('hex'), bytes: buf.length };
}

function versionLine(cmd, args) {
  const r = runCmd(cmd, args);
  const lines = (r.stdout || r.stderr || '')
    .split('\n')
    .map((l) => l.trim())
    .filter(Boolean);
  return lines.find((l) => /version/i.test(l)) || lines[0] || 'unknown';
}

function collectProvenance(localTokPath, emitJson, ready) {
  const tokDigest = sha256File(localTokPath);
  const lowerDigest = sha256File(LOWER_BIN);
  const stepperDigest = sha256File(STEPPER_BIN);
  const gitRev = versionLine('git', ['-C', WORKSPACE, 'rev-parse', 'HEAD']);

  const remoteScript = `python3 -c '
import hashlib, json, os, struct
p = "${MODEL_DIR}/model.safetensors"
st = os.stat(p)
with open(p, "rb") as f:
    hdr_len = struct.unpack("<Q", f.read(8))[0]
    hdr_bytes = f.read(hdr_len)
hdr_sha = hashlib.sha256(hdr_bytes).hexdigest()
h = hashlib.sha256()
with open(p, "rb") as f:
    for chunk in iter(lambda: f.read(8 * 1024 * 1024), b""):
        h.update(chunk)
print(json.dumps({"bytes": st.st_size, "header_bytes": hdr_len, "header_sha256": hdr_sha, "full_sha256": h.hexdigest()}))
'`;
  const remoteModelRes = runCmd('ssh', [SPARK_HOST, remoteScript]);
  assert(
    remoteModelRes.status === 0,
    `failed to collect remote model provenance on ${SPARK_HOST}: ${remoteModelRes.stderr}`
  );
  const modelDigest = JSON.parse(remoteModelRes.stdout.trim());
  const sparkGccVer = versionLine('ssh', [SPARK_HOST, `${SPARK_GCC} --version`]);

  return {
    recorded_at_utc: new Date().toISOString(),
    git_commit: gitRev,
    host_cpu: os.cpus()[0]?.model || 'unknown',
    host_arch: `${os.platform()}-${os.arch()}`,
    gpu_host: SPARK_HOST,
    gpu_device: ready.device,
    model_dir: MODEL_DIR,
    model_name: emitJson.model_name,
    tokenizer_json: tokDigest,
    model_safetensors: modelDigest,
    tools: {
      noble_gpu_lower: { path: LOWER_BIN, ...lowerDigest },
      noble_stepper: { path: STEPPER_BIN, ...stepperDigest },
      llvm_opt: versionLine(`${LLVM21_BIN}/opt`, ['--version']),
      llvm_llc: versionLine(`${LLVM21_BIN}/llc`, ['--version']),
      clang: versionLine(CLANG_BIN, ['--version']),
      alive_tv: `${path.basename(path.dirname(path.dirname(ALIVE2_BIN)))} (${versionLine(ALIVE2_BIN, ['--version'])})`,
      spark_gcc: sparkGccVer,
    },
  };
}

// ---------------------------------------------------------------------------
// Condition Summary Aggregation
// ---------------------------------------------------------------------------
function summarizeCondition(condName, records) {
  const n = records.length;
  const compiledOk = records.filter((r) => r.verification.compiled_ok).length;
  const aliveOk = records.filter((r) => r.verification.alive2_equivalent).length;
  const nativeOk = records.filter(
    (r) => r.verification.alive2_equivalent && r.verification.native_exec_verified
  ).length;
  const errorCounts = {};
  for (const r of records) {
    const ec = r.verification.error_class;
    errorCounts[ec] = (errorCounts[ec] || 0) + 1;
  }

  const totalWallMs = records.reduce((acc, r) => acc + r.e2e_wall_ms, 0);
  const totalUsefulTokens = records.reduce((acc, r) => acc + (r.generation?.bpe_token_count || 0), 0);
  const totalGpuStepMs = records.reduce((acc, r) => acc + (r.generation?.gpu_step_ms || 0), 0);
  const totalOverrides = records.reduce((acc, r) => acc + (r.generation?.mask_overrides || 0), 0);
  const budgetExhaustedCount = records.filter((r) => r.generation?.budget_exhausted).length;

  return {
    condition: condName,
    tasks_total: n,
    compiled_ok_count: compiledOk,
    compiled_ok_pct: Number(((compiledOk / Math.max(1, n)) * 100).toFixed(1)),
    alive2_verified_count: aliveOk,
    alive2_verified_pct: Number(((aliveOk / Math.max(1, n)) * 100).toFixed(1)),
    fully_verified_count: nativeOk,
    fully_verified_pct: Number(((nativeOk / Math.max(1, n)) * 100).toFixed(1)),
    budget_exhausted_count: budgetExhaustedCount,
    error_class_counts: errorCounts,
    total_useful_bpe_tokens: totalUsefulTokens,
    total_mask_overrides: totalOverrides,
    total_gpu_step_ms: Number(totalGpuStepMs.toFixed(2)),
    useful_code_tok_s:
      totalGpuStepMs > 0 ? Number(((totalUsefulTokens * 1000) / totalGpuStepMs).toFixed(2)) : null,
    total_e2e_wall_ms: Number(totalWallMs.toFixed(2)),
    e2e_verified_programs_per_sec: Number(((nativeOk * 1000) / Math.max(1e-3, totalWallMs)).toFixed(3)),
  };
}

// ---------------------------------------------------------------------------
// Main
// ---------------------------------------------------------------------------
async function main() {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble_hw42c_'));
  let session = null;
  try {
    console.log(
      '=== GPU-HW-42C: Neutral Non-Hinted 4-Condition Ablation + Non-LLM Enumerative Baseline (GB10) ==='
    );

    // 1. Emit constrained RWKV-7 1.5B PTX kernels + interactive C runner
    const emitDir = path.join(tmpDir, 'emit');
    const emitRes = runCmd(LOWER_BIN, ['emit-rwkv7-constrained', '--out-dir', emitDir]);
    assert(
      emitRes.status === 0,
      `emit-rwkv7-constrained failed:\n${emitRes.stdout}\n${emitRes.stderr}`
    );
    const emitJson = JSON.parse(emitRes.stdout);
    console.log(
      `  [1/5] Emitted ${emitJson.kernel_names.length} PTX 8.0 kernels (ptx_blake3=${emitJson.ptx_blake3.slice(0, 16)}...)`
    );

    // 2. Deploy to spark-e442:/tmp/noble_hw42c_neutral, compile runner, fetch tokenizer.json
    assert(
      runCmd('ssh', [SPARK_HOST, `mkdir -p ${REMOTE_DIR}`]).status === 0,
      `ssh mkdir ${REMOTE_DIR} failed`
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
      'scp tokenizer.json failed'
    );
    const tokenizer = loadTokenizer(localTokPath);
    assert(tokenizer.vocabSize === VOCAB_SIZE, `expected ${VOCAB_SIZE} vocab`);
    console.log(
      `  [2/5] Compiled runner on ${SPARK_HOST}:${REMOTE_DIR} and loaded ${tokenizer.vocabSize}-vocab tokenizer`
    );

    // 3. Launch live GB10 runner session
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
    assert(ready.event === 'ready', `bad ready event: ${JSON.stringify(ready)}`);
    const selftest = await session.send('SELFTEST_MASK');
    assert(selftest.passed === true, `SELFTEST_MASK failed: ${JSON.stringify(selftest)}`);
    console.log(
      `  [3/5] Live ${ready.device}: loaded ${(ready.weights_bytes / 1e9).toFixed(2)} GB BF16 in ${ready.load_ms}ms | SELFTEST_MASK PASS`
    );

    // 4. Lower all 6 reference specifications once & verify each ref compiles cleanly
    const tasks = buildNeutralTasks();
    const workDir = path.join(tmpDir, 'verify');
    fs.mkdirSync(workDir, { recursive: true });
    const refPaths = new Map();
    for (const task of tasks) {
      const refArt = runJson(LOWER_BIN, {
        mode: 'lower-noble-ssa',
        ssa_source: task.refSsa,
      });
      assert(refArt.fn_name === task.fnName, `ref fn_name mismatch on ${task.id}`);
      const refAliveLl = path.join(workDir, `ref_${task.id}_alive.ll`);
      fs.writeFileSync(
        refAliveLl,
        task.aliveFlags.length > 0 ? stripNoaliasForAlive2(refArt.llvm_x86_64_ir) : refArt.llvm_x86_64_ir
      );
      refPaths.set(task.id, refAliveLl);
    }

    // 5. Execute all 4 conditions across all 6 strictly non-hinted tasks
    const perCondition = {
      unconstrained_rwkv7_1b5: [],
      syntax_only_rwkv7_1b5: [],
      ssa_mask_01_rwkv7_1b5: [],
      enumerative_baseline: [],
    };

    console.log(
      `  [4/5] Running 6 non-hinted tasks x 4 conditions (equal ${BPE_BUDGET} BPE token budget for all LLM conditions):`
    );

    for (const task of tasks) {
      const refAliveLl = refPaths.get(task.id);
      const promptIds = tokenizer.encodeText(task.prompt);

      // Condition 1: Unconstrained 1.5B RWKV-7 (never assert failure!)
      const c1Gen = await runConditionUnconstrained(session, task, promptIds, tokenizer);
      const c1Ver = verifyCandidate(
        workDir,
        `c1_${task.id}`,
        task,
        refAliveLl,
        c1Gen.full_ssa_source,
        c1Gen.budget_exhausted
      );
      perCondition.unconstrained_rwkv7_1b5.push({
        task_id: task.id,
        prompt_bpe_tokens: promptIds.length,
        generation: c1Gen,
        verification: c1Ver,
        e2e_wall_ms: Number((c1Gen.decode_wall_ms + c1Ver.verify_ms).toFixed(2)),
      });

      // Condition 2: Syntax-only constrained 1.5B RWKV-7
      const c2Gen = await runConditionSyntaxOnly(session, task, promptIds, tokenizer);
      const c2Ver = verifyCandidate(
        workDir,
        `c2_${task.id}`,
        task,
        refAliveLl,
        c2Gen.full_ssa_source,
        c2Gen.budget_exhausted
      );
      perCondition.syntax_only_rwkv7_1b5.push({
        task_id: task.id,
        prompt_bpe_tokens: promptIds.length,
        generation: c2Gen,
        verification: c2Ver,
        e2e_wall_ms: Number((c2Gen.decode_wall_ms + c2Ver.verify_ms).toFixed(2)),
      });

      // Condition 3: Scope + Type + Linearity (SSA-MASK-01) constrained 1.5B RWKV-7
      const c3Gen = await runConditionSsaMask01(session, task, promptIds, tokenizer);
      const c3Ver = verifyCandidate(
        workDir,
        `c3_${task.id}`,
        task,
        refAliveLl,
        c3Gen.full_ssa_source,
        c3Gen.budget_exhausted
      );
      perCondition.ssa_mask_01_rwkv7_1b5.push({
        task_id: task.id,
        prompt_bpe_tokens: promptIds.length,
        generation: c3Gen,
        verification: c3Ver,
        e2e_wall_ms: Number((c3Gen.decode_wall_ms + c3Ver.verify_ms).toFixed(2)),
      });

      // Condition 4: Non-LLM Enumerative Baseline
      const c4Res = runConditionEnumerative(task, workDir, refAliveLl);
      perCondition.enumerative_baseline.push({
        task_id: task.id,
        enumeration: {
          expressions_enumerated: c4Res.expressions_enumerated,
          unique_oe_classes: c4Res.unique_oe_classes,
          alive2_checks: c4Res.alive2_checks,
          full_ssa_source: c4Res.full_ssa_source,
        },
        verification: c4Res.verification,
        e2e_wall_ms: c4Res.total_wall_ms,
      });

      console.log(
        `        ${task.id.padEnd(18)} | unc: cmp=${c1Ver.compiled_ok} alive=${c1Ver.alive2_equivalent} (${c1Ver.error_class}) | syn: cmp=${c2Ver.compiled_ok} alive=${c2Ver.alive2_equivalent} (${c2Ver.error_class}) | ssa: cmp=${c3Ver.compiled_ok} alive=${c3Ver.alive2_equivalent} (${c3Ver.error_class}) | enum: alive=${c4Res.verification.alive2_equivalent} (${c4Res.expressions_enumerated} exprs, ${c4Res.total_wall_ms}ms)`
      );
    }

    await session.close();
    session = null;

    const provenance = collectProvenance(localTokPath, emitJson, ready);

    const summaries = {
      unconstrained_rwkv7_1b5: summarizeCondition(
        'unconstrained_rwkv7_1b5',
        perCondition.unconstrained_rwkv7_1b5
      ),
      syntax_only_rwkv7_1b5: summarizeCondition(
        'syntax_only_rwkv7_1b5',
        perCondition.syntax_only_rwkv7_1b5
      ),
      ssa_mask_01_rwkv7_1b5: summarizeCondition(
        'ssa_mask_01_rwkv7_1b5',
        perCondition.ssa_mask_01_rwkv7_1b5
      ),
      enumerative_baseline: summarizeCondition(
        'enumerative_baseline',
        perCondition.enumerative_baseline
      ),
    };

    // Structural sanity invariants ONLY — NEVER assert that unconstrained must fail or that LLM must beat enumerator!
    // Every SSA-MASK-01 completion that finished within the 64-token budget MUST compile cleanly!
    for (const rec of perCondition.ssa_mask_01_rwkv7_1b5) {
      if (!rec.generation.budget_exhausted) {
        assert(
          rec.verification.compiled_ok === true,
          `SSA-MASK-01 completed ${rec.task_id} within budget yet failed compilation: ${rec.verification.lower_error}\n${rec.generation.full_ssa_source}`
        );
      }
    }
    // Enumerative baseline sanity: must be able to verify its own search cleanly (no crash)
    assert(
      summaries.enumerative_baseline.fully_verified_count >= 4,
      `expected enumerative baseline to solve >= 4/6 small tasks, got ${summaries.enumerative_baseline.fully_verified_count}/6`
    );

    console.log('  [5/5] Summary across 6 strictly non-hinted unseen tasks:');
    for (const [k, s] of Object.entries(summaries)) {
      console.log(
        `        ${k.padEnd(24)} | compile=${s.compiled_ok_count}/6 (${s.compiled_ok_pct}%) | alive2=${s.alive2_verified_count}/6 (${s.alive2_verified_pct}%) | native=${s.fully_verified_count}/6 | useful_tok/s=${s.useful_code_tok_s ?? 'n/a'} | e2e_wall=${s.total_e2e_wall_ms}ms | verified_prog/s=${s.e2e_verified_programs_per_sec}`
      );
    }

    const report = {
      schema: 'noble-hw42c-neutral-ablation/v1',
      status: 'pass',
      provenance,
      methodology: {
        bpe_token_budget: BPE_BUDGET,
        prompting_policy:
          'Strictly neutral mathematical specification ONLY. Zero algebraic rewrite hints, zero step-by-step instructions, zero solution templates. Identical prompt across all 3 LLM conditions.',
        loop_header_disclosure:
          'For loop tasks t4_bounded_sum and t5_buf_scale_bias, fnHeader opens the `iterate` block because `noble-stepper` SsaPrefixStepper operates inside a single straight-line or loop-body scope. All 4 conditions receive the exact same fnHeader and synthesize the body without hints.',
        constant_pool_policy:
          'Grammar constant pool per task is strictly {0, 1, 2} union {numeric literals literally appearing in the mathematical specification}. Zero algebraic-rewrite constants injected.',
        no_forced_failure_policy:
          'Unconstrained 1.5B RWKV-7 is evaluated identically and NEVER asserted to fail; every attempt, success, failure, and error class is retained verbatim.',
      },
      evidence_classification: {
        proved: [
          'Alive2 v21.0 exact refinement (--disable-poison-input --disable-undef-input) on acyclic tasks t1_affine_shift, t2_diff_sq, t3_piecewise_abs, t6_poly_quad',
          'Alive2 v21.0 bounded loop-unrolled refinement (--src-unroll=4 --tgt-unroll=4 on t4_bounded_sum; --src-unroll=2 --tgt-unroll=2 with noalias stripped + affine_check certificate on t5_buf_scale_bias)',
          'Static affine disjointness certificate (affine_check) and LLVM provenance audit on every compiled candidate',
        ],
        empirically_checked: [
          'On-GPU SELFTEST_MASK unit test on NVIDIA GB10',
          'Live x86_64 native execution parity on concrete test vectors for every compiled candidate',
          'Wall-clock end-to-end timing and useful non-padding BPE token throughput on live GB10 and host x86_64',
        ],
        assumed: [
          'Linux kernel, CUDA Driver API (libcuda.so), NVIDIA GB10 microcode, SSH transport, GCC 15.3 remote runner build, LLVM 21 / Clang 21 backend soundness outside Alive2 scope',
        ],
        untested: [
          'Fine-tuned / RL-trained RWKV-7 models on noble-ssa/0 (this experiment evaluates pretrained zero-shot RWKV7-G1j-1.5B-20260831 with greedy argmax decoding only)',
          'Sampling / best-of-N / search-guided neural decoding (each LLM condition runs single-sample greedy B=1 decoding under a 64-BPE-token budget)',
          'Unbounded loop equivalence beyond Alive2 unroll bounds (unroll=4 on t4, unroll=2 on t5)',
        ],
      },
      selftest_mask: selftest,
      tasks: tasks.map((t) => ({
        id: t.id,
        fn_name: t.fnName,
        spec: t.spec,
        fn_header: t.fnHeader,
        prompt: t.prompt,
        constants: t.constants,
        alive_flags: t.aliveFlags,
        reference_ssa: t.refSsa.trim(),
      })),
      condition_summaries: summaries,
      attempts: perCondition,
    };

    const outArgIdx = process.argv.indexOf('--out');
    const defaultOut = path.join(
      WORKSPACE,
      'verification/gpu-lower/receipts/hw42c-neutral-ablation-receipt.json'
    );
    const outPath = outArgIdx >= 0 && process.argv[outArgIdx + 1] ? process.argv[outArgIdx + 1] : defaultOut;
    fs.mkdirSync(path.dirname(outPath), { recursive: true });
    fs.writeFileSync(outPath, JSON.stringify(report, null, 2) + '\n');

    console.log(`\nWrote receipt: ${outPath}`);
    console.log('=== MILESTONE GPU-HW-42C NEUTRAL ABLATION PASSED ===');
  } finally {
    if (session) await session.close();
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

await main();
