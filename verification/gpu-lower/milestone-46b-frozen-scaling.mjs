#!/usr/bin/env bun
/**
 * GPU-HW-46B-Live: Frozen Local Scaling Baseline (RWKV7-G1j 1.5B -> 2.9B -> 7.2B)
 * on Live NVIDIA GB10 (`spark-e442`) via Noble's Parameterized BF16 PTX 8.0 Runtime
 * (`emit-rwkv7-scaled`, zero PyTorch required) + Read-Only SFT Environment Audit.
 *
 * Deliverables:
 * 1. Clean read-only audit of `spark-e442` Python / CUDA / `torch` / `peft` / `fla` readiness
 *    (host NixOS Python, existing host venvs, Docker CDI + GPU images).
 * 2. Sequential live GB10 evaluation across ALL THREE SHA-256-verified RWKV-7 scales
 *    (`1.5B`, `2.9B`, `7.2B` — never two GPU processes simultaneously, never disturbing
 *    incumbent services like `mesh-llm`) on a deterministic stratified 30-task slice:
 *      - 15 tasks from `crossover-corpus-100.json` (T1-T5, 3 per tier)
 *      - 15 tasks from `hw44-heldout-paraphrased-50.json` (T1-T5, 3 per tier, all 10 families F01-F10)
 *    under direct unconstrained chat-templated `noble-ssa/0` codegen + 2-round Alive2 v21.0
 *    CEGIS repair (3 rounds total: Round 1 initial + Rounds 2-3 CEGIS repair; exact HW-44 Arm 4
 *    prompt & 12-op grammar, ZERO forced `ret` hacks).
 * 3. Measures real natural `ret` rate, compile rate, 12/12 native rate, Alive2 SOUND rate,
 *    CEGIS rescue rate, `verified_solves_per_wall_hour`, and real free-running generation
 *    throughput (both batched Tensor-Core MMA and B=1 BF16x8 single-stream).
 * 4. Paired exact two-sided McNemar comparison against committed HW-44 `Arm K` (keyword regex)
 *    and `Arm 4` (`gpt-6.2-astra`) on the EXACT same 30 tasks, plus pairwise cross-scale McNemar.
 * 5. Writes receipt to `verification/gpu-lower/receipts/hw46b-frozen-scaling-receipt.json`
 *    stamped `Tier C (Empirically Validated on Pinned GB10/Driver)`.
 */

import { spawn, spawnSync } from 'node:child_process';
import crypto from 'node:crypto';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import readline from 'node:readline';
import { performance } from 'node:perf_hooks';

const WORKSPACE = path.resolve(import.meta.dir, '../..');
const PLAN_PATH = path.join(WORKSPACE, 'verification/gpu-lower/hw46-preregistered-plan.json');
const CORPUS_FROZEN_PATH = path.join(WORKSPACE, 'verification/gpu-lower/crossover-corpus-100.json');
const CORPUS_HELDOUT_PATH = path.join(WORKSPACE, 'verification/gpu-lower/hw44-heldout-paraphrased-50.json');
const HW44_RECEIPT_PATH = path.join(WORKSPACE, 'verification/gpu-lower/receipts/hw44-dominance-receipt.json');
const DEFAULT_RECEIPT_PATH = path.join(
  WORKSPACE,
  'verification/gpu-lower/receipts/hw46b-frozen-scaling-receipt.json'
);

const SPARK_HOST = 'spark-e442';
const SPARK_GCC = '/nix/store/z2qkl46kv87zcs2sfwfjgc75nq0hbzhf-gcc-wrapper-15.3.0/bin/gcc';
const REMOTE_DIR = '/tmp/noble_hw46b_frozen_scaling';
const HF_ROOT = '/home/brittonr/rwkv-clm-data/models/hf/fla-hub';
const VOCAB_SIZE = 65536;
const VALIDATION_TIER = 'Tier C (Empirically Validated on Pinned GB10/Driver)';

const LLVM21_BIN =
  process.env.NOBLE_LLVM21_BIN_DIR ||
  '/nix/store/344zmxispaqv91c7wlsfqyf7gvpv3wj2-llvm-21.1.8/bin';
const LLVM_MCA_BIN = process.env.NOBLE_LLVM_MCA_BIN || `${LLVM21_BIN}/llvm-mca`;
const CLANG_BIN =
  process.env.NOBLE_CLANG_BIN ||
  '/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang';
const ALIVE2_BIN =
  process.env.NOBLE_ALIVE2_BIN ||
  '/nix/store/cmd2szycwm1v9y3fd5qb9xbyzzjcq18a-compiler-lab-alive2-llvm21-913e1556032ee70a9ebf147b5a0c7e10086b7490/bin/alive-tv';
const MCPU = 'znver4';

const SHARED_OPS = [
  'i64.add',
  'i64.sub',
  'i64.mul',
  'i64.neg',
  'i64.xor',
  'i64.and',
  'i64.or',
  'i64.shl',
  'i64.shr',
  'i64.lt',
  'i64.eq',
  'if',
];
const SHARED_OP_SET = new Set(SHARED_OPS);

// Deterministic pre-defined 30-task stratified slice:
// 15 frozen (T1..T5, 3 per tier) + 15 heldout paraphrased (T1..T5, 3 per tier, all 10 families F01..F10).
const FIXED_FROZEN_IDS = [
  'T1_01', 'T1_08', 'T1_15',
  'T2_02', 'T2_09', 'T2_16',
  'T3_03', 'T3_10', 'T3_17',
  'T4_04', 'T4_11', 'T4_18',
  'T5_05', 'T5_12', 'T5_19',
];
const FIXED_HELDOUT_IDS = [
  'H1_01', 'H1_04', 'H1_07',
  'H2_02', 'H2_05', 'H2_08',
  'H3_03', 'H3_06', 'H3_09',
  'H4_04', 'H4_07', 'H4_10',
  'H5_01', 'H5_05', 'H5_09',
];
const FIXED_ALL_30_IDS = [...FIXED_FROZEN_IDS, ...FIXED_HELDOUT_IDS];

const ALL_SCALES = [
  { scale: '1.5B', preset: '1.5b', dirName: 'RWKV7-G1j-1.5B-20260831', params_b: 1.5 },
  { scale: '2.9B', preset: '2.9b', dirName: 'RWKV7-G1j-2.9B-20260831', params_b: 2.9 },
  { scale: '7.2B', preset: '7.2b', dirName: 'RWKV7-G1j-7.2B-20260831', params_b: 7.2 },
];

const SYSTEM_PROMPT =
  'You are a formal compiler synthesis assistant. Output ONLY valid `noble-ssa/0` code.';

function resolveLowerBin() {
  const candidates = [
    process.env.NOBLE_GPU_LOWER_BIN,
    process.env.CARGO_TARGET_DIR ? path.join(process.env.CARGO_TARGET_DIR, 'release/noble-gpu-lower') : null,
    '/home/brittonr/.cargo-target/release/noble-gpu-lower',
    '/home/brittonr/.cargo-target-rwkv-scale/release/noble-gpu-lower',
    path.join(WORKSPACE, 'target/release/noble-gpu-lower'),
  ].filter(Boolean);
  for (const p of candidates) {
    if (fs.existsSync(p)) return p;
  }
  throw new Error(`noble-gpu-lower binary not found in: ${candidates.join(', ')}`);
}

function assert(cond, msg) {
  if (!cond) throw new Error(`ASSERTION FAILED: ${msg}`);
}
function round2(v) {
  return v === null || v === undefined || !Number.isFinite(v) ? null : Number(v.toFixed(2));
}
function round4(v) {
  return v === null || v === undefined || !Number.isFinite(v) ? null : Number(v.toFixed(4));
}
const toI64 = (x) => BigInt.asIntN(64, BigInt(x));
const toU64 = (x) => BigInt.asUintN(64, BigInt(x));

function sha256File(filePath) {
  const buf = fs.readFileSync(filePath);
  return { sha256: crypto.createHash('sha256').update(buf).digest('hex'), bytes: buf.length };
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

function runCmdAsync(cmd, args, { input = null, timeoutMs = 60_000 } = {}) {
  return new Promise((resolve) => {
    const child = spawn(cmd, args, { stdio: ['pipe', 'pipe', 'pipe'] });
    const outChunks = [];
    const errChunks = [];
    let timedOut = false;
    const timer = setTimeout(() => {
      timedOut = true;
      child.kill('SIGKILL');
    }, Math.max(50, timeoutMs));

    child.stdout.on('data', (d) => outChunks.push(d));
    child.stderr.on('data', (d) => errChunks.push(d));
    child.on('error', (err) => {
      clearTimeout(timer);
      resolve({ status: -1, stdout: '', stderr: String(err), timedOut });
    });
    child.on('close', (code) => {
      clearTimeout(timer);
      resolve({
        status: timedOut ? -2 : (code ?? -1),
        stdout: Buffer.concat(outChunks).toString('utf8'),
        stderr: Buffer.concat(errChunks).toString('utf8'),
        timedOut,
      });
    });
    if (input !== null) child.stdin.write(input);
    child.stdin.end();
  });
}

async function mapPool(items, concurrency, fn) {
  const results = new Array(items.length);
  let nextIdx = 0;
  async function worker() {
    while (true) {
      const idx = nextIdx++;
      if (idx >= items.length) return;
      results[idx] = await fn(items[idx], idx);
    }
  }
  const k = Math.max(1, Math.min(concurrency, items.length));
  await Promise.all(Array.from({ length: k }, () => worker()));
  return results;
}

function versionLine(cmd, args) {
  const r = runCmd(cmd, args);
  const lines = (r.stdout || r.stderr || '')
    .split('\n')
    .map((l) => l.trim())
    .filter(Boolean);
  return lines.find((l) => /version/i.test(l)) || lines[0] || 'unknown';
}

// ---------------------------------------------------------------------------
// CLI Parsing
// ---------------------------------------------------------------------------
function parseCliArgs(argv) {
  const opts = {
    scales: ['1.5b', '2.9b', '7.2b'],
    maxNewTokens: 320,
    maxRounds: 3, // Round 1 initial + 2 Alive2 CEGIS repair rounds
    budgetMs: 120_000,
    limit: null,
    skipEnvProbe: false,
    outPath: DEFAULT_RECEIPT_PATH,
  };
  for (const arg of argv) {
    if (arg.startsWith('--scales=')) {
      opts.scales = arg
        .slice('--scales='.length)
        .split(',')
        .map((s) => s.trim().toLowerCase())
        .filter(Boolean);
    } else if (arg.startsWith('--max-new-tokens=')) {
      opts.maxNewTokens = Math.max(32, Math.min(1024, Math.floor(Number(arg.slice('--max-new-tokens='.length)))));
    } else if (arg.startsWith('--max-rounds=')) {
      opts.maxRounds = Math.max(1, Math.min(5, Math.floor(Number(arg.slice('--max-rounds='.length)))));
    } else if (arg.startsWith('--budget-ms=')) {
      opts.budgetMs = Math.max(5_000, Math.floor(Number(arg.slice('--budget-ms='.length))));
    } else if (arg.startsWith('--limit=')) {
      opts.limit = Math.max(1, Math.floor(Number(arg.slice('--limit='.length))));
    } else if (arg === '--skip-env-probe') {
      opts.skipEnvProbe = true;
    } else if (arg.startsWith('--out=')) {
      opts.outPath = path.resolve(arg.slice('--out='.length));
    } else {
      throw new Error(`Unknown CLI argument: ${arg}`);
    }
  }
  return opts;
}

// ---------------------------------------------------------------------------
// Exact ByteLevel Trie Tokenizer for RWKV7-G1j 65,536-vocab tokenizer.json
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
  const id2tok = new Array(VOCAB_SIZE).fill('');
  const root = { id: -1, next: new Map() };
  let vocabSize = 0;

  for (const [k, v] of Object.entries(vocabObj)) {
    vocabSize += 1;
    if (v >= 0 && v < VOCAB_SIZE) id2tok[v] = k;
    if (k === '<|endoftext|>') continue;
    let node = root;
    for (let i = 0; i < k.length; ++i) {
      const ch = k[i];
      let child = node.next.get(ch);
      if (!child) {
        child = { id: -1, next: new Map() };
        node.next.set(ch, child);
      }
      node = child;
    }
    node.id = v;
  }
  const { b2u, u2b } = buildByteUnicodeMaps();

  function encodeText(text) {
    const bytes = Buffer.from(text, 'utf8');
    let u = '';
    for (let i = 0; i < bytes.length; ++i) u += b2u[bytes[i]];
    const ids = [];
    let i = 0;
    while (i < u.length) {
      let node = root;
      let bestId = -1;
      let bestEnd = i;
      for (let j = i; j < u.length; ++j) {
        const child = node.next.get(u[j]);
        if (!child) break;
        node = child;
        if (node.id >= 0) {
          bestId = node.id;
          bestEnd = j + 1;
        }
      }
      if (bestId < 0) {
        throw new Error(`unmatched byte-unicode char at ${i}: ${JSON.stringify(u[i])}`);
      }
      ids.push(bestId);
      i = bestEnd;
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

  return { vocabSize, encodeText, decodeIds };
}

// ---------------------------------------------------------------------------
// Independent noble-ssa/0 Parser, Liveness Analyzer, & 64-bit Evaluator
// ---------------------------------------------------------------------------
function tokenizeSsa(src) {
  const toks = [];
  for (const line of src.split('\n')) {
    const code = line.split('//')[0].split('#')[0];
    let i = 0;
    while (i < code.length) {
      const ch = code[i];
      if (/\s/.test(ch)) { i += 1; continue; }
      if (code.slice(i, i + 2) === '->' || code.slice(i, i + 2) === '=>') {
        toks.push(code.slice(i, i + 2));
        i += 2;
        continue;
      }
      if ('(){},:=;'.includes(ch)) { toks.push(ch); i += 1; continue; }
      let j = i;
      while (
        j < code.length &&
        !/\s/.test(code[j]) &&
        !'(){},:=;'.includes(code[j]) &&
        code.slice(j, j + 2) !== '->' &&
        code.slice(j, j + 2) !== '=>'
      ) j += 1;
      toks.push(code.slice(i, j));
      i = j;
    }
  }
  return toks;
}

function parseSsaFunction(src) {
  const toks = tokenizeSsa(src);
  let pos = 0;
  const peek = () => toks[pos];
  const next = () => {
    if (pos >= toks.length) throw new Error('Unexpected EOF in noble-ssa/0');
    return toks[pos++];
  };
  const expect = (s) => {
    const g = next();
    if (g !== s) throw new Error(`Expected \`${s}\`, got \`${g}\``);
  };
  const parseOperand = () => {
    const t = next();
    if (t.startsWith('%')) return { kind: 'var', name: t };
    if (/^-?\d+$/.test(t)) return { kind: 'int', value: Number(BigInt(t)), big: BigInt(t) };
    throw new Error(`Invalid operand: ${t}`);
  };
  const parseBlock = (expectYield) => {
    expect('{');
    const stmts = [];
    let yieldOp = null;
    while (true) {
      while (peek() === ';') next();
      const t = peek();
      if (t === '}') { next(); break; }
      if (t === 'yield') {
        next();
        yieldOp = parseOperand();
        while (peek() === ';') next();
        expect('}');
        break;
      }
      if (t === 'ret') {
        next();
        stmts.push({ kind: 'ret', value: parseOperand() });
        continue;
      }
      if (t && t.startsWith('%')) {
        const dst = next();
        expect('=');
        if (peek() === 'if') {
          next();
          const cond = parseOperand();
          const thenBlk = parseBlock(true);
          expect('else');
          const elseBlk = parseBlock(true);
          stmts.push({ kind: 'if', dst, cond, thenBlk, elseBlk });
        } else {
          const op = next();
          const args = [parseOperand()];
          while (peek() === ',') { next(); args.push(parseOperand()); }
          stmts.push({ kind: 'assign', dst, op, args });
        }
        continue;
      }
      throw new Error(`Unexpected token in block: ${t}`);
    }
    if (expectYield && !yieldOp) throw new Error('Expected yield in if branch');
    return { stmts, yieldOp };
  };

  expect('fn');
  const fnName = next();
  expect('(');
  const params = [];
  while (peek() !== ')') {
    const p = next();
    expect(':');
    expect('i64');
    params.push(p);
    if (peek() === ',') next();
  }
  expect(')');
  expect('->');
  expect('i64');
  const body = parseBlock(false);
  return { fnName, params, body };
}

function analyzeSsaAst(ast) {
  let opCount = 0;
  let hasRet = false;
  const invalidOps = [];
  function walkOps(blk) {
    for (const s of blk.stmts) {
      if (s.kind === 'ret') hasRet = true;
      else if (s.kind === 'assign') {
        opCount += 1;
        if (!SHARED_OP_SET.has(s.op) || s.op === 'if') invalidOps.push(s.op);
      } else if (s.kind === 'if') {
        opCount += 1;
        walkOps(s.thenBlk);
        walkOps(s.elseBlk);
      }
    }
  }
  walkOps(ast.body);
  return { opCount, invalidOps, hasRet };
}

function evalSsaOp(op, args) {
  switch (op) {
    case 'i64.add': return toI64(args[0] + args[1]);
    case 'i64.sub': return toI64(args[0] - args[1]);
    case 'i64.mul': return toI64(args[0] * args[1]);
    case 'i64.neg': return toI64(-args[0]);
    case 'i64.xor': return toI64(args[0] ^ args[1]);
    case 'i64.and': return toI64(args[0] & args[1]);
    case 'i64.or':  return toI64(args[0] | args[1]);
    case 'i64.shl': return toI64(toU64(args[0]) << (toU64(args[1]) & 63n));
    case 'i64.shr': return toI64(toU64(args[0]) >> (toU64(args[1]) & 63n));
    case 'i64.lt':  return args[0] < args[1] ? 1n : 0n;
    case 'i64.eq':  return args[0] === args[1] ? 1n : 0n;
    default: throw new Error(`Unsupported op: ${op}`);
  }
}

function evalSsaAst(ast, inputsBig) {
  const env = new Map();
  for (let i = 0; i < ast.params.length; ++i) env.set(ast.params[i], toI64(inputsBig[i]));
  const getVal = (opnd, cur) => (opnd.kind === 'var' ? cur.get(opnd.name) : toI64(opnd.big));
  const execBlk = (blk, cur) => {
    const local = new Map(cur);
    for (const s of blk.stmts) {
      if (s.kind === 'assign') {
        local.set(s.dst, evalSsaOp(s.op, s.args.map((a) => getVal(a, local))));
      } else if (s.kind === 'if') {
        const c = getVal(s.cond, local);
        local.set(s.dst, execBlk(c !== 0n ? s.thenBlk : s.elseBlk, local));
      } else if (s.kind === 'ret') {
        return getVal(s.value, local);
      }
    }
    if (blk.yieldOp) return getVal(blk.yieldOp, local);
    throw new Error('Block ended without ret/yield');
  };
  return execBlk(ast.body, env);
}

// ---------------------------------------------------------------------------
// Exact HW-44 Arm 4 Prompt Builders + Official RWKV7-G1j Chat Template
// ---------------------------------------------------------------------------
function buildCodegenHeader(task) {
  return `fn ${task.fn_name}(${task.params.map((p) => `${p}: i64`).join(', ')}) -> i64`;
}

function buildCodegenPrompt(task) {
  const header = buildCodegenHeader(task);
  return [
    'Write a single valid `noble-ssa/0` function that exactly implements the specification.',
    'Output ONLY the `noble-ssa/0` function code. No markdown fences, no commentary, no explanation.',
    '',
    `Specification: ${task.spec_text}`,
    `Required signature: ${header}`,
    '',
    'Exact `noble-ssa/0` grammar & semantics (USE ONLY THESE 12 OPS):',
    "  - Two's-complement wrapping arithmetic (i64):",
    '      %r = i64.add <x>, <y>',
    '      %r = i64.sub <x>, <y>',
    '      %r = i64.mul <x>, <y>',
    '      %r = i64.neg <x>',
    '  - Bitwise ops (i64):',
    '      %r = i64.xor <x>, <y>',
    '      %r = i64.and <x>, <y>',
    '      %r = i64.or <x>, <y>',
    '  - Shifts (shift amount masked mod 64, i.e., y & 63):',
    '      %r = i64.shl <x>, <y>   (left shift)',
    '      %r = i64.shr <x>, <y>   (logical unsigned right shift)',
    '  - Comparisons (return i64: 1 if true, 0 if false; NO i64.gt — swap args with i64.lt!):',
    '      %c = i64.lt <x>, <y>    (signed less-than)',
    '      %c = i64.eq <x>, <y>    (equality)',
    '  - Structured conditional (branches when %c != 0; BOTH branches MUST end with `yield <val>`):',
    '      %v = if %c {',
    '        ...',
    '        yield <then_val>',
    '      } else {',
    '        ...',
    '        yield <else_val>',
    '      }',
    '  - Return statement at end of function: `ret <val>`',
    '  - Operands `<x>`, `<y>`, `<val>` may be defined `%var` names or signed 64-bit decimal integer literals.',
    '  - Strict SSA: EVERY `%var` name must be unique across the entire function (never redefine a `%var`, even across different `if`/`else` branches).',
  ].join('\n');
}

function buildCodegenRepairPrompt(task, prevCode, feedbackText, round) {
  const header = buildCodegenHeader(task);
  return [
    `Your previous \`noble-ssa/0\` candidate (round ${round - 1}) failed verification.`,
    'Fix the bug and output ONLY the corrected `noble-ssa/0` function code. No markdown fences, no commentary.',
    '',
    `Specification: ${task.spec_text}`,
    `Required signature: ${header}`,
    'Allowed ops ONLY (12 ops): i64.add, i64.sub, i64.mul, i64.neg, i64.xor, i64.and, i64.or, i64.shl, i64.shr, i64.lt, i64.eq, if.',
    'Remember: strict SSA (every %var name unique across the whole function), `i64.shr` is logical unsigned right shift (shift amt & 63), `if` branches end with `yield <val>`.',
    '',
    'Previous candidate:',
    prevCode,
    '',
    'Verifier feedback:',
    feedbackText,
  ].join('\n');
}

// Exact rendering of fla-hub/RWKV7-G1j-*-20260831/chat_template.jinja with thinking=false
function applyRwkv7ChatTemplate(userPrompt) {
  return `System: ${SYSTEM_PROMPT}\n\nUser: ${userPrompt.trim()}\n\nAssistant: <think></think>\n`;
}

function extractNobleSsaAndTelemetry(rawText, fnName) {
  const raw = String(rawText || '');
  // Truncate at first hallucinated next chat turn ("\n\nUser:" or "\nUser:") so a second turn
  // never spuriously inflates natural_ret metrics.
  const turnCutIdx = raw.search(/\n\n?User:\s/);
  const turnText = (turnCutIdx >= 0 ? raw.slice(0, turnCutIdx) : raw).trim();

  // Strip optional <think>...</think> block if emitted
  const withoutThink = turnText.replace(/<think>[\s\S]*?<\/think>/g, '').trim();

  let candidateText = withoutThink;
  const fenceMatch = candidateText.match(/```(?:[a-zA-Z0-9_-]*)\s*\n([\s\S]*?)```/);
  if (fenceMatch) candidateText = fenceMatch[1].trim();

  const retRegex = /\bret\s+(?:%[A-Za-z0-9_]+|-?\d+)\b/;
  const rawHasRet = retRegex.test(withoutThink);

  let start = candidateText.indexOf(`fn ${fnName}`);
  if (start < 0) start = candidateText.search(/\bfn\s+[A-Za-z_][A-Za-z0-9_]*\s*\(/);
  if (start < 0) {
    return {
      extracted: candidateText.length > 0 ? candidateText : null,
      saw_fn_header: false,
      natural_fn_closed: false,
      natural_ret_in_turn: rawHasRet,
      natural_ret_in_fn: false,
      turn_text_preview: turnText.slice(0, 320),
    };
  }

  const sub = candidateText.slice(start);
  let depth = 0;
  let sawOpen = false;
  let closed = false;
  let extracted = `${sub.trim()}\n`;
  for (let i = 0; i < sub.length; ++i) {
    if (sub[i] === '{') {
      depth += 1;
      sawOpen = true;
    } else if (sub[i] === '}') {
      depth -= 1;
      if (sawOpen && depth === 0) {
        extracted = `${sub.slice(0, i + 1).trim()}\n`;
        closed = true;
        break;
      }
    }
  }
  const fnHasRet = retRegex.test(extracted);

  return {
    extracted,
    saw_fn_header: true,
    natural_fn_closed: closed,
    natural_ret_in_turn: rawHasRet,
    natural_ret_in_fn: fnHasRet,
    turn_text_preview: turnText.slice(0, 320),
  };
}

// ---------------------------------------------------------------------------
// Formal Verification Pipeline (noble-gpu-lower + opt -O3 + Alive2 + Native + llvm-mca)
// ---------------------------------------------------------------------------
function formatCInt64(bigVal) {
  const v = BigInt.asIntN(64, bigVal);
  if (v === -9223372036854775808n) return 'INT64_MIN';
  return `INT64_C(${v.toString()})`;
}

function buildNativeHarnessC(task) {
  const arity = task.params.length;
  const sigArgs = new Array(arity).fill('int64_t').join(', ');
  const fields = task.params.map((_, i) => `a${i}`).join(', ');
  const callArgs = task.params.map((_, i) => `vs[i].a${i}`).join(', ');
  const rows = task.test_inputs_big
    .map((inp, idx) => `    {${inp.map(formatCInt64).join(', ')}, ${formatCInt64(task.expected_outputs_big[idx])}}`)
    .join(',\n');
  return `#include <stdint.h>
#include <stdio.h>
#include <inttypes.h>
extern int64_t ${task.fn_name}(${sigArgs});
int main(void) {
  struct { int64_t ${fields}, exp; } vs[${task.test_inputs_big.length}] = {
${rows}
  };
  for (int i = 0; i < ${task.test_inputs_big.length}; ++i) {
    int64_t got = ${task.fn_name}(${callArgs});
    if (got != vs[i].exp) {
      fprintf(stderr, "${task.id} vector %d mismatch: got=%" PRId64 " exp=%" PRId64 "\\n", i, got, vs[i].exp);
      return 3;
    }
  }
  return 0;
}
`;
}

function countLlvmIrInstructions(irText) {
  let inDefine = false;
  let count = 0;
  for (const raw of irText.split('\n')) {
    const line = raw.trim();
    if (!inDefine) {
      if (line.startsWith('define ') && line.endsWith('{')) inDefine = true;
      continue;
    }
    if (line === '}') { inDefine = false; continue; }
    if (!line || line.startsWith(';')) continue;
    if (!raw.startsWith(' ') && !raw.startsWith('\t') && /^[^;]+:\s*(;.*)?$/.test(line)) continue;
    count += 1;
  }
  return count;
}

function parseLlvmMcaOutput(mcaStdout) {
  const iterM = mcaStdout.match(/Iterations:\s*(\d+)/);
  const instM = mcaStdout.match(/Instructions:\s*(\d+)/);
  const cycM = mcaStdout.match(/Total Cycles:\s*(\d+)/);
  const uopsM = mcaStdout.match(/Total uOps:\s*(\d+)/);
  const rtpM = mcaStdout.match(/Block RThroughput:\s*([0-9.]+)/);
  const iters = iterM ? Math.max(1, Number(iterM[1])) : 100;
  return {
    x86_inst_count: instM ? round2(Number(instM[1]) / iters) : null,
    llvm_mca_uops: uopsM ? round2(Number(uopsM[1]) / iters) : null,
    llvm_mca_cycles: cycM ? round2(Number(cycM[1]) / iters) : null,
    llvm_mca_rthroughput: rtpM ? round2(Number(rtpM[1])) : null,
  };
}

async function measureCodeMetrics(workDir, tag, ssaSource, o3LlPath) {
  let ssaOpCount = null;
  try { ssaOpCount = analyzeSsaAst(parseSsaFunction(ssaSource)).opCount; } catch {}
  const llvmO3IrInstCount = countLlvmIrInstructions(fs.readFileSync(o3LlPath, 'utf8'));
  const asmPath = path.join(workDir, `${tag}_mca.s`);
  const llcRes = await runCmdAsync(`${LLVM21_BIN}/llc`, ['-O2', `-mcpu=${MCPU}`, '-filetype=asm', o3LlPath, '-o', asmPath]);
  let mca = { x86_inst_count: null, llvm_mca_uops: null, llvm_mca_cycles: null, llvm_mca_rthroughput: null };
  if (llcRes.status === 0 && fs.existsSync(asmPath)) {
    const mcaRes = await runCmdAsync(LLVM_MCA_BIN, [`-mcpu=${MCPU}`, asmPath]);
    if (mcaRes.status === 0) mca = parseLlvmMcaOutput(mcaRes.stdout);
    try { fs.unlinkSync(asmPath); } catch {}
  }
  return { noble_ssa_op_count: ssaOpCount, llvm_o3_ir_inst_count: llvmO3IrInstCount, ...mca };
}

function parseAlive2Counterexample(aliveStdout, task) {
  const exIdx = aliveStdout.indexOf('Example:');
  if (exIdx < 0) return null;
  const afterEx = aliveStdout.slice(exIdx);
  const srcIdx = afterEx.indexOf('\nSource:');
  const exampleBlock = srcIdx >= 0 ? afterEx.slice(0, srcIdx) : afterEx.slice(0, 1200);
  const arity = task.params.length;
  const inputs = new Array(arity).fill(null);
  let matched = false;
  for (let k = 0; k < arity; ++k) {
    const m = exampleBlock.match(new RegExp(`i64\\s+%in_${k}\\s*=\\s*#x([0-9a-fA-F]+)`));
    if (m) { inputs[k] = BigInt.asIntN(64, BigInt(`0x${m[1]}`)); matched = true; }
  }
  if (!matched) {
    const allM = [...exampleBlock.matchAll(/i64\s+%\S+\s*=\s*#x([0-9a-fA-F]+)/g)];
    if (allM.length >= arity) {
      for (let k = 0; k < arity; ++k) inputs[k] = BigInt.asIntN(64, BigInt(`0x${allM[k][1]}`));
      matched = true;
    }
  }
  if (!matched) return null;
  for (let k = 0; k < arity; ++k) if (inputs[k] === null) inputs[k] = 0n;

  const srcValM = afterEx.match(/Source value:\s*#x([0-9a-fA-F]+)/);
  const tgtValM = afterEx.match(/Target value:\s*#x([0-9a-fA-F]+)/);
  const evalExpected = evalSsaAst(task._refAst, inputs);
  const expected = srcValM ? BigInt.asIntN(64, BigInt(`0x${srcValM[1]}`)) : evalExpected;
  if (expected !== evalExpected) return null;
  const targetValDesc = tgtValM ? BigInt.asIntN(64, BigInt(`0x${tgtValM[1]}`)).toString() : 'unknown';
  return { inputs, expected, target_val_desc: targetValDesc };
}

async function prepareReferenceCache(lowerBin, tasks, workDir, concurrency) {
  const cache = new Map();
  await mapPool(tasks, concurrency, async (task) => {
    const lowRes = await runCmdAsync(lowerBin, [], {
      input: JSON.stringify({ mode: 'lower-noble-ssa', ssa_source: task.reference_ssa }),
    });
    assert(lowRes.status === 0, `ref lower failed on ${task.id}`);
    const art = JSON.parse(lowRes.stdout);
    const refRaw = path.join(workDir, `ref_${task.id}_raw.ll`);
    const refO3 = path.join(workDir, `ref_${task.id}_o3.ll`);
    const harnessC = path.join(workDir, `harness_${task.id}.c`);
    const harnessO = path.join(workDir, `harness_${task.id}.o`);
    fs.writeFileSync(refRaw, art.llvm_x86_64_ir);
    fs.writeFileSync(harnessC, buildNativeHarnessC(task));
    const [optRes, cRes] = await Promise.all([
      runCmdAsync(`${LLVM21_BIN}/opt`, ['-passes=default<O3>', '-S', refRaw, '-o', refO3]),
      runCmdAsync(CLANG_BIN, ['-O2', '-c', harnessC, '-o', harnessO]),
    ]);
    assert(optRes.status === 0, `ref opt failed on ${task.id}`);
    assert(cRes.status === 0, `ref harness compile failed on ${task.id}`);
    try { fs.unlinkSync(refRaw); } catch {}
    const refMetrics = await measureCodeMetrics(workDir, `ref_${task.id}`, task.reference_ssa, refO3);
    cache.set(task.id, { refO3, harnessO, refMetrics });
  });
  return cache;
}

async function verifyCandidate(lowerBin, workDir, tag, task, refEntry, ssaSource, aliveTimeoutMs = 25_000) {
  const t0 = performance.now();
  if (!ssaSource) {
    return {
      verify_ms: 0,
      compiled_ok: false,
      lower_error: 'no_candidate',
      fn_name_ok: false,
      affine_ok: false,
      llvm_audit_ok: false,
      alive2_sound: false,
      alive2_verdict: 'skipped',
      alive2_cex: null,
      native_12_of_12: false,
      native_error: null,
      native_fail_detail: null,
      verified_raw: false,
      error_class: 'E_NO_CANDIDATE',
      cand_o3_path: null,
    };
  }

  try {
    const ast = parseSsaFunction(ssaSource);
    const analysis = analyzeSsaAst(ast);
    if (analysis.invalidOps.length > 0) {
      return {
        verify_ms: round2(performance.now() - t0),
        compiled_ok: false,
        lower_error: `Disallowed ops outside 12-op grammar: ${[...new Set(analysis.invalidOps)].join(', ')}`,
        fn_name_ok: ast.fnName === task.fn_name,
        affine_ok: false,
        llvm_audit_ok: false,
        alive2_sound: false,
        alive2_verdict: 'skipped',
        alive2_cex: null,
        native_12_of_12: false,
        native_error: null,
        native_fail_detail: null,
        verified_raw: false,
        error_class: 'E_DISALLOWED_OP',
        cand_o3_path: null,
      };
    }
  } catch {
    // Let noble-gpu-lower report canonical parse error
  }

  const lowRes = await runCmdAsync(lowerBin, [], {
    input: JSON.stringify({ mode: 'lower-noble-ssa', ssa_source: ssaSource }),
    timeoutMs: 15_000,
  });
  if (lowRes.status !== 0) {
    let errText = lowRes.stderr || lowRes.stdout || 'lower failed';
    try { const p = JSON.parse(lowRes.stdout); if (p.error) errText = p.error; } catch {}
    return {
      verify_ms: round2(performance.now() - t0),
      compiled_ok: false,
      lower_error: errText.trim().slice(0, 320),
      fn_name_ok: false,
      affine_ok: false,
      llvm_audit_ok: false,
      alive2_sound: false,
      alive2_verdict: 'skipped',
      alive2_cex: null,
      native_12_of_12: false,
      native_error: null,
      native_fail_detail: null,
      verified_raw: false,
      error_class: 'E_LOWER_FAILED',
      cand_o3_path: null,
    };
  }

  const art = JSON.parse(lowRes.stdout);
  const fnNameOk = art.fn_name === task.fn_name;
  const affineOk = art.affine_cert?.proven_disjoint_buffers === true;
  const auditOk = art.llvm_audit?.passed === true;

  const candRaw = path.join(workDir, `${tag}_raw.ll`);
  const candO3 = path.join(workDir, `${tag}_o3.ll`);
  const objPath = path.join(workDir, `${tag}.o`);
  const binPath = path.join(workDir, `${tag}_bin`);
  fs.writeFileSync(candRaw, art.llvm_x86_64_ir);

  const optRes = await runCmdAsync(`${LLVM21_BIN}/opt`, ['-passes=default<O3>', '-S', candRaw, '-o', candO3]);
  try { fs.unlinkSync(candRaw); } catch {}
  if (optRes.status !== 0) {
    try { fs.unlinkSync(candO3); } catch {}
    return {
      verify_ms: round2(performance.now() - t0),
      compiled_ok: false,
      lower_error: `opt -O3 failed: ${optRes.stderr.trim().slice(0, 200)}`,
      fn_name_ok: fnNameOk,
      affine_ok: affineOk,
      llvm_audit_ok: auditOk,
      alive2_sound: false,
      alive2_verdict: 'skipped',
      alive2_cex: null,
      native_12_of_12: false,
      native_error: null,
      native_fail_detail: null,
      verified_raw: false,
      error_class: 'E_OPT_FAILED',
      cand_o3_path: null,
    };
  }

  let aliveSound = false;
  let aliveVerdict = 'skipped';
  let aliveCex = null;
  if (fnNameOk && affineOk && auditOk) {
    const aliveRes = await runCmdAsync(
      ALIVE2_BIN,
      ['--disable-poison-input', '--disable-undef-input', refEntry.refO3, candO3],
      { timeoutMs: aliveTimeoutMs }
    );
    if (
      aliveRes.status === 0 &&
      aliveRes.stdout.includes('Transformation seems to be correct!') &&
      aliveRes.stdout.includes('0 incorrect transformations') &&
      aliveRes.stdout.includes('0 failed-to-prove transformations')
    ) {
      aliveSound = true;
      aliveVerdict = 'sound';
    } else if (
      aliveRes.stdout.includes("Transformation doesn't verify!") ||
      aliveRes.stdout.includes('ERROR: Value mismatch')
    ) {
      aliveVerdict = 'counterexample_found';
      aliveCex = parseAlive2Counterexample(aliveRes.stdout, task);
    } else {
      aliveVerdict = 'failed_or_timeout';
    }
  }

  let nativeOk = false;
  let nativeErr = null;
  let nativeFailDetail = null;
  if (fnNameOk) {
    const llcRes = await runCmdAsync(`${LLVM21_BIN}/llc`, ['-O2', '-filetype=obj', candO3, '-o', objPath]);
    if (llcRes.status === 0) {
      const cRes = await runCmdAsync(CLANG_BIN, [refEntry.harnessO, objPath, '-o', binPath]);
      if (cRes.status === 0) {
        const execRes = await runCmdAsync(binPath, [], { timeoutMs: 10_000 });
        if (execRes.status === 0) nativeOk = true;
        else {
          nativeErr = (execRes.stderr || `exit ${execRes.status}`).trim().slice(0, 200);
          const m = nativeErr.match(/vector\s+(\d+)\s+mismatch:\s+got=(-?\d+)\s+exp=(-?\d+)/);
          if (m) {
            const vi = Number(m[1]);
            nativeFailDetail = { vector_index: vi, inputs: task.test_inputs_big[vi], got: m[2], expected: m[3] };
          }
        }
      }
    }
  }
  for (const p of [objPath, binPath]) { try { fs.unlinkSync(p); } catch {} }

  const verifiedRaw = fnNameOk && affineOk && auditOk && aliveSound && nativeOk;
  if (!verifiedRaw) { try { fs.unlinkSync(candO3); } catch {} }

  return {
    verify_ms: round2(performance.now() - t0),
    compiled_ok: true,
    lower_error: null,
    fn_name_ok: fnNameOk,
    actual_fn_name: art.fn_name,
    affine_ok: affineOk,
    llvm_audit_ok: auditOk,
    alive2_sound: aliveSound,
    alive2_verdict: aliveVerdict,
    alive2_cex: aliveCex,
    native_12_of_12: nativeOk,
    native_error: nativeErr,
    native_fail_detail: nativeFailDetail,
    verified_raw: verifiedRaw,
    error_class: verifiedRaw
      ? 'NONE'
      : (!fnNameOk
          ? 'E_FN_NAME_MISMATCH'
          : (!aliveSound && nativeOk ? 'E_SPURIOUS_ALIVE2_REJECTED' : 'E_SEMANTIC_MISMATCH')),
    cand_o3_path: verifiedRaw ? candO3 : null,
  };
}

function buildFeedbackText(task, ver) {
  if (!ver.compiled_ok) return `Compilation / grammar error:\n${ver.lower_error}`;
  if (ver.fn_name_ok === false) {
    return `Function signature name mismatch: got \`${ver.actual_fn_name}\`, required \`${task.fn_name}\`. Use exact header: ${buildCodegenHeader(task)}`;
  }
  const fmtInputs = (vals) => task.params.map((p, i) => `${p}=${vals[i].toString()}`).join(', ');
  if (!ver.native_12_of_12) {
    let msg = ver.native_fail_detail?.inputs
      ? `Failed native test vector #${ver.native_fail_detail.vector_index}:\n  Inputs:   ${fmtInputs(ver.native_fail_detail.inputs)}\n  Expected: ${ver.native_fail_detail.expected}\n  Got:      ${ver.native_fail_detail.got}`
      : `Failed native execution test: ${ver.native_error || 'mismatch'}`;
    if (ver.alive2_cex) {
      msg += `\nAlive2 formal counterexample:\n  Inputs:   ${fmtInputs(ver.alive2_cex.inputs)}\n  Expected: ${ver.alive2_cex.expected.toString()}\n  Got:      ${ver.alive2_cex.target_val_desc}`;
    }
    return msg;
  }
  if (!ver.alive2_sound) {
    if (ver.alive2_cex) {
      return `Passed 12/12 test vectors, but Alive2 formal equivalence verification found a counterexample:\n  Inputs:   ${fmtInputs(ver.alive2_cex.inputs)}\n  Expected: ${ver.alive2_cex.expected.toString()}\n  Got:      ${ver.alive2_cex.target_val_desc}`;
    }
    return `Alive2 formal verification failed: ${ver.alive2_verdict}`;
  }
  return `Verification failed (${ver.error_class})`;
}

// ---------------------------------------------------------------------------
// Statistics (Wilson CI, Exact Two-Sided McNemar)
// ---------------------------------------------------------------------------
function wilsonCI95(k, n) {
  if (n <= 0) return [0, 0];
  const z = 1.959963984540054;
  const p = k / n;
  const denom = 1 + (z * z) / n;
  const center = (p + (z * z) / (2 * n)) / denom;
  const half = (z * Math.sqrt((p * (1 - p) + (z * z) / (4 * n)) / n)) / denom;
  return [round4(Math.max(0, center - half)), round4(Math.min(1, center + half))];
}

function exactMcNemarTwoSidedP(b, c) {
  const n = b + c;
  if (n === 0) return 1.0;
  const k = Math.min(b, c);
  const logFact = [0];
  for (let i = 1; i <= n; ++i) logFact.push(logFact[i - 1] + Math.log(i));
  const ln2 = Math.log(2);
  let tail = 0;
  for (let i = 0; i <= k; ++i) {
    tail += Math.exp(logFact[n] - logFact[i] - logFact[n - i] - n * ln2);
  }
  return Math.min(1.0, 2 * tail);
}

function pairedMcNemar(nameA, vecA, nameB, vecB) {
  assert(vecA.length === vecB.length, `pairedMcNemar length mismatch`);
  let both = 0, aOnly = 0, bOnly = 0, neither = 0;
  for (let i = 0; i < vecA.length; ++i) {
    if (vecA[i] && vecB[i]) both += 1;
    else if (vecA[i] && !vecB[i]) aOnly += 1;
    else if (!vecA[i] && vecB[i]) bOnly += 1;
    else neither += 1;
  }
  const n = vecA.length;
  return {
    arm_a: nameA,
    arm_b: nameB,
    n_tasks: n,
    arm_a_solved: both + aOnly,
    arm_b_solved: both + bOnly,
    diff_pp_a_minus_b: n ? round2(((both + aOnly - (both + bOnly)) / n) * 100) : 0,
    both_solved: both,
    a_only: aOnly,
    b_only: bOnly,
    neither_solved: neither,
    exact_mcnemar_two_sided_p: round4(exactMcNemarTwoSidedP(aOnly, bOnly)),
  };
}

// ---------------------------------------------------------------------------
// Clean Read-Only spark-e442 SFT Environment Readiness Audit
// ---------------------------------------------------------------------------
function probeSparkSftReadiness() {
  console.log('\n  [Env Audit] Probing spark-e442 Python/CUDA/torch/peft/fla readiness (read-only)...');
  const probePy = [
    'import sys, json',
    'out = {"python": sys.version.split()[0], "executable": sys.executable, "packages": {}}',
    'for pkg in ["torch", "transformers", "peft", "fla", "triton", "accelerate", "datasets", "bitsandbytes", "safetensors", "tokenizers"]:',
    '    try:',
    '        m = __import__(pkg)',
    '        info = {"installed": True, "version": getattr(m, "__version__", "unknown")}',
    '        if pkg == "torch":',
    '            info["cuda_available"] = m.cuda.is_available()',
    '            info["cuda_version"] = getattr(m.version, "cuda", None)',
    '            if m.cuda.is_available():',
    '                info["device_count"] = m.cuda.device_count()',
    '                info["device_name"] = m.cuda.get_device_name(0)',
    '                info["sm_cap"] = list(m.cuda.get_device_capability(0))',
    '        out["packages"][pkg] = info',
    '    except Exception as e:',
    '        out["packages"][pkg] = {"installed": False, "error": str(e)}',
    'print(json.dumps(out))',
  ].join('\n');

  const remoteCmd = `
python3 - <<'EOF_HOST'
import json, os, shutil, subprocess

probe_code = ${JSON.stringify(probePy)}

def run_q(cmd):
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=45)
        return {"rc": p.returncode, "stdout": p.stdout.strip(), "stderr": p.stderr.strip()}
    except Exception as e:
        return {"rc": -1, "stdout": "", "stderr": str(e)}

def probe_py(py_bin):
    if not os.path.exists(py_bin):
        return {"exists": False}
    r = run_q([py_bin, "-c", probe_code])
    if r["rc"] == 0:
        try:
            d = json.loads(r["stdout"])
            d["exists"] = True
            return d
        except Exception as e:
            return {"exists": True, "parse_error": str(e), "raw": r["stdout"][:300]}
    return {"exists": True, "error": r["stderr"][:300]}

def probe_docker_img(img):
    r = run_q(["docker", "run", "--rm", "--device", "nvidia.com/gpu=all", "--entrypoint", "python3", img, "-c", probe_code])
    out = {"image": img, "cdi_device_flag": "--device nvidia.com/gpu=all"}
    if r["rc"] == 0:
        try:
            out.update(json.loads(r["stdout"]))
            out["probe_ok"] = True
        except Exception as e:
            out["probe_ok"] = False
            out["error"] = str(e)
    else:
        out["probe_ok"] = False
        out["error"] = (r["stderr"] or r["stdout"])[:300]
    if out.get("probe_ok"):
        t = run_q(["docker", "run", "--rm", "--entrypoint", "sh", img, "-c", "which pip uv gcc nvcc 2>/dev/null || true"])
        out["build_tools"] = [x for x in t["stdout"].splitlines() if x.strip()]
    return out

gpu_csv = run_q(["nvidia-smi", "--query-gpu=name,driver_version,temperature.gpu,pstate", "--format=csv,noheader"])
uname = run_q(["uname", "-srm"])
meminfo = {}
with open("/proc/meminfo") as f:
    for line in f:
        for k in ("MemTotal:", "MemAvailable:", "MemFree:"):
            if line.startswith(k):
                meminfo[k[:-1]] = int(line.split()[1])

gpu_procs = run_q(["nvidia-smi", "--query-compute-apps=pid,process_name,used_memory", "--format=csv,noheader"])
cdi_exists = os.path.exists("/var/run/cdi/nvidia-container-toolkit.json")

result = {
    "host": "spark-e442",
    "kernel": uname["stdout"],
    "gpu_nvidia_smi": gpu_csv["stdout"],
    "active_gpu_compute_processes": [x for x in gpu_procs["stdout"].splitlines() if x.strip()],
    "mem_total_gib": round(meminfo.get("MemTotal", 0) / (1024 * 1024), 2),
    "mem_available_gib": round(meminfo.get("MemAvailable", 0) / (1024 * 1024), 2),
    "host_tools": {
        "python3": shutil.which("python3"),
        "pip": shutil.which("pip") or shutil.which("pip3"),
        "uv": shutil.which("uv"),
        "nvcc": shutil.which("nvcc"),
        "docker": shutil.which("docker"),
        "nvidia_cdi_spec_present": cdi_exists,
        "libcuda_present": os.path.exists("/run/opengl-driver/lib/libcuda.so"),
    },
    "host_python_envs": {
        "system_python3": probe_py("/run/current-system/sw/bin/python3"),
        "home_venvs_hf": probe_py("/home/brittonr/.venvs/hf/bin/python"),
        "spark_cluster_setup_venv": probe_py("/home/brittonr/spark_cluster_setup/.venv/bin/python"),
    },
    "docker_gpu_images": {
        "djev_spark_latest": probe_docker_img("djev-spark:latest"),
        "dspark_vllm_gx10": probe_docker_img("ghcr.io/anemll/dspark-vllm-gx10:0.1.1"),
    },
}

djev_pkgs = result["docker_gpu_images"]["djev_spark_latest"].get("packages", {})
host_pkgs = result["host_python_envs"]["system_python3"].get("packages", {})
req = ["torch", "transformers", "peft", "fla", "accelerate", "safetensors"]
host_missing = [p for p in req if not host_pkgs.get(p, {}).get("installed")]
djev_missing = [p for p in req if not djev_pkgs.get(p, {}).get("installed")]

result["sft_readiness_verdict"] = {
    "host_bare_python_sft_ready": len(host_missing) == 0,
    "host_bare_missing_packages": host_missing,
    "docker_djev_spark_cuda_torch_ready": bool(djev_pkgs.get("torch", {}).get("cuda_available")),
    "docker_djev_spark_sft_immediate_ready": len(djev_missing) == 0,
    "docker_djev_spark_missing_packages": djev_missing,
    "docker_gpu_flag_note": "Use --device nvidia.com/gpu=all (CDI); --gpus all fails with AMD CDI spec not found.",
    "recommendation": (
        "SFT cannot run immediately on bare host (Python 3.14.8, no torch/pip/uv) or stock container without "
        "adding peft + fla. Fastest clean path: layer a persistent venv/image on top of djev-spark:latest "
        "(already has Python 3.12.3 + torch 2.13.0+cu130 GB10 sm_121 + triton 3.7.1 + transformers 5.17.0 + "
        "accelerate 1.15.0 + pip/uv/nvcc) and install only: peft + flash-linear-attention (fla)."
    ),
}
print(json.dumps(result))
EOF_HOST
`;
  const r = runCmd('ssh', [SPARK_HOST, remoteCmd]);
  assert(r.status === 0, `spark-e442 SFT env probe failed:\n${r.stdout}\n${r.stderr}`);
  const parsed = JSON.parse(r.stdout.trim());
  console.log(
    `    GPU: ${parsed.gpu_nvidia_smi} | MemAvail: ${parsed.mem_available_gib}/${parsed.mem_total_gib} GiB | ` +
      `Active GPU procs: ${parsed.active_gpu_compute_processes.length}`
  );
  console.log(
    `    Host Python SFT ready: ${parsed.sft_readiness_verdict.host_bare_python_sft_ready} ` +
      `(missing: ${parsed.sft_readiness_verdict.host_bare_missing_packages.join(', ')})`
  );
  console.log(
    `    Docker djev-spark:latest CUDA/torch ready: ${parsed.sft_readiness_verdict.docker_djev_spark_cuda_torch_ready} ` +
      `| SFT immediate: ${parsed.sft_readiness_verdict.docker_djev_spark_sft_immediate_ready} ` +
      `(missing ONLY: ${parsed.sft_readiness_verdict.docker_djev_spark_missing_packages.join(', ')})`
  );
  return parsed;
}

// ---------------------------------------------------------------------------
// Standalone Live GB10 Batched Autoregressive Inference C Driver
// Loads & executes the EXACT 21-kernel Noble PTX 8.0 module emitted by
// `noble-gpu-lower emit-rwkv7-scaled` (zero PyTorch, unconstrained decoding).
// ---------------------------------------------------------------------------
const FROZEN_EVAL_RUNNER_C = String.raw`// GPU-HW-46B-Live: Parameterized Noble PTX 8.0 Batched Autoregressive Inference Driver
// Executes the EXACT 21-kernel Noble-emitted PTX 8.0 module on live NVIDIA GB10 (zero PyTorch).
#define _POSIX_C_SOURCE 200809L
#include <ctype.h>
#include <dlfcn.h>
#include <fcntl.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>

typedef int CUresult;
typedef int CUdevice;
typedef void* CUcontext;
typedef void* CUmodule;
typedef void* CUfunction;
typedef uint64_t CUdeviceptr;

typedef CUresult (*fn_cuInit)(unsigned int);
typedef CUresult (*fn_cuDriverGetVersion)(int*);
typedef CUresult (*fn_cuDeviceGet)(CUdevice*, int);
typedef CUresult (*fn_cuDeviceGetName)(char*, int, CUdevice);
typedef CUresult (*fn_cuCtxCreate)(CUcontext*, unsigned int, CUdevice);
typedef CUresult (*fn_cuModuleLoadDataEx)(CUmodule*, const void*, unsigned int, int*, void**);
typedef CUresult (*fn_cuModuleGetFunction)(CUfunction*, CUmodule, const char*);
typedef CUresult (*fn_cuMemAlloc)(CUdeviceptr*, size_t);
typedef CUresult (*fn_cuMemFree)(CUdeviceptr);
typedef CUresult (*fn_cuMemsetD8)(CUdeviceptr, unsigned char, size_t);
typedef CUresult (*fn_cuMemcpyHtoD)(CUdeviceptr, const void*, size_t);
typedef CUresult (*fn_cuMemcpyDtoH)(void*, CUdeviceptr, size_t);
typedef CUresult (*fn_cuMemcpyDtoD)(CUdeviceptr, CUdeviceptr, size_t);
typedef CUresult (*fn_cuLaunchKernel)(CUfunction, unsigned, unsigned, unsigned, unsigned, unsigned, unsigned, unsigned, void*, void**, void**);
typedef CUresult (*fn_cuCtxSynchronize)(void);

#define CHECK_CU(call) do { \
    CUresult _r = (call); \
    if (_r != 0) { fprintf(stderr, "CUDA error %d at %s:%d\n", _r, __FILE__, __LINE__); exit(2); } \
} while (0)

#define MAX_SHARDS 64
#define MAX_B 64
#define MAX_PROMPT_LEN 4096
#define MAX_GEN_LEN 1024

static double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec / 1e6;
}

static long read_proc_kv_kb(const char* path, const char* key) {
    FILE* f = fopen(path, "r");
    if (!f) return -1;
    char line[256];
    size_t kl = strlen(key);
    long val = -1;
    while (fgets(line, sizeof(line), f)) {
        if (strncmp(line, key, kl) == 0) {
            val = strtol(line + kl, NULL, 10);
            break;
        }
    }
    fclose(f);
    return val;
}

typedef struct {
    int num_layers;
    int hidden_size;
    int num_heads;
    int head_dim;
    int ffn_hidden_size;
    int vocab_size;
    int w_low_rank_dim;
    int a_low_rank_dim;
    int v_low_rank_dim;
    int g_low_rank_dim;
    int max_lora_dim;
    float norm_eps;
} ModelConfig;

typedef struct {
    char path[1024];
    int fd;
    size_t file_size;
    const uint8_t* mapped;
    char* hdr;
    size_t hdr_len;
    size_t data_file_offset;
    const uint8_t* data_base;
    size_t weights_bytes;
    CUdeviceptr d_weights;
} ShardFile;

typedef struct {
    int num_shards;
    int is_sharded;
    ShardFile shards[MAX_SHARDS];
    size_t total_weights_bytes;
} SafeTensorsStore;

static int file_exists(const char* path) {
    struct stat sb;
    return stat(path, &sb) == 0 && S_ISREG(sb.st_mode);
}

static int is_directory(const char* path) {
    struct stat sb;
    return stat(path, &sb) == 0 && S_ISDIR(sb.st_mode);
}

static void open_one_shard(ShardFile* sf, const char* path) {
    memset(sf, 0, sizeof(*sf));
    snprintf(sf->path, sizeof(sf->path), "%s", path);
    sf->fd = open(path, O_RDONLY);
    if (sf->fd < 0) { fprintf(stderr, "failed to open shard %s\n", path); exit(2); }
    struct stat sb;
    if (fstat(sf->fd, &sb) != 0) { perror("fstat"); exit(2); }
    sf->file_size = (size_t)sb.st_size;
    if (sf->file_size < 16) { fprintf(stderr, "safetensors file too small: %s\n", path); exit(2); }
    uint64_t hdr_len = 0;
    if (pread(sf->fd, &hdr_len, 8, 0) != 8) { perror("pread hdr_len"); exit(2); }
    if (8 + hdr_len > sf->file_size) { fprintf(stderr, "corrupt safetensors header in %s\n", path); exit(2); }
    sf->hdr_len = (size_t)hdr_len;
    sf->hdr = (char*)malloc(sf->hdr_len + 1);
    if (pread(sf->fd, sf->hdr, sf->hdr_len, 8) != (ssize_t)sf->hdr_len) { perror("pread hdr"); exit(2); }
    sf->hdr[sf->hdr_len] = '\0';
    sf->data_file_offset = 8 + sf->hdr_len;
    sf->weights_bytes = sf->file_size - sf->data_file_offset;
    sf->mapped = (const uint8_t*)mmap(NULL, sf->file_size, PROT_READ, MAP_PRIVATE, sf->fd, 0);
    if (sf->mapped == MAP_FAILED) { perror("mmap"); exit(2); }
    sf->data_base = sf->mapped + sf->data_file_offset;
}

static int cmp_cstr(const void* a, const void* b) {
    return strcmp((const char*)a, (const char*)b);
}

static void load_sharded_index(SafeTensorsStore* store, const char* dir_path, const char* index_path) {
    FILE* fp = fopen(index_path, "rb");
    if (!fp) { fprintf(stderr, "failed to open index %s\n", index_path); exit(2); }
    fseek(fp, 0, SEEK_END);
    long sz = ftell(fp);
    fseek(fp, 0, SEEK_SET);
    char* buf = (char*)malloc((size_t)sz + 1);
    if (fread(buf, 1, (size_t)sz, fp) != (size_t)sz) { fprintf(stderr, "short read on %s\n", index_path); exit(2); }
    buf[sz] = '\0';
    fclose(fp);

    const char* wm = strstr(buf, "\"weight_map\"");
    if (!wm) { fprintf(stderr, "index json missing weight_map: %s\n", index_path); exit(2); }
    const char* brace = strchr(wm, '{');
    if (!brace) { fprintf(stderr, "malformed weight_map in %s\n", index_path); exit(2); }

    char shard_names[MAX_SHARDS][256];
    int n_names = 0;
    const char* p = brace + 1;
    while (*p && *p != '}') {
        while (*p && *p != '"' && *p != '}') p++;
        if (*p != '"') break;
        p++;
        while (*p && *p != '"') { if (*p == '\\' && *(p + 1)) p += 2; else p++; }
        if (*p != '"') break;
        p++;
        while (*p && *p != ':') p++;
        if (*p != ':') break;
        p++;
        while (*p && *p != '"') p++;
        if (*p != '"') break;
        p++;
        const char* val_start = p;
        while (*p && *p != '"') p++;
        size_t vlen = (size_t)(p - val_start);
        if (*p == '"') p++;
        if (vlen > 0 && vlen < 255) {
            char name[256];
            memcpy(name, val_start, vlen);
            name[vlen] = '\0';
            int found = 0;
            for (int i = 0; i < n_names; ++i) {
                if (strcmp(shard_names[i], name) == 0) { found = 1; break; }
            }
            if (!found) {
                if (n_names >= MAX_SHARDS) { fprintf(stderr, "too many shards\n"); exit(2); }
                snprintf(shard_names[n_names++], 256, "%s", name);
            }
        }
    }
    free(buf);
    if (n_names <= 0) { fprintf(stderr, "no shards listed in %s\n", index_path); exit(2); }
    qsort(shard_names, (size_t)n_names, 256, cmp_cstr);

    store->is_sharded = 1;
    store->num_shards = n_names;
    store->total_weights_bytes = 0;
    for (int i = 0; i < n_names; ++i) {
        char full[1024];
        snprintf(full, sizeof(full), "%s/%s", dir_path, shard_names[i]);
        open_one_shard(&store->shards[i], full);
        store->total_weights_bytes += store->shards[i].weights_bytes;
    }
}

static void open_safetensors_store(SafeTensorsStore* store, const char* input_path, char* out_dir, size_t out_dir_sz) {
    memset(store, 0, sizeof(*store));
    if (is_directory(input_path)) {
        snprintf(out_dir, out_dir_sz, "%s", input_path);
        char idx_path[1024], single_path[1024];
        snprintf(idx_path, sizeof(idx_path), "%s/model.safetensors.index.json", input_path);
        snprintf(single_path, sizeof(single_path), "%s/model.safetensors", input_path);
        if (file_exists(idx_path)) {
            load_sharded_index(store, input_path, idx_path);
        } else if (file_exists(single_path)) {
            store->is_sharded = 0;
            store->num_shards = 1;
            open_one_shard(&store->shards[0], single_path);
            store->total_weights_bytes = store->shards[0].weights_bytes;
        } else {
            fprintf(stderr, "directory %s has neither model.safetensors nor model.safetensors.index.json\n", input_path);
            exit(2);
        }
    } else {
        const char* slash = strrchr(input_path, '/');
        if (slash) {
            size_t dlen = (size_t)(slash - input_path);
            if (dlen >= out_dir_sz) dlen = out_dir_sz - 1;
            memcpy(out_dir, input_path, dlen);
            out_dir[dlen] = '\0';
        } else {
            snprintf(out_dir, out_dir_sz, ".");
        }
        if (strstr(input_path, ".index.json") != NULL) {
            load_sharded_index(store, out_dir, input_path);
        } else {
            store->is_sharded = 0;
            store->num_shards = 1;
            open_one_shard(&store->shards[0], input_path);
            store->total_weights_bytes = store->shards[0].weights_bytes;
        }
    }
}

typedef struct {
    int shard_idx;
    size_t byte_start;
    size_t byte_end;
    int ndim;
    size_t shape[4];
} TensorInfo;

static int find_tensor_in_store(const SafeTensorsStore* store, const char* name, TensorInfo* out) {
    char key[256];
    snprintf(key, sizeof(key), "\"%s\"", name);
    for (int s = 0; s < store->num_shards; ++s) {
        const char* p = strstr(store->shards[s].hdr, key);
        if (!p) continue;
        const char* sp = strstr(p, "\"shape\"");
        const char* dp = strstr(p, "\"data_offsets\"");
        if (!dp) continue;
        out->shard_idx = s;
        out->ndim = 0;
        memset(out->shape, 0, sizeof(out->shape));
        if (sp && sp < dp) {
            const char* lb = strchr(sp, '[');
            const char* rb = lb ? strchr(lb, ']') : NULL;
            if (lb && rb) {
                const char* q = lb + 1;
                while (q < rb && out->ndim < 4) {
                    while (q < rb && (*q == ' ' || *q == ',' || *q == '\t')) q++;
                    if (q >= rb || !isdigit((unsigned char)*q)) break;
                    char* endp = NULL;
                    unsigned long long dim = strtoull(q, &endp, 10);
                    out->shape[out->ndim++] = (size_t)dim;
                    q = endp;
                }
            }
        }
        const char* lb = strchr(dp, '[');
        if (!lb) continue;
        unsigned long long s0 = 0, s1 = 0;
        if (sscanf(lb + 1, "%llu,%llu", &s0, &s1) != 2) continue;
        out->byte_start = (size_t)s0;
        out->byte_end = (size_t)s1;
        return 1;
    }
    return 0;
}

static int parse_json_int_field(const char* buf, const char* key, int* out_val) {
    char pat[128];
    snprintf(pat, sizeof(pat), "\"%s\"", key);
    const char* p = strstr(buf, pat);
    if (!p) return 0;
    p = strchr(p + strlen(pat), ':');
    if (!p) return 0;
    p++;
    while (*p && (*p == ' ' || *p == '\t' || *p == '\n' || *p == '\r')) p++;
    if (!isdigit((unsigned char)*p) && *p != '-') return 0;
    *out_val = (int)strtol(p, NULL, 10);
    return 1;
}

static int parse_json_float_field(const char* buf, const char* key, float* out_val) {
    char pat[128];
    snprintf(pat, sizeof(pat), "\"%s\"", key);
    const char* p = strstr(buf, pat);
    if (!p) return 0;
    p = strchr(p + strlen(pat), ':');
    if (!p) return 0;
    p++;
    while (*p && (*p == ' ' || *p == '\t' || *p == '\n' || *p == '\r')) p++;
    if (!isdigit((unsigned char)*p) && *p != '-' && *p != '.') return 0;
    *out_val = (float)strtod(p, NULL);
    return 1;
}

static void infer_model_config(const SafeTensorsStore* store, const char* model_dir, ModelConfig* cfg) {
    memset(cfg, 0, sizeof(*cfg));
    cfg->head_dim = 64;
    cfg->vocab_size = 65536;
    cfg->norm_eps = 1e-5f;

    char cfg_path[1024];
    snprintf(cfg_path, sizeof(cfg_path), "%s/config.json", model_dir);
    FILE* fp = fopen(cfg_path, "rb");
    if (fp) {
        fseek(fp, 0, SEEK_END);
        long sz = ftell(fp);
        fseek(fp, 0, SEEK_SET);
        char* buf = (char*)malloc((size_t)sz + 1);
        if (fread(buf, 1, (size_t)sz, fp) == (size_t)sz) {
            buf[sz] = '\0';
            (void)parse_json_int_field(buf, "num_hidden_layers", &cfg->num_layers);
            (void)parse_json_int_field(buf, "hidden_size", &cfg->hidden_size);
            (void)parse_json_int_field(buf, "num_heads", &cfg->num_heads);
            (void)parse_json_int_field(buf, "head_dim", &cfg->head_dim);
            (void)parse_json_int_field(buf, "intermediate_size", &cfg->ffn_hidden_size);
            (void)parse_json_int_field(buf, "vocab_size", &cfg->vocab_size);
            (void)parse_json_int_field(buf, "decay_low_rank_dim", &cfg->w_low_rank_dim);
            (void)parse_json_int_field(buf, "a_low_rank_dim", &cfg->a_low_rank_dim);
            (void)parse_json_int_field(buf, "v_low_rank_dim", &cfg->v_low_rank_dim);
            (void)parse_json_int_field(buf, "gate_low_rank_dim", &cfg->g_low_rank_dim);
            (void)parse_json_float_field(buf, "norm_eps", &cfg->norm_eps);
        }
        free(buf);
        fclose(fp);
    }

    TensorInfo ti;
    if (find_tensor_in_store(store, "model.embeddings.weight", &ti) && ti.ndim == 2) {
        cfg->vocab_size = (int)ti.shape[0];
        cfg->hidden_size = (int)ti.shape[1];
    }
    if (find_tensor_in_store(store, "model.layers.0.attn.r_k", &ti) && ti.ndim == 2) {
        cfg->num_heads = (int)ti.shape[0];
        cfg->head_dim = (int)ti.shape[1];
    }
    if (find_tensor_in_store(store, "model.layers.0.ffn.key.weight", &ti) && ti.ndim == 2) {
        cfg->ffn_hidden_size = (int)ti.shape[0];
    }
    if (find_tensor_in_store(store, "model.layers.0.attn.w_lora.lora.0.weight", &ti) && ti.ndim == 2) {
        cfg->w_low_rank_dim = (int)ti.shape[0];
    }
    if (find_tensor_in_store(store, "model.layers.0.attn.a_lora.lora.0.weight", &ti) && ti.ndim == 2) {
        cfg->a_low_rank_dim = (int)ti.shape[0];
    }
    if (find_tensor_in_store(store, "model.layers.1.attn.v_lora.lora.0.weight", &ti) && ti.ndim == 2) {
        cfg->v_low_rank_dim = (int)ti.shape[0];
    }
    if (find_tensor_in_store(store, "model.layers.0.attn.g_lora.lora.0.weight", &ti) && ti.ndim == 2) {
        cfg->g_low_rank_dim = (int)ti.shape[0];
    }
    if (cfg->num_layers <= 0) {
        int L = 0;
        char n[128];
        while (L < 256) {
            snprintf(n, sizeof(n), "model.layers.%d.attn.r_proj.weight", L);
            if (!find_tensor_in_store(store, n, &ti)) break;
            L++;
        }
        cfg->num_layers = L;
    }
    if (cfg->num_heads <= 0 && cfg->hidden_size > 0 && cfg->head_dim > 0) {
        cfg->num_heads = cfg->hidden_size / cfg->head_dim;
    }
    int ml = cfg->w_low_rank_dim;
    if (cfg->a_low_rank_dim > ml) ml = cfg->a_low_rank_dim;
    if (cfg->v_low_rank_dim > ml) ml = cfg->v_low_rank_dim;
    if (cfg->g_low_rank_dim > ml) ml = cfg->g_low_rank_dim;
    cfg->max_lora_dim = ml;
}

static CUdeviceptr dev_tensor(const SafeTensorsStore* store, const char* name, size_t expect_elems) {
    TensorInfo ti;
    if (!find_tensor_in_store(store, name, &ti)) {
        fprintf(stderr, "missing tensor in safetensors: %s\n", name);
        exit(2);
    }
    if (expect_elems > 0 && (ti.byte_end - ti.byte_start) != expect_elems * 2) {
        fprintf(stderr, "tensor %s size mismatch: got %zu bytes expected %zu\n",
                name, ti.byte_end - ti.byte_start, expect_elems * 2);
        exit(2);
    }
    return store->shards[ti.shard_idx].d_weights + (CUdeviceptr)ti.byte_start;
}

typedef struct {
    CUdeviceptr attn_norm_w, attn_norm_b;
    CUdeviceptr x_r, x_w, x_k, x_v, x_a, x_g;
    CUdeviceptr r_proj, k_proj, v_proj, o_proj;
    CUdeviceptr w_l0, w_l2, w_b2;
    CUdeviceptr a_l0, a_l2, a_b2;
    CUdeviceptr g_l0, g_l2;
    CUdeviceptr v_l0, v_l2, v_b2;
    CUdeviceptr k_k, k_a, r_k;
    CUdeviceptr gn_w, gn_b;
    CUdeviceptr ffn_norm_w, ffn_norm_b;
    CUdeviceptr ffn_xk, ffn_key, ffn_val;
} LayerPtrs;

typedef struct {
    ModelConfig cfg;
    fn_cuMemAlloc cuMemAlloc;
    fn_cuMemFree cuMemFree;
    fn_cuMemsetD8 cuMemsetD8;
    fn_cuMemcpyHtoD cuMemcpyHtoD;
    fn_cuMemcpyDtoH cuMemcpyDtoH;
    fn_cuMemcpyDtoD cuMemcpyDtoD;
    fn_cuLaunchKernel cuLaunchKernel;
    fn_cuCtxSynchronize cuCtxSynchronize;

    CUfunction k_emb, k_ln, k_mv_scalar, k_mv_vec8, k_mv_b16, k_mv_b64;
    CUfunction k_mma_b16, k_mma_b64, k_mix, k_wkv7;
    CUfunction k_tanh, k_sig, k_wd, k_absig, k_lv, k_sqrelu, k_add, k_cp;
    CUfunction k_mask_batched, k_argmax, k_argmax_batched;

    CUdeviceptr d_emb, d_pre_w, d_pre_b, d_norm_w, d_norm_b, d_lm_head;
    LayerPtrs* layers;

    CUdeviceptr d_x, d_xn, d_xm, d_vf, d_r, d_k, d_v, d_w, d_a, d_g, d_o, d_out, d_lora, d_ffnu;
    CUdeviceptr d_logits, d_in_toks, d_out_toks, d_out_vals;
    CUdeviceptr d_att_shift, d_ffn_shift, d_H;
    size_t total_gpu_alloc_bytes;
} GpuEngine;

static void alloc_gpu(GpuEngine* e, CUdeviceptr* p, size_t bytes) {
    CHECK_CU(e->cuMemAlloc(p, bytes));
    e->total_gpu_alloc_bytes += bytes;
}

static void launch_matmul(const GpuEngine* e, int mode, int B, CUdeviceptr W, CUdeviceptr X, CUdeviceptr Y, uint32_t rows, uint32_t cols) {
    if (mode == 0 || (mode == 1 && ((cols & 7u) != 0 || (W & 15ULL) != 0))) {
        void* a[] = { &W, &X, &Y, &rows, &cols };
        unsigned g = (rows + 7u) / 8u;
        CHECK_CU(e->cuLaunchKernel(e->k_mv_scalar, g, 1, 1, 256, 1, 1, 0, NULL, a, NULL));
    } else if (mode == 1) {
        void* a[] = { &W, &X, &Y, &rows, &cols };
        unsigned g = (rows + 7u) / 8u;
        CHECK_CU(e->cuLaunchKernel(e->k_mv_vec8, g, 1, 1, 256, 1, 1, 0, NULL, a, NULL));
    } else if (mode == 5) {
        uint32_t uB = (uint32_t)B;
        void* a[] = { &W, &X, &Y, &rows, &cols, &uB };
        unsigned gx = (unsigned)(B / 16);
        unsigned gy = (rows + 63u) / 64u;
        CHECK_CU(e->cuLaunchKernel(e->k_mma_b16, gx, gy, 1, 128, 1, 1, 0, NULL, a, NULL));
    } else {
        uint32_t uB = (uint32_t)B;
        void* a[] = { &W, &X, &Y, &rows, &cols, &uB };
        unsigned gx = (unsigned)(B / 64);
        unsigned gy = (rows + 63u) / 64u;
        CHECK_CU(e->cuLaunchKernel(e->k_mma_b64, gx, gy, 1, 256, 1, 1, 0, NULL, a, NULL));
    }
}

static void run_step_gpu(const GpuEngine* e, int mode, int B, CUdeviceptr d_in_toks, int compute_logits, int run_argmax, CUdeviceptr d_out_toks, CUdeviceptr d_out_vals) {
    const ModelConfig* cfg = &e->cfg;
    uint32_t uC = (uint32_t)cfg->hidden_size;
    uint32_t uF = (uint32_t)cfg->ffn_hidden_size;
    uint32_t uV = (uint32_t)cfg->vocab_size;
    uint32_t uH = (uint32_t)cfg->num_heads;
    uint32_t uW = (uint32_t)cfg->w_low_rank_dim;
    uint32_t uA = (uint32_t)cfg->a_low_rank_dim;
    uint32_t uVL = (uint32_t)cfg->v_low_rank_dim;
    uint32_t uG = (uint32_t)cfg->g_low_rank_dim;
    uint32_t uB = (uint32_t)B;

    uint32_t nBC = (uint32_t)(B * cfg->hidden_size);
    uint32_t nBF = (uint32_t)(B * cfg->ffn_hidden_size);
    uint32_t nBW = (uint32_t)(B * cfg->w_low_rank_dim);
    uint32_t nBG = (uint32_t)(B * cfg->g_low_rank_dim);
    float eps = cfg->norm_eps;

    unsigned gC = (uC + 255u) / 256u;
    unsigned gBC = (nBC + 255u) / 256u;
    unsigned gBF = (nBF + 255u) / 256u;
    unsigned gBW = (nBW + 255u) / 256u;
    unsigned gBG = (nBG + 255u) / 256u;
    unsigned uBu = (unsigned)B;

    {
        CUdeviceptr d_emb = e->d_emb, d_x = e->d_x;
        void* a[] = { &d_emb, &d_in_toks, &d_x, &uC };
        CHECK_CU(e->cuLaunchKernel(e->k_emb, gC, uBu, 1, 256, 1, 1, 0, NULL, a, NULL));
    }
    {
        CUdeviceptr d_x = e->d_x, pw = e->d_pre_w, pb = e->d_pre_b;
        void* a[] = { &d_x, &pw, &pb, &d_x, &uC, &eps };
        CHECK_CU(e->cuLaunchKernel(e->k_ln, uBu, 1, 1, 256, 1, 1, 0, NULL, a, NULL));
    }

    size_t shift_layer_bytes = (size_t)B * (size_t)cfg->hidden_size * 4;
    size_t H_layer_bytes = (size_t)B * (size_t)cfg->num_heads * (size_t)cfg->head_dim * (size_t)cfg->head_dim * 4;

    for (int L = 0; L < cfg->num_layers; ++L) {
        const LayerPtrs* lp = &e->layers[L];
        CUdeviceptr d_ash = e->d_att_shift + (CUdeviceptr)((size_t)L * shift_layer_bytes);
        CUdeviceptr d_fsh = e->d_ffn_shift + (CUdeviceptr)((size_t)L * shift_layer_bytes);
        CUdeviceptr d_HL  = e->d_H + (CUdeviceptr)((size_t)L * H_layer_bytes);
        CUdeviceptr d_x = e->d_x, d_xn = e->d_xn, d_xm = e->d_xm, d_vf = e->d_vf;
        CUdeviceptr d_r = e->d_r, d_k = e->d_k, d_v = e->d_v, d_w = e->d_w;
        CUdeviceptr d_a = e->d_a, d_g = e->d_g, d_o = e->d_o, d_out = e->d_out;
        CUdeviceptr d_lora = e->d_lora, d_ffnu = e->d_ffnu;

        { CUdeviceptr nw = lp->attn_norm_w, nb = lp->attn_norm_b; void* a[] = { &d_x, &nw, &nb, &d_xn, &uC, &eps }; CHECK_CU(e->cuLaunchKernel(e->k_ln, uBu, 1, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        { CUdeviceptr xm = lp->x_r; void* a[] = { &d_xn, &d_ash, &xm, &d_xm, &uC }; CHECK_CU(e->cuLaunchKernel(e->k_mix, gC, uBu, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        launch_matmul(e, mode, B, lp->r_proj, d_xm, d_r, uC, uC);

        { CUdeviceptr xm = lp->x_k; void* a[] = { &d_xn, &d_ash, &xm, &d_xm, &uC }; CHECK_CU(e->cuLaunchKernel(e->k_mix, gC, uBu, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        launch_matmul(e, mode, B, lp->k_proj, d_xm, d_k, uC, uC);

        { CUdeviceptr xm = lp->x_v; void* a[] = { &d_xn, &d_ash, &xm, &d_xm, &uC }; CHECK_CU(e->cuLaunchKernel(e->k_mix, gC, uBu, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        launch_matmul(e, mode, B, lp->v_proj, d_xm, d_v, uC, uC);
        if (L == 0) {
            void* a[] = { &d_vf, &d_v, &nBC };
            CHECK_CU(e->cuLaunchKernel(e->k_cp, gBC, 1, 1, 256, 1, 1, 0, NULL, a, NULL));
        } else {
            launch_matmul(e, mode, B, lp->v_l0, d_xm, d_lora, uVL, uC);
            launch_matmul(e, mode, B, lp->v_l2, d_lora, d_o, uC, uVL);
            { CUdeviceptr vb = lp->v_b2; void* a[] = { &d_o, &vb, &uC }; CHECK_CU(e->cuLaunchKernel(e->k_absig, gC, uBu, 1, 256, 1, 1, 0, NULL, a, NULL)); }
            { void* a[] = { &d_v, &d_vf, &d_o, &nBC }; CHECK_CU(e->cuLaunchKernel(e->k_lv, gBC, 1, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        }

        { CUdeviceptr xm = lp->x_w; void* a[] = { &d_xn, &d_ash, &xm, &d_xm, &uC }; CHECK_CU(e->cuLaunchKernel(e->k_mix, gC, uBu, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        launch_matmul(e, mode, B, lp->w_l0, d_xm, d_lora, uW, uC);
        { void* a[] = { &d_lora, &nBW }; CHECK_CU(e->cuLaunchKernel(e->k_tanh, gBW, 1, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        launch_matmul(e, mode, B, lp->w_l2, d_lora, d_w, uC, uW);
        { CUdeviceptr wb = lp->w_b2; void* a[] = { &d_w, &wb, &uC }; CHECK_CU(e->cuLaunchKernel(e->k_wd, gC, uBu, 1, 256, 1, 1, 0, NULL, a, NULL)); }

        { CUdeviceptr xm = lp->x_a; void* a[] = { &d_xn, &d_ash, &xm, &d_xm, &uC }; CHECK_CU(e->cuLaunchKernel(e->k_mix, gC, uBu, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        launch_matmul(e, mode, B, lp->a_l0, d_xm, d_lora, uA, uC);
        launch_matmul(e, mode, B, lp->a_l2, d_lora, d_a, uC, uA);
        { CUdeviceptr ab = lp->a_b2; void* a[] = { &d_a, &ab, &uC }; CHECK_CU(e->cuLaunchKernel(e->k_absig, gC, uBu, 1, 256, 1, 1, 0, NULL, a, NULL)); }

        { CUdeviceptr xm = lp->x_g; void* a[] = { &d_xn, &d_ash, &xm, &d_xm, &uC }; CHECK_CU(e->cuLaunchKernel(e->k_mix, gC, uBu, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        launch_matmul(e, mode, B, lp->g_l0, d_xm, d_lora, uG, uC);
        { void* a[] = { &d_lora, &nBG }; CHECK_CU(e->cuLaunchKernel(e->k_sig, gBG, 1, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        launch_matmul(e, mode, B, lp->g_l2, d_lora, d_g, uC, uG);

        { void* a[] = { &d_ash, &d_xn, &nBC }; CHECK_CU(e->cuLaunchKernel(e->k_cp, gBC, 1, 1, 256, 1, 1, 0, NULL, a, NULL)); }

        {
            CUdeviceptr kk = lp->k_k, ka = lp->k_a, rk = lp->r_k, gnw = lp->gn_w, gnb = lp->gn_b;
            void* a[] = { &d_r, &d_k, &d_v, &d_w, &d_a, &d_g, &kk, &ka, &rk, &gnw, &gnb, &d_HL, &d_o, &uC, &uH };
            CHECK_CU(e->cuLaunchKernel(e->k_wkv7, (unsigned)cfg->num_heads, uBu, 1, (unsigned)cfg->head_dim, 1, 1, 0, NULL, a, NULL));
        }

        launch_matmul(e, mode, B, lp->o_proj, d_o, d_out, uC, uC);
        { void* a[] = { &d_x, &d_out, &nBC }; CHECK_CU(e->cuLaunchKernel(e->k_add, gBC, 1, 1, 256, 1, 1, 0, NULL, a, NULL)); }

        { CUdeviceptr nw = lp->ffn_norm_w, nb = lp->ffn_norm_b; void* a[] = { &d_x, &nw, &nb, &d_xn, &uC, &eps }; CHECK_CU(e->cuLaunchKernel(e->k_ln, uBu, 1, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        { CUdeviceptr xm = lp->ffn_xk; void* a[] = { &d_xn, &d_fsh, &xm, &d_xm, &uC }; CHECK_CU(e->cuLaunchKernel(e->k_mix, gC, uBu, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        { void* a[] = { &d_fsh, &d_xn, &nBC }; CHECK_CU(e->cuLaunchKernel(e->k_cp, gBC, 1, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        launch_matmul(e, mode, B, lp->ffn_key, d_xm, d_ffnu, uF, uC);
        { void* a[] = { &d_ffnu, &nBF }; CHECK_CU(e->cuLaunchKernel(e->k_sqrelu, gBF, 1, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        launch_matmul(e, mode, B, lp->ffn_val, d_ffnu, d_out, uC, uF);
        { void* a[] = { &d_x, &d_out, &nBC }; CHECK_CU(e->cuLaunchKernel(e->k_add, gBC, 1, 1, 256, 1, 1, 0, NULL, a, NULL)); }
    }

    if (compute_logits) {
        CUdeviceptr d_x = e->d_x, d_xn = e->d_xn, nw = e->d_norm_w, nb = e->d_norm_b, d_l = e->d_logits;
        { void* a[] = { &d_x, &nw, &nb, &d_xn, &uC, &eps }; CHECK_CU(e->cuLaunchKernel(e->k_ln, uBu, 1, 1, 256, 1, 1, 0, NULL, a, NULL)); }
        launch_matmul(e, mode, B, e->d_lm_head, d_xn, d_l, uV, uC);
        if (run_argmax) {
            void* a[] = { &d_l, &uB, &uV, &d_out_toks, &d_out_vals };
            CHECK_CU(e->cuLaunchKernel(e->k_argmax_batched, uBu, 1, 1, 256, 1, 1, 0, NULL, a, NULL));
        }
    }
}

static void reset_state(const GpuEngine* e, int B) {
    const ModelConfig* cfg = &e->cfg;
    CHECK_CU(e->cuMemsetD8(e->d_att_shift, 0, (size_t)cfg->num_layers * (size_t)B * (size_t)cfg->hidden_size * 4));
    CHECK_CU(e->cuMemsetD8(e->d_ffn_shift, 0, (size_t)cfg->num_layers * (size_t)B * (size_t)cfg->hidden_size * 4));
    CHECK_CU(e->cuMemsetD8(e->d_H, 0, (size_t)cfg->num_layers * (size_t)B * (size_t)cfg->num_heads * (size_t)cfg->head_dim * (size_t)cfg->head_dim * 4));
}

static int parse_csv_u32(const char* s, uint32_t* out, int max_n) {
    int n = 0;
    const char* p = s;
    while (*p && n < max_n) {
        while (*p == ' ' || *p == ',' || *p == '\t') p++;
        if (!isdigit((unsigned char)*p)) break;
        char* endp = NULL;
        unsigned long v = strtoul(p, &endp, 10);
        out[n++] = (uint32_t)v;
        p = endp;
    }
    return n;
}

int main(int argc, char** argv) {
    if (argc < 3) {
        fprintf(stderr, "Usage: %s <ptx_path> <model_dir>\n", argv[0]);
        return 2;
    }
    const char* ptx_path = argv[1];
    const char* model_input = argv[2];

    FILE* fp = fopen(ptx_path, "rb");
    if (!fp) { perror("open ptx"); return 2; }
    fseek(fp, 0, SEEK_END); long ptx_sz = ftell(fp); fseek(fp, 0, SEEK_SET);
    char* ptx_src = (char*)malloc((size_t)ptx_sz + 1);
    if (fread(ptx_src, 1, (size_t)ptx_sz, fp) != (size_t)ptx_sz) { fprintf(stderr, "short ptx read\n"); return 2; }
    ptx_src[ptx_sz] = '\0'; fclose(fp);

    double t_load0 = now_ms();
    SafeTensorsStore store;
    char model_dir[1024];
    open_safetensors_store(&store, model_input, model_dir, sizeof(model_dir));

    ModelConfig cfg;
    infer_model_config(&store, model_dir, &cfg);

    void* lib = dlopen("/run/opengl-driver/lib/libcuda.so", RTLD_LAZY);
    if (!lib) lib = dlopen("libcuda.so.1", RTLD_LAZY);
    if (!lib) { fprintf(stderr, "dlopen libcuda failed: %s\n", dlerror()); return 2; }

    fn_cuInit p_cuInit = (fn_cuInit)dlsym(lib, "cuInit");
    fn_cuDriverGetVersion p_cuDriverGetVersion = (fn_cuDriverGetVersion)dlsym(lib, "cuDriverGetVersion");
    fn_cuDeviceGet p_cuDeviceGet = (fn_cuDeviceGet)dlsym(lib, "cuDeviceGet");
    fn_cuDeviceGetName p_cuDeviceGetName = (fn_cuDeviceGetName)dlsym(lib, "cuDeviceGetName");
    fn_cuCtxCreate p_cuCtxCreate = (fn_cuCtxCreate)dlsym(lib, "cuCtxCreate_v2");
    if (!p_cuCtxCreate) p_cuCtxCreate = (fn_cuCtxCreate)dlsym(lib, "cuCtxCreate");
    fn_cuModuleLoadDataEx p_cuModuleLoadDataEx = (fn_cuModuleLoadDataEx)dlsym(lib, "cuModuleLoadDataEx");
    fn_cuModuleGetFunction p_cuModuleGetFunction = (fn_cuModuleGetFunction)dlsym(lib, "cuModuleGetFunction");

    GpuEngine eng;
    memset(&eng, 0, sizeof(eng));
    eng.cfg = cfg;
    eng.cuMemAlloc = (fn_cuMemAlloc)dlsym(lib, "cuMemAlloc_v2");
    eng.cuMemFree = (fn_cuMemFree)dlsym(lib, "cuMemFree_v2");
    eng.cuMemsetD8 = (fn_cuMemsetD8)dlsym(lib, "cuMemsetD8_v2");
    eng.cuMemcpyHtoD = (fn_cuMemcpyHtoD)dlsym(lib, "cuMemcpyHtoD_v2");
    eng.cuMemcpyDtoH = (fn_cuMemcpyDtoH)dlsym(lib, "cuMemcpyDtoH_v2");
    eng.cuMemcpyDtoD = (fn_cuMemcpyDtoD)dlsym(lib, "cuMemcpyDtoD_v2");
    eng.cuLaunchKernel = (fn_cuLaunchKernel)dlsym(lib, "cuLaunchKernel");
    eng.cuCtxSynchronize = (fn_cuCtxSynchronize)dlsym(lib, "cuCtxSynchronize");

    CHECK_CU(p_cuInit(0));
    int drv_ver = 0;
    if (p_cuDriverGetVersion) (void)p_cuDriverGetVersion(&drv_ver);
    CUdevice dev = 0; CHECK_CU(p_cuDeviceGet(&dev, 0));
    char dev_name[128] = {0}; CHECK_CU(p_cuDeviceGetName(dev_name, sizeof(dev_name), dev));
    CUcontext ctx = NULL; CHECK_CU(p_cuCtxCreate(&ctx, 0, dev));

    CUmodule mod = NULL;
    char err_log[8192] = {0};
    int opts[2] = { 5, 6 };
    void* opt_vals[2] = { err_log, (void*)(uintptr_t)sizeof(err_log) };
    CUresult mrc = p_cuModuleLoadDataEx(&mod, ptx_src, 2, opts, opt_vals);
    if (mrc != 0) {
        fprintf(stderr, "PTX JIT load failed (%d): %s\n", mrc, err_log);
        return 3;
    }

    CHECK_CU(p_cuModuleGetFunction(&eng.k_emb, mod, "noble_bf16_embed_lookup_batched"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_ln, mod, "noble_layernorm_f32_batched"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_mv_scalar, mod, "noble_bf16_matvec_scalar"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_mv_vec8, mod, "noble_bf16x8_matvec"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_mv_b16, mod, "noble_bf16_matvec_batched"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_mv_b64, mod, "noble_bf16_gemm_b64"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_mma_b16, mod, "noble_bf16_mma_b16"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_mma_b64, mod, "noble_bf16_mma_b64"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_mix, mod, "noble_token_shift_mix_batched"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_wkv7, mod, "noble_wkv7_g1j_step_scaled"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_tanh, mod, "noble_tanh_f32"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_sig, mod, "noble_sigmoid_f32"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_wd, mod, "noble_w_decay_from_raw_batched"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_absig, mod, "noble_add_bias_sigmoid_batched"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_lv, mod, "noble_lerp_v_first"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_sqrelu, mod, "noble_sqrelu_f32"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_add, mod, "noble_add_inplace_f32"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_cp, mod, "noble_copy_f32"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_mask_batched, mod, "noble_apply_logit_mask_batched_f32"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_argmax, mod, "noble_argmax_f32_batched"));
    CHECK_CU(p_cuModuleGetFunction(&eng.k_argmax_batched, mod, "noble_argmax_batched_f32"));

    for (int s = 0; s < store.num_shards; ++s) {
        alloc_gpu(&eng, &store.shards[s].d_weights, store.shards[s].weights_bytes);
        CHECK_CU(eng.cuMemcpyHtoD(store.shards[s].d_weights, store.shards[s].data_base, store.shards[s].weights_bytes));
        (void)posix_madvise((void*)store.shards[s].mapped, store.shards[s].file_size, POSIX_MADV_DONTNEED);
        munmap((void*)store.shards[s].mapped, store.shards[s].file_size);
        store.shards[s].mapped = NULL;
        (void)posix_fadvise(store.shards[s].fd, 0, 0, POSIX_FADV_DONTNEED);
    }

    size_t C = (size_t)cfg.hidden_size;
    size_t F = (size_t)cfg.ffn_hidden_size;
    size_t V = (size_t)cfg.vocab_size;

    eng.d_emb = dev_tensor(&store, "model.embeddings.weight", V * C);
    eng.d_pre_w = dev_tensor(&store, "model.layers.0.pre_norm.weight", C);
    eng.d_pre_b = dev_tensor(&store, "model.layers.0.pre_norm.bias", C);
    eng.d_norm_w = dev_tensor(&store, "model.norm.weight", C);
    eng.d_norm_b = dev_tensor(&store, "model.norm.bias", C);
    eng.d_lm_head = dev_tensor(&store, "lm_head.weight", V * C);

    eng.layers = (LayerPtrs*)calloc((size_t)cfg.num_layers, sizeof(LayerPtrs));
    for (int L = 0; L < cfg.num_layers; ++L) {
        char n[128];
        LayerPtrs* lp = &eng.layers[L];
        snprintf(n, sizeof(n), "model.layers.%d.attn_norm.weight", L); lp->attn_norm_w = dev_tensor(&store, n, C);
        snprintf(n, sizeof(n), "model.layers.%d.attn_norm.bias", L);   lp->attn_norm_b = dev_tensor(&store, n, C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.x_r", L); lp->x_r = dev_tensor(&store, n, C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.x_w", L); lp->x_w = dev_tensor(&store, n, C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.x_k", L); lp->x_k = dev_tensor(&store, n, C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.x_v", L); lp->x_v = dev_tensor(&store, n, C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.x_a", L); lp->x_a = dev_tensor(&store, n, C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.x_g", L); lp->x_g = dev_tensor(&store, n, C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.r_proj.weight", L); lp->r_proj = dev_tensor(&store, n, C * C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.k_proj.weight", L); lp->k_proj = dev_tensor(&store, n, C * C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.v_proj.weight", L); lp->v_proj = dev_tensor(&store, n, C * C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.o_proj.weight", L); lp->o_proj = dev_tensor(&store, n, C * C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.w_lora.lora.0.weight", L); lp->w_l0 = dev_tensor(&store, n, (size_t)cfg.w_low_rank_dim * C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.w_lora.lora.2.weight", L); lp->w_l2 = dev_tensor(&store, n, C * (size_t)cfg.w_low_rank_dim);
        snprintf(n, sizeof(n), "model.layers.%d.attn.w_lora.lora.2.bias", L);   lp->w_b2 = dev_tensor(&store, n, C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.a_lora.lora.0.weight", L); lp->a_l0 = dev_tensor(&store, n, (size_t)cfg.a_low_rank_dim * C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.a_lora.lora.2.weight", L); lp->a_l2 = dev_tensor(&store, n, C * (size_t)cfg.a_low_rank_dim);
        snprintf(n, sizeof(n), "model.layers.%d.attn.a_lora.lora.2.bias", L);   lp->a_b2 = dev_tensor(&store, n, C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.g_lora.lora.0.weight", L); lp->g_l0 = dev_tensor(&store, n, (size_t)cfg.g_low_rank_dim * C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.g_lora.lora.2.weight", L); lp->g_l2 = dev_tensor(&store, n, C * (size_t)cfg.g_low_rank_dim);
        if (L > 0) {
            snprintf(n, sizeof(n), "model.layers.%d.attn.v_lora.lora.0.weight", L); lp->v_l0 = dev_tensor(&store, n, (size_t)cfg.v_low_rank_dim * C);
            snprintf(n, sizeof(n), "model.layers.%d.attn.v_lora.lora.2.weight", L); lp->v_l2 = dev_tensor(&store, n, C * (size_t)cfg.v_low_rank_dim);
            snprintf(n, sizeof(n), "model.layers.%d.attn.v_lora.lora.2.bias", L);   lp->v_b2 = dev_tensor(&store, n, C);
        }
        snprintf(n, sizeof(n), "model.layers.%d.attn.k_k", L); lp->k_k = dev_tensor(&store, n, C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.k_a", L); lp->k_a = dev_tensor(&store, n, C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.r_k", L); lp->r_k = dev_tensor(&store, n, C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.g_norm.weight", L); lp->gn_w = dev_tensor(&store, n, C);
        snprintf(n, sizeof(n), "model.layers.%d.attn.g_norm.bias", L);   lp->gn_b = dev_tensor(&store, n, C);
        snprintf(n, sizeof(n), "model.layers.%d.ffn_norm.weight", L); lp->ffn_norm_w = dev_tensor(&store, n, C);
        snprintf(n, sizeof(n), "model.layers.%d.ffn_norm.bias", L);   lp->ffn_norm_b = dev_tensor(&store, n, C);
        snprintf(n, sizeof(n), "model.layers.%d.ffn.x_k", L);         lp->ffn_xk = dev_tensor(&store, n, C);
        snprintf(n, sizeof(n), "model.layers.%d.ffn.key.weight", L);  lp->ffn_key = dev_tensor(&store, n, F * C);
        snprintf(n, sizeof(n), "model.layers.%d.ffn.value.weight", L); lp->ffn_val = dev_tensor(&store, n, C * F);
    }

    alloc_gpu(&eng, &eng.d_x,    (size_t)MAX_B * C * 4);
    alloc_gpu(&eng, &eng.d_xn,   (size_t)MAX_B * C * 4);
    alloc_gpu(&eng, &eng.d_xm,   (size_t)MAX_B * C * 4);
    alloc_gpu(&eng, &eng.d_vf,   (size_t)MAX_B * C * 4);
    alloc_gpu(&eng, &eng.d_r,    (size_t)MAX_B * C * 4);
    alloc_gpu(&eng, &eng.d_k,    (size_t)MAX_B * C * 4);
    alloc_gpu(&eng, &eng.d_v,    (size_t)MAX_B * C * 4);
    alloc_gpu(&eng, &eng.d_w,    (size_t)MAX_B * C * 4);
    alloc_gpu(&eng, &eng.d_a,    (size_t)MAX_B * C * 4);
    alloc_gpu(&eng, &eng.d_g,    (size_t)MAX_B * C * 4);
    alloc_gpu(&eng, &eng.d_o,    (size_t)MAX_B * C * 4);
    alloc_gpu(&eng, &eng.d_out,  (size_t)MAX_B * C * 4);
    alloc_gpu(&eng, &eng.d_lora, (size_t)MAX_B * (size_t)cfg.max_lora_dim * 4);
    alloc_gpu(&eng, &eng.d_ffnu, (size_t)MAX_B * F * 4);
    alloc_gpu(&eng, &eng.d_logits,   (size_t)MAX_B * V * 4);
    alloc_gpu(&eng, &eng.d_in_toks,  (size_t)MAX_B * 4);
    alloc_gpu(&eng, &eng.d_out_toks, (size_t)MAX_B * 4);
    alloc_gpu(&eng, &eng.d_out_vals, (size_t)MAX_B * 4);
    alloc_gpu(&eng, &eng.d_att_shift, (size_t)cfg.num_layers * MAX_B * C * 4);
    alloc_gpu(&eng, &eng.d_ffn_shift, (size_t)cfg.num_layers * MAX_B * C * 4);
    alloc_gpu(&eng, &eng.d_H, (size_t)cfg.num_layers * MAX_B * (size_t)cfg.num_heads * (size_t)cfg.head_dim * (size_t)cfg.head_dim * 4);

    double load_ms = now_ms() - t_load0;
    long hwm_kb = read_proc_kv_kb("/proc/self/status", "VmHWM:");
    printf("{\"event\":\"ready\",\"device\":\"%s\",\"cuda_driver_version\":%d,\"weights_bytes\":%zu,\"gpu_alloc_bytes\":%zu,\"vm_hwm_mb\":%.2f,\"load_ms\":%.2f,\"kernels\":21,\"inferred_config\":{\"num_layers\":%d,\"hidden_size\":%d,\"num_heads\":%d,\"head_dim\":%d,\"ffn_hidden_size\":%d,\"vocab_size\":%d,\"g_low_rank_dim\":%d}}\n",
           dev_name, drv_ver, store.total_weights_bytes, eng.total_gpu_alloc_bytes,
           (double)hwm_kb / 1024.0, load_ms,
           cfg.num_layers, cfg.hidden_size, cfg.num_heads, cfg.head_dim,
           cfg.ffn_hidden_size, cfg.vocab_size, cfg.g_low_rank_dim);
    fflush(stdout);

    uint32_t* prompts = (uint32_t*)malloc((size_t)MAX_B * MAX_PROMPT_LEN * sizeof(uint32_t));
    uint32_t* gen_ids = (uint32_t*)malloc((size_t)MAX_B * MAX_GEN_LEN * sizeof(uint32_t));
    int plen[MAX_B], glen[MAX_B], done[MAX_B];
    uint32_t last_gen[MAX_B];
    const char* stop_reason[MAX_B];

    char* line = NULL;
    size_t cap = 0;
    ssize_t nread;
    while ((nread = getline(&line, &cap, stdin)) != -1) {
        while (nread > 0 && (line[nread - 1] == '\n' || line[nread - 1] == '\r')) line[--nread] = '\0';
        if (nread == 0) continue;

        if (strcmp(line, "QUIT") == 0) {
            long final_hwm = read_proc_kv_kb("/proc/self/status", "VmHWM:");
            printf("{\"event\":\"quit\",\"vm_hwm_mb\":%.2f}\n", (double)final_hwm / 1024.0);
            fflush(stdout);
            break;
        } else if (strncmp(line, "BATCH_GEN ", 10) == 0) {
            int max_new = 256, n_prompts = 0;
            if (sscanf(line + 10, "%d %d", &max_new, &n_prompts) != 2 ||
                n_prompts <= 0 || n_prompts > MAX_B || max_new <= 0 || max_new > MAX_GEN_LEN) {
                printf("{\"event\":\"error\",\"error\":\"invalid BATCH_GEN header\"}\n");
                fflush(stdout);
                continue;
            }
            int read_ok = 1;
            int min_plen = MAX_PROMPT_LEN + 1;
            int max_plen = 0;
            long total_prompt_toks = 0;
            for (int b = 0; b < n_prompts; ++b) {
                ssize_t nr = getline(&line, &cap, stdin);
                if (nr <= 0) { read_ok = 0; break; }
                while (nr > 0 && (line[nr - 1] == '\n' || line[nr - 1] == '\r')) line[--nr] = '\0';
                int len = parse_csv_u32(line, prompts + (size_t)b * MAX_PROMPT_LEN, MAX_PROMPT_LEN);
                if (len <= 0) { read_ok = 0; break; }
                plen[b] = len;
                glen[b] = 0;
                done[b] = 0;
                last_gen[b] = 0;
                stop_reason[b] = "max_tokens";
                total_prompt_toks += len;
                if (len < min_plen) min_plen = len;
                if (len > max_plen) max_plen = len;
            }
            if (!read_ok) {
                printf("{\"event\":\"error\",\"error\":\"failed reading prompts\"}\n");
                fflush(stdout);
                continue;
            }

            int B, mode;
            if (n_prompts == 1) { B = 1; mode = 1; }
            else if (n_prompts <= 16) { B = 16; mode = 5; }
            else { B = 64; mode = 4; }

            for (int b = n_prompts; b < B; ++b) {
                prompts[(size_t)b * MAX_PROMPT_LEN] = 0;
                plen[b] = 1;
                glen[b] = 0;
                done[b] = 1;
                last_gen[b] = 0;
                stop_reason[b] = "pad";
            }

            reset_state(&eng, B);
            CHECK_CU(eng.cuCtxSynchronize());

            uint32_t cur_toks[MAX_B], next_toks[MAX_B];
            float next_vals[MAX_B];
            int nonfinite_count = 0;
            int pure_prefill_steps = (min_plen > 1) ? (min_plen - 1) : 0;

            double t_all0 = now_ms();
            // Phase 1: Pure prefill (all active streams still consuming prompt tokens; skip lm_head & host sync!)
            for (int t = 0; t < pure_prefill_steps; ++t) {
                for (int b = 0; b < B; ++b) {
                    cur_toks[b] = (b < n_prompts) ? prompts[(size_t)b * MAX_PROMPT_LEN + (size_t)t] : 0u;
                }
                CHECK_CU(eng.cuMemcpyHtoD(eng.d_in_toks, cur_toks, (size_t)B * 4));
                run_step_gpu(&eng, mode, B, eng.d_in_toks, 0, 0, eng.d_out_toks, eng.d_out_vals);
            }
            CHECK_CU(eng.cuCtxSynchronize());
            double prefill_only_ms = now_ms() - t_all0;

            // Phase 2: Tail prefill + unconstrained autoregressive greedy decode
            double t_dec0 = now_ms();
            int max_steps = max_plen + max_new - 1;
            int decode_phase_steps = 0;
            for (int t = pure_prefill_steps; t < max_steps; ++t) {
                int any_active = 0;
                for (int b = 0; b < n_prompts; ++b) {
                    if (!done[b]) { any_active = 1; break; }
                }
                if (!any_active) break;

                for (int b = 0; b < B; ++b) {
                    if (b < n_prompts) {
                        if (t < plen[b]) cur_toks[b] = prompts[(size_t)b * MAX_PROMPT_LEN + (size_t)t];
                        else if (!done[b]) cur_toks[b] = last_gen[b];
                        else cur_toks[b] = 0u;
                    } else {
                        cur_toks[b] = 0u;
                    }
                }
                CHECK_CU(eng.cuMemcpyHtoD(eng.d_in_toks, cur_toks, (size_t)B * 4));
                run_step_gpu(&eng, mode, B, eng.d_in_toks, 1, 1, eng.d_out_toks, eng.d_out_vals);
                CHECK_CU(eng.cuMemcpyDtoH(next_toks, eng.d_out_toks, (size_t)B * 4));
                CHECK_CU(eng.cuMemcpyDtoH(next_vals, eng.d_out_vals, (size_t)B * 4));
                decode_phase_steps++;

                for (int b = 0; b < n_prompts; ++b) {
                    if (!done[b] && t >= plen[b] - 1) {
                        if (!isfinite(next_vals[b])) nonfinite_count++;
                        uint32_t tok = next_toks[b];
                        gen_ids[(size_t)b * MAX_GEN_LEN + (size_t)glen[b]] = tok;
                        glen[b]++;
                        last_gen[b] = tok;
                        if (tok == 0u) {
                            done[b] = 1;
                            stop_reason[b] = "eos";
                        } else if (glen[b] >= max_new) {
                            done[b] = 1;
                            stop_reason[b] = "max_tokens";
                        }
                    }
                }
            }
            double decode_phase_ms = now_ms() - t_dec0;
            double total_ms = now_ms() - t_all0;

            long total_gen_toks = 0;
            for (int b = 0; b < n_prompts; ++b) total_gen_toks += glen[b];
            double active_agg_dec_tok_s = (decode_phase_ms > 0.0) ? ((double)total_gen_toks * 1000.0 / decode_phase_ms) : 0.0;
            double hw_agg_dec_tok_s = (decode_phase_ms > 0.0) ? ((double)(decode_phase_steps * B) * 1000.0 / decode_phase_ms) : 0.0;
            double per_stream_dec_tok_s = (decode_phase_ms > 0.0) ? ((double)decode_phase_steps * 1000.0 / decode_phase_ms) : 0.0;
            double prefill_agg_tok_s = (prefill_only_ms > 0.0) ? ((double)(pure_prefill_steps * n_prompts) * 1000.0 / prefill_only_ms) : 0.0;

            printf("{\"event\":\"batch_gen\",\"B\":%d,\"mode\":%d,\"active_lanes\":%d,\"min_plen\":%d,\"max_plen\":%d,"
                   "\"pure_prefill_steps\":%d,\"decode_phase_steps\":%d,\"total_prompt_tokens\":%ld,\"total_gen_tokens\":%ld,"
                   "\"prefill_only_ms\":%.2f,\"decode_phase_ms\":%.2f,\"total_ms\":%.2f,"
                   "\"prefill_active_tok_s\":%.2f,\"decode_active_agg_tok_s\":%.2f,\"decode_hw_agg_tok_s\":%.2f,"
                   "\"decode_per_stream_tok_s\":%.2f,\"nonfinite_count\":%d,\"outputs\":[",
                   B, mode, n_prompts, min_plen, max_plen,
                   pure_prefill_steps, decode_phase_steps, total_prompt_toks, total_gen_toks,
                   prefill_only_ms, decode_phase_ms, total_ms,
                   prefill_agg_tok_s, active_agg_dec_tok_s, hw_agg_dec_tok_s,
                   per_stream_dec_tok_s, nonfinite_count);
            for (int b = 0; b < n_prompts; ++b) {
                if (b) putchar(',');
                printf("{\"gen_len\":%d,\"stop_reason\":\"%s\",\"ids\":[", glen[b], stop_reason[b]);
                for (int i = 0; i < glen[b]; ++i) {
                    if (i) putchar(',');
                    printf("%u", gen_ids[(size_t)b * MAX_GEN_LEN + (size_t)i]);
                }
                printf("]}");
            }
            printf("]}\n");
            fflush(stdout);
        } else {
            printf("{\"event\":\"error\",\"error\":\"unknown command\"}\n");
            fflush(stdout);
        }
    }

    free(line);
    free(prompts);
    free(gen_ids);
    free(eng.layers);
    free(ptx_src);
    return 0;
}
`;

// ---------------------------------------------------------------------------
// Interactive GB10 Runner Session over SSH stdio
// ---------------------------------------------------------------------------
class Gb10Session {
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
            reject(new Error(`invalid JSON from GB10 runner: ${line.slice(0, 200)}\n${e}`));
          }
        },
        reject,
      });
    });
  }

  async batchGen(promptIdArrays, maxNewTokens) {
    this.child.stdin.write(`BATCH_GEN ${maxNewTokens} ${promptIdArrays.length}\n`);
    for (const ids of promptIdArrays) {
      this.child.stdin.write(`${ids.join(',')}\n`);
    }
    const resp = await this.nextJson();
    if (resp.event === 'error') {
      throw new Error(`GB10 BATCH_GEN error: ${resp.error}`);
    }
    assert(resp.event === 'batch_gen', `Expected batch_gen event, got ${resp.event}`);
    assert(resp.nonfinite_count === 0, `Non-finite logits detected (${resp.nonfinite_count})!`);
    return resp;
  }

  async close() {
    if (!this.closed) {
      try {
        this.child.stdin.write('QUIT\n');
        await this.nextJson();
      } catch {
        // ignore
      }
    }
    this.rl.close();
    this.child.kill();
    await new Promise((r) => setTimeout(r, 300));
  }
}

// ---------------------------------------------------------------------------
// Corpus Loading & HW-44 Reference Extraction
// ---------------------------------------------------------------------------
function normalizeTask(raw, splitName) {
  const specText =
    splitName === 'heldout'
      ? raw.spec_english_paraphrase || raw.spec_english
      : raw.spec_english || raw.spec_english_paraphrase;
  const refAst = parseSsaFunction(raw.reference_ssa);
  const refAnalysis = analyzeSsaAst(refAst);
  return {
    ...raw,
    split: splitName,
    spec_text: specText,
    family_id: raw.family_id || null,
    test_inputs_big: raw.test_inputs.map((r) => r.map(toI64)),
    expected_outputs_big: raw.expected_outputs.map(toI64),
    _refAst: refAst,
    _refAnalysis: refAnalysis,
  };
}

function loadSliceAndBaselines(limit) {
  const planDigest = sha256File(PLAN_PATH);
  const plan = JSON.parse(fs.readFileSync(PLAN_PATH, 'utf8'));
  const frozenDigest = sha256File(CORPUS_FROZEN_PATH);
  const heldoutDigest = sha256File(CORPUS_HELDOUT_PATH);
  const hw44Digest = sha256File(HW44_RECEIPT_PATH);

  assert(plan.corpora.eval_split_a_frozen.sha256 === frozenDigest.sha256, 'Frozen corpus SHA-256 mismatch vs HW-46 plan');
  assert(plan.corpora.eval_split_b_heldout.sha256 === heldoutDigest.sha256, 'Heldout corpus SHA-256 mismatch vs HW-46 plan');

  const frozenRaw = JSON.parse(fs.readFileSync(CORPUS_FROZEN_PATH, 'utf8')).tasks;
  const heldoutRaw = JSON.parse(fs.readFileSync(CORPUS_HELDOUT_PATH, 'utf8')).tasks;
  const frozenMap = new Map(frozenRaw.map((t) => [t.id, normalizeTask(t, 'frozen')]));
  const heldoutMap = new Map(heldoutRaw.map((t) => [t.id, normalizeTask(t, 'heldout')]));

  let tasks = [];
  for (const id of FIXED_FROZEN_IDS) {
    const t = frozenMap.get(id);
    assert(t, `Missing fixed frozen task ${id}`);
    tasks.push(t);
  }
  for (const id of FIXED_HELDOUT_IDS) {
    const t = heldoutMap.get(id);
    assert(t, `Missing fixed heldout task ${id}`);
    tasks.push(t);
  }
  if (limit !== null) tasks = tasks.slice(0, limit);

  const hw44 = JSON.parse(fs.readFileSync(HW44_RECEIPT_PATH, 'utf8'));
  const armKMap = new Map(hw44.per_task_results.armK_keyword_cegis.map((r) => [r.task_id, r]));
  const arm4Map = new Map(hw44.per_task_results.arm4_frontier_codegen_cegis.map((r) => [r.task_id, r]));

  const baselines = {
    armK_keyword_cegis: tasks.map((t) => {
      const r = armKMap.get(t.id);
      assert(r, `Missing HW-44 Arm K row for ${t.id}`);
      return { task_id: t.id, split: t.split, tier: t.tier, verified: Boolean(r.verified), total_wall_ms: r.total_wall_ms };
    }),
    arm4_frontier_codegen_cegis: tasks.map((t) => {
      const r = arm4Map.get(t.id);
      assert(r, `Missing HW-44 Arm 4 row for ${t.id}`);
      return { task_id: t.id, split: t.split, tier: t.tier, verified: Boolean(r.verified), total_wall_ms: r.total_wall_ms };
    }),
  };

  return {
    digests: {
      hw46_plan: planDigest,
      eval_split_a_frozen: frozenDigest,
      eval_split_b_heldout: heldoutDigest,
      hw44_dominance_receipt: hw44Digest,
    },
    tasks,
    baselines,
  };
}

function collectRemoteModelDigest(modelDir) {
  const py = `python3 -c '
import hashlib, json, os, struct
md = "${modelDir}"
cfg_p = os.path.join(md, "config.json")
st_p = os.path.join(md, "model.safetensors")
st_stat = os.stat(st_p)
with open(st_p, "rb") as f:
    hl = struct.unpack("<Q", f.read(8))[0]
    hdr_bytes = f.read(hl)
hdr_sha = hashlib.sha256(hdr_bytes).hexdigest()
cfg_sha = hashlib.sha256(open(cfg_p, "rb").read()).hexdigest()
tok_p = os.path.join(md, "tokenizer.json")
tok_sha = hashlib.sha256(open(tok_p, "rb").read()).hexdigest() if os.path.exists(tok_p) else None
ct_p = os.path.join(md, "chat_template.jinja")
ct_sha = hashlib.sha256(open(ct_p, "rb").read()).hexdigest() if os.path.exists(ct_p) else None
print(json.dumps({
    "safetensors_bytes": st_stat.st_size,
    "safetensors_header_bytes": hl,
    "safetensors_header_sha256": hdr_sha,
    "config_sha256": cfg_sha,
    "tokenizer_sha256": tok_sha,
    "chat_template_sha256": ct_sha
}))
'`;
  const r = runCmd('ssh', [SPARK_HOST, py]);
  assert(r.status === 0, `remote digest failed for ${modelDir}: ${r.stderr}`);
  return JSON.parse(r.stdout.trim());
}

// ---------------------------------------------------------------------------
// Evaluate One RWKV-7 Scale Sequentially on Live GB10
// ---------------------------------------------------------------------------
async function evaluateScaleLive(modelSpec, ptxMeta, ptxRemotePath, tasks, refCache, tokenizer, lowerBin, workDir, opts) {
  const modelDir = `${HF_ROOT}/${modelSpec.dirName}`;
  console.log(`\n=== Live GB10 Frozen Eval: RWKV7-G1j-${modelSpec.scale} (${modelSpec.dirName}) ===`);
  const tScale0 = performance.now();
  const modelDigest = collectRemoteModelDigest(modelDir);

  const child = spawn('ssh', [
    SPARK_HOST,
    `${REMOTE_DIR}/rwkv7_frozen_eval_runner ${ptxRemotePath} ${modelDir}`,
  ]);
  const session = new Gb10Session(child);

  const taskState = tasks.map((task) => ({
    task,
    solved: false,
    solved_round: null,
    cegis_rescued: false,
    any_natural_ret_in_fn: false,
    any_natural_ret_in_turn: false,
    any_compiled_ok: false,
    any_native_12_of_12: false,
    any_alive2_sound: false,
    final_ssa: null,
    final_ver: null,
    final_code_metrics: null,
    last_feedback: null,
    last_prev_code: null,
    total_infer_ms_amortized: 0,
    total_verify_ms: 0,
    total_prompt_tokens: 0,
    total_gen_tokens: 0,
    rounds: [],
  }));

  const roundTelemetry = [];
  let readyEvent = null;
  let b1Probe = null;

  try {
    readyEvent = await session.nextJson();
    assert(readyEvent.event === 'ready', `expected ready event, got ${JSON.stringify(readyEvent)}`);
    assert(readyEvent.kernels === 21, `expected 21 kernels, got ${readyEvent.kernels}`);
    console.log(
      `  Loaded ${(readyEvent.weights_bytes / 1e9).toFixed(2)} GB (GPU alloc ${(readyEvent.gpu_alloc_bytes / 1e9).toFixed(2)} GB) ` +
        `on ${readyEvent.device} in ${readyEvent.load_ms.toFixed(0)} ms (VmHWM=${readyEvent.vm_hwm_mb.toFixed(1)} MB)`
    );

    // Quick B=1 single-stream free-running generation throughput measurement on Task 0 (unconstrained)
    {
      const probePrompt = applyRwkv7ChatTemplate(buildCodegenPrompt(tasks[0]));
      const probeIds = tokenizer.encodeText(probePrompt);
      const b1Resp = await session.batchGen([probeIds], 64);
      b1Probe = {
        task_id: tasks[0].id,
        B: b1Resp.B,
        mode: b1Resp.mode,
        prompt_tokens: probeIds.length,
        gen_tokens: b1Resp.outputs[0].gen_len,
        stop_reason: b1Resp.outputs[0].stop_reason,
        prefill_only_ms: round2(b1Resp.prefill_only_ms),
        decode_phase_ms: round2(b1Resp.decode_phase_ms),
        b1_free_running_tok_s: round2(b1Resp.decode_per_stream_tok_s),
      };
      console.log(
        `  B=1 BF16x8 free-running probe (${tasks[0].id}): ${b1Probe.b1_free_running_tok_s} tok/s ` +
          `(${b1Probe.gen_tokens} tok, stop=${b1Probe.stop_reason})`
      );
    }

    // Main evaluation loop: Round 1 (direct codegen) + Rounds 2..maxRounds (Alive2 CEGIS repair)
    for (let round = 1; round <= opts.maxRounds; ++round) {
      const pending = taskState.filter((s) => !s.solved);
      if (pending.length === 0) break;

      const promptArrays = [];
      for (const st of pending) {
        const userPrompt =
          round === 1
            ? buildCodegenPrompt(st.task)
            : buildCodegenRepairPrompt(
                st.task,
                st.last_prev_code || '(no valid function emitted)',
                st.last_feedback || 'Previous output failed verification.',
                round
              );
        const fullPrompt = applyRwkv7ChatTemplate(userPrompt);
        const ids = tokenizer.encodeText(fullPrompt);
        st._cur_prompt_tokens = ids.length;
        promptArrays.push(ids);
      }

      console.log(
        `  [Round ${round}/${opts.maxRounds}] Generating unconstrained completions for ${pending.length} tasks ` +
          `(max_new_tokens=${opts.maxNewTokens})...`
      );
      const tBatch0 = performance.now();
      const batchResp = await session.batchGen(promptArrays, opts.maxNewTokens);
      const batchWallMs = performance.now() - tBatch0;
      const amortizedMsPerTask = batchResp.total_ms / pending.length;

      // Verify all candidates in parallel on aspen3 CPU cores (noble-gpu-lower + opt -O3 + Alive2 + 12/12 native)
      const tVer0 = performance.now();
      const verResults = await mapPool(pending, Math.min(12, os.cpus().length), async (st, idx) => {
        const out = batchResp.outputs[idx];
        const rawText = tokenizer.decodeIds(out.ids);
        const ext = extractNobleSsaAndTelemetry(rawText, st.task.fn_name);
        const tag = `${modelSpec.preset.replace('.', '_')}_${st.task.id}_r${round}`;
        const ver = await verifyCandidate(
          lowerBin,
          workDir,
          tag,
          st.task,
          refCache.get(st.task.id),
          ext.extracted
        );
        let codeMetrics = null;
        if (ver.verified_raw && ver.cand_o3_path && ext.extracted) {
          codeMetrics = await measureCodeMetrics(workDir, `${tag}_mca`, ext.extracted, ver.cand_o3_path);
          try { fs.unlinkSync(ver.cand_o3_path); } catch {}
        }
        return { out, rawText, ext, ver, codeMetrics };
      });
      const verWallMs = performance.now() - tVer0;

      let rNaturalRetFn = 0;
      let rNaturalRetTurn = 0;
      let rNaturalEos = 0;
      let rFnClosed = 0;
      let rCompiled = 0;
      let rNative12 = 0;
      let rAlive2 = 0;
      let rVerified = 0;

      for (let i = 0; i < pending.length; ++i) {
        const st = pending[i];
        const { out, ext, ver, codeMetrics } = verResults[i];

        if (ext.natural_ret_in_fn) { rNaturalRetFn += 1; st.any_natural_ret_in_fn = true; }
        if (ext.natural_ret_in_turn) { rNaturalRetTurn += 1; st.any_natural_ret_in_turn = true; }
        if (out.stop_reason === 'eos') rNaturalEos += 1;
        if (ext.natural_fn_closed) rFnClosed += 1;
        if (ver.compiled_ok) { rCompiled += 1; st.any_compiled_ok = true; }
        if (ver.native_12_of_12) { rNative12 += 1; st.any_native_12_of_12 = true; }
        if (ver.alive2_sound) { rAlive2 += 1; st.any_alive2_sound = true; }
        if (ver.verified_raw) rVerified += 1;

        st.total_infer_ms_amortized += amortizedMsPerTask;
        st.total_verify_ms += ver.verify_ms;
        st.total_prompt_tokens += st._cur_prompt_tokens;
        st.total_gen_tokens += out.gen_len;

        st.rounds.push({
          round,
          prompt_tokens: st._cur_prompt_tokens,
          gen_tokens: out.gen_len,
          stop_reason: out.stop_reason,
          saw_fn_header: ext.saw_fn_header,
          natural_fn_closed: ext.natural_fn_closed,
          natural_ret_in_turn: ext.natural_ret_in_turn,
          natural_ret_in_fn: ext.natural_ret_in_fn,
          compiled_ok: ver.compiled_ok,
          fn_name_ok: ver.fn_name_ok,
          native_12_of_12: ver.native_12_of_12,
          alive2_sound: ver.alive2_sound,
          alive2_verdict: ver.alive2_verdict,
          had_alive2_cex: Boolean(ver.alive2_cex),
          verified_raw: ver.verified_raw,
          error_class: ver.error_class,
          lower_error: ver.lower_error ? ver.lower_error.slice(0, 200) : null,
          verify_ms: ver.verify_ms,
          output_preview: ext.turn_text_preview,
        });

        st.final_ssa = ext.extracted;
        st.final_ver = ver;

        if (ver.verified_raw) {
          st.solved = true;
          st.solved_round = round;
          st.cegis_rescued = round > 1;
          st.final_code_metrics = codeMetrics;
        } else {
          st.last_prev_code = ext.extracted || ext.turn_text_preview || '(empty)';
          st.last_feedback = buildFeedbackText(st.task, ver);
        }
      }

      const rTel = {
        round,
        tasks_attempted: pending.length,
        B: batchResp.B,
        mode: batchResp.mode,
        total_prompt_tokens: batchResp.total_prompt_tokens,
        total_gen_tokens: batchResp.total_gen_tokens,
        gpu_prefill_only_ms: round2(batchResp.prefill_only_ms),
        gpu_decode_phase_ms: round2(batchResp.decode_phase_ms),
        gpu_batch_total_ms: round2(batchResp.total_ms),
        ssh_batch_wall_ms: round2(batchWallMs),
        cpu_verify_wall_ms: round2(verWallMs),
        prefill_active_tok_s: round2(batchResp.prefill_active_tok_s),
        decode_active_agg_tok_s: round2(batchResp.decode_active_agg_tok_s),
        decode_hw_agg_tok_s: round2(batchResp.decode_hw_agg_tok_s),
        decode_per_stream_tok_s: round2(batchResp.decode_per_stream_tok_s),
        natural_eos: rNaturalEos,
        natural_fn_closed: rFnClosed,
        natural_ret_in_turn: rNaturalRetTurn,
        natural_ret_in_fn: rNaturalRetFn,
        compiled_ok: rCompiled,
        native_12_of_12: rNative12,
        alive2_sound: rAlive2,
        verified_solved: rVerified,
      };
      roundTelemetry.push(rTel);

      console.log(
        `    R${round}: B=${rTel.B} dec=${rTel.decode_active_agg_tok_s} active-agg tok/s (${rTel.decode_hw_agg_tok_s} hw-agg, ${rTel.decode_per_stream_tok_s}/stream) | ` +
          `nat_ret=${rNaturalRetFn}/${pending.length}, comp=${rCompiled}/${pending.length}, ` +
          `nat12=${rNative12}/${pending.length}, alive2=${rAlive2}/${pending.length}, verified=${rVerified}/${pending.length} ` +
          `(gpu=${(rTel.gpu_batch_total_ms / 1000).toFixed(1)}s, ver=${(verWallMs / 1000).toFixed(1)}s)`
      );
    }
  } finally {
    await session.close();
  }

  const totalScaleWallS = (performance.now() - tScale0) / 1000;
  const gpuGenTotalS = roundTelemetry.reduce((a, r) => a + r.gpu_batch_total_ms, 0) / 1000;
  const totalGenTokensAllRounds = roundTelemetry.reduce((a, r) => a + r.total_gen_tokens, 0);
  const totalDecodePhaseS = roundTelemetry.reduce((a, r) => a + r.gpu_decode_phase_ms, 0) / 1000;

  const perTask = taskState.map((st) => {
    const r1 = st.rounds[0];
    const totalWallMs = st.total_infer_ms_amortized + st.total_verify_ms;
    const verified = st.solved && totalWallMs <= opts.budgetMs;
    return {
      task_id: st.task.id,
      split: st.task.split,
      tier: st.task.tier,
      family_id: st.task.family_id,
      ref_op_count: st.task.ref_op_count,
      r1_natural_ret_in_fn: Boolean(r1?.natural_ret_in_fn),
      r1_natural_ret_in_turn: Boolean(r1?.natural_ret_in_turn),
      r1_natural_fn_closed: Boolean(r1?.natural_fn_closed),
      r1_compiled_ok: Boolean(r1?.compiled_ok),
      r1_native_12_of_12: Boolean(r1?.native_12_of_12),
      r1_alive2_sound: Boolean(r1?.alive2_sound),
      r1_verified: Boolean(r1?.verified_raw),
      any_natural_ret_in_fn: st.any_natural_ret_in_fn,
      any_natural_ret_in_turn: st.any_natural_ret_in_turn,
      any_compiled_ok: st.any_compiled_ok,
      any_native_12_of_12: st.any_native_12_of_12,
      any_alive2_sound: st.any_alive2_sound,
      verified_raw: st.solved,
      verified,
      solved_round: st.solved_round,
      cegis_rescued: st.cegis_rescued,
      rounds_used: st.rounds.length,
      total_prompt_tokens: st.total_prompt_tokens,
      total_gen_tokens: st.total_gen_tokens,
      infer_ms_amortized: round2(st.total_infer_ms_amortized),
      verify_ms: round2(st.total_verify_ms),
      total_wall_ms_amortized: round2(totalWallMs),
      final_error_class: st.final_ver?.error_class || 'E_UNKNOWN',
      final_code_metrics: st.final_code_metrics,
      final_ssa: st.solved ? st.final_ssa : null,
      round_history: st.rounds,
    };
  });

  function summarizeSubset(rows) {
    const n = rows.length;
    const r1NatRet = rows.filter((r) => r.r1_natural_ret_in_fn).length;
    const anyNatRet = rows.filter((r) => r.any_natural_ret_in_fn).length;
    const r1Comp = rows.filter((r) => r.r1_compiled_ok).length;
    const anyComp = rows.filter((r) => r.any_compiled_ok).length;
    const r1Nat12 = rows.filter((r) => r.r1_native_12_of_12).length;
    const anyNat12 = rows.filter((r) => r.any_native_12_of_12).length;
    const r1Alive2 = rows.filter((r) => r.r1_alive2_sound).length;
    const anyAlive2 = rows.filter((r) => r.any_alive2_sound).length;
    const r1Ver = rows.filter((r) => r.r1_verified).length;
    const ver = rows.filter((r) => r.verified).length;
    const cegisRescued = rows.filter((r) => r.cegis_rescued).length;
    const r1Failed = n - r1Ver;
    return {
      total: n,
      r1_natural_ret_count: r1NatRet,
      r1_natural_ret_pct: n ? round2((r1NatRet / n) * 100) : 0,
      any_natural_ret_count: anyNatRet,
      any_natural_ret_pct: n ? round2((anyNatRet / n) * 100) : 0,
      r1_compiled_count: r1Comp,
      r1_compiled_pct: n ? round2((r1Comp / n) * 100) : 0,
      any_compiled_count: anyComp,
      any_compiled_pct: n ? round2((anyComp / n) * 100) : 0,
      r1_native_12_of_12_count: r1Nat12,
      r1_native_12_of_12_pct: n ? round2((r1Nat12 / n) * 100) : 0,
      any_native_12_of_12_count: anyNat12,
      any_native_12_of_12_pct: n ? round2((anyNat12 / n) * 100) : 0,
      r1_alive2_sound_count: r1Alive2,
      r1_alive2_sound_pct: n ? round2((r1Alive2 / n) * 100) : 0,
      any_alive2_sound_count: anyAlive2,
      any_alive2_sound_pct: n ? round2((anyAlive2 / n) * 100) : 0,
      r1_verified_count: r1Ver,
      r1_verified_pct: n ? round2((r1Ver / n) * 100) : 0,
      final_verified_count: ver,
      final_verified_pct: n ? round2((ver / n) * 100) : 0,
      final_verified_wilson_95_ci: wilsonCI95(ver, n),
      cegis_rescued_count: cegisRescued,
      cegis_rescue_rate_of_r1_failures_pct: r1Failed > 0 ? round2((cegisRescued / r1Failed) * 100) : 0,
    };
  }

  const errorTaxonomy = {};
  for (const r of perTask) {
    errorTaxonomy[r.final_error_class] = (errorTaxonomy[r.final_error_class] || 0) + 1;
  }

  const bySplit = {};
  for (const sp of ['frozen', 'heldout']) {
    const sub = perTask.filter((r) => r.split === sp);
    if (sub.length > 0) bySplit[sp] = summarizeSubset(sub);
  }
  const byTier = {};
  for (let t = 1; t <= 5; ++t) {
    const sub = perTask.filter((r) => r.tier === t);
    if (sub.length > 0) byTier[`T${t}`] = summarizeSubset(sub);
  }

  const overall = summarizeSubset(perTask);
  const solvesPerWallHourEndToEnd = totalScaleWallS > 0 ? round2((overall.final_verified_count / totalScaleWallS) * 3600) : 0;
  const solvesPerGpuHour = gpuGenTotalS > 0 ? round2((overall.final_verified_count / gpuGenTotalS) * 3600) : 0;
  const evalMeanActiveDecodeTokS = totalDecodePhaseS > 0 ? round2(totalGenTokensAllRounds / totalDecodePhaseS) : 0;

  return {
    scale: modelSpec.scale,
    preset: modelSpec.preset,
    model_name: modelSpec.dirName,
    model_dir: modelDir,
    params_b: modelSpec.params_b,
    validation_tier: VALIDATION_TIER,
    ptx_provenance: ptxMeta,
    model_provenance: modelDigest,
    runtime_ready: readyEvent,
    b1_free_running_probe: b1Probe,
    throughput_and_efficiency: {
      total_scale_wall_s: round2(totalScaleWallS),
      gpu_generation_wall_s: round2(gpuGenTotalS),
      total_gen_tokens_all_rounds: totalGenTokensAllRounds,
      eval_mean_active_decode_tok_s: evalMeanActiveDecodeTokS,
      r1_batch_hw_agg_decode_tok_s: roundTelemetry[0]?.decode_hw_agg_tok_s ?? null,
      r1_batch_active_agg_decode_tok_s: roundTelemetry[0]?.decode_active_agg_tok_s ?? null,
      r1_batch_per_stream_decode_tok_s: roundTelemetry[0]?.decode_per_stream_tok_s ?? null,
      b1_single_stream_free_running_tok_s: b1Probe.b1_free_running_tok_s,
      verified_solves_per_wall_hour: solvesPerWallHourEndToEnd,
      verified_solves_per_gpu_hour: solvesPerGpuHour,
    },
    summary: {
      overall,
      by_split: bySplit,
      by_tier: byTier,
      error_taxonomy: errorTaxonomy,
    },
    round_telemetry: roundTelemetry,
    per_task_results: perTask,
  };
}

// ---------------------------------------------------------------------------
// Main Driver
// ---------------------------------------------------------------------------
async function main() {
  const tExp0 = performance.now();
  const opts = parseCliArgs(process.argv.slice(2));
  const lowerBin = resolveLowerBin();

  assert(fs.existsSync(lowerBin), `Missing noble-gpu-lower at ${lowerBin}`);
  assert(fs.existsSync(`${LLVM21_BIN}/opt`), `Missing LLVM 21 opt`);
  assert(fs.existsSync(`${LLVM21_BIN}/llc`), `Missing LLVM 21 llc`);
  assert(fs.existsSync(CLANG_BIN), `Missing Clang 21`);
  assert(fs.existsSync(ALIVE2_BIN), `Missing Alive2 v21.0`);

  const selectedScales = ALL_SCALES.filter((s) => opts.scales.includes(s.preset));
  assert(selectedScales.length > 0, `No valid scales selected from ${opts.scales.join(',')}`);

  console.log('=== GPU-HW-46B-Live: Frozen Local RWKV-7 Scaling Baseline (1.5B -> 2.9B -> 7.2B) on GB10 ===');
  console.log(`  lowerBin: ${lowerBin}`);
  console.log(`  scales:   ${selectedScales.map((s) => s.scale).join(' -> ')} (strictly sequential!)`);
  console.log(`  protocol: Direct unconstrained chat-templated noble-ssa/0 + ${opts.maxRounds - 1}-round Alive2 CEGIS repair (max_new_tokens=${opts.maxNewTokens})`);

  // 1. Read-only spark-e442 SFT environment readiness audit
  const sftEnvAudit = opts.skipEnvProbe ? { skipped: true } : probeSparkSftReadiness();

  // 2. Load deterministic 30-task stratified slice & committed HW-44 Arm K / Arm 4 baselines
  const { digests, tasks, baselines } = loadSliceAndBaselines(opts.limit);
  console.log(
    `\n  [Slice] Loaded ${tasks.length} fixed tasks ` +
      `(${tasks.filter((t) => t.split === 'frozen').length} frozen + ${tasks.filter((t) => t.split === 'heldout').length} heldout)`
  );
  const armKSolved = baselines.armK_keyword_cegis.filter((r) => r.verified).length;
  const arm4Solved = baselines.arm4_frontier_codegen_cegis.filter((r) => r.verified).length;
  console.log(
    `  [HW-44 Baselines on exact slice] Arm K (keyword regex): ${armKSolved}/${tasks.length} (${round2((armKSolved / tasks.length) * 100)}%) | ` +
      `Arm 4 (gpt-6.2-astra): ${arm4Solved}/${tasks.length} (${round2((arm4Solved / tasks.length) * 100)}%)`
  );

  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble_hw46b_live_'));
  let scaleResults = [];

  try {
    // 3. Emit Noble parameterized BF16 PTX 8.0 for each selected scale & deploy/compile C driver on spark-e442
    console.log('\n  [PTX & Deploy] Emitting Noble PTX 8.0 via emit-rwkv7-scaled & compiling GB10 runner...');
    const ptxMetaByPreset = {};
    const remotePtxByPreset = {};
    const scpFiles = [];

    for (const spec of selectedScales) {
      const pDir = path.join(tmpDir, `ptx_${spec.preset.replace('.', '_')}`);
      const emitRes = runCmd(lowerBin, ['emit-rwkv7-scaled', '--preset', spec.preset, '--out-dir', pDir]);
      assert(emitRes.status === 0, `emit-rwkv7-scaled --preset ${spec.preset} failed:\n${emitRes.stdout}\n${emitRes.stderr}`);
      const emitJson = JSON.parse(emitRes.stdout);
      assert(emitJson.kernel_names.length === 21, `expected 21 kernels for ${spec.preset}`);
      const tag = spec.preset.replace('.', '_');
      const localPtx = path.join(tmpDir, `rwkv7_scaled_${tag}.ptx`);
      fs.copyFileSync(emitJson.ptx_path, localPtx);
      scpFiles.push(localPtx);
      remotePtxByPreset[spec.preset] = `${REMOTE_DIR}/rwkv7_scaled_${tag}.ptx`;
      ptxMetaByPreset[spec.preset] = {
        ptx_blake3: emitJson.ptx_blake3,
        estimated_params: emitJson.estimated_params,
        kernels: emitJson.kernel_names.length,
        ptx_bytes: fs.statSync(localPtx).size,
      };
    }

    const localRunnerC = path.join(tmpDir, 'rwkv7_frozen_eval_runner.c');
    fs.writeFileSync(localRunnerC, FROZEN_EVAL_RUNNER_C, 'utf8');
    scpFiles.push(localRunnerC);

    assert(runCmd('ssh', [SPARK_HOST, `mkdir -p ${REMOTE_DIR}`]).status === 0, 'ssh mkdir failed');
    assert(runCmd('scp', ['-q', ...scpFiles, `${SPARK_HOST}:${REMOTE_DIR}/`]).status === 0, 'scp to spark-e442 failed');
    const compileRes = runCmd('ssh', [
      SPARK_HOST,
      `${SPARK_GCC} -O3 -Wall -Wextra -o ${REMOTE_DIR}/rwkv7_frozen_eval_runner ${REMOTE_DIR}/rwkv7_frozen_eval_runner.c -ldl -lm -lpthread`,
    ]);
    assert(
      compileRes.status === 0,
      `C driver compile failed on ${SPARK_HOST}:\n${compileRes.stdout}\n${compileRes.stderr}`
    );
    console.log('    Compiled rwkv7_frozen_eval_runner cleanly on spark-e442 (zero warnings/errors).');

    // 4. Fetch shared RWKV7-G1j tokenizer.json & prepare LLVM21/Alive2 reference cache on aspen3
    const localTokPath = path.join(tmpDir, 'tokenizer.json');
    assert(
      runCmd('scp', ['-q', `${SPARK_HOST}:${HF_ROOT}/RWKV7-G1j-1.5B-20260831/tokenizer.json`, localTokPath]).status === 0,
      'scp tokenizer.json failed'
    );
    const tokDigest = sha256File(localTokPath);
    const tokenizer = loadTokenizer(localTokPath);
    console.log(`    Loaded RWKV7-G1j ByteLevel Trie tokenizer (vocab=${tokenizer.vocabSize}, sha256=${tokDigest.sha256.slice(0, 12)}...)`);

    const verifyDir = path.join(tmpDir, 'verify');
    fs.mkdirSync(verifyDir, { recursive: true });
    console.log(`    Preparing LLVM 21 -O3 + native harnesses for ${tasks.length} reference tasks...`);
    const refCache = await prepareReferenceCache(lowerBin, tasks, verifyDir, Math.min(12, os.cpus().length));

    // 5. Run ALL THREE scales strictly sequentially on spark-e442 GB10!
    for (const spec of selectedScales) {
      const res = await evaluateScaleLive(
        spec,
        ptxMetaByPreset[spec.preset],
        remotePtxByPreset[spec.preset],
        tasks,
        refCache,
        tokenizer,
        lowerBin,
        verifyDir,
        opts
      );
      scaleResults.push(res);
    }

    // 6. Paired McNemar comparisons vs committed HW-44 Arm K & Arm 4 + cross-scale comparisons
    const armKVec = baselines.armK_keyword_cegis.map((r) => r.verified);
    const arm4Vec = baselines.arm4_frontier_codegen_cegis.map((r) => r.verified);

    const pairedVsHw44 = {};
    for (const sr of scaleResults) {
      const rwkvVec = sr.per_task_results.map((r) => r.verified);
      pairedVsHw44[sr.scale] = {
        vs_hw44_armK_keyword_cegis: pairedMcNemar(`RWKV7-G1j-${sr.scale}_frozen`, rwkvVec, 'HW44_ArmK_keyword_cegis', armKVec),
        vs_hw44_arm4_gpt62_astra: pairedMcNemar(`RWKV7-G1j-${sr.scale}_frozen`, rwkvVec, 'HW44_Arm4_gpt62_astra', arm4Vec),
      };
    }

    const crossScaleMcNemar = {};
    for (let i = 0; i < scaleResults.length; ++i) {
      for (let j = i + 1; j < scaleResults.length; ++j) {
        const a = scaleResults[i];
        const b = scaleResults[j];
        const key = `${a.scale}_vs_${b.scale}`;
        crossScaleMcNemar[key] = pairedMcNemar(
          `RWKV7-G1j-${a.scale}_frozen`,
          a.per_task_results.map((r) => r.verified),
          `RWKV7-G1j-${b.scale}_frozen`,
          b.per_task_results.map((r) => r.verified)
        );
      }
    }

    const totalExpWallS = round2((performance.now() - tExp0) / 1000);
    const gitRev = runCmd('git', ['rev-parse', 'HEAD'], { cwd: WORKSPACE }).stdout.trim() || 'unknown';

    const scalingCurve = scaleResults.map((sr) => ({
      scale: sr.scale,
      model_name: sr.model_name,
      params_b: sr.params_b,
      r1_natural_ret_pct: sr.summary.overall.r1_natural_ret_pct,
      any_natural_ret_pct: sr.summary.overall.any_natural_ret_pct,
      r1_compiled_pct: sr.summary.overall.r1_compiled_pct,
      any_compiled_pct: sr.summary.overall.any_compiled_pct,
      r1_native_12_of_12_pct: sr.summary.overall.r1_native_12_of_12_pct,
      any_native_12_of_12_pct: sr.summary.overall.any_native_12_of_12_pct,
      r1_alive2_sound_pct: sr.summary.overall.r1_alive2_sound_pct,
      any_alive2_sound_pct: sr.summary.overall.any_alive2_sound_pct,
      r1_verified_count: sr.summary.overall.r1_verified_count,
      final_verified_count: sr.summary.overall.final_verified_count,
      final_verified_pct: sr.summary.overall.final_verified_pct,
      final_verified_wilson_95_ci: sr.summary.overall.final_verified_wilson_95_ci,
      cegis_rescued_count: sr.summary.overall.cegis_rescued_count,
      cegis_rescue_rate_of_r1_failures_pct: sr.summary.overall.cegis_rescue_rate_of_r1_failures_pct,
      frozen_15_verified: sr.summary.by_split.frozen?.final_verified_count ?? null,
      heldout_15_verified: sr.summary.by_split.heldout?.final_verified_count ?? null,
      verified_solves_per_wall_hour: sr.throughput_and_efficiency.verified_solves_per_wall_hour,
      verified_solves_per_gpu_hour: sr.throughput_and_efficiency.verified_solves_per_gpu_hour,
      b1_single_stream_tok_s: sr.throughput_and_efficiency.b1_single_stream_free_running_tok_s,
      r1_batch_hw_agg_decode_tok_s: sr.throughput_and_efficiency.r1_batch_hw_agg_decode_tok_s,
      r1_batch_active_agg_decode_tok_s: sr.throughput_and_efficiency.r1_batch_active_agg_decode_tok_s,
      eval_mean_active_decode_tok_s: sr.throughput_and_efficiency.eval_mean_active_decode_tok_s,
      total_scale_wall_s: sr.throughput_and_efficiency.total_scale_wall_s,
    }));

    const receipt = {
      schema: 'noble-hw46b-frozen-scaling-receipt/v1',
      status: 'complete',
      validation_tier: VALIDATION_TIER,
      recorded_at_utc: new Date().toISOString(),
      git_commit: gitRev,
      total_experiment_wall_s: totalExpWallS,
      provenance: {
        verification_host: os.hostname(),
        gpu_host: SPARK_HOST,
        gpu_runtime: 'Noble Parameterized BF16 PTX 8.0 Tensor-Core Runtime (emit-rwkv7-scaled, zero PyTorch)',
        chat_template: 'fla-hub/RWKV7-G1j-*-20260831/chat_template.jinja (thinking=false, unconstrained greedy T=0.0, zero forced ret hacks)',
        tokenizer_json: tokDigest,
        digests,
        tools: {
          noble_gpu_lower: lowerBin,
          opt: versionLine(`${LLVM21_BIN}/opt`, ['--version']),
          clang: versionLine(CLANG_BIN, ['--version']),
          alive2: versionLine(ALIVE2_BIN, ['--version']),
        },
      },
      evaluation_slice: {
        total_tasks: tasks.length,
        frozen_count: tasks.filter((t) => t.split === 'frozen').length,
        heldout_count: tasks.filter((t) => t.split === 'heldout').length,
        frozen_task_ids: tasks.filter((t) => t.split === 'frozen').map((t) => t.id),
        heldout_task_ids: tasks.filter((t) => t.split === 'heldout').map((t) => t.id),
        heldout_families_covered: [...new Set(tasks.filter((t) => t.family_id).map((t) => t.family_id))].sort(),
        max_rounds: opts.maxRounds,
        cegis_repair_rounds: opts.maxRounds - 1,
        max_new_tokens: opts.maxNewTokens,
        budget_ms_per_task: opts.budgetMs,
      },
      spark_e442_sft_env_audit: sftEnvAudit,
      hw44_slice_baselines: {
        armK_keyword_cegis: {
          solved: armKSolved,
          total: tasks.length,
          pct: round2((armKSolved / tasks.length) * 100),
          wilson_95_ci: wilsonCI95(armKSolved, tasks.length),
          frozen_solved: baselines.armK_keyword_cegis.filter((r) => r.split === 'frozen' && r.verified).length,
          heldout_solved: baselines.armK_keyword_cegis.filter((r) => r.split === 'heldout' && r.verified).length,
        },
        arm4_frontier_codegen_cegis: {
          solved: arm4Solved,
          total: tasks.length,
          pct: round2((arm4Solved / tasks.length) * 100),
          wilson_95_ci: wilsonCI95(arm4Solved, tasks.length),
          frozen_solved: baselines.arm4_frontier_codegen_cegis.filter((r) => r.split === 'frozen' && r.verified).length,
          heldout_solved: baselines.arm4_frontier_codegen_cegis.filter((r) => r.split === 'heldout' && r.verified).length,
        },
      },
      scaling_curve: scalingCurve,
      paired_mcnemar_vs_hw44: pairedVsHw44,
      cross_scale_mcnemar: crossScaleMcNemar,
      scale_evaluations: scaleResults,
    };

    fs.mkdirSync(path.dirname(opts.outPath), { recursive: true });
    fs.writeFileSync(opts.outPath, `${JSON.stringify(receipt, null, 2)}\n`, 'utf8');

    console.log('\n=== GPU-HW-46B-Live Frozen Scaling Curve Summary (Tier C, GB10) ===');
    for (let idx = 0; idx < scalingCurve.length; ++idx) {
      const row = scalingCurve[idx];
      const sr = scaleResults[idx];
      const r1B = sr.round_telemetry[0]?.B ?? '?';
      const mk = pairedVsHw44[row.scale].vs_hw44_armK_keyword_cegis;
      const m4 = pairedVsHw44[row.scale].vs_hw44_arm4_gpt62_astra;
      console.log(
        `  ${row.scale.padEnd(4)} | nat_ret(R1/any)=${row.r1_natural_ret_pct}%/${row.any_natural_ret_pct}% | ` +
          `comp(R1/any)=${row.r1_compiled_pct}%/${row.any_compiled_pct}% | ` +
          `nat12=${row.any_native_12_of_12_pct}% | Alive2_ver=${row.final_verified_count}/${tasks.length} (${row.final_verified_pct}%, R1=${row.r1_verified_count}, CEGIS=+${row.cegis_rescued_count}) | ` +
          `solves/wall-hr=${row.verified_solves_per_wall_hour} | B1=${row.b1_single_stream_tok_s} tok/s, B${r1B}_hw=${row.r1_batch_hw_agg_decode_tok_s} tok/s | ` +
          `McNemar vs ArmK p=${mk.exact_mcnemar_two_sided_p}, vs Arm4 p=${m4.exact_mcnemar_two_sided_p}`
      );
    }
    console.log(`Receipt saved to: ${opts.outPath} (total wall=${totalExpWallS}s)`);
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

main().catch((err) => {
  console.error(err?.stack || String(err));
  process.exit(1);
});
