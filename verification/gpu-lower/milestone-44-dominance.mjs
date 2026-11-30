#!/usr/bin/env bun
/**
 * GPU-HW-44: "Buy Weights or Buy Code?"
 * Pre-Registered 150-Task x 5-Arm Dominance, Lexical/Oracle Controls, Alive2 CEGIS,
 * and `llvm-mca` Superoptimization Trial.
 *
 * Strictly zero budget asymmetry:
 *   - Common hard wall-clock budget per task: TOTAL_BUDGET_MS = 120_000 (overridable via --budget-ms).
 *   - EVERY arm charges total_wall_ms = infer_ms + search_ms + verify_ms (including queueing,
 *     retries, CEGIS rounds, lowering, opt -O3, Alive2 v21.0, and 12/12 native execution).
 *   - Anytime deadlines evaluated identically across ALL 5 arms: 2_000 ms, 30_000 ms, 120_000 ms.
 *     A task counts as solved at deadline D iff verified_raw === true && total_wall_ms <= D.
 *
 * The 5 Pre-Registered Arms (identical noble-gpu-lower, 12-op grammar, LLVM 21 -O3, Alive2 v21.0,
 * and 12/12 native x86_64 verifier):
 *   1. arm1_unguided_cegis         : OE unguided search + Alive2 CEGIS (up to 5 rounds)
 *   2. armK_keyword_cegis          : Zero-LLM deterministic lexical/keyword prior + OE + Alive2 CEGIS
 *   3. armO_oracle_cegis           : Diagnostic ceiling (exact ops/consts/params from reference_ssa) + OE + CEGIS
 *   4. arm3b_frontier_weights_cegis: underclass/gpt-6.2-astra flat JSON relevance weights (NO code) + OE + CEGIS
 *   5. arm4_frontier_codegen_cegis : underclass/gpt-6.2-astra direct noble-ssa/0 codegen + up to 3 CEGIS repair rounds
 *
 * CLI Flags:
 *   --arms=arm1,armK,armO,arm3b,arm4   Comma-separated subset of arms (default: all 5)
 *   --split=all|frozen|heldout         Benchmark split (default: all)
 *   --budget-ms=120000                 Per-task wall-clock budget in ms (default: 120000; 5000 in --quick-smoke)
 *   --search-concurrency=20            CPU search worker concurrency (default: 20)
 *   --omp-concurrency=14               Frontier API (omp) worker concurrency (default: 14)
 *   --checkpoint-dir=<dir>             Save/resume per-arm checkpoints cleanly
 *   --out=<receipt_path>               Output JSON receipt path
 *   --quick-smoke                      Fast 6-task subset (incl. T3_04) on arm1,armK,armO @ 5000ms (<20s)
 */

import { spawn, spawnSync } from 'node:child_process';
import crypto from 'node:crypto';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { performance } from 'node:perf_hooks';

const WORKSPACE = path.resolve(import.meta.dir, '../..');
const PLAN_PATH = path.join(WORKSPACE, 'verification/gpu-lower/hw44-preregistered-plan.json');
const CORPUS_FROZEN_PATH = path.join(WORKSPACE, 'verification/gpu-lower/crossover-corpus-100.json');
const CORPUS_HELDOUT_PATH = path.join(
  WORKSPACE,
  'verification/gpu-lower/hw44-heldout-paraphrased-50.json'
);
const DEFAULT_RECEIPT_PATH = path.join(
  WORKSPACE,
  'verification/gpu-lower/receipts/hw44-dominance-receipt.json'
);
const EXPECTED_FROZEN_SHA256 = 'f26b61bc28e5a3f92e923da46afe0f3779112070c437f3862ff457688bda964e';

const TARGET_DIR = process.env.CARGO_TARGET_DIR || '/home/brittonr/.cargo-target';
const LOWER_BIN = process.env.NOBLE_GPU_LOWER_BIN || `${TARGET_DIR}/release/noble-gpu-lower`;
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

const FRONTIER_MODEL = 'underclass/gpt-6.2-astra';
const MCPU = 'znver4';

const DEFAULT_TOTAL_BUDGET_MS = 120_000;
const ANYTIME_DEADLINES_MS = [2_000, 30_000, 120_000];
const SEARCH_MAX_NODES = 10_000_000;
const SEARCH_MAX_HEAP = 1_500_000;
const SEARCH_MAX_DEPTH = 9;
const CEGIS_MAX_ROUNDS_ENUM = 5;
const CEGIS_MAX_ROUNDS_CODEGEN = 3;
const BOOTSTRAP_RESAMPLES = 10_000;
const BOOTSTRAP_SEED = 0x48573434; // "HW44"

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
const SHARED_CONSTANTS = [0, 1, 2, 3, 4, 5, 7, 8, 11, 13, 16, 26, 31, 64, 255, 1024, 65536];
const SHARED_CONST_STRS = SHARED_CONSTANTS.map(String);

const ARM_ALIASES = {
  arm1: 'arm1_unguided_cegis',
  arm1_unguided_cegis: 'arm1_unguided_cegis',
  armk: 'armK_keyword_cegis',
  armK: 'armK_keyword_cegis',
  armK_keyword_cegis: 'armK_keyword_cegis',
  armo: 'armO_oracle_cegis',
  armO: 'armO_oracle_cegis',
  armO_oracle_cegis: 'armO_oracle_cegis',
  arm3b: 'arm3b_frontier_weights_cegis',
  arm3b_frontier_weights_cegis: 'arm3b_frontier_weights_cegis',
  arm4: 'arm4_frontier_codegen_cegis',
  arm4_frontier_codegen_cegis: 'arm4_frontier_codegen_cegis',
};
const ALL_ARMS = [
  'arm1_unguided_cegis',
  'armK_keyword_cegis',
  'armO_oracle_cegis',
  'arm3b_frontier_weights_cegis',
  'arm4_frontier_codegen_cegis',
];
const ARM_SHORT_LABEL = {
  arm1_unguided_cegis: 'arm1',
  armK_keyword_cegis: 'armK',
  armO_oracle_cegis: 'armO',
  arm3b_frontier_weights_cegis: 'arm3b',
  arm4_frontier_codegen_cegis: 'arm4',
};

const KEY_PAIRWISE_COMPARISONS = [
  ['arm4_vs_arm3b', 'arm4_frontier_codegen_cegis', 'arm3b_frontier_weights_cegis'],
  ['arm3b_vs_armK', 'arm3b_frontier_weights_cegis', 'armK_keyword_cegis'],
  ['arm3b_vs_arm1', 'arm3b_frontier_weights_cegis', 'arm1_unguided_cegis'],
  ['armK_vs_arm1', 'armK_keyword_cegis', 'arm1_unguided_cegis'],
  ['armO_vs_arm3b', 'armO_oracle_cegis', 'arm3b_frontier_weights_cegis'],
  ['arm4_vs_arm1', 'arm4_frontier_codegen_cegis', 'arm1_unguided_cegis'],
  ['arm4_vs_armO', 'arm4_frontier_codegen_cegis', 'armO_oracle_cegis'],
];

// ---------------------------------------------------------------------------
// CLI Parsing
// ---------------------------------------------------------------------------
function parseCliArgs(argv) {
  const opts = {
    quickSmoke: false,
    split: 'all',
    armsExplicit: false,
    arms: [...ALL_ARMS],
    budgetExplicit: false,
    budgetMs: DEFAULT_TOTAL_BUDGET_MS,
    searchConcurrency: 20,
    ompConcurrency: 14,
    checkpointDir: null,
    outExplicit: false,
    outPath: DEFAULT_RECEIPT_PATH,
  };

  for (const arg of argv) {
    if (arg === '--quick-smoke') {
      opts.quickSmoke = true;
    } else if (arg.startsWith('--split=')) {
      const v = arg.slice('--split='.length).trim().toLowerCase();
      if (!['all', 'frozen', 'heldout'].includes(v)) {
        throw new Error(`Invalid --split=${v}; expected all|frozen|heldout`);
      }
      opts.split = v;
    } else if (arg.startsWith('--arms=')) {
      opts.armsExplicit = true;
      const raw = arg
        .slice('--arms='.length)
        .split(',')
        .map((s) => s.trim())
        .filter(Boolean);
      const resolved = [];
      for (const tok of raw) {
        const mapped = ARM_ALIASES[tok] || ARM_ALIASES[tok.toLowerCase()];
        if (!mapped) {
          throw new Error(
            `Unknown arm "${tok}". Allowed: arm1, armK, armO, arm3b, arm4`
          );
        }
        if (!resolved.includes(mapped)) resolved.push(mapped);
      }
      if (resolved.length === 0) throw new Error('--arms cannot be empty');
      opts.arms = resolved;
    } else if (arg.startsWith('--budget-ms=')) {
      opts.budgetExplicit = true;
      const n = Number(arg.slice('--budget-ms='.length));
      if (!Number.isFinite(n) || n <= 0) throw new Error(`Invalid --budget-ms=${arg}`);
      opts.budgetMs = Math.floor(n);
    } else if (arg.startsWith('--search-concurrency=')) {
      const n = Number(arg.slice('--search-concurrency='.length));
      if (!Number.isFinite(n) || n < 1) throw new Error(`Invalid --search-concurrency=${arg}`);
      opts.searchConcurrency = Math.floor(n);
    } else if (arg.startsWith('--omp-concurrency=')) {
      const n = Number(arg.slice('--omp-concurrency='.length));
      if (!Number.isFinite(n) || n < 1) throw new Error(`Invalid --omp-concurrency=${arg}`);
      opts.ompConcurrency = Math.floor(n);
    } else if (arg.startsWith('--checkpoint-dir=')) {
      opts.checkpointDir = path.resolve(arg.slice('--checkpoint-dir='.length));
    } else if (arg.startsWith('--out=')) {
      opts.outExplicit = true;
      opts.outPath = path.resolve(arg.slice('--out='.length));
    } else {
      throw new Error(`Unknown CLI argument: ${arg}`);
    }
  }

  if (opts.quickSmoke) {
    if (!opts.armsExplicit) {
      opts.arms = ['arm1_unguided_cegis', 'armK_keyword_cegis', 'armO_oracle_cegis'];
    }
    if (!opts.budgetExplicit) {
      opts.budgetMs = 5_000;
    }
    if (!opts.outExplicit) {
      opts.outPath = null;
    }
  }

  return opts;
}

// ---------------------------------------------------------------------------
// General Utilities & Async Concurrency Primitives
// ---------------------------------------------------------------------------
function assert(cond, msg) {
  if (!cond) throw new Error(`ASSERTION FAILED: ${msg}`);
}

function clamp(v, lo, hi) {
  if (!Number.isFinite(v)) return hi;
  return Math.max(lo, Math.min(hi, v));
}

function round2(v) {
  return v === null || v === undefined || !Number.isFinite(v) ? null : Number(v.toFixed(2));
}

function round4(v) {
  return v === null || v === undefined || !Number.isFinite(v) ? null : Number(v.toFixed(4));
}

const toI64 = (x) => BigInt.asIntN(64, BigInt(x));
const toU64 = (x) => BigInt.asUintN(64, BigInt(x));

function stringifyWithBigInt(obj) {
  return JSON.stringify(obj, (_, v) =>
    typeof v === 'bigint' ? `__BIGINT__${v.toString()}__END__` : v
  ).replace(/"__BIGINT__(-?\d+)__END__"/g, '$1');
}

function sha256File(filePath) {
  const buf = fs.readFileSync(filePath);
  return {
    sha256: crypto.createHash('sha256').update(buf).digest('hex'),
    bytes: buf.length,
  };
}

function sha256Str(str) {
  return crypto.createHash('sha256').update(str, 'utf8').digest('hex');
}

function runCmdSync(cmd, args, opts = {}) {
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

function versionLine(cmd, args) {
  const r = runCmdSync(cmd, args);
  const lines = (r.stdout || r.stderr || '')
    .split('\n')
    .map((l) => l.trim())
    .filter(Boolean);
  return lines.find((l) => /version/i.test(l)) || lines[0] || 'unknown';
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
    if (input !== null) {
      child.stdin.write(input);
    }
    child.stdin.end();
  });
}

class Semaphore {
  constructor(max) {
    this.max = Math.max(1, max);
    this.inUse = 0;
    this.queue = [];
  }

  async acquire() {
    if (this.inUse < this.max) {
      this.inUse += 1;
      return;
    }
    await new Promise((resolve) => this.queue.push(resolve));
    this.inUse += 1;
  }

  release() {
    this.inUse -= 1;
    if (this.queue.length > 0) {
      const next = this.queue.shift();
      next();
    }
  }

  async withPermit(fn) {
    await this.acquire();
    try {
      return await fn();
    } finally {
      this.release();
    }
  }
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
  const workers = [];
  const k = Math.max(1, Math.min(concurrency, items.length));
  for (let i = 0; i < k; ++i) workers.push(worker());
  await Promise.all(workers);
  return results;
}

// ---------------------------------------------------------------------------
// Independent noble-ssa/0 Parser, Analyzer, Grammar Checker, & Wrapping Evaluator
// ---------------------------------------------------------------------------
function tokenizeSsa(src) {
  const toks = [];
  for (const line of src.split('\n')) {
    const code = line.split('//')[0].split('#')[0];
    let i = 0;
    while (i < code.length) {
      const ch = code[i];
      if (/\s/.test(ch)) {
        i += 1;
        continue;
      }
      if (code.slice(i, i + 2) === '->' || code.slice(i, i + 2) === '=>') {
        toks.push(code.slice(i, i + 2));
        i += 2;
        continue;
      }
      if ('(){},:=;'.includes(ch)) {
        toks.push(ch);
        i += 1;
        continue;
      }
      let j = i;
      while (
        j < code.length &&
        !/\s/.test(code[j]) &&
        !'(){},:=;'.includes(code[j]) &&
        code.slice(j, j + 2) !== '->' &&
        code.slice(j, j + 2) !== '=>'
      ) {
        j += 1;
      }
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
    if (/^-?\d+$/.test(t)) {
      const big = BigInt(t);
      return { kind: 'int', value: Number(big), big };
    }
    throw new Error(`Invalid operand: ${t}`);
  };
  const parseBlock = (expectYield) => {
    expect('{');
    const stmts = [];
    let yieldOp = null;
    while (true) {
      while (peek() === ';') next();
      const t = peek();
      if (t === '}') {
        next();
        break;
      }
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
          while (peek() === ',') {
            next();
            args.push(parseOperand());
          }
          stmts.push({ kind: 'assign', dst, op, args });
        }
        continue;
      }
      throw new Error(`Unexpected token in block: ${t}`);
    }
    if (expectYield && yieldOp === null) {
      throw new Error('Expected yield in if branch');
    }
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
  if (pos !== toks.length) {
    throw new Error(`Trailing tokens after function: ${toks.slice(pos, pos + 6).join(' ')}`);
  }
  return { fnName, params, body };
}

function analyzeSsaAst(ast) {
  let opCount = 0;
  const opsUsed = new Set();
  const constsUsed = new Set();
  const usedParams = new Set();
  const invalidOps = [];
  const paramSet = new Set(ast.params);

  const noteOpnd = (opnd) => {
    if (opnd.kind === 'var') {
      if (paramSet.has(opnd.name)) usedParams.add(opnd.name);
    } else {
      constsUsed.add(opnd.big.toString());
    }
  };

  const walk = (stmts) => {
    for (const s of stmts) {
      if (s.kind === 'assign') {
        opCount += 1;
        opsUsed.add(s.op);
        if (!SHARED_OP_SET.has(s.op) || s.op === 'if') {
          invalidOps.push(s.op);
        }
        for (const a of s.args) noteOpnd(a);
      } else if (s.kind === 'if') {
        opCount += 1;
        opsUsed.add('if');
        noteOpnd(s.cond);
        walk(s.thenBlk.stmts);
        noteOpnd(s.thenBlk.yieldOp);
        walk(s.elseBlk.stmts);
        noteOpnd(s.elseBlk.yieldOp);
      } else if (s.kind === 'ret') {
        noteOpnd(s.value);
      }
    }
  };
  walk(ast.body.stmts);

  return {
    fnName: ast.fnName,
    params: ast.params,
    opCount,
    opsUsed,
    constsUsed,
    usedParams,
    invalidOps,
  };
}

function evalSsaOp(op, args) {
  switch (op) {
    case 'i64.add':
      return toI64(args[0] + args[1]);
    case 'i64.sub':
      return toI64(args[0] - args[1]);
    case 'i64.mul':
      return toI64(args[0] * args[1]);
    case 'i64.neg':
      return toI64(-args[0]);
    case 'i64.xor':
      return toI64(args[0] ^ args[1]);
    case 'i64.and':
      return toI64(args[0] & args[1]);
    case 'i64.or':
      return toI64(args[0] | args[1]);
    case 'i64.shl':
      return toI64(toU64(args[0]) << (toU64(args[1]) & 63n));
    case 'i64.shr':
      return toI64(toU64(args[0]) >> (toU64(args[1]) & 63n));
    case 'i64.lt':
      return args[0] < args[1] ? 1n : 0n;
    case 'i64.eq':
      return args[0] === args[1] ? 1n : 0n;
    default:
      throw new Error(`Unsupported op in evaluator: ${op}`);
  }
}

function evalSsaAst(ast, inputBigInts) {
  assert(
    ast.params.length === inputBigInts.length,
    `evalSsaAst arity mismatch: ${ast.params.length} vs ${inputBigInts.length}`
  );
  const env = new Map();
  for (let i = 0; i < ast.params.length; ++i) {
    env.set(ast.params[i], toI64(inputBigInts[i]));
  }
  const getVal = (opnd, curEnv) => {
    if (opnd.kind === 'int') return toI64(opnd.big);
    if (!curEnv.has(opnd.name)) throw new Error(`undefined var ${opnd.name}`);
    return curEnv.get(opnd.name);
  };
  const evalBlock = (blk, curEnv) => {
    const localEnv = new Map(curEnv);
    for (const s of blk.stmts) {
      if (s.kind === 'assign') {
        const vals = s.args.map((a) => getVal(a, localEnv));
        localEnv.set(s.dst, evalSsaOp(s.op, vals));
      } else if (s.kind === 'if') {
        const c = getVal(s.cond, localEnv);
        const branch = c !== 0n ? s.thenBlk : s.elseBlk;
        const v = evalBlock(branch, localEnv);
        localEnv.set(s.dst, v);
      } else if (s.kind === 'ret') {
        return getVal(s.value, localEnv);
      }
    }
    if (blk.yieldOp) return getVal(blk.yieldOp, localEnv);
    throw new Error('evalSsaAst: block ended without ret/yield');
  };
  return evalBlock(ast.body, env);
}

// ---------------------------------------------------------------------------
// Corpus & Pre-Registered Plan Loading
// ---------------------------------------------------------------------------
function normalizeTask(raw, splitName) {
  const specText =
    splitName === 'heldout'
      ? raw.spec_english_paraphrase || raw.spec_english
      : raw.spec_english || raw.spec_english_paraphrase;
  assert(typeof specText === 'string' && specText.length > 0, `missing spec text on ${raw.id}`);
  const refAst = parseSsaFunction(raw.reference_ssa);
  const refAnalysis = analyzeSsaAst(refAst);
  return {
    ...raw,
    split: splitName,
    spec_text: specText,
    family_id: raw.family_id || null,
    test_inputs_big: raw.test_inputs.map((row) => row.map(toI64)),
    expected_outputs_big: raw.expected_outputs.map(toI64),
    _refAst: refAst,
    _refAnalysis: refAnalysis,
  };
}

function loadCorporaAndPlan(split) {
  let planMeta = {
    path: 'verification/gpu-lower/hw44-preregistered-plan.json',
    present: false,
    sha256: null,
    bytes: null,
    plan: null,
  };
  if (fs.existsSync(PLAN_PATH)) {
    const digest = sha256File(PLAN_PATH);
    const parsed = JSON.parse(fs.readFileSync(PLAN_PATH, 'utf8'));
    planMeta = {
      path: 'verification/gpu-lower/hw44-preregistered-plan.json',
      present: true,
      sha256: digest.sha256,
      bytes: digest.bytes,
      plan: parsed,
    };
  }

  let frozenSha256 = null;
  let frozenBytes = null;
  let frozenTasks = [];
  if (fs.existsSync(CORPUS_FROZEN_PATH)) {
    const digest = sha256File(CORPUS_FROZEN_PATH);
    frozenSha256 = digest.sha256;
    frozenBytes = digest.bytes;
    assert(
      frozenSha256 === EXPECTED_FROZEN_SHA256,
      `frozen corpus sha256 mismatch: got ${frozenSha256}, expected ${EXPECTED_FROZEN_SHA256}`
    );
    if (split === 'frozen' || split === 'all') {
      const corpus = JSON.parse(fs.readFileSync(CORPUS_FROZEN_PATH, 'utf8'));
      assert(corpus.tasks.length === 100, `expected 100 frozen tasks, got ${corpus.tasks.length}`);
      assert(
        JSON.stringify(corpus.grammar.ops) === JSON.stringify(SHARED_OPS),
        'frozen corpus ops mismatch'
      );
      assert(
        JSON.stringify(corpus.grammar.constants) === JSON.stringify(SHARED_CONSTANTS),
        'frozen corpus constants mismatch'
      );
      frozenTasks = corpus.tasks.map((t) => normalizeTask(t, 'frozen'));
    }
  } else if (split === 'frozen' || split === 'all') {
    throw new Error(`Frozen corpus not found: ${CORPUS_FROZEN_PATH}`);
  }

  let heldoutSha256 = null;
  let heldoutBytes = null;
  let heldoutTasks = [];
  if (fs.existsSync(CORPUS_HELDOUT_PATH)) {
    const digest = sha256File(CORPUS_HELDOUT_PATH);
    heldoutSha256 = digest.sha256;
    heldoutBytes = digest.bytes;
    if (split === 'heldout' || split === 'all') {
      const corpus = JSON.parse(fs.readFileSync(CORPUS_HELDOUT_PATH, 'utf8'));
      assert(
        corpus.tasks.length === 50,
        `expected 50 heldout tasks, got ${corpus.tasks.length}`
      );
      assert(
        JSON.stringify(corpus.grammar.ops) === JSON.stringify(SHARED_OPS),
        'heldout corpus ops mismatch'
      );
      assert(
        JSON.stringify(corpus.grammar.constants) === JSON.stringify(SHARED_CONSTANTS),
        'heldout corpus constants mismatch'
      );
      heldoutTasks = corpus.tasks.map((t) => normalizeTask(t, 'heldout'));
    }
  } else if (split === 'heldout' || split === 'all') {
    throw new Error(
      `Held-out corpus not found: ${CORPUS_HELDOUT_PATH} (use --split=frozen if running before Split B is committed)`
    );
  }

  // Cross-check pre-registered plan hashes if present in the plan JSON
  if (planMeta.present && planMeta.plan) {
    const p = planMeta.plan;
    const expectedFrozenFromPlan =
      p.frozen_corpus_sha256 ||
      p.split_a_sha256 ||
      p.corpora?.frozen_sha256 ||
      p.corpora?.split_a_frozen?.sha256 ||
      null;
    const expectedHeldoutFromPlan =
      p.heldout_corpus_sha256 ||
      p.split_b_sha256 ||
      p.corpora?.heldout_sha256 ||
      p.corpora?.split_b_heldout?.sha256 ||
      null;
    if (expectedFrozenFromPlan && frozenSha256) {
      assert(
        expectedFrozenFromPlan === frozenSha256,
        `Plan frozen_corpus_sha256 mismatch: plan=${expectedFrozenFromPlan}, actual=${frozenSha256}`
      );
    }
    if (expectedHeldoutFromPlan && heldoutSha256) {
      assert(
        expectedHeldoutFromPlan === heldoutSha256,
        `Plan heldout_corpus_sha256 mismatch: plan=${expectedHeldoutFromPlan}, actual=${heldoutSha256}`
      );
    }
  }

  const tasks =
    split === 'frozen'
      ? frozenTasks
      : split === 'heldout'
        ? heldoutTasks
        : [...frozenTasks, ...heldoutTasks];

  return {
    planMeta,
    frozenMeta: {
      path: 'verification/gpu-lower/crossover-corpus-100.json',
      present: frozenSha256 !== null,
      sha256: frozenSha256,
      bytes: frozenBytes,
    },
    heldoutMeta: {
      path: 'verification/gpu-lower/hw44-heldout-paraphrased-50.json',
      present: heldoutSha256 !== null,
      sha256: heldoutSha256,
      bytes: heldoutBytes,
    },
    tasks,
  };
}

// ---------------------------------------------------------------------------
// Superoptimization Cost Measurements (SSA ops + LLVM O3 IR + llc/llvm-mca znver4)
// ---------------------------------------------------------------------------
function countLlvmIrInstructions(irText) {
  let inDefine = false;
  let count = 0;
  for (const raw of irText.split('\n')) {
    const line = raw.trim();
    if (!inDefine) {
      if (line.startsWith('define ') && line.endsWith('{')) {
        inDefine = true;
      }
      continue;
    }
    if (line === '}') {
      inDefine = false;
      continue;
    }
    if (!line || line.startsWith(';')) continue;
    // Basic block labels are unindented and end with ':' (optionally followed by a comment)
    if (!raw.startsWith(' ') && !raw.startsWith('\t') && /^[^;]+:\s*(;.*)?$/.test(line)) {
      continue;
    }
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

function countAsmInstructionsFallback(asmText, fnName) {
  let inFn = false;
  let count = 0;
  for (const raw of asmText.split('\n')) {
    const t = raw.trim();
    if (t === `${fnName}:`) {
      inFn = true;
      continue;
    }
    if (inFn) {
      if (t.startsWith('.Lfunc_end') || t.startsWith('.size')) break;
      if (!t || t.startsWith('.') || t.startsWith('#') || t.endsWith(':')) continue;
      count += 1;
    }
  }
  return count > 0 ? count : null;
}

async function measureCodeMetrics(workDir, tag, fnName, ssaSource, o3LlPath) {
  let ssaOpCount = null;
  try {
    ssaOpCount = analyzeSsaAst(parseSsaFunction(ssaSource)).opCount;
  } catch {
    ssaOpCount = null;
  }

  const o3IrText = fs.readFileSync(o3LlPath, 'utf8');
  const llvmO3IrInstCount = countLlvmIrInstructions(o3IrText);

  const asmPath = path.join(workDir, `${tag}_mca.s`);
  const llcRes = await runCmdAsync(
    `${LLVM21_BIN}/llc`,
    ['-O2', `-mcpu=${MCPU}`, '-filetype=asm', o3LlPath, '-o', asmPath],
    { timeoutMs: 20_000 }
  );

  let mcaParsed = {
    x86_inst_count: null,
    llvm_mca_uops: null,
    llvm_mca_cycles: null,
    llvm_mca_rthroughput: null,
  };

  if (llcRes.status === 0 && fs.existsSync(asmPath)) {
    const mcaRes = await runCmdAsync(LLVM_MCA_BIN, [`-mcpu=${MCPU}`, asmPath], {
      timeoutMs: 20_000,
    });
    if (mcaRes.status === 0) {
      mcaParsed = parseLlvmMcaOutput(mcaRes.stdout);
    }
    if (mcaParsed.x86_inst_count === null) {
      const asmText = fs.readFileSync(asmPath, 'utf8');
      mcaParsed.x86_inst_count = countAsmInstructionsFallback(asmText, fnName);
    }
    try {
      fs.unlinkSync(asmPath);
    } catch {
      // ignore
    }
  }

  return {
    noble_ssa_op_count: ssaOpCount,
    llvm_o3_ir_inst_count: llvmO3IrInstCount,
    x86_inst_count: mcaParsed.x86_inst_count,
    llvm_mca_uops: mcaParsed.llvm_mca_uops,
    llvm_mca_cycles: mcaParsed.llvm_mca_cycles,
    llvm_mca_rthroughput: mcaParsed.llvm_mca_rthroughput,
  };
}

// ---------------------------------------------------------------------------
// Reference Preparation & Independent Verification Pipeline + Alive2 CEGIS Parser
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
    .map((inp, idx) => {
      const vals = inp.map((x) => formatCInt64(x));
      const exp = formatCInt64(task.expected_outputs_big[idx]);
      return `    {${vals.join(', ')}, ${exp}}`;
    })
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

async function prepareReferenceCache(tasks, workDir, concurrency) {
  const cache = new Map();
  await mapPool(tasks, concurrency, async (task) => {
    const lowRes = await runCmdAsync(LOWER_BIN, [], {
      input: JSON.stringify({ mode: 'lower-noble-ssa', ssa_source: task.reference_ssa }),
    });
    assert(
      lowRes.status === 0,
      `ref lower failed on ${task.id}: ${lowRes.stdout} ${lowRes.stderr}`
    );
    const art = JSON.parse(lowRes.stdout);
    assert(art.fn_name === task.fn_name, `ref fn_name mismatch on ${task.id}`);
    const refRaw = path.join(workDir, `ref_${task.id}_raw.ll`);
    const refO3 = path.join(workDir, `ref_${task.id}_o3.ll`);
    const harnessC = path.join(workDir, `harness_${task.id}.c`);
    const harnessO = path.join(workDir, `harness_${task.id}.o`);
    fs.writeFileSync(refRaw, art.llvm_x86_64_ir);
    fs.writeFileSync(harnessC, buildNativeHarnessC(task));

    const [optRes, harnessObjRes] = await Promise.all([
      runCmdAsync(`${LLVM21_BIN}/opt`, ['-passes=default<O3>', '-S', refRaw, '-o', refO3]),
      runCmdAsync(CLANG_BIN, ['-O2', '-c', harnessC, '-o', harnessO]),
    ]);
    assert(optRes.status === 0, `ref opt -O3 failed on ${task.id}: ${optRes.stderr}`);
    assert(
      harnessObjRes.status === 0,
      `harness compile failed on ${task.id}: ${harnessObjRes.stderr}`
    );
    try {
      fs.unlinkSync(refRaw);
    } catch {
      // ignore
    }

    const refMetrics = await measureCodeMetrics(
      workDir,
      `ref_${task.id}`,
      task.fn_name,
      task.reference_ssa,
      refO3
    );
    cache.set(task.id, { refO3, harnessC, harnessO, refMetrics });
  });
  return cache;
}

/**
 * Parse concrete counterexample inputs + expected Source value from `alive-tv` stdout.
 * Handles full 64-bit signed integers via BigInt.asIntN(64, BigInt('0x' + hex)),
 * unused/don't-care inputs, and cross-checks against the exact reference SSA evaluator.
 */
function parseAlive2Counterexample(aliveStdout, task) {
  const exIdx = aliveStdout.indexOf('Example:');
  if (exIdx < 0) return null;

  const afterEx = aliveStdout.slice(exIdx);
  const srcIdx = afterEx.indexOf('\nSource:');
  const exampleBlock = srcIdx >= 0 ? afterEx.slice(0, srcIdx) : afterEx.slice(0, 1200);

  const arity = task.params.length;
  const inputs = new Array(arity).fill(null);
  let matchedAny = false;

  for (let k = 0; k < arity; ++k) {
    const reHex = new RegExp(`i64\\s+%in_${k}\\s*=\\s*#x([0-9a-fA-F]+)`);
    const m = exampleBlock.match(reHex);
    if (m) {
      inputs[k] = BigInt.asIntN(64, BigInt(`0x${m[1]}`));
      matchedAny = true;
    }
  }

  // Fallback: positional `i64 %<arg> = #x...` if LLVM renamed args
  if (!matchedAny) {
    const allMatches = [...exampleBlock.matchAll(/i64\s+%\S+\s*=\s*#x([0-9a-fA-F]+)/g)];
    if (allMatches.length >= arity) {
      for (let k = 0; k < arity; ++k) {
        inputs[k] = BigInt.asIntN(64, BigInt(`0x${allMatches[k][1]}`));
      }
      matchedAny = true;
    }
  }

  if (!matchedAny) return null;

  // Unused/unconstrained inputs omitted by Z3/Alive2 default safely to 0n
  for (let k = 0; k < arity; ++k) {
    if (inputs[k] === null) inputs[k] = 0n;
  }

  const srcValM = afterEx.match(/Source value:\s*#x([0-9a-fA-F]+)/);
  const tgtValHexM = afterEx.match(/Target value:\s*#x([0-9a-fA-F]+)/);
  const tgtValLineM = afterEx.match(/Target value:\s*([^\n]+)/);

  const evalExpected = evalSsaAst(task._refAst, inputs);
  let expected = evalExpected;
  let sourceHex = null;
  if (srcValM) {
    sourceHex = `#x${srcValM[1]}`;
    const parsedSource = BigInt.asIntN(64, BigInt(`0x${srcValM[1]}`));
    if (parsedSource !== evalExpected) {
      // Never poison CEGIS with a mismatched parse
      return null;
    }
    expected = parsedSource;
  }

  const targetValBig = tgtValHexM ? BigInt.asIntN(64, BigInt(`0x${tgtValHexM[1]}`)) : null;
  const targetValDesc =
    targetValBig !== null
      ? targetValBig.toString()
      : tgtValLineM
        ? tgtValLineM[1].trim()
        : 'unknown';

  return {
    inputs,
    expected,
    source_hex: sourceHex,
    target_val_big: targetValBig,
    target_val_desc: targetValDesc,
  };
}

function classifyVerifyError(lowerError, affineOk, aliveOk, nativeOk) {
  if (lowerError) {
    const e = lowerError.toLowerCase();
    if (e.includes('disallowed op')) return 'E_DISALLOWED_OP';
    if (e.includes('e_ssa_redef') || e.includes('already defined')) return 'E_SSA_REDEF';
    if (e.includes('e_ssa_undef') || e.includes('undefined ssa')) return 'E_SSA_UNDEF';
    if (e.includes('type mismatch') || e.includes('expected i64')) return 'E_TYPE_MISMATCH';
    if (e.includes('unexpected end') || e.includes('expected ')) return 'E_PARSE_SYNTAX';
    return 'E_LOWER_FAILED';
  }
  if (!affineOk) return 'E_AUDIT_FAILED';
  if (!aliveOk && nativeOk) return 'E_SPURIOUS_OVERFIT_ALIVE2_REJECTED';
  if (!aliveOk || !nativeOk) return 'E_SEMANTIC_MISMATCH';
  return 'NONE';
}

function cleanupFiles(paths) {
  for (const p of paths) {
    if (!p) continue;
    try {
      if (fs.existsSync(p)) fs.unlinkSync(p);
    } catch {
      // ignore
    }
  }
}

async function verifyCandidate(
  workDir,
  tag,
  task,
  refEntry,
  ssaSource,
  { enforceStrict12Ops = false, aliveTimeoutMs = 30_000, keepO3OnVerified = true } = {}
) {
  if (!ssaSource) {
    return {
      verify_ms: 0,
      compiled_ok: false,
      lower_error: 'no_candidate_produced',
      affine_ok: false,
      llvm_audit_ok: false,
      alive2_sound: false,
      alive2_verdict: 'not_run_no_candidate',
      alive2_cex: null,
      native_12_of_12: false,
      native_error: null,
      native_fail_detail: null,
      verified_raw: false,
      error_class: 'E_SEARCH_TIMEOUT',
      cand_o3_path: null,
    };
  }

  const t0 = performance.now();

  // Optional strict 12-op grammar enforcement (for Arm 4 parity with OE grammar)
  if (enforceStrict12Ops) {
    try {
      const ast = parseSsaFunction(ssaSource);
      const analysis = analyzeSsaAst(ast);
      if (analysis.invalidOps.length > 0) {
        const errText = `Disallowed op(s) outside 12-op grammar: ${[...new Set(analysis.invalidOps)].join(', ')}. Allowed ops ONLY: ${SHARED_OPS.join(', ')}`;
        return {
          verify_ms: round2(performance.now() - t0),
          compiled_ok: false,
          lower_error: errText,
          affine_ok: false,
          llvm_audit_ok: false,
          alive2_sound: false,
          alive2_verdict: 'not_run_grammar_rejected',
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
      // Let noble-gpu-lower report its canonical parser/lowering error below
    }
  }

  const lowRes = await runCmdAsync(LOWER_BIN, [], {
    input: JSON.stringify({ mode: 'lower-noble-ssa', ssa_source: ssaSource }),
    timeoutMs: 20_000,
  });

  if (lowRes.status !== 0) {
    let errText = lowRes.stderr || lowRes.stdout || 'lower-noble-ssa failed';
    try {
      const parsed = JSON.parse(lowRes.stdout);
      if (parsed.error) errText = parsed.error;
    } catch {
      // keep raw
    }
    errText = errText.trim().slice(0, 320);
    return {
      verify_ms: round2(performance.now() - t0),
      compiled_ok: false,
      lower_error: errText,
      affine_ok: false,
      llvm_audit_ok: false,
      alive2_sound: false,
      alive2_verdict: 'not_run_compile_failed',
      alive2_cex: null,
      native_12_of_12: false,
      native_error: null,
      native_fail_detail: null,
      verified_raw: false,
      error_class: classifyVerifyError(errText, false, false, false),
      cand_o3_path: null,
    };
  }

  const art = JSON.parse(lowRes.stdout);
  const affineOk = art.affine_cert?.proven_disjoint_buffers === true;
  const auditOk = art.llvm_audit?.passed === true;
  const fnNameOk = art.fn_name === task.fn_name;

  const candRaw = path.join(workDir, `${tag}_raw.ll`);
  const candO3 = path.join(workDir, `${tag}_o3.ll`);
  const objPath = path.join(workDir, `${tag}.o`);
  const binPath = path.join(workDir, `${tag}_bin`);
  fs.writeFileSync(candRaw, art.llvm_x86_64_ir);

  // 2. opt -passes=default<O3>
  const optRes = await runCmdAsync(
    `${LLVM21_BIN}/opt`,
    ['-passes=default<O3>', '-S', candRaw, '-o', candO3],
    { timeoutMs: 20_000 }
  );
  cleanupFiles([candRaw]);
  if (optRes.status !== 0) {
    cleanupFiles([candO3]);
    return {
      verify_ms: round2(performance.now() - t0),
      compiled_ok: false,
      lower_error: `opt -O3 failed: ${optRes.stderr.trim().slice(0, 200)}`,
      affine_ok: affineOk,
      llvm_audit_ok: auditOk,
      alive2_sound: false,
      alive2_verdict: 'opt_failed',
      alive2_cex: null,
      native_12_of_12: false,
      native_error: null,
      native_fail_detail: null,
      verified_raw: false,
      error_class: 'E_OPT_FAILED',
      cand_o3_path: null,
    };
  }

  // 3. Pinned Alive2 v21.0: ref.o3.ll vs cand.o3.ll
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
      aliveRes.stdout.includes('ERROR: Value mismatch') ||
      aliveRes.stdout.includes('ERROR: Target is more poisonous') ||
      aliveRes.stdout.includes('ERROR: Target is more undefined')
    ) {
      aliveVerdict = 'counterexample_found';
      aliveCex = parseAlive2Counterexample(aliveRes.stdout, task);
    } else {
      aliveVerdict = `failed_or_timeout: ${(aliveRes.stdout || aliveRes.stderr).trim().slice(0, 120)}`;
    }
  } else {
    aliveVerdict = `metadata_mismatch(fn=${art.fn_name},affine=${affineOk},audit=${auditOk})`;
  }

  // 4. Native x86_64 execution via llc -O2 + clang -O2 on ALL 12 canonical test vectors
  let nativeOk = false;
  let nativeErr = null;
  let nativeFailDetail = null;
  if (fnNameOk) {
    const llcRes = await runCmdAsync(
      `${LLVM21_BIN}/llc`,
      ['-O2', '-filetype=obj', candO3, '-o', objPath],
      { timeoutMs: 20_000 }
    );
    if (llcRes.status === 0) {
      const clangRes = await runCmdAsync(
        CLANG_BIN,
        [refEntry.harnessO, objPath, '-o', binPath],
        { timeoutMs: 20_000 }
      );
      if (clangRes.status === 0) {
        const execRes = await runCmdAsync(binPath, [], { timeoutMs: 10_000 });
        if (execRes.status === 0) {
          nativeOk = true;
        } else {
          nativeErr = (execRes.stderr || `exit ${execRes.status}`).trim().slice(0, 200);
          const m = nativeErr.match(/vector\s+(\d+)\s+mismatch:\s+got=(-?\d+)\s+exp=(-?\d+)/);
          if (m) {
            const vecIdx = Number(m[1]);
            nativeFailDetail = {
              vector_index: vecIdx,
              inputs: task.test_inputs_big[vecIdx] || null,
              got: m[2],
              expected: m[3],
            };
          }
        }
      } else {
        nativeErr = clangRes.stderr.trim().slice(0, 200);
      }
    } else {
      nativeErr = llcRes.stderr.trim().slice(0, 200);
    }
  }
  cleanupFiles([objPath, binPath]);

  const verifiedRaw = affineOk && auditOk && fnNameOk && aliveSound && nativeOk;
  if (!verifiedRaw || !keepO3OnVerified) {
    cleanupFiles([candO3]);
  }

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
    error_class: classifyVerifyError(null, affineOk && auditOk && fnNameOk, aliveSound, nativeOk),
    cand_o3_path: verifiedRaw && keepO3OnVerified ? candO3 : null,
  };
}

// ---------------------------------------------------------------------------
// Shared Rust Enumerator Call (`noble-gpu-lower crossover-search`)
// ---------------------------------------------------------------------------
async function runCrossoverSearch(
  task,
  { mode, budgetMs, prior = null, testInputsBig, expectedOutputsBig }
) {
  const safeBudget = Math.max(1, Math.floor(budgetMs));
  const req = {
    fn_name: task.fn_name,
    param_names: task.params,
    test_inputs: testInputsBig,
    expected_outputs: expectedOutputsBig,
    constants: SHARED_CONSTANTS,
    ops: SHARED_OPS,
    mode,
    budget_ms: safeBudget,
    max_nodes: SEARCH_MAX_NODES,
    max_depth: SEARCH_MAX_DEPTH,
    max_heap: SEARCH_MAX_HEAP,
    ...(prior ? { prior } : {}),
  };
  const t0 = performance.now();
  const res = await runCmdAsync(LOWER_BIN, ['crossover-search'], {
    input: stringifyWithBigInt(req),
    timeoutMs: Math.max(15_000, safeBudget + 15_000),
  });
  const wallMs = performance.now() - t0;
  if (res.timedOut) {
    return {
      solved: false,
      timeout: true,
      max_nodes_hit: false,
      elapsed_ms: wallMs,
      proc_wall_ms: wallMs,
      nodes_popped: 0,
      nodes_generated: 0,
      oe_pruned: 0,
      bank_size: 0,
      ast_size: null,
      depth: null,
      ssa_source: null,
    };
  }
  assert(
    res.status === 0,
    `crossover-search failed on ${task.id} (${mode}): ${res.stdout} ${res.stderr}`
  );
  const parsed = JSON.parse(res.stdout);
  assert(parsed.status === 'ok', `crossover-search error on ${task.id}: ${res.stdout}`);
  return { ...parsed, proc_wall_ms: wallMs };
}

function vectorAlreadyPresent(inputsList, candidateInputs) {
  for (const row of inputsList) {
    if (row.length !== candidateInputs.length) continue;
    let same = true;
    for (let i = 0; i < row.length; ++i) {
      if (row[i] !== candidateInputs[i]) {
        same = false;
        break;
      }
    }
    if (same) return true;
  }
  return false;
}

// ---------------------------------------------------------------------------
// Shared Alive2 CEGIS Loop for All 4 Enumerative Arms (Arm 1, K, O, 3b)
// ---------------------------------------------------------------------------
async function runEnumerativeCegisTask({
  task,
  refEntry,
  verifyDir,
  armShort,
  mode,
  prior,
  inferMs,
  budgetMs,
  extraMeta = {},
}) {
  let curInputs = task.test_inputs_big.map((r) => [...r]);
  let curOutputs = [...task.expected_outputs_big];

  let searchMs = 0;
  let verifyMs = 0;
  let totalNodesPopped = 0;
  let totalNodesGenerated = 0;
  let totalOePruned = 0;
  let lastBankSize = 0;
  let lastAstSize = null;
  let lastDepth = null;
  let lastSearchSolved = false;
  let lastTimeout = false;
  let lastMaxNodesHit = false;
  let finalSsa = null;
  let finalVer = null;

  let cegisRounds = 0;
  let spuriousRejected = 0;
  let round1Alive2Rejected = false;
  let cegisRescued = false;
  let cegisStopReason = null;
  const cegisCounterexamples = [];

  if (budgetMs - inferMs <= 100) {
    lastTimeout = true;
    cegisStopReason = 'infer_budget_exhausted';
    finalVer = {
      verify_ms: 0,
      compiled_ok: false,
      lower_error: 'budget_exhausted_during_inference',
      affine_ok: false,
      llvm_audit_ok: false,
      alive2_sound: false,
      alive2_verdict: 'not_run_budget_exhausted',
      native_12_of_12: false,
      native_error: null,
      verified_raw: false,
      error_class: 'E_INFER_BUDGET_EXHAUSTED',
      cand_o3_path: null,
    };
  } else {
    for (let round = 1; round <= CEGIS_MAX_ROUNDS_ENUM; ++round) {
      const elapsedSoFar = inferMs + searchMs + verifyMs;
      const remainingMs = budgetMs - elapsedSoFar;
      if (remainingMs <= 100) {
        lastTimeout = true;
        cegisStopReason = 'budget_exhausted';
        break;
      }

      cegisRounds = round;
      const s = await runCrossoverSearch(task, {
        mode,
        budgetMs: Math.floor(remainingMs),
        prior,
        testInputsBig: curInputs,
        expectedOutputsBig: curOutputs,
      });

      searchMs += s.proc_wall_ms;
      totalNodesPopped += s.nodes_popped || 0;
      totalNodesGenerated += s.nodes_generated || 0;
      totalOePruned += s.oe_pruned || 0;
      lastBankSize = s.bank_size || 0;
      lastAstSize = s.ast_size ?? null;
      lastDepth = s.depth ?? null;
      lastSearchSolved = s.solved;
      lastTimeout = s.timeout;
      lastMaxNodesHit = s.max_nodes_hit;

      if (!s.solved || !s.ssa_source) {
        finalSsa = null;
        finalVer = {
          verify_ms: 0,
          compiled_ok: false,
          lower_error: 'no_candidate_produced',
          affine_ok: false,
          llvm_audit_ok: false,
          alive2_sound: false,
          alive2_verdict: 'not_run_no_candidate',
          native_12_of_12: false,
          native_error: null,
          verified_raw: false,
          error_class: s.max_nodes_hit ? 'E_SEARCH_MAX_NODES' : 'E_SEARCH_TIMEOUT',
          cand_o3_path: null,
        };
        cegisStopReason = s.max_nodes_hit ? 'max_nodes_hit' : 'search_timeout';
        break;
      }

      finalSsa = s.ssa_source;
      const ver = await verifyCandidate(
        verifyDir,
        `${armShort}_${task.id}_r${round}`,
        task,
        refEntry,
        s.ssa_source,
        { enforceStrict12Ops: false, keepO3OnVerified: true }
      );
      verifyMs += ver.verify_ms;
      finalVer = ver;

      if (ver.verified_raw) {
        if (round > 1 && round1Alive2Rejected) {
          cegisRescued = true;
        }
        cegisStopReason = 'verified';
        break;
      }

      if (ver.alive2_verdict === 'counterexample_found') {
        if (ver.native_12_of_12) {
          spuriousRejected += 1;
          if (round === 1) round1Alive2Rejected = true;
        }
        if (ver.alive2_cex) {
          if (vectorAlreadyPresent(curInputs, ver.alive2_cex.inputs)) {
            cegisStopReason = 'duplicate_counterexample';
            break;
          }
          curInputs.push(ver.alive2_cex.inputs);
          curOutputs.push(ver.alive2_cex.expected);
          cegisCounterexamples.push({
            round,
            inputs: ver.alive2_cex.inputs.map((x) => x.toString()),
            expected: ver.alive2_cex.expected.toString(),
            target_val: ver.alive2_cex.target_val_desc,
          });
          if (round === CEGIS_MAX_ROUNDS_ENUM) {
            cegisStopReason = 'max_cegis_rounds_hit';
          }
          continue;
        } else {
          cegisStopReason = 'unparseable_counterexample';
          break;
        }
      } else {
        cegisStopReason = `verify_failed:${ver.alive2_verdict}`;
        break;
      }
    }
  }

  const totalWallMs = inferMs + searchMs + verifyMs;
  const verifiedRaw = Boolean(finalVer?.verified_raw);
  const verifiedWithinBudget = verifiedRaw && totalWallMs <= budgetMs;

  // Post-hoc superoptimization cost measurement (OUTSIDE synthesis/verify budget!)
  let codeMetrics = null;
  if (verifiedRaw && finalVer?.cand_o3_path && finalSsa) {
    codeMetrics = await measureCodeMetrics(
      verifyDir,
      `${armShort}_${task.id}_final`,
      task.fn_name,
      finalSsa,
      finalVer.cand_o3_path
    );
    cleanupFiles([finalVer.cand_o3_path]);
  }

  const cleanVerification = finalVer
    ? {
        verify_ms: finalVer.verify_ms,
        compiled_ok: finalVer.compiled_ok,
        lower_error: finalVer.lower_error,
        affine_ok: finalVer.affine_ok,
        llvm_audit_ok: finalVer.llvm_audit_ok,
        alive2_sound: finalVer.alive2_sound,
        alive2_verdict: finalVer.alive2_verdict,
        native_12_of_12: finalVer.native_12_of_12,
        native_error: finalVer.native_error,
        verified_raw: finalVer.verified_raw,
        error_class: finalVer.error_class,
      }
    : null;

  return {
    task_id: task.id,
    split: task.split,
    tier: task.tier,
    family_id: task.family_id,
    ref_op_count: task.ref_op_count,
    ref_depth: task.ref_depth,
    search_solved: lastSearchSolved,
    timeout: lastTimeout,
    max_nodes_hit: lastMaxNodesHit,
    infer_ms: round2(inferMs),
    search_ms: round2(searchMs),
    verify_ms: round2(verifyMs),
    total_wall_ms: round2(totalWallMs),
    verified_raw: verifiedRaw,
    verified: verifiedWithinBudget,
    solved_at_2s: verifiedRaw && totalWallMs <= 2_000,
    solved_at_30s: verifiedRaw && totalWallMs <= 30_000,
    solved_at_120s: verifiedRaw && totalWallMs <= 120_000,
    cegis_rounds: cegisRounds,
    spurious_candidates_rejected: spuriousRejected,
    cegis_rescued: cegisRescued,
    cegis_stop_reason: cegisStopReason,
    cegis_counterexamples: cegisCounterexamples,
    nodes_popped: totalNodesPopped,
    nodes_generated: totalNodesGenerated,
    oe_pruned: totalOePruned,
    bank_size: lastBankSize,
    ast_size: lastAstSize,
    depth: lastDepth,
    code_metrics: codeMetrics,
    verification: cleanVerification,
    ssa_source: verifiedRaw ? finalSsa : null,
    ...extraMeta,
  };
}

// ---------------------------------------------------------------------------
// Arm K: Zero-LLM Deterministic Lexical / Keyword Prior Extractor
// ---------------------------------------------------------------------------
function weightToCost(w) {
  return round4(clamp(-Math.log(clamp(w, 0.01, 1.0)), 0.05, 6.0));
}

const OP_KEYWORD_RULES = {
  'i64.add': {
    strong: /\b(add|added|adding|addition|sum|plus|total|increment|increase|increased|offset|accumulate)\b|\+/i,
    moderate: /\b(combine|polynomial|affine|linear|horner|midpoint|average|round up|align up)\b/i,
  },
  'i64.sub': {
    strong: /\b(sub|subtract|subtracted|subtracting|subtraction|minus|diff|difference|distance|decrement|decrease|decreased|gap|delta)\b|\s-\s/i,
    moderate: /\b(complement|remainder|offset|below|excess|abs|absolute|magnitude)\b/i,
  },
  'i64.mul': {
    strong: /\b(mul|mult|multiply|multiplied|multiplying|multiplication|product|times|double|doubled|twice|triple|tripled|thrice|threefold|quadruple|fivefold|sevenfold|eightfold|square|squared|cube|cubed|cubic|quadratic|polynomial|scale|scaled|scaling|multiple)\b|\*/i,
    moderate: /\b(affine|linear|horner|stride|factor|weighted)\b/i,
  },
  'i64.neg': {
    strong: /\b(neg|negate|negated|negation|opposite|additive inverse|unary minus|flip sign|negating)\b/i,
    moderate: /\b(negative|abs|absolute|magnitude|sign|minus)\b/i,
  },
  'i64.xor': {
    strong: /\b(xor|exclusive\s+or|exclusive-or|exclusive|toggle|toggled|toggling|flip|flipped|bit-flip|parity|scramble)\b|\^/i,
    moderate: /\b(invert|inverted|mix|mixing|hash|hashing|symmetric difference)\b/i,
  },
  'i64.and': {
    strong: /\b(and|mask|masked|masking|bitwise and|clear|cleared|extract|extracted|lowest|low\s+byte|low\s+octet|least-significant|lsb|nybble|nibble|byte\s+mask|octet\s+mask|modulo|mod|align|aligned|alignment|round down|truncate|truncated)\b|&/i,
    moderate: /\b(bit|bits|bitfield|byte|octet|even|odd|parity|low|lower|keep|retain)\b/i,
  },
  'i64.or': {
    strong: /\b(bitwise\s+or|union|set\s+bit|set\s+the|pack|packed|assemble|assembly|merge|coalesce)\b|\||\bor\b/i,
    moderate: /\b(combine|join|insert|replace|byte|nybble|nibble)\b/i,
  },
  'i64.shl': {
    strong: /\b(shl|shift\s+left|left-shift|left\s+shift|leftward|shifted\s+left|most-significant|pack|assemble)\b|<</i,
    moderate: /\b(left|upper|high\s+byte|high|power\s+of\s+two|scale\s+by\s+a\s+power|kilobyte|nybble|nibble|byte)\b/i,
  },
  'i64.shr': {
    strong: /\b(shr|shift\s+right|right-shift|right\s+shift|rightward|shifted\s+right|unsigned\s+shift|logical\s+shift|logical\s+right)\b|>>/i,
    moderate: /\b(right|halve|half|midpoint|average|extract|upper|high|divide\s+by|least-significant\s+end)\b/i,
  },
  'i64.lt': {
    strong: /\b(lt|less|smaller|smallest|min|minimum|max|maximum|greater|larger|largest|clamp|clamped|clamping|clip|clipped|saturat\w*|abs|absolute|magnitude|negative|positive|non-negative|nonnegative|threshold|bound|bounded|interval|exceed|exceeds|above|below|compare|order|ordering)\b|<|>/i,
    moderate: /\b(if|branch|when|otherwise|else|select|choose|sign|piecewise|step|distance|between|range)\b/i,
  },
  'i64.eq': {
    strong: /\b(eq|equal|equals|equality|is\s+zero|if\s+zero|nonzero|non-zero|same|identical|match|matches|indicator)\b|==|!=/i,
    moderate: /\b(zero|if|branch|otherwise|else|select)\b/i,
  },
  if: {
    strong: /\b(if|branch|when|otherwise|else|select|choose|clamp|clamped|clamping|clip|clipped|saturat\w*|min|minimum|max|maximum|smaller|larger|abs|absolute|magnitude|threshold|piecewise|step|bounded|interval)\b|\?/i,
    moderate: /\b(negative|positive|non-negative|nonnegative|sign|zero|non-zero|nonzero|distance)\b/i,
  },
};

const CONST_KEYWORD_RULES = {
  '0': {
    strong: /\b(0|zero|null|origin|non-negative|nonnegative|negative|positive|is\s+zero|nonzero|non-zero|sign)\b/i,
    moderate: /\b(abs|absolute|clear|clamp|clip|below)\b/i,
  },
  '1': {
    strong: /\b(1|one|unit|unity|single|lsb|least-significant\s+bit|increment|decrement|parity|odd|even)\b/i,
    moderate: /\b(half|halve|midpoint|average|toggle|indicator|flag|bit)\b/i,
  },
  '2': {
    strong: /\b(2|two|double|doubled|twice|pair)\b/i,
    moderate: /\b(quarter|even|half|halve|square|squared|midpoint|average)\b/i,
  },
  '3': {
    strong: /\b(3|three|triple|tripled|thrice|threefold)\b/i,
    moderate: /\b(cubic|cube|low\s+two|two-bit|2-bit)\b/i,
  },
  '4': {
    strong: /\b(4|four|quad|quadruple|fourfold|nybble|nibble)\b/i,
    moderate: /\b(quarter|align|alignment|4-bit|four-bit)\b/i,
  },
  '5': {
    strong: /\b(5|five|fivefold|quintuple)\b/i,
    moderate: /\b(5-bit|five-bit)\b/i,
  },
  '7': {
    strong: /\b(7|0x0?7|seven|sevenfold|three-bit|3-bit|low\s+3)\b/i,
    moderate: /\b(octal|mod\s+8|modulo\s+8|align\w*\s+to\s+(8|eight))\b/i,
  },
  '8': {
    strong: /\b(8|0x0?8|eight|eightfold|octet|byte|8-bit)\b/i,
    moderate: /\b(bytes|octets|shift\s+by\s+a\s+byte|second\s+byte)\b/i,
  },
  '11': {
    strong: /\b(11|eleven|elevenfold)\b/i,
    moderate: null,
  },
  '13': {
    strong: /\b(13|thirteen|thirteenfold)\b/i,
    moderate: null,
  },
  '16': {
    strong: /\b(16|0x10|sixteen|sixteen-bit|16-bit|two-byte|two\s+bytes|halfword)\b/i,
    moderate: /\b(nybble|nibble|hex|align|page)\b/i,
  },
  '26': {
    strong: /\b(26|twenty-six|twenty\s+six)\b/i,
    moderate: null,
  },
  '31': {
    strong: /\b(31|0x1f|thirty-one|thirty\s+one|five-bit|5-bit|low\s+5)\b/i,
    moderate: /\b(mod\s+32|modulo\s+32)\b/i,
  },
  '64': {
    // Note: "64-bit" is stripped before matching so it never false-triggers!
    strong: /\b(64|0x40|sixty-four|sixty\s+four|cache\s+line)\b/i,
    moderate: null,
  },
  '255': {
    strong: /\b(255|0xff|two\s+hundred\s+(?:and\s+)?fifty-five|lowest\s+byte|low\s+byte|low\s+octet|lowest\s+octet|single\s+byte|byte\s+mask|octet\s+mask|byte's\s+maximum|max(?:imum)?\s+byte|unsigned\s+byte)\b/i,
    moderate: /\b(byte|octet|8-bit)\b/i,
  },
  '1024': {
    strong: /\b(1024|0x400|kilobyte|kibibyte|one\s+thousand\s+(?:and\s+)?twenty-four|1k|1kb|2\^10|ten-bit\s+unit)\b/i,
    moderate: /\b(10-bit|ten\s+bits)\b/i,
  },
  '65536': {
    strong: /\b(65536|0x10000|64k|64kb|sixteen-bit\s+unit|sixty-five\s+thousand|2\^16)\b/i,
    moderate: /\b(16-bit|two-byte)\b/i,
  },
};

function extractKeywordPrior(specText, taskParams) {
  const t0 = performance.now();
  // Strip ubiquitous "64-bit" / "64 bit" / "sixty-four-bit" phrases so constant 64 doesn't false-trigger on every task
  const sanitized = specText.replace(/\b(64|sixty[-\s]four)[-\s]?bit\b/gi, 'word');

  const opWeights = {};
  const opCosts = {};
  for (const op of SHARED_OPS) {
    const rule = OP_KEYWORD_RULES[op];
    let w = 0.04;
    if (rule.strong && rule.strong.test(sanitized)) {
      w = 1.0;
    } else if (rule.moderate && rule.moderate.test(sanitized)) {
      w = 0.45;
    }
    opWeights[op] = w;
    opCosts[op] = weightToCost(w);
  }

  const constWeights = {};
  const constCosts = {};
  for (const c of SHARED_CONST_STRS) {
    const rule = CONST_KEYWORD_RULES[c];
    let w = 0.03;
    if (rule.strong && rule.strong.test(sanitized)) {
      w = 1.0;
    } else if (rule.moderate && rule.moderate.test(sanitized)) {
      w = 0.35;
    }
    constWeights[c] = w;
    constCosts[c] = weightToCost(w);
  }

  const varCosts = {};
  for (const p of taskParams) {
    const name = p.startsWith('%') ? p.slice(1) : p;
    const re = new RegExp(`\\b${name.replace(/[.*+?^${}()|[\]\\]/g, '\\$&')}\\b`);
    const w = re.test(specText) ? 1.0 : 0.25;
    varCosts[p] = weightToCost(w);
  }

  const inferMs = performance.now() - t0;
  return {
    prior: { op_costs: opCosts, const_costs: constCosts, var_costs: varCosts },
    infer_ms: inferMs,
  };
}

// ---------------------------------------------------------------------------
// Arm O: Oracle Diagnostic Ceiling Prior Extractor (parses reference_ssa AST)
// ---------------------------------------------------------------------------
function extractOraclePrior(task) {
  const t0 = performance.now();
  const analysis = task._refAnalysis;

  const opCosts = {};
  for (const op of SHARED_OPS) {
    opCosts[op] = weightToCost(analysis.opsUsed.has(op) ? 1.0 : 0.01);
  }

  const constCosts = {};
  for (const c of SHARED_CONST_STRS) {
    constCosts[c] = weightToCost(analysis.constsUsed.has(c) ? 1.0 : 0.01);
  }

  const varCosts = {};
  for (const p of task.params) {
    varCosts[p] = weightToCost(analysis.usedParams.has(p) ? 1.0 : 0.01);
  }

  const inferMs = performance.now() - t0;
  return {
    prior: { op_costs: opCosts, const_costs: constCosts, var_costs: varCosts },
    infer_ms: inferMs,
  };
}

// ---------------------------------------------------------------------------
// Arm 3b: Frontier Flat JSON Relevance Weights (`underclass/gpt-6.2-astra`)
// ---------------------------------------------------------------------------
function buildFrontierPriorPrompt(task) {
  return [
    'Predict flat per-symbol relevance weights for a bottom-up enumerative program synthesizer.',
    'Do NOT write code, SSA, formulas, or expression trees.',
    'Output ONLY a single valid JSON object with keys "ops", "constants", and "vars". No markdown fences, no commentary.',
    '',
    `Specification: ${task.spec_text}`,
    `Parameters: ${JSON.stringify(task.params)}`,
    `Allowed ops: ${JSON.stringify(SHARED_OPS)}`,
    `Allowed constants: ${JSON.stringify(SHARED_CONST_STRS)}`,
    '',
    'For every symbol in ops, constants, and vars, assign a relevance weight in [0.01, 1.0] (1.0 = definitely needed, 0.01 = unlikely needed).',
  ].join('\n');
}

function extractJsonObject(text) {
  const cleaned = text
    .replace(/```json\s*/gi, '')
    .replace(/```\s*/g, '')
    .trim();
  const first = cleaned.indexOf('{');
  const last = cleaned.lastIndexOf('}');
  if (first < 0 || last <= first) {
    throw new Error(`no JSON object found in output: ${cleaned.slice(0, 200)}`);
  }
  return JSON.parse(cleaned.slice(first, last + 1));
}

function weightsToPrior(rawObj, taskParams) {
  const opsObj = rawObj.ops || rawObj.op_weights || {};
  const constsObj = rawObj.constants || rawObj.const_weights || {};
  const varsObj = rawObj.vars || rawObj.params || rawObj.var_weights || {};

  const toCost = (val) => {
    const num = typeof val === 'number' ? val : Number(val);
    const w = Number.isFinite(num) ? clamp(num, 0.01, 1.0) : 0.05;
    return weightToCost(w);
  };

  const op_costs = {};
  for (const op of SHARED_OPS) op_costs[op] = toCost(opsObj[op]);

  const const_costs = {};
  for (const c of SHARED_CONST_STRS) const_costs[c] = toCost(constsObj[c]);

  const var_costs = {};
  for (const p of taskParams) {
    const v = varsObj[p] !== undefined ? varsObj[p] : varsObj[p.slice(1)];
    var_costs[p] = toCost(v);
  }
  return { op_costs, const_costs, var_costs };
}

async function callOmpFrontier(prompt, timeoutMs) {
  return runCmdAsync(
    'omp',
    [
      '-p',
      '--no-session',
      '--no-tools',
      '--no-lsp',
      '--thinking=low',
      `--model=${FRONTIER_MODEL}`,
      prompt,
    ],
    { input: '', timeoutMs: Math.max(1_000, Math.floor(timeoutMs)) }
  );
}

async function fetchFrontierPriorWithinBudget(task, budgetMs) {
  const prompt = buildFrontierPriorPrompt(task);
  const t0 = performance.now();
  let lastErr = null;
  let attempts = 0;

  for (let attempt = 1; attempt <= 3; ++attempt) {
    const elapsed = performance.now() - t0;
    const remaining = budgetMs - elapsed;
    if (remaining <= 100) {
      lastErr = lastErr || 'budget_exhausted_before_attempt';
      break;
    }
    attempts = attempt;
    const timeoutMs = Math.min(110_000, Math.max(1_000, Math.floor(remaining)));
    const res = await callOmpFrontier(prompt, timeoutMs);
    if (res.status === 0) {
      try {
        const parsed = extractJsonObject(res.stdout);
        const prior = weightsToPrior(parsed, task.params);
        return {
          ok: true,
          attempts,
          infer_ms: performance.now() - t0,
          error: null,
          prior,
        };
      } catch (e) {
        lastErr = `parse error (attempt ${attempt}): ${e.message}`;
      }
    } else if (res.timedOut) {
      lastErr = `omp timeout after ${timeoutMs}ms (attempt ${attempt})`;
      break;
    } else {
      lastErr = `omp exit=${res.status} (attempt ${attempt}): ${(res.stderr || res.stdout).trim().slice(0, 180)}`;
    }
  }

  // Honest fallback to uniform prior if all attempts failed (never hides failures!)
  const uniformOp = Object.fromEntries(SHARED_OPS.map((o) => [o, 1.0]));
  const uniformConst = Object.fromEntries(SHARED_CONST_STRS.map((c) => [c, 1.0]));
  const uniformVar = Object.fromEntries(task.params.map((p) => [p, 1.0]));
  return {
    ok: false,
    attempts,
    infer_ms: performance.now() - t0,
    error: lastErr,
    prior: { op_costs: uniformOp, const_costs: uniformConst, var_costs: uniformVar },
  };
}

// ---------------------------------------------------------------------------
// Arm 4: Frontier Direct `noble-ssa/0` Codegen + Up to 3 CEGIS Repair Rounds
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
    '  - Two\'s-complement wrapping arithmetic (i64):',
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

function extractNobleSsaCode(rawText, fnName) {
  if (!rawText) return null;
  let text = rawText.trim();
  // Prefer fenced code block if present
  const fenceMatch = text.match(/```(?:[a-zA-Z0-9_-]*)\s*\n([\s\S]*?)```/);
  if (fenceMatch) {
    text = fenceMatch[1].trim();
  }
  // Extract starting from `fn <fnName>` or first `fn ` through its balanced closing brace
  let start = text.indexOf(`fn ${fnName}`);
  if (start < 0) start = text.search(/\bfn\s+[A-Za-z_][A-Za-z0-9_]*\s*\(/);
  if (start < 0) return text;
  const sub = text.slice(start);
  let depth = 0;
  let sawOpen = false;
  for (let i = 0; i < sub.length; ++i) {
    const ch = sub[i];
    if (ch === '{') {
      depth += 1;
      sawOpen = true;
    } else if (ch === '}') {
      depth -= 1;
      if (sawOpen && depth === 0) {
        return `${sub.slice(0, i + 1).trim()}\n`;
      }
    }
  }
  return `${sub.trim()}\n`;
}

function formatInputAssignment(params, inputBigInts) {
  return params.map((p, i) => `${p}=${inputBigInts[i].toString()}`).join(', ');
}

async function runArm4CodegenCegisTask(task, refEntry, verifyDir, budgetMs) {
  const tTaskStart = performance.now();
  let inferMs = 0;
  let verifyMs = 0;
  let roundsUsed = 0;
  let hadCompileErr = false;
  let hadAlive2Cex = false;
  let hadNativeFail = false;
  let round1Alive2Rejected = false;
  let spuriousRejected = 0;
  let finalSsa = null;
  let finalVer = null;
  let lastFeedback = null;
  const roundHistory = [];

  for (let round = 1; round <= CEGIS_MAX_ROUNDS_CODEGEN; ++round) {
    const remainingMs = budgetMs - (inferMs + verifyMs);
    if (remainingMs <= 100) {
      if (!finalVer) {
        finalVer = {
          verify_ms: 0,
          compiled_ok: false,
          lower_error: 'budget_exhausted_before_codegen',
          affine_ok: false,
          llvm_audit_ok: false,
          alive2_sound: false,
          alive2_verdict: 'not_run_budget_exhausted',
          native_12_of_12: false,
          native_error: null,
          verified_raw: false,
          error_class: 'E_INFER_BUDGET_EXHAUSTED',
          cand_o3_path: null,
        };
      }
      break;
    }

    roundsUsed = round;
    const prompt =
      round === 1
        ? buildCodegenPrompt(task)
        : buildCodegenRepairPrompt(task, finalSsa || '(no code extracted)', lastFeedback, round);

    const tInf0 = performance.now();
    const res = await callOmpFrontier(prompt, Math.max(1_000, Math.floor(remainingMs)));
    const rInfMs = performance.now() - tInf0;
    inferMs += rInfMs;

    if (res.status !== 0) {
      const errMsg = res.timedOut
        ? `omp timeout after ${Math.floor(remainingMs)}ms`
        : `omp exit=${res.status}: ${(res.stderr || res.stdout).trim().slice(0, 180)}`;
      roundHistory.push({ round, infer_ms: round2(rInfMs), omp_ok: false, error: errMsg });
      finalVer = {
        verify_ms: 0,
        compiled_ok: false,
        lower_error: errMsg,
        affine_ok: false,
        llvm_audit_ok: false,
        alive2_sound: false,
        alive2_verdict: 'not_run_omp_failed',
        native_12_of_12: false,
        native_error: null,
        verified_raw: false,
        error_class: res.timedOut ? 'E_INFER_TIMEOUT' : 'E_OMP_FAILED',
        cand_o3_path: null,
      };
      if (res.timedOut) break;
      lastFeedback = `Previous API call failed (${errMsg}). Please output the complete valid noble-ssa/0 function.`;
      continue;
    }

    const candSsa = extractNobleSsaCode(res.stdout, task.fn_name);
    finalSsa = candSsa;

    const ver = await verifyCandidate(
      verifyDir,
      `a4_${task.id}_r${round}`,
      task,
      refEntry,
      candSsa,
      { enforceStrict12Ops: true, keepO3OnVerified: true }
    );
    verifyMs += ver.verify_ms;
    finalVer = ver;

    roundHistory.push({
      round,
      infer_ms: round2(rInfMs),
      verify_ms: ver.verify_ms,
      omp_ok: true,
      compiled_ok: ver.compiled_ok,
      alive2_sound: ver.alive2_sound,
      native_12_of_12: ver.native_12_of_12,
      verified_raw: ver.verified_raw,
      error_class: ver.error_class,
    });

    if (ver.verified_raw) {
      break;
    }

    // Build exact CEGIS feedback for next repair round
    if (!ver.compiled_ok) {
      hadCompileErr = true;
      lastFeedback = `Compilation / grammar error:\n${ver.lower_error}`;
    } else if (ver.fn_name_ok === false) {
      hadCompileErr = true;
      lastFeedback = `Function signature name mismatch: got \`${ver.actual_fn_name}\`, required \`${task.fn_name}\`. Use exact header: ${buildCodegenHeader(task)}`;
    } else if (!ver.native_12_of_12) {
      hadNativeFail = true;
      if (ver.native_fail_detail && ver.native_fail_detail.inputs) {
        const assign = formatInputAssignment(task.params, ver.native_fail_detail.inputs);
        lastFeedback =
          `Failed native test vector #${ver.native_fail_detail.vector_index}:\n` +
          `  Inputs:   ${assign}\n` +
          `  Expected: ${ver.native_fail_detail.expected}\n` +
          `  Got:      ${ver.native_fail_detail.got}`;
      } else {
        lastFeedback = `Failed native execution test: ${ver.native_error || 'mismatch'}`;
      }
      if (ver.alive2_cex) {
        hadAlive2Cex = true;
        const cAssign = formatInputAssignment(task.params, ver.alive2_cex.inputs);
        lastFeedback +=
          `\nAlive2 formal counterexample:\n` +
          `  Inputs:   ${cAssign}\n` +
          `  Expected: ${ver.alive2_cex.expected.toString()}\n` +
          `  Got:      ${ver.alive2_cex.target_val_desc}`;
      }
    } else if (!ver.alive2_sound) {
      spuriousRejected += 1;
      if (round === 1) round1Alive2Rejected = true;
      hadAlive2Cex = true;
      if (ver.alive2_cex) {
        const cAssign = formatInputAssignment(task.params, ver.alive2_cex.inputs);
        lastFeedback =
          `Passed the 12 test vectors, but Alive2 formal equivalence verification found a counterexample:\n` +
          `  Inputs:   ${cAssign}\n` +
          `  Expected: ${ver.alive2_cex.expected.toString()}\n` +
          `  Got:      ${ver.alive2_cex.target_val_desc}`;
      } else {
        lastFeedback = `Alive2 formal verification failed: ${ver.alive2_verdict}`;
      }
    } else {
      lastFeedback = `Verification failed (${ver.error_class}): ${ver.alive2_verdict}`;
    }
  }

  const totalWallMs = inferMs + verifyMs;
  const verifiedRaw = Boolean(finalVer?.verified_raw);
  const verifiedWithinBudget = verifiedRaw && totalWallMs <= budgetMs;

  let codeMetrics = null;
  if (verifiedRaw && finalVer?.cand_o3_path && finalSsa) {
    codeMetrics = await measureCodeMetrics(
      verifyDir,
      `a4_${task.id}_final`,
      task.fn_name,
      finalSsa,
      finalVer.cand_o3_path
    );
    cleanupFiles([finalVer.cand_o3_path]);
  }

  const cleanVerification = finalVer
    ? {
        verify_ms: finalVer.verify_ms,
        compiled_ok: finalVer.compiled_ok,
        lower_error: finalVer.lower_error,
        affine_ok: finalVer.affine_ok,
        llvm_audit_ok: finalVer.llvm_audit_ok,
        alive2_sound: finalVer.alive2_sound,
        alive2_verdict: finalVer.alive2_verdict,
        native_12_of_12: finalVer.native_12_of_12,
        native_error: finalVer.native_error,
        verified_raw: finalVer.verified_raw,
        error_class: finalVer.error_class,
      }
    : null;

  return {
    task_id: task.id,
    split: task.split,
    tier: task.tier,
    family_id: task.family_id,
    ref_op_count: task.ref_op_count,
    ref_depth: task.ref_depth,
    infer_ms: round2(inferMs),
    search_ms: 0,
    verify_ms: round2(verifyMs),
    total_wall_ms: round2(totalWallMs),
    wall_clock_observed_ms: round2(performance.now() - tTaskStart),
    verified_raw: verifiedRaw,
    verified: verifiedWithinBudget,
    solved_at_2s: verifiedRaw && totalWallMs <= 2_000,
    solved_at_30s: verifiedRaw && totalWallMs <= 30_000,
    solved_at_120s: verifiedRaw && totalWallMs <= 120_000,
    rounds_used: roundsUsed,
    cegis_rounds: roundsUsed,
    spurious_candidates_rejected: spuriousRejected,
    cegis_rescued: verifiedRaw && roundsUsed > 1 && round1Alive2Rejected,
    repaired_from_compile_err: verifiedRaw && roundsUsed > 1 && hadCompileErr,
    repaired_from_alive2_cex: verifiedRaw && roundsUsed > 1 && hadAlive2Cex,
    repaired_from_native_fail: verifiedRaw && roundsUsed > 1 && hadNativeFail,
    round_history: roundHistory,
    nodes_popped: null,
    code_metrics: codeMetrics,
    verification: cleanVerification,
    ssa_source: verifiedRaw ? finalSsa : null,
  };
}

// ---------------------------------------------------------------------------
// Statistical Analysis: Wilson CI, Exact Two-Sided McNemar, Seeded Bootstrap
// ---------------------------------------------------------------------------
function wilsonCI95(k, n) {
  if (n <= 0) return [0, 0];
  const z = 1.959963984540054;
  const z2 = z * z;
  const p = k / n;
  const denom = 1 + z2 / n;
  const center = (p + z2 / (2 * n)) / denom;
  const half = (z * Math.sqrt((p * (1 - p) + z2 / (4 * n)) / n)) / denom;
  return [round4(Math.max(0, center - half)), round4(Math.min(1, center + half))];
}

const LOG_FACT_CACHE = [0];
function logFact(n) {
  while (LOG_FACT_CACHE.length <= n) {
    const k = LOG_FACT_CACHE.length;
    LOG_FACT_CACHE.push(LOG_FACT_CACHE[k - 1] + Math.log(k));
  }
  return LOG_FACT_CACHE[n];
}

function mcnemarExactTwoSided(aSolved, bSolved) {
  assert(aSolved.length === bSolved.length, 'McNemar arrays must match length');
  let b = 0; // A solved, B failed
  let c = 0; // A failed, B solved
  let bothSolved = 0;
  let bothFailed = 0;
  for (let i = 0; i < aSolved.length; ++i) {
    if (aSolved[i] && !bSolved[i]) b += 1;
    else if (!aSolved[i] && bSolved[i]) c += 1;
    else if (aSolved[i] && bSolved[i]) bothSolved += 1;
    else bothFailed += 1;
  }
  const m = b + c;
  let pValue = 1.0;
  if (m > 0) {
    const k = Math.min(b, c);
    const logHalfM = -m * Math.LN2;
    let tail = 0;
    for (let i = 0; i <= k; ++i) {
      const logPmf = logFact(m) - logFact(i) - logFact(m - i) + logHalfM;
      tail += Math.exp(logPmf);
    }
    pValue = Math.min(1.0, 2 * tail);
  }
  const n = aSolved.length;
  const rateA = n > 0 ? (bothSolved + b) / n : 0;
  const rateB = n > 0 ? (bothSolved + c) / n : 0;
  return {
    n,
    arm_a_solved: bothSolved + b,
    arm_b_solved: bothSolved + c,
    rate_diff: round4(rateA - rateB),
    both_solved: bothSolved,
    both_failed: bothFailed,
    b_only_arm_a: b,
    c_only_arm_b: c,
    discordant_total: m,
    exact_two_sided_p: Number(pValue.toPrecision(6)),
    significant_p05: pValue < 0.05,
  };
}

function createMulberry32(seed) {
  let a = seed >>> 0;
  return function nextFloat() {
    a = (a + 0x6d2b79f5) >>> 0;
    let t = Math.imul(a ^ (a >>> 15), 1 | a);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

/**
 * Deterministic seeded cluster bootstrap 95% CI over cluster keys (e.g. `family_id` on Split B).
 * Resamples G clusters with replacement for `resamples` iterations (default 10,000).
 */
function clusteredBootstrapDiffCI95(
  recordsA,
  recordsB,
  deadlineMs,
  { clusterByFamily = true, resamples = BOOTSTRAP_RESAMPLES, seed = BOOTSTRAP_SEED } = {}
) {
  assert(recordsA.length === recordsB.length, 'bootstrap arrays must match length');
  const n = recordsA.length;
  if (n === 0) return null;

  const solvedA = recordsA.map((r) => Boolean(r.verified_raw && r.total_wall_ms <= deadlineMs));
  const solvedB = recordsB.map((r) => Boolean(r.verified_raw && r.total_wall_ms <= deadlineMs));

  const clusterMap = new Map();
  for (let i = 0; i < n; ++i) {
    const key =
      clusterByFamily && recordsA[i].family_id
        ? recordsA[i].family_id
        : recordsA[i].task_id;
    if (!clusterMap.has(key)) clusterMap.set(key, []);
    clusterMap.get(key).push(i);
  }
  const clusterKeys = [...clusterMap.keys()].sort();
  const clusters = clusterKeys.map((k) => {
    const idxs = clusterMap.get(k);
    let sumA = 0;
    let sumB = 0;
    for (const i of idxs) {
      if (solvedA[i]) sumA += 1;
      if (solvedB[i]) sumB += 1;
    }
    return { size: idxs.length, sumA, sumB };
  });

  const G = clusters.length;
  const totalA = solvedA.filter(Boolean).length;
  const totalB = solvedB.filter(Boolean).length;
  const pointDiff = (totalA - totalB) / n;

  const rand = createMulberry32(seed);
  const diffs = new Float64Array(resamples);
  let countLeZero = 0;
  let countGeZero = 0;

  for (let r = 0; r < resamples; ++r) {
    let sA = 0;
    let sB = 0;
    let cnt = 0;
    for (let g = 0; g < G; ++g) {
      const c = clusters[Math.floor(rand() * G)];
      sA += c.sumA;
      sB += c.sumB;
      cnt += c.size;
    }
    const d = (sA - sB) / Math.max(1, cnt);
    diffs[r] = d;
    if (d <= 0) countLeZero += 1;
    if (d >= 0) countGeZero += 1;
  }

  diffs.sort();
  const loIdx = Math.floor(0.025 * resamples);
  const hiIdx = Math.min(resamples - 1, Math.floor(0.975 * resamples));
  const ciLo = diffs[loIdx];
  const ciHi = diffs[hiIdx];
  const bootP = Math.min(1.0, (2 * Math.min(countLeZero, countGeZero)) / resamples);

  return {
    n_tasks: n,
    n_clusters: G,
    clustered_by: clusterByFamily ? 'family_id' : 'task_id',
    resamples,
    seed,
    rate_a: round4(totalA / n),
    rate_b: round4(totalB / n),
    point_diff: round4(pointDiff),
    ci_95: [round4(ciLo), round4(ciHi)],
    excludes_zero: ciLo > 0 || ciHi < 0,
    boot_two_sided_p: round4(bootP),
  };
}

function median(arr) {
  if (arr.length === 0) return null;
  const s = [...arr].sort((a, b) => a - b);
  const mid = Math.floor(s.length / 2);
  return s.length % 2 === 1 ? s[mid] : (s[mid - 1] + s[mid]) / 2;
}

function mean(arr) {
  if (arr.length === 0) return null;
  return arr.reduce((a, b) => a + b, 0) / arr.length;
}

function summarizeArmSlice(records, budgetMs) {
  const n = records.length;
  const solvedAt = (D) => records.filter((r) => r.verified_raw && r.total_wall_ms <= D);

  const s2 = solvedAt(2_000);
  const s30 = solvedAt(30_000);
  const s120 = solvedAt(120_000);
  const sPrimary = solvedAt(budgetMs);

  const k = sPrimary.length;
  const par2Penalty = 2 * budgetMs;
  const par2Total = mean(
    records.map((r) => (r.verified_raw && r.total_wall_ms <= budgetMs ? r.total_wall_ms : par2Penalty))
  );

  const errorCounts = {};
  for (const r of records) {
    const ec = r.verification?.error_class || 'UNKNOWN';
    errorCounts[ec] = (errorCounts[ec] || 0) + 1;
  }

  const metricMean = (field) =>
    round2(mean(sPrimary.map((r) => r.code_metrics?.[field]).filter((v) => v != null)));

  const out = {
    tasks_total: n,
    primary_budget_ms: budgetMs,
    verified_solved: k,
    verified_solve_rate: round4(k / Math.max(1, n)),
    verified_solve_pct: round2((k * 100) / Math.max(1, n)),
    wilson_95_ci: wilsonCI95(k, n),
    anytime_coverage: {
      at_2s: {
        solved: s2.length,
        rate: round4(s2.length / Math.max(1, n)),
        pct: round2((s2.length * 100) / Math.max(1, n)),
        wilson_95_ci: wilsonCI95(s2.length, n),
      },
      at_30s: {
        solved: s30.length,
        rate: round4(s30.length / Math.max(1, n)),
        pct: round2((s30.length * 100) / Math.max(1, n)),
        wilson_95_ci: wilsonCI95(s30.length, n),
      },
      at_120s: {
        solved: s120.length,
        rate: round4(s120.length / Math.max(1, n)),
        pct: round2((s120.length * 100) / Math.max(1, n)),
        wilson_95_ci: wilsonCI95(s120.length, n),
      },
    },
    compiled_ok_count: records.filter((r) => r.verification?.compiled_ok).length,
    alive2_sound_count: records.filter((r) => r.verification?.alive2_sound).length,
    native_12_of_12_count: records.filter((r) => r.verification?.native_12_of_12).length,
    error_class_counts: errorCounts,
    cegis_diagnostics: {
      mean_cegis_rounds: round2(mean(records.map((r) => r.cegis_rounds || 0))),
      spurious_candidates_rejected_total: records.reduce(
        (a, r) => a + (r.spurious_candidates_rejected || 0),
        0
      ),
      cegis_rescued_count: records.filter((r) => r.cegis_rescued).length,
      ...(records.some((r) => r.repaired_from_compile_err !== undefined)
        ? {
            repaired_from_compile_err_count: records.filter((r) => r.repaired_from_compile_err)
              .length,
            repaired_from_alive2_cex_count: records.filter((r) => r.repaired_from_alive2_cex)
              .length,
            repaired_from_native_fail_count: records.filter((r) => r.repaired_from_native_fail)
              .length,
          }
        : {}),
    },
    timing_ms: {
      infer_median_all: round2(median(records.map((r) => r.infer_ms || 0))),
      infer_mean_all: round2(mean(records.map((r) => r.infer_ms || 0))),
      search_median_solved: round2(median(sPrimary.map((r) => r.search_ms || 0))),
      verify_median_solved: round2(median(sPrimary.map((r) => r.verify_ms || 0))),
      total_wall_median_solved: round2(median(sPrimary.map((r) => r.total_wall_ms || 0))),
      total_wall_mean_solved: round2(mean(sPrimary.map((r) => r.total_wall_ms || 0))),
      par2_total_wall_ms: round2(par2Total),
    },
    code_quality_means_solved: {
      noble_ssa_op_count: metricMean('noble_ssa_op_count'),
      llvm_o3_ir_inst_count: metricMean('llvm_o3_ir_inst_count'),
      x86_inst_count: metricMean('x86_inst_count'),
      llvm_mca_uops: metricMean('llvm_mca_uops'),
      llvm_mca_cycles: metricMean('llvm_mca_cycles'),
      llvm_mca_rthroughput: metricMean('llvm_mca_rthroughput'),
    },
  };

  const nodesSolved = sPrimary.filter((r) => r.nodes_popped != null).map((r) => r.nodes_popped);
  if (nodesSolved.length > 0) {
    out.search_work = {
      median_nodes_popped_solved: round2(median(nodesSolved)),
      mean_nodes_popped_solved: round2(mean(nodesSolved)),
    };
  }
  return out;
}

// ---------------------------------------------------------------------------
// Superoptimization Pairwise Win-Rate Computation
// ---------------------------------------------------------------------------
const SUPEROPT_METRICS = [
  'noble_ssa_op_count',
  'llvm_o3_ir_inst_count',
  'x86_inst_count',
  'llvm_mca_uops',
  'llvm_mca_cycles',
  'llvm_mca_rthroughput',
];

function computeSuperoptComparison(armRecs, baselineById, budgetMs) {
  const jointPairs = [];
  for (const r of armRecs) {
    if (!(r.verified_raw && r.total_wall_ms <= budgetMs) || !r.code_metrics) continue;
    const base = baselineById.get(r.task_id);
    if (!base) continue;
    jointPairs.push({ task_id: r.task_id, arm: r.code_metrics, base });
  }

  const metricsSummary = {};
  const EPS = 1e-9;
  for (const m of SUPEROPT_METRICS) {
    let wins = 0;
    let ties = 0;
    let losses = 0;
    const armVals = [];
    const baseVals = [];
    const pctReductions = [];
    const winTaskIds = [];

    for (const pair of jointPairs) {
      const av = pair.arm[m];
      const bv = pair.base[m];
      if (av == null || bv == null) continue;
      armVals.push(av);
      baseVals.push(bv);
      if (bv > 0) pctReductions.push(((bv - av) / bv) * 100);
      if (av < bv - EPS) {
        wins += 1;
        winTaskIds.push(pair.task_id);
      } else if (av > bv + EPS) {
        losses += 1;
      } else {
        ties += 1;
      }
    }
    const validN = wins + ties + losses;
    metricsSummary[m] = {
      valid_joint_n: validN,
      strict_wins: wins,
      ties,
      strict_losses: losses,
      strict_win_rate: validN > 0 ? round4(wins / validN) : null,
      strict_win_pct: validN > 0 ? round2((wins * 100) / validN) : null,
      mean_arm: round2(mean(armVals)),
      mean_baseline: round2(mean(baseVals)),
      median_arm: round2(median(armVals)),
      median_baseline: round2(median(baseVals)),
      mean_pct_reduction: round2(mean(pctReductions)),
      sample_win_tasks: winTaskIds.slice(0, 12),
    };
  }

  return {
    jointly_solved_count: jointPairs.length,
    metrics: metricsSummary,
  };
}

// ---------------------------------------------------------------------------
// Pre-Registered Decision Rules (Kill / Pass / Superoptimizer-Pivot Verdicts)
// ---------------------------------------------------------------------------
function evaluateDecisionRules({
  armsMap,
  mcnemarCombined,
  mcnemarSplitB,
  bootstrapSplitB,
  superoptVsArm4,
  superoptVsRef,
  budgetMs,
}) {
  const has = (name) => Boolean(armsMap[name]);
  const solveRate = (recs) =>
    recs.filter((r) => r.verified_raw && r.total_wall_ms <= budgetMs).length /
    Math.max(1, recs.length);

  const verdicts = {
    primary_endpoint_ms: budgetMs,
    h1_buy_weights_vs_buy_code: 'NOT_RUN',
    h2_neural_prior_vs_lexical_control: 'NOT_RUN',
    h3_diagnostic_ceiling_oracle: 'NOT_RUN',
    h4_superoptimizer_pivot: 'NOT_RUN',
    overall_decision: 'PARTIAL_ARMS_RUN',
    summary_lines: [],
  };

  // H1: arm3b vs arm4 (Buy Weights vs Buy Code)
  if (has('arm3b_frontier_weights_cegis') && has('arm4_frontier_codegen_cegis')) {
    const r3b = solveRate(armsMap.arm3b_frontier_weights_cegis);
    const r4 = solveRate(armsMap.arm4_frontier_codegen_cegis);
    const mc = mcnemarCombined.arm4_vs_arm3b;
    const diff = r3b - r4; // positive favors Buy Weights
    if (diff > 0 && mc?.significant_p05) {
      verdicts.h1_buy_weights_vs_buy_code = 'PASS_BUY_WEIGHTS_DOMINATES';
    } else if (diff < 0 && (mc?.significant_p05 || r4 - r3b >= 0.05)) {
      verdicts.h1_buy_weights_vs_buy_code = 'KILL_BUY_WEIGHTS_COVERAGE_BUY_CODE_WINS';
    } else {
      verdicts.h1_buy_weights_vs_buy_code = 'PARITY_OR_INCONCLUSIVE';
    }
    verdicts.summary_lines.push(
      `H1 (Buy Weights vs Buy Code @ ${budgetMs}ms): arm3b=${round2(r3b * 100)}% vs arm4=${round2(r4 * 100)}% (delta=${round2(diff * 100)}pp, McNemar p=${mc?.exact_two_sided_p}) => ${verdicts.h1_buy_weights_vs_buy_code}`
    );
  }

  // H2: arm3b vs armK (Neural prior vs zero-LLM lexical control, especially on Split B paraphrased!)
  if (has('arm3b_frontier_weights_cegis') && has('armK_keyword_cegis')) {
    const mcAll = mcnemarCombined.arm3b_vs_armK;
    const mcB = mcnemarSplitB?.arm3b_vs_armK || null;
    const bootB = bootstrapSplitB?.arm3b_vs_armK || null;
    const r3bAll = solveRate(armsMap.arm3b_frontier_weights_cegis);
    const rKAll = solveRate(armsMap.armK_keyword_cegis);
    const beatsOnB =
      bootB && bootB.point_diff > 0 && (bootB.excludes_zero || mcB?.significant_p05);
    const beatsOnAll = r3bAll > rKAll && mcAll?.significant_p05;
    if (beatsOnB || beatsOnAll) {
      verdicts.h2_neural_prior_vs_lexical_control = 'PASS_NEURAL_PRIOR_BEATS_LEXICAL';
    } else if (r3bAll <= rKAll) {
      verdicts.h2_neural_prior_vs_lexical_control = 'KILL_LEXICAL_MATCHES_OR_BEATS_NEURAL_PRIOR';
    } else {
      verdicts.h2_neural_prior_vs_lexical_control = 'WEAK_OR_INSIGNIFICANT_GAIN_OVER_LEXICAL';
    }
    verdicts.summary_lines.push(
      `H2 (Neural Prior vs Lexical Control): combined arm3b=${round2(r3bAll * 100)}% vs armK=${round2(rKAll * 100)}% (McNemar p=${mcAll?.exact_two_sided_p})` +
        (bootB
          ? `, Split-B clustered diff=${round2(bootB.point_diff * 100)}pp 95% CI=[${round2(bootB.ci_95[0] * 100)}pp, ${round2(bootB.ci_95[1] * 100)}pp]`
          : '') +
        ` => ${verdicts.h2_neural_prior_vs_lexical_control}`
    );
  }

  // H3: Diagnostic Ceiling (armO vs arm3b & arm4)
  if (has('armO_oracle_cegis')) {
    const rO = solveRate(armsMap.armO_oracle_cegis);
    const r3b = has('arm3b_frontier_weights_cegis')
      ? solveRate(armsMap.arm3b_frontier_weights_cegis)
      : null;
    const r4 = has('arm4_frontier_codegen_cegis')
      ? solveRate(armsMap.arm4_frontier_codegen_cegis)
      : null;
    if (r4 !== null && rO < r4 - 0.05) {
      verdicts.h3_diagnostic_ceiling_oracle = 'SEARCH_ENGINE_CEILING_BELOW_CODEGEN';
    } else if (r3b !== null && rO - r3b >= 0.1) {
      verdicts.h3_diagnostic_ceiling_oracle = 'PRIOR_QUALITY_BOTTLENECK_HEADROOM_EXISTS';
    } else {
      verdicts.h3_diagnostic_ceiling_oracle = 'PRIOR_NEAR_ORACLE_CEILING';
    }
    verdicts.summary_lines.push(
      `H3 (Oracle Ceiling): armO=${round2(rO * 100)}%` +
        (r3b !== null ? `, arm3b=${round2(r3b * 100)}%` : '') +
        (r4 !== null ? `, arm4=${round2(r4 * 100)}%` : '') +
        ` => ${verdicts.h3_diagnostic_ceiling_oracle}`
    );
  }

  // H4: Superoptimizer Pivot check
  const enumSuperoptArms = [
    'arm3b_frontier_weights_cegis',
    'armO_oracle_cegis',
    'armK_keyword_cegis',
    'arm1_unguided_cegis',
  ].filter((a) => has(a));

  let bestWinX86VsArm4 = 0;
  let bestWinRtpVsArm4 = 0;
  let bestWinSsaVsArm4 = 0;
  let bestWinX86VsRef = 0;
  for (const a of enumSuperoptArms) {
    const vs4 = superoptVsArm4[a];
    if (vs4 && vs4.jointly_solved_count > 0) {
      bestWinX86VsArm4 = Math.max(
        bestWinX86VsArm4,
        vs4.metrics.x86_inst_count.strict_win_rate || 0
      );
      bestWinRtpVsArm4 = Math.max(
        bestWinRtpVsArm4,
        vs4.metrics.llvm_mca_rthroughput.strict_win_rate || 0
      );
      bestWinSsaVsArm4 = Math.max(
        bestWinSsaVsArm4,
        vs4.metrics.noble_ssa_op_count.strict_win_rate || 0
      );
    }
    const vsR = superoptVsRef[a];
    if (vsR && vsR.jointly_solved_count > 0) {
      bestWinX86VsRef = Math.max(
        bestWinX86VsRef,
        vsR.metrics.x86_inst_count.strict_win_rate || 0
      );
    }
  }

  const hasSuperoptSignal =
    bestWinX86VsArm4 >= 0.1 || bestWinRtpVsArm4 >= 0.1 || bestWinSsaVsArm4 >= 0.15;
  if (has('arm4_frontier_codegen_cegis') && enumSuperoptArms.length > 0) {
    verdicts.h4_superoptimizer_pivot = hasSuperoptSignal
      ? 'SUPEROPTIMIZER_VALUE_CONFIRMED'
      : 'NO_SUPEROPTIMIZER_ADVANTAGE';
    verdicts.summary_lines.push(
      `H4 (Superoptimization vs Arm 4): best strict win rates on jointly solved tasks: x86_inst=${round2(bestWinX86VsArm4 * 100)}%, llvm_mca_rthroughput=${round2(bestWinRtpVsArm4 * 100)}%, ssa_ops=${round2(bestWinSsaVsArm4 * 100)}% (vs ref x86_inst=${round2(bestWinX86VsRef * 100)}%) => ${verdicts.h4_superoptimizer_pivot}`
    );
  }

  // Overall Pre-Registered Decision
  if (
    has('arm3b_frontier_weights_cegis') &&
    has('arm4_frontier_codegen_cegis') &&
    has('armK_keyword_cegis')
  ) {
    if (
      verdicts.h1_buy_weights_vs_buy_code === 'PASS_BUY_WEIGHTS_DOMINATES' &&
      verdicts.h2_neural_prior_vs_lexical_control === 'PASS_NEURAL_PRIOR_BEATS_LEXICAL'
    ) {
      verdicts.overall_decision = 'PASS_BUY_WEIGHTS';
    } else if (
      verdicts.h1_buy_weights_vs_buy_code === 'KILL_BUY_WEIGHTS_COVERAGE_BUY_CODE_WINS' &&
      verdicts.h4_superoptimizer_pivot === 'SUPEROPTIMIZER_VALUE_CONFIRMED'
    ) {
      verdicts.overall_decision = 'SUPEROPTIMIZER_PIVOT';
    } else if (
      verdicts.h1_buy_weights_vs_buy_code === 'KILL_BUY_WEIGHTS_COVERAGE_BUY_CODE_WINS'
    ) {
      verdicts.overall_decision = 'KILL_BUY_WEIGHTS_USE_CODEGEN_CEGIS';
    } else if (verdicts.h4_superoptimizer_pivot === 'SUPEROPTIMIZER_VALUE_CONFIRMED') {
      verdicts.overall_decision = 'HYBRID_CODEGEN_PLUS_SUPEROPT';
    } else {
      verdicts.overall_decision = 'INCONCLUSIVE_MIXED_SIGNAL';
    }
  }

  return verdicts;
}

// ---------------------------------------------------------------------------
// Checkpointing Helpers
// ---------------------------------------------------------------------------
function tryLoadCheckpoint(checkpointDir, armName, expectedMeta) {
  if (!checkpointDir) return null;
  const ckPath = path.join(checkpointDir, `${armName}.json`);
  if (!fs.existsSync(ckPath)) return null;
  try {
    const data = JSON.parse(fs.readFileSync(ckPath, 'utf8'));
    if (
      data.schema === 'noble-hw44-arm-checkpoint/v1' &&
      data.arm_name === armName &&
      data.split === expectedMeta.split &&
      data.budget_ms === expectedMeta.budget_ms &&
      data.task_ids_sha256 === expectedMeta.task_ids_sha256 &&
      Array.isArray(data.records) &&
      data.records.length === expectedMeta.task_count
    ) {
      return data.records;
    }
  } catch {
    // ignore corrupt checkpoint and re-run
  }
  return null;
}

function saveCheckpoint(checkpointDir, armName, meta, records) {
  if (!checkpointDir) return;
  fs.mkdirSync(checkpointDir, { recursive: true });
  const ckPath = path.join(checkpointDir, `${armName}.json`);
  const tmpPath = `${ckPath}.tmp.${process.pid}`;
  const payload = {
    schema: 'noble-hw44-arm-checkpoint/v1',
    saved_at_utc: new Date().toISOString(),
    arm_name: armName,
    split: meta.split,
    budget_ms: meta.budget_ms,
    task_ids_sha256: meta.task_ids_sha256,
    task_count: records.length,
    records,
  };
  fs.writeFileSync(tmpPath, `${JSON.stringify(payload, null, 2)}\n`);
  fs.renameSync(tmpPath, ckPath);
}

// ---------------------------------------------------------------------------
// Provenance Collection
// ---------------------------------------------------------------------------
function collectProvenance(loaded, opts) {
  const lowerDigest = sha256File(LOWER_BIN);
  const gitRev = versionLine('git', ['-C', WORKSPACE, 'rev-parse', 'HEAD']);
  return {
    recorded_at_utc: new Date().toISOString(),
    git_commit: gitRev,
    preregistered_plan: {
      path: loaded.planMeta.path,
      present: loaded.planMeta.present,
      sha256: loaded.planMeta.sha256,
      bytes: loaded.planMeta.bytes,
    },
    corpora: {
      split_a_frozen: loaded.frozenMeta,
      split_b_heldout: loaded.heldoutMeta,
    },
    run_config: {
      split: opts.split,
      arms: opts.arms,
      budget_ms: opts.budgetMs,
      anytime_deadlines_ms: ANYTIME_DEADLINES_MS,
      search_max_nodes: SEARCH_MAX_NODES,
      search_max_heap: SEARCH_MAX_HEAP,
      search_max_depth: SEARCH_MAX_DEPTH,
      cegis_max_rounds_enum: CEGIS_MAX_ROUNDS_ENUM,
      cegis_max_rounds_codegen: CEGIS_MAX_ROUNDS_CODEGEN,
      search_concurrency: opts.searchConcurrency,
      omp_concurrency: opts.ompConcurrency,
      quick_smoke: opts.quickSmoke,
      frontier_model: FRONTIER_MODEL,
      mca_mcpu: MCPU,
      bootstrap_resamples: BOOTSTRAP_RESAMPLES,
      bootstrap_seed: BOOTSTRAP_SEED,
    },
    host: {
      cpu: os.cpus()[0]?.model || 'unknown',
      cpus: os.cpus().length,
      arch: `${os.platform()}-${os.arch()}`,
      hostname: os.hostname(),
    },
    tools: {
      noble_gpu_lower: { path: LOWER_BIN, ...lowerDigest },
      llvm_opt: versionLine(`${LLVM21_BIN}/opt`, ['--version']),
      llvm_llc: versionLine(`${LLVM21_BIN}/llc`, ['--version']),
      llvm_mca: versionLine(LLVM_MCA_BIN, ['--version']),
      clang: versionLine(CLANG_BIN, ['--version']),
      alive_tv: `${path.basename(path.dirname(path.dirname(ALIVE2_BIN)))} (${versionLine(ALIVE2_BIN, ['--version'])})`,
      omp: versionLine('omp', ['--version']),
    },
  };
}

// ---------------------------------------------------------------------------
// Arm Execution Drivers
// ---------------------------------------------------------------------------
async function executeArm(armName, tasks, refCache, verifyDir, opts) {
  const t0 = performance.now();
  const shortLabel = ARM_SHORT_LABEL[armName];
  let done = 0;
  const total = tasks.length;
  const logEvery = total >= 40 ? 25 : Math.max(1, total);

  const reportProgress = () => {
    done += 1;
    if (done % logEvery === 0 || done === total) {
      console.log(
        `    [${shortLabel}] ${done}/${total} tasks (${((performance.now() - t0) / 1000).toFixed(1)}s)`
      );
    }
  };

  if (armName === 'arm1_unguided_cegis') {
    return mapPool(tasks, opts.searchConcurrency, async (task) => {
      const rec = await runEnumerativeCegisTask({
        task,
        refEntry: refCache.get(task.id),
        verifyDir,
        armShort: 'a1',
        mode: 'unguided',
        prior: null,
        inferMs: 0,
        budgetMs: opts.budgetMs,
      });
      reportProgress();
      return rec;
    });
  }

  if (armName === 'armK_keyword_cegis') {
    return mapPool(tasks, opts.searchConcurrency, async (task) => {
      const kp = extractKeywordPrior(task.spec_text, task.params);
      const rec = await runEnumerativeCegisTask({
        task,
        refEntry: refCache.get(task.id),
        verifyDir,
        armShort: 'aK',
        mode: 'prior_guided',
        prior: kp.prior,
        inferMs: kp.infer_ms,
        budgetMs: opts.budgetMs,
      });
      reportProgress();
      return rec;
    });
  }

  if (armName === 'armO_oracle_cegis') {
    return mapPool(tasks, opts.searchConcurrency, async (task) => {
      const op = extractOraclePrior(task);
      const rec = await runEnumerativeCegisTask({
        task,
        refEntry: refCache.get(task.id),
        verifyDir,
        armShort: 'aO',
        mode: 'prior_guided',
        prior: op.prior,
        inferMs: op.infer_ms,
        budgetMs: opts.budgetMs,
      });
      reportProgress();
      return rec;
    });
  }

  if (armName === 'arm3b_frontier_weights_cegis') {
    const ompSem = new Semaphore(opts.ompConcurrency);
    const searchSem = new Semaphore(opts.searchConcurrency);
    const maxWorkers = Math.max(opts.ompConcurrency, opts.searchConcurrency);
    return mapPool(tasks, maxWorkers, async (task) => {
      const pInfo = await ompSem.withPermit(() =>
        fetchFrontierPriorWithinBudget(task, opts.budgetMs)
      );
      const rec = await searchSem.withPermit(() =>
        runEnumerativeCegisTask({
          task,
          refEntry: refCache.get(task.id),
          verifyDir,
          armShort: 'a3b',
          mode: 'prior_guided',
          prior: pInfo.prior,
          inferMs: pInfo.infer_ms,
          budgetMs: opts.budgetMs,
          extraMeta: {
            prior_fetch_ok: pInfo.ok,
            prior_fetch_attempts: pInfo.attempts,
            prior_fetch_error: pInfo.error,
          },
        })
      );
      reportProgress();
      return rec;
    });
  }

  if (armName === 'arm4_frontier_codegen_cegis') {
    return mapPool(tasks, opts.ompConcurrency, async (task) => {
      const rec = await runArm4CodegenCegisTask(
        task,
        refCache.get(task.id),
        verifyDir,
        opts.budgetMs
      );
      reportProgress();
      return rec;
    });
  }

  throw new Error(`Unhandled arm: ${armName}`);
}

// ---------------------------------------------------------------------------
// Pairwise Stats Builder
// ---------------------------------------------------------------------------
function buildPairwiseStats(armsMap, sliceFilterFn, { budgetMs, clusterByFamily = false } = {}) {
  const mcnemarByDeadline = {};
  const deadlines = [
    ['at_2s', 2_000],
    ['at_30s', 30_000],
    ['at_120s', 120_000],
  ];
  if (![2_000, 30_000, 120_000].includes(budgetMs)) {
    deadlines.push([`at_${budgetMs}ms`, budgetMs]);
  }

  for (const [dKey, dMs] of deadlines) {
    mcnemarByDeadline[dKey] = {};
    for (const [pairKey, armA, armB] of KEY_PAIRWISE_COMPARISONS) {
      if (!armsMap[armA] || !armsMap[armB]) continue;
      const rA = armsMap[armA].filter(sliceFilterFn);
      const rB = armsMap[armB].filter(sliceFilterFn);
      if (rA.length === 0) continue;
      mcnemarByDeadline[dKey][pairKey] = mcnemarExactTwoSided(
        rA.map((r) => Boolean(r.verified_raw && r.total_wall_ms <= dMs)),
        rB.map((r) => Boolean(r.verified_raw && r.total_wall_ms <= dMs))
      );
    }
  }

  const bootstrapPrimary = {};
  for (const [pairKey, armA, armB] of KEY_PAIRWISE_COMPARISONS) {
    if (!armsMap[armA] || !armsMap[armB]) continue;
    const rA = armsMap[armA].filter(sliceFilterFn);
    const rB = armsMap[armB].filter(sliceFilterFn);
    if (rA.length === 0) continue;
    bootstrapPrimary[pairKey] = clusteredBootstrapDiffCI95(rA, rB, budgetMs, {
      clusterByFamily,
      resamples: BOOTSTRAP_RESAMPLES,
      seed: BOOTSTRAP_SEED,
    });
  }

  return { mcnemar: mcnemarByDeadline, bootstrap_95_ci_primary: bootstrapPrimary };
}

function buildPerTierSummary(armsMap, sliceFilterFn, budgetMs) {
  const out = {};
  for (const [armName, recs] of Object.entries(armsMap)) {
    const slice = recs.filter(sliceFilterFn);
    if (slice.length === 0) continue;
    out[armName] = {};
    for (let tier = 1; tier <= 5; ++tier) {
      const tRecs = slice.filter((r) => r.tier === tier);
      if (tRecs.length > 0) {
        out[armName][`T${tier}`] = summarizeArmSlice(tRecs, budgetMs);
      }
    }
  }
  return out;
}

// ---------------------------------------------------------------------------
// Quick-Smoke Subset Selection (6 tasks including T3_04 for CEGIS parser check)
// ---------------------------------------------------------------------------
function selectQuickSmokeTasks(allTasks) {
  const picked = [];
  const usedIds = new Set();
  const addById = (id) => {
    const t = allTasks.find((x) => x.id === id);
    if (t && !usedIds.has(t.id)) {
      picked.push(t);
      usedIds.add(t.id);
    }
  };
  // Always include T3_04 (known Alive2 CEGIS rescue test) + 1 task per tier T1..T5
  addById('T1_01');
  addById('T2_04');
  addById('T3_04');
  addById('T3_01');
  addById('T4_01');
  addById('T5_01');
  for (const t of allTasks) {
    if (picked.length >= 6) break;
    if (!usedIds.has(t.id)) {
      picked.push(t);
      usedIds.add(t.id);
    }
  }
  return picked.slice(0, 6);
}

// ---------------------------------------------------------------------------
// Pretty Summary Printing
// ---------------------------------------------------------------------------
function printSummaryTables(receipt) {
  const arms = Object.keys(receipt.summaries.combined);
  const budgetMs = receipt.provenance.run_config.budget_ms;
  console.log(`\n=== GPU-HW-44 SUMMARY (Primary Budget = ${budgetMs}ms, Alive2 SOUND + 12/12 Native) ===`);
  console.log(
    `${'Arm'.padEnd(30)} | ${'2s'.padStart(9)} | ${'30s'.padStart(9)} | ${'120s/Prim'.padStart(11)} | ${'CEGIS Resc'.padStart(10)} | ${'Spur Rej'.padStart(8)} | ${'Med Wall'.padStart(9)}`
  );
  console.log('-'.repeat(102));
  for (const armName of arms) {
    const s = receipt.summaries.combined[armName];
    const n = s.tasks_total;
    const c2 = `${s.anytime_coverage.at_2s.solved}/${n}`;
    const c30 = `${s.anytime_coverage.at_30s.solved}/${n}`;
    const cP = `${s.verified_solved}/${n} (${s.verified_solve_pct}%)`;
    const resc = String(s.cegis_diagnostics.cegis_rescued_count);
    const spur = String(s.cegis_diagnostics.spurious_candidates_rejected_total);
    const med =
      s.timing_ms.total_wall_median_solved != null
        ? `${s.timing_ms.total_wall_median_solved}ms`
        : 'n/a';
    console.log(
      `${armName.padEnd(30)} | ${c2.padStart(9)} | ${c30.padStart(9)} | ${cP.padStart(11)} | ${resc.padStart(10)} | ${spur.padStart(8)} | ${med.padStart(9)}`
    );
  }

  for (const [label, splitSummary] of [
    ['Split A (Frozen 100)', receipt.summaries.split_a_frozen],
    ['Split B (Held-Out Paraphrased 50)', receipt.summaries.split_b_heldout],
  ]) {
    if (!splitSummary || Object.keys(splitSummary).length === 0) continue;
    console.log(`\n--- ${label} ---`);
    for (const armName of Object.keys(splitSummary)) {
      const s = splitSummary[armName];
      console.log(
        `  ${armName.padEnd(30)}: ${s.verified_solved}/${s.tasks_total} (${s.verified_solve_pct}%, 95% Wilson=[${round2(s.wilson_95_ci[0] * 100)}%, ${round2(s.wilson_95_ci[1] * 100)}%]) | 2s=${s.anytime_coverage.at_2s.solved} | 30s=${s.anytime_coverage.at_30s.solved} | 120s=${s.anytime_coverage.at_120s.solved}`
      );
    }
  }

  if (Object.keys(receipt.superoptimization.vs_arm4).length > 0) {
    console.log('\n--- Superoptimization Strict Win Rates vs Arm 4 (Jointly Solved) ---');
    for (const [armName, cmp] of Object.entries(receipt.superoptimization.vs_arm4)) {
      const m = cmp.metrics;
      console.log(
        `  ${armName.padEnd(30)} (n=${cmp.jointly_solved_count}): ssa_ops=${m.noble_ssa_op_count.strict_wins} (${m.noble_ssa_op_count.strict_win_pct}%) | x86_inst=${m.x86_inst_count.strict_wins} (${m.x86_inst_count.strict_win_pct}%) | rtp=${m.llvm_mca_rthroughput.strict_wins} (${m.llvm_mca_rthroughput.strict_win_pct}%)`
      );
    }
  }

  if (Object.keys(receipt.superoptimization.vs_reference).length > 0) {
    console.log('\n--- Superoptimization Strict Win Rates vs Reference SSA ---');
    for (const [armName, cmp] of Object.entries(receipt.superoptimization.vs_reference)) {
      const m = cmp.metrics;
      console.log(
        `  ${armName.padEnd(30)} (n=${cmp.jointly_solved_count}): ssa_ops=${m.noble_ssa_op_count.strict_wins} (${m.noble_ssa_op_count.strict_win_pct}%) | x86_inst=${m.x86_inst_count.strict_wins} (${m.x86_inst_count.strict_win_pct}%) | rtp=${m.llvm_mca_rthroughput.strict_wins} (${m.llvm_mca_rthroughput.strict_win_pct}%)`
      );
    }
  }

  console.log('\n=== PRE-REGISTERED DECISION VERDICTS ===');
  console.log(`  Overall Decision: ${receipt.decision_verdicts.overall_decision}`);
  for (const line of receipt.decision_verdicts.summary_lines) {
    console.log(`  - ${line}`);
  }
}

// ---------------------------------------------------------------------------
// Main
// ---------------------------------------------------------------------------
async function main() {
  const tGlobalStart = performance.now();
  const opts = parseCliArgs(process.argv.slice(2));

  assert(fs.existsSync(LOWER_BIN), `noble-gpu-lower not found: ${LOWER_BIN}`);
  assert(fs.existsSync(`${LLVM21_BIN}/opt`), `opt not found in ${LLVM21_BIN}`);
  assert(fs.existsSync(`${LLVM21_BIN}/llc`), `llc not found in ${LLVM21_BIN}`);
  assert(fs.existsSync(LLVM_MCA_BIN), `llvm-mca not found: ${LLVM_MCA_BIN}`);
  assert(fs.existsSync(CLANG_BIN), `clang not found: ${CLANG_BIN}`);
  assert(fs.existsSync(ALIVE2_BIN), `alive-tv not found: ${ALIVE2_BIN}`);

  const loaded = loadCorporaAndPlan(opts.split);
  const tasks = opts.quickSmoke ? selectQuickSmokeTasks(loaded.tasks) : loaded.tasks;
  assert(tasks.length > 0, 'No tasks loaded');

  const taskIdsSha256 = sha256Str(tasks.map((t) => `${t.split}:${t.id}`).join(','));
  const ckMeta = {
    split: opts.split,
    budget_ms: opts.budgetMs,
    task_ids_sha256: taskIdsSha256,
    task_count: tasks.length,
  };

  console.log(
    `=== GPU-HW-44: "Buy Weights or Buy Code?" (${opts.quickSmoke ? 'QUICK-SMOKE' : 'LIVE'}, split=${opts.split}, tasks=${tasks.length}, budget=${opts.budgetMs}ms) ===`
  );
  console.log(
    `  Plan: ${loaded.planMeta.present ? loaded.planMeta.sha256.slice(0, 16) + '...' : 'not_found (smoke/pre-commit)'}`
  );
  console.log(
    `  Frozen SHA-256:  ${loaded.frozenMeta.sha256 || 'n/a'} | Heldout SHA-256: ${loaded.heldoutMeta.sha256 || 'n/a'}`
  );
  console.log(
    `  Arms: ${opts.arms.map((a) => ARM_SHORT_LABEL[a]).join(', ')} | search_conc=${opts.searchConcurrency} | omp_conc=${opts.ompConcurrency}`
  );

  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble_hw44_'));
  const verifyDir = path.join(tmpDir, 'verify');
  fs.mkdirSync(verifyDir, { recursive: true });

  try {
    // 1. Prepare reference O3 IR, native harnesses, and reference llvm-mca metrics
    const tRef0 = performance.now();
    const refCache = await prepareReferenceCache(tasks, verifyDir, opts.searchConcurrency);
    console.log(
      `  [Ref] Prepared ${tasks.length} ref.o3.ll + native harnesses + znver4 llvm-mca metrics in ${((performance.now() - tRef0) / 1000).toFixed(1)}s`
    );

    const refMetricsById = new Map();
    const refMetricsList = [];
    for (const t of tasks) {
      const rm = refCache.get(t.id).refMetrics;
      refMetricsById.set(t.id, rm);
      refMetricsList.push({
        task_id: t.id,
        split: t.split,
        tier: t.tier,
        family_id: t.family_id,
        ...rm,
      });
    }

    // 2. Execute each requested arm (with checkpoint resume/save)
    const armsMap = {};
    for (const armName of opts.arms) {
      const cached = tryLoadCheckpoint(opts.checkpointDir, armName, ckMeta);
      if (cached) {
        const solved = cached.filter((r) => r.verified).length;
        console.log(
          `  [Checkpoint] Loaded ${armName}: ${solved}/${cached.length} verified (skipped re-run)`
        );
        armsMap[armName] = cached;
        continue;
      }

      const tArm0 = performance.now();
      console.log(`  [Run] Starting ${armName} on ${tasks.length} tasks...`);
      const recs = await executeArm(armName, tasks, refCache, verifyDir, opts);
      armsMap[armName] = recs;
      saveCheckpoint(opts.checkpointDir, armName, ckMeta, recs);
      const solved = recs.filter((r) => r.verified).length;
      const rescued = recs.filter((r) => r.cegis_rescued).length;
      const spurious = recs.reduce((a, r) => a + (r.spurious_candidates_rejected || 0), 0);
      console.log(
        `  [Done] ${armName} in ${((performance.now() - tArm0) / 1000).toFixed(1)}s: ${solved}/${recs.length} verified | cegis_rescued=${rescued} | spurious_rejected=${spurious}`
      );
    }

    // 3. Quick-smoke assertions (verify T3_04 Alive2 CEGIS counterexample parser + llvm-mca metrics!)
    if (opts.quickSmoke) {
      const armORecs = armsMap.armO_oracle_cegis;
      assert(armORecs, 'quick-smoke expects armO_oracle_cegis');
      const t304Task = tasks.find((t) => t.id === 'T3_04');
      if (t304Task) {
        const t304O = armORecs.find((r) => r.task_id === 'T3_04');
        assert(t304O, 'quick-smoke must include T3_04');
        assert(
          t304O.spurious_candidates_rejected >= 1 &&
            t304O.cegis_counterexamples.length >= 1 &&
            t304O.cegis_rounds >= 1,
          `expected Alive2 CEGIS counterexample parsing on T3_04 in armO, got: ${JSON.stringify({
            spurious: t304O.spurious_candidates_rejected,
            cex: t304O.cegis_counterexamples,
            rounds: t304O.cegis_rounds,
            stop: t304O.cegis_stop_reason,
            verified: t304O.verified,
          })}`
        );
        for (const cex of t304O.cegis_counterexamples) {
          const inpBig = cex.inputs.map(toI64);
          assert(
            inpBig.length === t304Task.params.length,
            `T3_04 CEGIS cex arity mismatch: ${inpBig.length}`
          );
          const refOut = evalSsaAst(t304Task._refAst, inpBig);
          assert(
            refOut === toI64(cex.expected),
            `T3_04 CEGIS cex expected mismatch: parsed=${cex.expected}, refEval=${refOut.toString()}`
          );
        }
        console.log(
          `  [Smoke Check] T3_04 Alive2 CEGIS parser PASS: rounds=${t304O.cegis_rounds}, spurious_rejected=${t304O.spurious_candidates_rejected}, cegis_rescued=${t304O.cegis_rescued}, cex_count=${t304O.cegis_counterexamples.length}, first_cex=${JSON.stringify(t304O.cegis_counterexamples[0])}`
        );
      }

      const verifiedO = armORecs.filter((r) => r.verified);
      assert(verifiedO.length >= 2, `expected armO to verify >=2 smoke tasks, got ${verifiedO.length}`);
      for (const vr of verifiedO) {
        assert(
          vr.code_metrics &&
            vr.code_metrics.noble_ssa_op_count > 0 &&
            vr.code_metrics.llvm_o3_ir_inst_count > 0 &&
            vr.code_metrics.x86_inst_count > 0 &&
            vr.code_metrics.llvm_mca_uops > 0 &&
            vr.code_metrics.llvm_mca_cycles > 0 &&
            vr.code_metrics.llvm_mca_rthroughput > 0,
          `expected valid llvm-mca code_metrics on verified ${vr.task_id}, got: ${JSON.stringify(vr.code_metrics)}`
        );
      }

      const arm1Recs = armsMap.arm1_unguided_cegis;
      if (arm1Recs) {
        const s1 = arm1Recs.filter((r) => r.verified).length;
        assert(s1 >= 1, `expected arm1 to verify >=1 smoke task, got ${s1}`);
      }
      const armKRecs = armsMap.armK_keyword_cegis;
      if (armKRecs) {
        const sK = armKRecs.filter((r) => r.verified).length;
        assert(sK >= 2, `expected armK to verify >=2 smoke tasks, got ${sK}`);
      }
    }

    // 4. Aggregate Summaries: Combined, Split A, Split B, Per-Tier
    const combinedSummary = {};
    const splitASummary = {};
    const splitBSummary = {};
    for (const [armName, recs] of Object.entries(armsMap)) {
      combinedSummary[armName] = summarizeArmSlice(recs, opts.budgetMs);
      const recsA = recs.filter((r) => r.split === 'frozen');
      const recsB = recs.filter((r) => r.split === 'heldout');
      if (recsA.length > 0) splitASummary[armName] = summarizeArmSlice(recsA, opts.budgetMs);
      if (recsB.length > 0) splitBSummary[armName] = summarizeArmSlice(recsB, opts.budgetMs);
    }

    const perTierCombined = buildPerTierSummary(armsMap, () => true, opts.budgetMs);
    const perTierSplitA = buildPerTierSummary(armsMap, (r) => r.split === 'frozen', opts.budgetMs);
    const perTierSplitB = buildPerTierSummary(armsMap, (r) => r.split === 'heldout', opts.budgetMs);

    // 5. Pairwise McNemar & Seeded Bootstrap 95% CIs (family-clustered on Split B!)
    const pairwiseCombined = buildPairwiseStats(armsMap, () => true, {
      budgetMs: opts.budgetMs,
      clusterByFamily: true,
    });
    const hasSplitA = tasks.some((t) => t.split === 'frozen');
    const hasSplitB = tasks.some((t) => t.split === 'heldout');
    const pairwiseSplitA = hasSplitA
      ? buildPairwiseStats(armsMap, (r) => r.split === 'frozen', {
          budgetMs: opts.budgetMs,
          clusterByFamily: false,
        })
      : null;
    const pairwiseSplitB = hasSplitB
      ? buildPairwiseStats(armsMap, (r) => r.split === 'heldout', {
          budgetMs: opts.budgetMs,
          clusterByFamily: true,
        })
      : null;

    // 6. Superoptimization Pairwise Win Rates (vs Arm 4 and vs Reference SSA)
    const superoptVsArm4 = {};
    const superoptVsRef = {};
    const arm4MetricsById = new Map();
    if (armsMap.arm4_frontier_codegen_cegis) {
      for (const r of armsMap.arm4_frontier_codegen_cegis) {
        if (r.verified_raw && r.total_wall_ms <= opts.budgetMs && r.code_metrics) {
          arm4MetricsById.set(r.task_id, r.code_metrics);
        }
      }
    }
    for (const [armName, recs] of Object.entries(armsMap)) {
      superoptVsRef[armName] = computeSuperoptComparison(recs, refMetricsById, opts.budgetMs);
      if (armName !== 'arm4_frontier_codegen_cegis' && armsMap.arm4_frontier_codegen_cegis) {
        superoptVsArm4[armName] = computeSuperoptComparison(recs, arm4MetricsById, opts.budgetMs);
      }
    }

    // 7. Pre-Registered Decision Rules
    const primaryMcKey = [2_000, 30_000, 120_000].includes(opts.budgetMs)
      ? `at_${opts.budgetMs / 1000}s`
      : `at_${opts.budgetMs}ms`;
    const decisionVerdicts = evaluateDecisionRules({
      armsMap,
      mcnemarCombined: pairwiseCombined.mcnemar[primaryMcKey] || {},
      mcnemarSplitB: pairwiseSplitB ? pairwiseSplitB.mcnemar[primaryMcKey] || {} : null,
      bootstrapSplitB: pairwiseSplitB ? pairwiseSplitB.bootstrap_95_ci_primary : null,
      superoptVsArm4,
      superoptVsRef,
      budgetMs: opts.budgetMs,
    });

    const provenance = collectProvenance(loaded, opts);

    const receipt = {
      schema: 'noble-hw44-dominance/v1',
      status: opts.quickSmoke ? 'smoke_pass' : 'complete',
      total_experiment_wall_s: round2((performance.now() - tGlobalStart) / 1000),
      provenance,
      decision_verdicts: decisionVerdicts,
      summaries: {
        combined: combinedSummary,
        split_a_frozen: splitASummary,
        split_b_heldout: splitBSummary,
        per_tier_combined: perTierCombined,
        per_tier_split_a: perTierSplitA,
        per_tier_split_b: perTierSplitB,
      },
      pairwise_statistics: {
        combined: pairwiseCombined,
        split_a_frozen: pairwiseSplitA,
        split_b_heldout: pairwiseSplitB,
      },
      superoptimization: {
        mcpu: MCPU,
        vs_arm4: superoptVsArm4,
        vs_reference: superoptVsRef,
        reference_metrics: refMetricsList,
      },
      per_task_results: armsMap,
    };

    printSummaryTables(receipt);

    if (opts.outPath) {
      fs.mkdirSync(path.dirname(opts.outPath), { recursive: true });
      fs.writeFileSync(opts.outPath, `${JSON.stringify(receipt, null, 2)}\n`);
      console.log(`\nReceipt written to: ${opts.outPath}`);
    }
    console.log(
      `\nPASS GPU-HW-44 ${opts.quickSmoke ? '--quick-smoke ' : ''}completed in ${receipt.total_experiment_wall_s}s`
    );
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

await main();
