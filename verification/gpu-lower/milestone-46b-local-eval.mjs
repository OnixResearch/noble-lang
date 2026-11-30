#!/usr/bin/env bun
/**
 * GPU-HW-46B: Unified Local Model Evaluation Harness (Best-of-N + Alive2 CEGIS + llvm-mca).
 *
 * Evaluates ANY local model endpoint or CLI driver (`RWKV7-{1.5B,2.9B,7.2B}`, `Qwen3-8B`,
 * frozen / LoRA SFT / LoRA SFT + CEGIS-EI) under the EXACT same `120 s` equal wall-clock
 * deadline, Alive2 v21.0 formal equivalence verifier, 12/12 native x86_64 bit-exact check,
 * and post-hoc `llvm-mca -mcpu=znver4` superoptimization cost pipeline as GPU-HW-44.
 *
 * Drivers (`--driver=...`):
 *   - `openai-http`  Local OpenAI-compatible HTTP endpoint (vLLM / llama.cpp / sglang / fla)
 *                    via `--endpoint=http://127.0.0.1:8000/v1/chat/completions` & `--model=...`
 *   - `cmd`          Local CLI driver (e.g., Noble PTX RWKV-7 binary or Python runner) via `--cmd="..."`
 *                    Protocol: JSON prompt payload on stdin -> JSON `{ "candidates": ["..."] }` on stdout.
 *   - `omp`          Optional frontier comparison via `omp -p --no-session --no-tools --no-lsp --model=...`
 *   - `mock-oracle`  Built-in smoke driver (for `--quick-smoke`): exercises BOTH direct verification
 *                    AND a real Alive2 v21.0 CEGIS counterexample-repair round end-to-end!
 *
 * CLI Flags:
 *   --driver=openai-http|cmd|omp|mock-oracle   Model driver (default: openai-http; mock-oracle in --quick-smoke)
 *   --model=<id>                               Model identifier recorded in receipt & sent to endpoint
 *   --regime=frozen|lora_sft|lora_sft_plus_cegis_ei  Adaptation regime tag (default: frozen)
 *   --endpoint=<url>                           HTTP endpoint for openai-http driver
 *   --api-mode=chat|completions                HTTP API format (default: chat)
 *   --cmd=<command>                            Shell command for `cmd` driver
 *   --split=eval|frozen|heldout|dev-t6|all     Task split (default: eval = frozen 100 + heldout 50)
 *   --budget-ms=120000                         Equal per-task wall-clock budget (default: 120000)
 *   --best-of-n=8                              Candidates sampled per CEGIS round (default: 8)
 *   --max-cegis-rounds=3                       Max CEGIS repair rounds per task (default: 3)
 *   --temperature=0.6                          Sampling temperature for Best-of-N (sample 0 uses 0.0 when N>1)
 *   --max-tokens=768                           Max completion tokens per candidate
 *   --concurrency=8                            Task evaluation concurrency
 *   --limit=<n>                                Optional cap on number of tasks
 *   --out=<receipt_path>                       Output JSON receipt path
 *   --compare-receipt=<other_receipt.json>     Compare against another receipt (McNemar + >10pp cliff kill rule)
 *   --quick-smoke                              Fast 6-task end-to-end smoke test (incl. real Alive2 CEGIS repair + T6!)
 */

import { spawn, spawnSync } from 'node:child_process';
import crypto from 'node:crypto';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { performance } from 'node:perf_hooks';

const WORKSPACE = path.resolve(import.meta.dir, '../..');
const PLAN_PATH = path.join(WORKSPACE, 'verification/gpu-lower/hw46-preregistered-plan.json');
const CORPUS_FROZEN_PATH = path.join(WORKSPACE, 'verification/gpu-lower/crossover-corpus-100.json');
const CORPUS_HELDOUT_PATH = path.join(WORKSPACE, 'verification/gpu-lower/hw44-heldout-paraphrased-50.json');
const CORPUS_DEV_PATH = path.join(WORKSPACE, 'verification/gpu-lower/hw46-dev-corpus-300.json');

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

const MCPU = 'znver4';
const ANYTIME_DEADLINES_MS = [2_000, 30_000, 120_000];
const BOOTSTRAP_RESAMPLES = 10_000;
const BOOTSTRAP_SEED = 0x48573436; // "HW46"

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

// Reference HW-44 baselines (150-task combined eval)
const HW44_BASELINES = {
  arm1_unguided_cegis: { solved: 42, total: 150, pct: 28.0 },
  armK_keyword_cegis: { solved: 62, total: 150, pct: 41.33 },
  arm3b_frontier_weights_cegis: { solved: 66, total: 150, pct: 44.0 },
  armO_oracle_cegis: { solved: 75, total: 150, pct: 50.0 },
  arm4_frontier_codegen_cegis: { solved: 150, total: 150, pct: 100.0, median_wall_ms: 38887.03 },
};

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

function runCmdAsync(cmd, args, { input = null, timeoutMs = 60_000, shell = false } = {}) {
  return new Promise((resolve) => {
    const child = spawn(cmd, args, { stdio: ['pipe', 'pipe', 'pipe'], shell });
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

// ---------------------------------------------------------------------------
// CLI Parsing
// ---------------------------------------------------------------------------
function parseCliArgs(argv) {
  const opts = {
    quickSmoke: false,
    driver: 'openai-http',
    driverExplicit: false,
    model: 'fla-hub/RWKV7-G1j-7.2B-20260831',
    regime: 'frozen',
    endpoint: 'http://127.0.0.1:8000/v1/chat/completions',
    apiMode: 'chat',
    cmd: null,
    split: 'eval',
    splitExplicit: false,
    budgetMs: 120_000,
    budgetExplicit: false,
    bestOfN: 8,
    bestOfNExplicit: false,
    maxCegisRounds: 3,
    temperature: 0.6,
    maxTokens: 768,
    concurrency: 8,
    limit: null,
    outPath: null,
    compareReceipt: null,
  };

  for (const arg of argv) {
    if (arg === '--quick-smoke') opts.quickSmoke = true;
    else if (arg.startsWith('--driver=')) {
      opts.driver = arg.slice('--driver='.length).trim();
      opts.driverExplicit = true;
    } else if (arg.startsWith('--model=')) opts.model = arg.slice('--model='.length).trim();
    else if (arg.startsWith('--regime=')) opts.regime = arg.slice('--regime='.length).trim();
    else if (arg.startsWith('--endpoint=')) opts.endpoint = arg.slice('--endpoint='.length).trim();
    else if (arg.startsWith('--api-mode=')) opts.apiMode = arg.slice('--api-mode='.length).trim();
    else if (arg.startsWith('--cmd=')) opts.cmd = arg.slice('--cmd='.length).trim();
    else if (arg.startsWith('--split=')) {
      opts.split = arg.slice('--split='.length).trim().toLowerCase();
      opts.splitExplicit = true;
    } else if (arg.startsWith('--budget-ms=')) {
      opts.budgetMs = Math.floor(Number(arg.slice('--budget-ms='.length)));
      opts.budgetExplicit = true;
    } else if (arg.startsWith('--best-of-n=')) {
      opts.bestOfN = Math.max(1, Math.floor(Number(arg.slice('--best-of-n='.length))));
      opts.bestOfNExplicit = true;
    } else if (arg.startsWith('--max-cegis-rounds=')) {
      opts.maxCegisRounds = Math.max(1, Math.floor(Number(arg.slice('--max-cegis-rounds='.length))));
    } else if (arg.startsWith('--temperature=')) {
      opts.temperature = Number(arg.slice('--temperature='.length));
    } else if (arg.startsWith('--max-tokens=')) {
      opts.maxTokens = Math.max(64, Math.floor(Number(arg.slice('--max-tokens='.length))));
    } else if (arg.startsWith('--concurrency=')) {
      opts.concurrency = Math.max(1, Math.floor(Number(arg.slice('--concurrency='.length))));
    } else if (arg.startsWith('--limit=')) {
      opts.limit = Math.max(1, Math.floor(Number(arg.slice('--limit='.length))));
    } else if (arg.startsWith('--out=')) {
      opts.outPath = path.resolve(arg.slice('--out='.length));
    } else if (arg.startsWith('--compare-receipt=')) {
      opts.compareReceipt = path.resolve(arg.slice('--compare-receipt='.length));
    } else {
      throw new Error(`Unknown argument: ${arg}`);
    }
  }

  assert(
    ['openai-http', 'cmd', 'omp', 'mock-oracle'].includes(opts.driver),
    `Unsupported --driver=${opts.driver}`
  );
  assert(
    ['eval', 'frozen', 'heldout', 'dev-t6', 'all'].includes(opts.split),
    `Unsupported --split=${opts.split}`
  );

  if (opts.quickSmoke) {
    if (!opts.driverExplicit) opts.driver = 'mock-oracle';
    if (!opts.splitExplicit) opts.split = 'all';
    if (!opts.budgetExplicit) opts.budgetMs = 30_000;
    if (!opts.bestOfNExplicit) opts.bestOfN = 2;
    opts.model = opts.driver === 'mock-oracle' ? 'mock-oracle-cegis-smoke' : opts.model;
  }

  return opts;
}

// ---------------------------------------------------------------------------
// Independent noble-ssa/0 Parser, Liveness Analyzer, & 64-bit Wrapping Evaluator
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
  const invalidOps = [];
  let peakLiveVars = 0;

  function walkOps(blk) {
    for (const s of blk.stmts) {
      if (s.kind === 'assign') {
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

  function livenessBlock(blk, liveOutAfter) {
    let live = new Set(liveOutAfter);
    if (blk.yieldOp && blk.yieldOp.kind === 'var') live.add(blk.yieldOp.name);
    peakLiveVars = Math.max(peakLiveVars, live.size);
    for (let i = blk.stmts.length - 1; i >= 0; --i) {
      const s = blk.stmts[i];
      if (s.kind === 'ret') {
        live = new Set();
        if (s.value.kind === 'var') live.add(s.value.name);
        peakLiveVars = Math.max(peakLiveVars, live.size);
      } else if (s.kind === 'assign') {
        peakLiveVars = Math.max(peakLiveVars, live.size);
        live.delete(s.dst);
        for (const a of s.args) if (a.kind === 'var') live.add(a.name);
        peakLiveVars = Math.max(peakLiveVars, live.size);
      } else if (s.kind === 'if') {
        peakLiveVars = Math.max(peakLiveVars, live.size);
        const afterIf = new Set(live);
        afterIf.delete(s.dst);
        const lt = livenessBlock(s.thenBlk, afterIf);
        const le = livenessBlock(s.elseBlk, afterIf);
        live = new Set([...lt, ...le]);
        if (s.cond.kind === 'var') live.add(s.cond.name);
        peakLiveVars = Math.max(peakLiveVars, live.size);
      }
    }
    return live;
  }
  livenessBlock(ast.body, new Set());

  return { opCount, invalidOps, peakLiveVars };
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
// Corpus Loading & Pre-Registration Verification
// ---------------------------------------------------------------------------
function normalizeTask(raw, splitName) {
  const specText =
    splitName === 'heldout'
      ? raw.spec_english_paraphrase || raw.spec_english
      : splitName === 'dev-t6'
        ? raw.spec_english_dev || raw.spec_english
        : raw.spec_english || raw.spec_english_paraphrase;
  const refAst = parseSsaFunction(raw.reference_ssa);
  const refAnalysis = analyzeSsaAst(refAst);
  const peakLive = raw.peak_live_vars ?? refAnalysis.peakLiveVars;
  return {
    ...raw,
    split: splitName,
    spec_text: specText,
    family_id: raw.family_id || null,
    peak_live_vars: peakLive,
    test_inputs_big: raw.test_inputs.map((r) => r.map(toI64)),
    expected_outputs_big: raw.expected_outputs.map(toI64),
    _refAst: refAst,
    _refAnalysis: refAnalysis,
  };
}

function loadPlanAndTasks(opts) {
  const planMeta = { path: 'verification/gpu-lower/hw46-preregistered-plan.json', present: false, sha256: null, plan: null };
  if (fs.existsSync(PLAN_PATH)) {
    const d = sha256File(PLAN_PATH);
    planMeta.present = true;
    planMeta.sha256 = d.sha256;
    planMeta.plan = JSON.parse(fs.readFileSync(PLAN_PATH, 'utf8'));
  }

  const frozenDigest = sha256File(CORPUS_FROZEN_PATH);
  const heldoutDigest = sha256File(CORPUS_HELDOUT_PATH);
  const devDigest = fs.existsSync(CORPUS_DEV_PATH) ? sha256File(CORPUS_DEV_PATH) : null;

  if (planMeta.plan?.corpora) {
    const c = planMeta.plan.corpora;
    if (c.eval_split_a_frozen?.sha256) {
      assert(c.eval_split_a_frozen.sha256 === frozenDigest.sha256, 'Split A sha256 mismatch vs HW-46 plan');
    }
    if (c.eval_split_b_heldout?.sha256) {
      assert(c.eval_split_b_heldout.sha256 === heldoutDigest.sha256, 'Split B sha256 mismatch vs HW-46 plan');
    }
    if (c.dev_train?.sha256 && devDigest) {
      assert(c.dev_train.sha256 === devDigest.sha256, 'DEV corpus sha256 mismatch vs HW-46 plan');
    }
  }

  const frozenTasks = JSON.parse(fs.readFileSync(CORPUS_FROZEN_PATH, 'utf8')).tasks.map((t) =>
    normalizeTask(t, 'frozen')
  );
  const heldoutTasks = JSON.parse(fs.readFileSync(CORPUS_HELDOUT_PATH, 'utf8')).tasks.map((t) =>
    normalizeTask(t, 'heldout')
  );
  const devT6Tasks = fs.existsSync(CORPUS_DEV_PATH)
    ? JSON.parse(fs.readFileSync(CORPUS_DEV_PATH, 'utf8'))
        .tasks.filter((t) => t.tier === 6)
        .map((t) => normalizeTask(t, 'dev-t6'))
    : [];

  let tasks;
  if (opts.quickSmoke) {
    // Representative 6-task smoke slice: 2 frozen (T1, T3), 2 heldout (T2, T4), 2 T6 length-cliff (13-20 ops)!
    tasks = [
      frozenTasks[0],
      frozenTasks.find((t) => t.id === 'T3_04') || frozenTasks[43],
      heldoutTasks.find((t) => t.tier === 2),
      heldoutTasks.find((t) => t.tier === 4),
      devT6Tasks[0],
      devT6Tasks[1],
    ].filter(Boolean);
  } else if (opts.split === 'frozen') tasks = frozenTasks;
  else if (opts.split === 'heldout') tasks = heldoutTasks;
  else if (opts.split === 'dev-t6') tasks = devT6Tasks;
  else if (opts.split === 'eval') tasks = [...frozenTasks, ...heldoutTasks];
  else tasks = [...frozenTasks, ...heldoutTasks, ...devT6Tasks];

  if (opts.limit !== null) tasks = tasks.slice(0, opts.limit);

  return {
    planMeta,
    corporaMeta: {
      eval_split_a_frozen: frozenDigest,
      eval_split_b_heldout: heldoutDigest,
      dev_train: devDigest,
    },
    tasks,
  };
}

// ---------------------------------------------------------------------------
// Prompt Builders (100% Identical to train-hw46-lora.py & HW-44 Arm 4)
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

function extractNobleSsaCode(rawText, fnName) {
  if (!rawText) return null;
  let text = String(rawText).trim();
  const fenceMatch = text.match(/```(?:[a-zA-Z0-9_-]*)\s*\n([\s\S]*?)```/);
  if (fenceMatch) text = fenceMatch[1].trim();
  let start = text.indexOf(`fn ${fnName}`);
  if (start < 0) start = text.search(/\bfn\s+[A-Za-z_][A-Za-z0-9_]*\s*\(/);
  if (start < 0) return text;
  const sub = text.slice(start);
  let depth = 0;
  let sawOpen = false;
  for (let i = 0; i < sub.length; ++i) {
    if (sub[i] === '{') { depth += 1; sawOpen = true; }
    else if (sub[i] === '}') {
      depth -= 1;
      if (sawOpen && depth === 0) return `${sub.slice(0, i + 1).trim()}\n`;
    }
  }
  return `${sub.trim()}\n`;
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
  return {
    noble_ssa_op_count: ssaOpCount,
    llvm_o3_ir_inst_count: llvmO3IrInstCount,
    ...mca,
  };
}

async function prepareReferenceCache(tasks, workDir, concurrency) {
  const cache = new Map();
  await mapPool(tasks, concurrency, async (task) => {
    const lowRes = await runCmdAsync(LOWER_BIN, [], {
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

function quickScoreCandidate(ssaSource, task) {
  try {
    const ast = parseSsaFunction(ssaSource);
    const analysis = analyzeSsaAst(ast);
    if (analysis.invalidOps.length > 0) return { syntaxOk: false, passed: 0 };
    if (ast.fnName !== task.fn_name || ast.params.length !== task.params.length) return { syntaxOk: false, passed: 0 };
    let passed = 0;
    for (let i = 0; i < task.test_inputs_big.length; ++i) {
      if (evalSsaAst(ast, task.test_inputs_big[i]) === task.expected_outputs_big[i]) passed += 1;
    }
    return { syntaxOk: true, passed };
  } catch {
    return { syntaxOk: false, passed: 0 };
  }
}

async function verifyCandidate(workDir, tag, task, refEntry, ssaSource, aliveTimeoutMs = 25_000) {
  const t0 = performance.now();
  if (!ssaSource) {
    return { verify_ms: 0, compiled_ok: false, lower_error: 'no_candidate', alive2_sound: false, native_12_of_12: false, verified_raw: false, error_class: 'E_NO_CANDIDATE' };
  }

  try {
    const ast = parseSsaFunction(ssaSource);
    const analysis = analyzeSsaAst(ast);
    if (analysis.invalidOps.length > 0) {
      return {
        verify_ms: round2(performance.now() - t0),
        compiled_ok: false,
        lower_error: `Disallowed ops outside 12-op grammar: ${[...new Set(analysis.invalidOps)].join(', ')}`,
        alive2_sound: false,
        native_12_of_12: false,
        verified_raw: false,
        error_class: 'E_DISALLOWED_OP',
      };
    }
  } catch {
    // Let noble-gpu-lower report canonical parse error
  }

  const lowRes = await runCmdAsync(LOWER_BIN, [], {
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
      alive2_sound: false,
      native_12_of_12: false,
      verified_raw: false,
      error_class: 'E_LOWER_FAILED',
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
      alive2_sound: false,
      native_12_of_12: false,
      verified_raw: false,
      error_class: 'E_OPT_FAILED',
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
      aliveVerdict = `failed_or_timeout`;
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
    error_class: verifiedRaw ? 'NONE' : (!aliveSound && nativeOk ? 'E_SPURIOUS_ALIVE2_REJECTED' : 'E_SEMANTIC_MISMATCH'),
    cand_o3_path: verifiedRaw ? candO3 : null,
  };
}

// ---------------------------------------------------------------------------
// Unified Model Drivers (openai-http | cmd | omp | mock-oracle)
// ---------------------------------------------------------------------------
function mutateSsaForSmokeCegis(ssa) {
  const lines = ssa.split('\n');
  for (let i = 0; i < lines.length; ++i) {
    if (lines[i].includes('i64.add ')) { lines[i] = lines[i].replace('i64.add ', 'i64.sub '); return lines.join('\n'); }
    if (lines[i].includes('i64.sub ')) { lines[i] = lines[i].replace('i64.sub ', 'i64.add '); return lines.join('\n'); }
    if (lines[i].includes('i64.xor ')) { lines[i] = lines[i].replace('i64.xor ', 'i64.or '); return lines.join('\n'); }
    if (lines[i].includes('i64.and ')) { lines[i] = lines[i].replace('i64.and ', 'i64.or '); return lines.join('\n'); }
  }
  return ssa;
}

async function sampleModelCandidates(opts, task, prompt, round, nSamples, timeoutMs) {
  const t0 = performance.now();

  if (opts.driver === 'mock-oracle') {
    // On odd-indexed smoke tasks in round 1, intentionally return a 1-op buggy SSA to exercise REAL Alive2 CEGIS!
    const triggerCegis = round === 1 && (task.id === 'T3_04' || task.tier === 6 && task.id.endsWith('_02'));
    const cands = triggerCegis
      ? [mutateSsaForSmokeCegis(task.reference_ssa)]
      : [task.reference_ssa];
    return { ok: true, infer_ms: performance.now() - t0, candidates: cands, error: null };
  }

  if (opts.driver === 'openai-http') {
    const controller = new AbortController();
    const timer = setTimeout(() => controller.abort(), Math.max(500, Math.floor(timeoutMs)));
    try {
      const isChat = opts.apiMode === 'chat';
      const body = isChat
        ? {
            model: opts.model,
            messages: [
              { role: 'system', content: 'You are a formal compiler synthesis assistant. Output ONLY valid `noble-ssa/0` code.' },
              { role: 'user', content: prompt },
            ],
            n: nSamples,
            temperature: nSamples === 1 ? 0.0 : opts.temperature,
            max_tokens: opts.maxTokens,
          }
        : {
            model: opts.model,
            prompt: `User: ${prompt}\n\nAssistant:\n`,
            n: nSamples,
            temperature: nSamples === 1 ? 0.0 : opts.temperature,
            max_tokens: opts.maxTokens,
          };

      const resp = await fetch(opts.endpoint, {
        method: 'POST',
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify(body),
        signal: controller.signal,
      });
      if (!resp.ok) {
        const txt = await resp.text();
        return { ok: false, infer_ms: performance.now() - t0, candidates: [], error: `HTTP ${resp.status}: ${txt.slice(0, 200)}` };
      }
      const data = await resp.json();
      const rawTexts = (data.choices || []).map((c) => (isChat ? c.message?.content : c.text)).filter(Boolean);
      const cands = rawTexts.map((rt) => extractNobleSsaCode(rt, task.fn_name)).filter(Boolean);
      return { ok: true, infer_ms: performance.now() - t0, candidates: cands, error: null };
    } catch (err) {
      return { ok: false, infer_ms: performance.now() - t0, candidates: [], error: String(err).slice(0, 200) };
    } finally {
      clearTimeout(timer);
    }
  }

  if (opts.driver === 'cmd') {
    assert(opts.cmd, '--cmd is required when --driver=cmd');
    const payload = JSON.stringify({
      task_id: task.id,
      fn_name: task.fn_name,
      params: task.params,
      prompt,
      round,
      n: nSamples,
      temperature: nSamples === 1 ? 0.0 : opts.temperature,
      max_tokens: opts.maxTokens,
    });
    const res = await runCmdAsync(opts.cmd, [], { input: payload, timeoutMs, shell: true });
    if (res.status !== 0) {
      return { ok: false, infer_ms: performance.now() - t0, candidates: [], error: (res.stderr || res.stdout).slice(0, 200) };
    }
    try {
      const parsed = JSON.parse(res.stdout);
      const rawList = Array.isArray(parsed.candidates) ? parsed.candidates : [parsed.text || parsed.code || ''];
      const cands = rawList.map((rt) => extractNobleSsaCode(rt, task.fn_name)).filter(Boolean);
      return { ok: true, infer_ms: performance.now() - t0, candidates: cands, error: null };
    } catch {
      const single = extractNobleSsaCode(res.stdout, task.fn_name);
      return { ok: Boolean(single), infer_ms: performance.now() - t0, candidates: single ? [single] : [], error: null };
    }
  }

  if (opts.driver === 'omp') {
    const res = await runCmdAsync(
      'omp',
      ['-p', '--no-session', '--no-tools', '--no-lsp', '--thinking=low', `--model=${opts.model}`, prompt],
      { input: '', timeoutMs }
    );
    if (res.status !== 0) {
      return { ok: false, infer_ms: performance.now() - t0, candidates: [], error: (res.stderr || res.stdout).slice(0, 200) };
    }
    const single = extractNobleSsaCode(res.stdout, task.fn_name);
    return { ok: Boolean(single), infer_ms: performance.now() - t0, candidates: single ? [single] : [], error: null };
  }

  throw new Error(`Unhandled driver: ${opts.driver}`);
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

async function evaluateTask(opts, task, refEntry, verifyDir) {
  const tTask0 = performance.now();
  let inferMs = 0;
  let verifyMs = 0;
  let roundsUsed = 0;
  let totalCandidatesSampled = 0;
  let totalCandidatesVerified = 0;
  let cegisRepaired = false;
  let finalSsa = null;
  let finalVer = null;
  let lastFeedback = null;
  const roundHistory = [];

  for (let round = 1; round <= opts.maxCegisRounds; ++round) {
    const remaining = opts.budgetMs - (inferMs + verifyMs);
    if (remaining <= 100) break;
    roundsUsed = round;

    const prompt =
      round === 1
        ? buildCodegenPrompt(task)
        : buildCodegenRepairPrompt(task, finalSsa || '(no candidate)', lastFeedback, round);

    const nSamples = round === 1 ? opts.bestOfN : Math.min(opts.bestOfN, 4);
    const samp = await sampleModelCandidates(opts, task, prompt, round, nSamples, remaining);
    inferMs += samp.infer_ms;
    totalCandidatesSampled += samp.candidates.length;

    if (!samp.ok || samp.candidates.length === 0) {
      roundHistory.push({ round, infer_ms: round2(samp.infer_ms), candidates: 0, error: samp.error });
      lastFeedback = `Previous generation failed (${samp.error || 'empty output'}). Output ONLY a valid noble-ssa/0 function.`;
      continue;
    }

    // Deduplicate & rank Best-of-N candidates by fast JS 12-vector check so 12/12 matches verify FIRST
    const uniq = [...new Set(samp.candidates)];
    const ranked = uniq
      .map((code) => ({ code, ...quickScoreCandidate(code, task) }))
      .sort((a, b) => (b.passed - a.passed) || (Number(b.syntaxOk) - Number(a.syntaxOk)));

    // Verify top candidates (any passing 12/12 vectors, or at least the best 1 candidate for CEGIS feedback)
    const toVerify = ranked.filter((r) => r.passed === task.test_inputs_big.length);
    if (toVerify.length === 0) toVerify.push(ranked[0]);

    let roundSolved = false;
    let bestVerForFeedback = null;
    let bestCodeForFeedback = ranked[0].code;

    for (let ci = 0; ci < toVerify.length; ++ci) {
      if (opts.budgetMs - (inferMs + verifyMs) <= 100) break;
      const cand = toVerify[ci];
      totalCandidatesVerified += 1;
      const ver = await verifyCandidate(verifyDir, `${task.id}_r${round}_c${ci}`, task, refEntry, cand.code);
      verifyMs += ver.verify_ms;
      bestVerForFeedback = ver;
      bestCodeForFeedback = cand.code;

      if (ver.verified_raw) {
        finalSsa = cand.code;
        finalVer = ver;
        roundSolved = true;
        break;
      }
    }

    roundHistory.push({
      round,
      infer_ms: round2(samp.infer_ms),
      candidates_sampled: samp.candidates.length,
      candidates_unique: uniq.length,
      best_fast_vectors: ranked[0].passed,
      verified_raw: roundSolved,
      alive2_verdict: bestVerForFeedback?.alive2_verdict || null,
      had_alive2_cex: Boolean(bestVerForFeedback?.alive2_cex),
    });

    if (roundSolved) {
      if (round > 1) cegisRepaired = true;
      break;
    }

    finalSsa = bestCodeForFeedback;
    finalVer = bestVerForFeedback;
    lastFeedback = buildFeedbackText(task, bestVerForFeedback);
  }

  const totalWallMs = inferMs + verifyMs;
  const verifiedRaw = Boolean(finalVer?.verified_raw);
  const verifiedWithinBudget = verifiedRaw && totalWallMs <= opts.budgetMs;

  let codeMetrics = null;
  if (verifiedRaw && finalVer?.cand_o3_path && finalSsa) {
    codeMetrics = await measureCodeMetrics(verifyDir, `${task.id}_final`, finalSsa, finalVer.cand_o3_path);
    try { fs.unlinkSync(finalVer.cand_o3_path); } catch {}
  }

  return {
    task_id: task.id,
    split: task.split,
    tier: task.tier,
    family_id: task.family_id,
    ref_op_count: task.ref_op_count,
    ref_depth: task.ref_depth,
    peak_live_vars: task.peak_live_vars,
    infer_ms: round2(inferMs),
    verify_ms: round2(verifyMs),
    total_wall_ms: round2(totalWallMs),
    wall_observed_ms: round2(performance.now() - tTask0),
    verified_raw: verifiedRaw,
    verified: verifiedWithinBudget,
    solved_at_2s: verifiedRaw && totalWallMs <= 2_000,
    solved_at_30s: verifiedRaw && totalWallMs <= 30_000,
    solved_at_120s: verifiedRaw && totalWallMs <= 120_000,
    rounds_used: roundsUsed,
    cegis_repaired: cegisRepaired,
    candidates_sampled: totalCandidatesSampled,
    candidates_verified: totalCandidatesVerified,
    code_metrics: codeMetrics,
    ref_code_metrics: refEntry.refMetrics,
    error_class: finalVer?.error_class || 'E_BUDGET_EXHAUSTED',
    round_history: roundHistory,
  };
}

// ---------------------------------------------------------------------------
// Statistical & Stratified Analysis (Wilson CI, Family Bootstrap, McNemar, Kill Rules)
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
  // Compute sum_{i=0..k} C(n, i) * 2^-n in log-space for numerical stability
  const logFact = [0];
  for (let i = 1; i <= n; ++i) logFact.push(logFact[i - 1] + Math.log(i));
  const ln2 = Math.log(2);
  let tail = 0;
  for (let i = 0; i <= k; ++i) {
    tail += Math.exp(logFact[n] - logFact[i] - logFact[n - i] - n * ln2);
  }
  return Math.min(1.0, 2 * tail);
}

function familyClusteredBootstrapCI(rows) {
  const byFam = new Map();
  for (const r of rows) {
    if (!r.family_id) continue;
    if (!byFam.has(r.family_id)) byFam.set(r.family_id, []);
    byFam.get(r.family_id).push(r.verified ? 1 : 0);
  }
  const fams = [...byFam.values()];
  if (fams.length < 2) return null;

  let s = BOOTSTRAP_SEED >>> 0;
  const nextU32 = () => {
    s = (s + 0x6d2b79f5) >>> 0;
    let t = Math.imul(s ^ (s >>> 15), s | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return (t ^ (t >>> 14)) >>> 0;
  };
  const samples = [];
  for (let b = 0; b < BOOTSTRAP_RESAMPLES; ++b) {
    let solved = 0;
    let total = 0;
    for (let i = 0; i < fams.length; ++i) {
      const f = fams[nextU32() % fams.length];
      for (const v of f) solved += v;
      total += f.length;
    }
    samples.push(solved / total);
  }
  samples.sort((a, b) => a - b);
  return [
    round4(samples[Math.floor(0.025 * BOOTSTRAP_RESAMPLES)]),
    round4(samples[Math.floor(0.975 * BOOTSTRAP_RESAMPLES)]),
  ];
}

function summarizeBucket(rows, wallTotalS = null) {
  const n = rows.length;
  const solved = rows.filter((r) => r.verified).length;
  const at2s = rows.filter((r) => r.solved_at_2s).length;
  const at30s = rows.filter((r) => r.solved_at_30s).length;
  const at120s = rows.filter((r) => r.solved_at_120s).length;
  const sumWallS = rows.reduce((a, r) => a + (r.total_wall_ms || 0), 0) / 1000;
  const effWallS = wallTotalS !== null ? wallTotalS : sumWallS;
  return {
    total: n,
    verified_solved: solved,
    verified_pct: n ? round2((solved / n) * 100) : 0,
    wilson_95_ci: wilsonCI95(solved, n),
    at_2s: at2s,
    at_30s: at30s,
    at_120s: at120s,
    cegis_repaired: rows.filter((r) => r.cegis_repaired).length,
    sum_task_wall_s: round2(sumWallS),
    verified_solves_per_wall_sec: effWallS > 0 ? round4(solved / effWallS) : 0,
  };
}

function opCountBucket(ops) {
  if (ops <= 2) return '1-2_ops';
  if (ops <= 4) return '3-4_ops';
  if (ops <= 6) return '5-6_ops';
  if (ops <= 8) return '7-8_ops';
  if (ops <= 12) return '9-12_ops';
  return '13-20_ops';
}

function liveVarsBucket(lv) {
  if (lv <= 2) return '1-2_live';
  if (lv === 3) return '3_live';
  if (lv <= 5) return '4-5_live';
  return '6-8_live';
}

function buildStratifiedSummary(results, totalExpWallS) {
  const bySplit = {};
  for (const sp of ['frozen', 'heldout', 'dev-t6']) {
    const sub = results.filter((r) => r.split === sp);
    if (sub.length > 0) {
      bySplit[sp] = summarizeBucket(sub);
      if (sp === 'heldout') bySplit[sp].family_clustered_95_ci = familyClusteredBootstrapCI(sub);
    }
  }
  const eval150 = results.filter((r) => r.split === 'frozen' || r.split === 'heldout');

  const byTier = {};
  for (let t = 1; t <= 6; ++t) {
    const sub = results.filter((r) => r.tier === t);
    if (sub.length > 0) byTier[`T${t}`] = summarizeBucket(sub);
  }

  const byOpBucket = {};
  for (const bk of ['1-2_ops', '3-4_ops', '5-6_ops', '7-8_ops', '9-12_ops', '13-20_ops']) {
    const sub = results.filter((r) => opCountBucket(r.ref_op_count) === bk);
    if (sub.length > 0) byOpBucket[bk] = summarizeBucket(sub);
  }

  const byLiveBucket = {};
  for (const bk of ['1-2_live', '3_live', '4-5_live', '6-8_live']) {
    const sub = results.filter((r) => liveVarsBucket(r.peak_live_vars) === bk);
    if (sub.length > 0) byLiveBucket[bk] = summarizeBucket(sub);
  }

  return {
    overall: summarizeBucket(results, totalExpWallS),
    eval_150_combined: eval150.length > 0 ? summarizeBucket(eval150) : null,
    by_split: bySplit,
    by_tier: byTier,
    by_op_count: byOpBucket,
    by_peak_live_vars: byLiveBucket,
  };
}

function compareReceipts(curResults, otherReceiptPath) {
  const other = JSON.parse(fs.readFileSync(otherReceiptPath, 'utf8'));
  const otherMap = new Map((other.per_task_results || []).map((r) => [r.task_id, r]));
  let both = 0;
  let curOnly = 0;
  let otherOnly = 0;
  let neither = 0;
  let t6Cur = 0;
  let t6Other = 0;
  let t6N = 0;

  for (const r of curResults) {
    const o = otherMap.get(r.task_id);
    if (!o) continue;
    if (r.verified && o.verified) both += 1;
    else if (r.verified && !o.verified) curOnly += 1;
    else if (!r.verified && o.verified) otherOnly += 1;
    else neither += 1;
    if (r.ref_op_count >= 13) {
      t6N += 1;
      if (r.verified) t6Cur += 1;
      if (o.verified) t6Other += 1;
    }
  }
  const t6GapPp = t6N > 0 ? round2(((t6Other - t6Cur) / t6N) * 100) : null;
  return {
    compared_against: other.run_config?.model || otherReceiptPath,
    joint_tasks: both + curOnly + otherOnly + neither,
    both_solved: both,
    current_only: curOnly,
    other_only: otherOnly,
    neither_solved: neither,
    mcnemar_two_sided_p: round4(exactMcNemarTwoSidedP(curOnly, otherOnly)),
    length_cliff_13_20_ops: {
      tasks: t6N,
      current_solved: t6Cur,
      other_solved: t6Other,
      other_minus_current_pp: t6GapPp,
      kill_rule_gt_10pp_triggered: t6GapPp !== null ? t6GapPp > 10.0 : null,
    },
  };
}

async function main() {
  const tExp0 = performance.now();
  const opts = parseCliArgs(process.argv.slice(2));

  assert(fs.existsSync(LOWER_BIN), `Missing ${LOWER_BIN}`);
  assert(fs.existsSync(`${LLVM21_BIN}/opt`), `Missing LLVM 21 opt`);
  assert(fs.existsSync(`${LLVM21_BIN}/llc`), `Missing LLVM 21 llc`);
  assert(fs.existsSync(CLANG_BIN), `Missing Clang 21`);
  assert(fs.existsSync(ALIVE2_BIN), `Missing Alive2 v21.0`);

  const { planMeta, corporaMeta, tasks } = loadPlanAndTasks(opts);
  assert(tasks.length > 0, 'No tasks selected to evaluate');

  const workDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble-hw46b-eval-'));
  let results;
  try {
    console.log(
      `[hw46b-eval] Preparing ${tasks.length} reference tasks (driver=${opts.driver}, model=${opts.model}, regime=${opts.regime}, best_of_n=${opts.bestOfN}, budget=${opts.budgetMs}ms)...`
    );
    const refCache = await prepareReferenceCache(tasks, workDir, Math.min(12, os.cpus().length));
    results = await mapPool(tasks, opts.concurrency, async (task) =>
      evaluateTask(opts, task, refCache.get(task.id), workDir)
    );
  } finally {
    fs.rmSync(workDir, { recursive: true, force: true });
  }

  const totalExpWallS = round2((performance.now() - tExp0) / 1000);
  const summary = buildStratifiedSummary(results, totalExpWallS);
  const comparison = opts.compareReceipt ? compareReceipts(results, opts.compareReceipt) : null;

  const gitRev = spawnSync('git', ['rev-parse', 'HEAD'], { cwd: WORKSPACE, encoding: 'utf8' });
  const receipt = {
    schema: 'noble-hw46b-local-eval-receipt/v1',
    status: 'complete',
    recorded_at_utc: new Date().toISOString(),
    git_commit: (gitRev.stdout || '').trim() || 'unknown',
    total_experiment_wall_s: totalExpWallS,
    provenance: {
      plan: { path: planMeta.path, present: planMeta.present, sha256: planMeta.sha256 },
      corpora: corporaMeta,
      hw44_baselines: HW44_BASELINES,
    },
    run_config: {
      driver: opts.driver,
      model: opts.model,
      regime: opts.regime,
      endpoint: opts.driver === 'openai-http' ? opts.endpoint : null,
      split: opts.split,
      quick_smoke: opts.quickSmoke,
      budget_ms: opts.budgetMs,
      anytime_deadlines_ms: ANYTIME_DEADLINES_MS,
      best_of_n: opts.bestOfN,
      max_cegis_rounds: opts.maxCegisRounds,
      temperature: opts.temperature,
      max_tokens: opts.maxTokens,
      concurrency: opts.concurrency,
      mca_mcpu: MCPU,
    },
    summary,
    comparison,
    per_task_results: results,
  };

  if (opts.outPath) {
    fs.mkdirSync(path.dirname(opts.outPath), { recursive: true });
    fs.writeFileSync(opts.outPath, `${JSON.stringify(receipt, null, 2)}\n`, 'utf8');
  }

  console.log('');
  console.log('=== GPU-HW-46B Unified Local Evaluation Report ===');
  console.log(`driver / model:   ${opts.driver} / ${opts.model} (regime=${opts.regime})`);
  console.log(`tasks evaluated:  ${summary.overall.total} (split=${opts.split}, quick_smoke=${opts.quickSmoke})`);
  console.log(
    `verified solved:  ${summary.overall.verified_solved}/${summary.overall.total} (${summary.overall.verified_pct}%) | at 2s=${summary.overall.at_2s}, 30s=${summary.overall.at_30s}, 120s=${summary.overall.at_120s}`
  );
  console.log(`CEGIS repaired:   ${summary.overall.cegis_repaired} tasks`);
  console.log(`solves / wall-s:  ${summary.overall.verified_solves_per_wall_sec} (wall=${totalExpWallS}s)`);
  console.log('By op-count bucket:', JSON.stringify(summary.by_op_count));
  console.log('By peak live vars: ', JSON.stringify(summary.by_peak_live_vars));
  if (comparison) console.log('Comparison:', JSON.stringify(comparison));
  if (opts.outPath) console.log(`Receipt saved to: ${opts.outPath}`);

  if (opts.quickSmoke) {
    assert(summary.overall.verified_solved === summary.overall.total, 'Quick smoke expected 100% verified solves!');
    assert(summary.overall.cegis_repaired >= 1, 'Quick smoke must exercise >=1 real Alive2 CEGIS repair round!');
    assert(summary.by_op_count['13-20_ops']?.verified_solved >= 1, 'Quick smoke must verify T6 13-20 op tasks!');
    console.log('QUICK SMOKE PASS: Direct verification + real Alive2 CEGIS repair + T6 (13-20 ops) + llvm-mca verified!');
  }
}

main().catch((err) => {
  console.error(err?.stack || String(err));
  process.exit(1);
});
