#!/usr/bin/env bun
/**
 * GPU-HW-46B: Generator & Mechanical Formal Verifier for the 300-Task 0%-Overlap
 * Formally Verified DEV Training Corpus (`verification/gpu-lower/hw46-dev-corpus-300.json`).
 *
 * Guarantees:
 * 1. Exactly 300 freshly generated DEV tasks across 6 complexity tiers (50 tasks/tier):
 *      - T1:  1..2 ops  (depth 1..2,  arity 1..2, 0 if)
 *      - T2:  3..4 ops  (depth 2..3,  arity 1..3, ~30% structured if)
 *      - T3:  5..6 ops  (depth 3..4,  arity 1..4, ~30% structured if)
 *      - T4:  7..8 ops  (depth 4..5,  arity 2..4, ~30% structured if)
 *      - T5:  9..12 ops (depth 5..7,  arity 2..4, ~30% structured if)
 *      - T6: 13..20 ops (depth 6..14, arity 4..6, 4..8 peak live variables, long-range
 *                        def-use recall >= 5, ~30% structured if — specifically designed
 *                        to test the recurrent-state recall / length-cliff hypothesis!)
 * 2. Strict grammar adherence: exact 12 ops + 17 shared constants matching
 *    `crossover-corpus-100.json` and `hw44-heldout-paraphrased-50.json`, 12/12 ops and
 *    17/17 constants covered, zero unused params, zero dead bindings, zero SSA leaks in
 *    varied paraphrased `spec_english_dev`.
 * 3. STRICT 0% OVERLAP GUARANTEE:
 *      - 0 behavioral duplicates against `crossover-corpus-100.json` (100 tasks)
 *      - 0 behavioral duplicates against `hw44-heldout-paraphrased-50.json` (50 tasks)
 *      - 0 intra-DEV duplicates across all 300 tasks (32-vector per-arity probes +
 *        unique `alpha_normalized_blake3`, `fn_name`, and `spec_english_dev`).
 * 4. 100% FORMAL VERIFICATION across ALL 300/300 tasks:
 *      - `noble-gpu-lower` (`lower-noble-ssa`) + affine cert + LLVM audit
 *      - LLVM 21 `opt -passes=default<O3>` + Alive2 v21.0 SOUND (`300/300`)
 *      - LLVM 21 `llc -O2` + Clang 21 `-O2` native x86_64 execution (`3,600/3,600` bit-exact)
 * 5. 100 REAL Alive2 v21.0 CEGIS Counterexample-Repair Traces (stratified across T1..T6):
 *      - Mutates 1 op or 1 constant in `reference_ssa` -> `buggy_ssa`
 *      - Runs real Alive2 v21.0 (`alive-tv`) to capture a real concrete counterexample
 *        (`Example: ... Source value: ... Target value: ...`), cross-checked against our
 *        exact 64-bit wrapping SSA evaluator, storing `(buggy_ssa, alive2_cex, repaired_ssa)`.
 */

import { spawn } from 'node:child_process';
import crypto from 'node:crypto';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { performance } from 'node:perf_hooks';

const WORKSPACE = path.resolve(import.meta.dir, '../..');
const FROZEN_PATH = path.join(WORKSPACE, 'verification/gpu-lower/crossover-corpus-100.json');
const HELDOUT_PATH = path.join(WORKSPACE, 'verification/gpu-lower/hw44-heldout-paraphrased-50.json');
const OUT_PATH = path.join(WORKSPACE, 'verification/gpu-lower/hw46-dev-corpus-300.json');

const LOWER_BIN =
  process.env.NOBLE_GPU_LOWER_BIN ||
  '/home/brittonr/.cargo-target/release/noble-gpu-lower';
const LLVM21_BIN =
  process.env.NOBLE_LLVM21_BIN_DIR ||
  '/nix/store/344zmxispaqv91c7wlsfqyf7gvpv3wj2-llvm-21.1.8/bin';
const CLANG_BIN =
  process.env.NOBLE_CLANG_BIN ||
  '/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang';
const ALIVE2_BIN =
  process.env.NOBLE_ALIVE2_BIN ||
  '/nix/store/cmd2szycwm1v9y3fd5qb9xbyzzjcq18a-compiler-lab-alive2-llvm21-913e1556032ee70a9ebf147b5a0c7e10086b7490/bin/alive-tv';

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
const SHARED_CONST_SET = new Set(SHARED_CONSTANTS);

const NONZERO_CONSTANTS = SHARED_CONSTANTS.filter((c) => c !== 0);
const MUL_CONSTANTS = [2, 3, 4, 5, 7, 8, 11, 13, 16, 26, 31, 64, 255];
const ADD_SUB_CONSTANTS = [1, 2, 3, 4, 5, 7, 8, 11, 13, 16, 26, 31, 64, 255, 1024, 65536];
const BIT_MASK_CONSTANTS = [1, 3, 5, 7, 11, 13, 15, 31, 64, 255, 1024, 65536].filter((c) =>
  SHARED_CONST_SET.has(c)
);
const XOR_OR_CONSTANTS = [1, 2, 3, 4, 5, 7, 8, 11, 13, 16, 26, 31, 64, 255, 1024, 65536];
const SHL_CONSTANTS = [1, 2, 3, 4, 5, 7, 8, 11, 13, 16];
const SHR_CONSTANTS = [1, 2, 3, 4, 5, 7, 8, 11, 13, 16, 26, 31];
const CMP_CONSTANTS = [0, 1, 2, 3, 4, 5, 7, 8, 11, 13, 16, 26, 31, 64, 255, 1024];

const TIER_SPECS = [
  {
    tier: 1,
    count: 50,
    minOps: 1,
    maxOps: 2,
    minDepth: 1,
    maxDepth: 2,
    ifTarget: 0,
    cegisTarget: 16,
    arities: [1, 2],
    description: 'Tier 1: Trivial (1-2 ops, depth 1-2, 1-2 params)',
  },
  {
    tier: 2,
    count: 50,
    minOps: 3,
    maxOps: 4,
    minDepth: 2,
    maxDepth: 3,
    ifTarget: 15,
    cegisTarget: 16,
    arities: [1, 2, 3],
    description: 'Tier 2: Shallow (3-4 ops, depth 2-3, 1-3 params, 30% structured if)',
  },
  {
    tier: 3,
    count: 50,
    minOps: 5,
    maxOps: 6,
    minDepth: 3,
    maxDepth: 4,
    ifTarget: 15,
    cegisTarget: 17,
    arities: [2, 3, 4],
    description: 'Tier 3: Medium (5-6 ops, depth 3-4, 2-4 params + reuse/branches, 30% structured if)',
  },
  {
    tier: 4,
    count: 50,
    minOps: 7,
    maxOps: 8,
    minDepth: 4,
    maxDepth: 5,
    ifTarget: 15,
    cegisTarget: 17,
    arities: [2, 3, 4],
    description: 'Tier 4: Complex (7-8 ops, depth 4-5, 2-4 params + deeper reuse/conditionals, 30% structured if)',
  },
  {
    tier: 5,
    count: 50,
    minOps: 9,
    maxOps: 12,
    minDepth: 5,
    maxDepth: 7,
    ifTarget: 15,
    cegisTarget: 17,
    arities: [2, 3, 4],
    description: 'Tier 5: Deep (9-12 ops, depth 5-7, 2-4 params + multi-stage reuse/conditionals, 30% structured if)',
  },
  {
    tier: 6,
    count: 50,
    minOps: 13,
    maxOps: 20,
    minDepth: 6,
    maxDepth: 15,
    minLiveVars: 4,
    maxLiveVars: 8,
    minDefUseDist: 5,
    ifTarget: 16,
    cegisTarget: 17,
    arities: [4, 5, 6],
    description: 'Tier 6: Recurrent-State Recall / Length-Cliff Stress Tier (13-20 ops, 4-8 peak live variables, long-range def-use recall >= 5, 32% structured if)',
  },
];

const PARAM_NAME_SETS = [
  ['%a', '%b', '%c', '%d', '%e', '%f'],
  ['%x', '%y', '%z', '%w', '%u', '%v'],
  ['%p', '%q', '%r', '%s', '%t', '%k'],
  ['%m', '%n', '%g', '%h', '%j', '%l'],
];

const FAMILY_TAGS = [
  'bitfield_pipeline',
  'affine_mix',
  'threshold_select',
  'parity_scramble',
  'modular_align',
  'feistel_round',
  'horner_poly',
  'mask_pack',
  'branch_guard',
  'dual_lane_recall',
];

const SEED = 0x48573436; // "HW46"

function assert(cond, msg) {
  if (!cond) throw new Error(`ASSERTION FAILED: ${msg}`);
}

function makeRng(seed) {
  let state = seed >>> 0;
  return {
    next() {
      state = (state + 0x6d2b79f5) >>> 0;
      let t = state;
      t = Math.imul(t ^ (t >>> 15), t | 1);
      t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
      return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
    },
    int(lo, hi) {
      return lo + Math.floor(this.next() * (hi - lo + 1));
    },
    pick(arr) {
      return arr[Math.floor(this.next() * arr.length)];
    },
    chance(p) {
      return this.next() < p;
    },
    shuffle(arr) {
      const copy = [...arr];
      for (let i = copy.length - 1; i > 0; --i) {
        const j = Math.floor(this.next() * (i + 1));
        [copy[i], copy[j]] = [copy[j], copy[i]];
      }
      return copy;
    },
  };
}

function runCmdAsync(cmd, args, { input = null, timeoutMs = 30_000 } = {}) {
  return new Promise((resolve) => {
    const child = spawn(cmd, args, { stdio: ['pipe', 'pipe', 'pipe'] });
    const outChunks = [];
    const errChunks = [];
    let timedOut = false;
    const timer = setTimeout(() => {
      timedOut = true;
      child.kill('SIGKILL');
    }, timeoutMs);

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

// ---------------------------------------------------------------------------
// Independent noble-ssa/0 Parser, Analyzer (with exact Liveness), & Evaluator
// ---------------------------------------------------------------------------
const toI64 = (x) => BigInt.asIntN(64, BigInt(x));
const toU64 = (x) => BigInt.asUintN(64, BigInt(x));

function evalOp(op, args) {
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

function tokenizeSsa(src) {
  const toks = [];
  for (const line of src.split('\n')) {
    const code = line.split('//')[0].split('#')[0];
    let i = 0;
    while (i < code.length) {
      const ch = code[i];
      if (/\s/.test(ch)) { i++; continue; }
      if (code.slice(i, i + 2) === '->' || code.slice(i, i + 2) === '=>') {
        toks.push(code.slice(i, i + 2));
        i += 2;
        continue;
      }
      if ('(){},:=;'.includes(ch)) {
        toks.push(ch);
        i++;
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
        j++;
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
  const defined = new Set();
  const peek = () => toks[pos];
  const next = () => {
    assert(pos < toks.length, 'Unexpected EOF in noble-ssa/0');
    return toks[pos++];
  };
  const expect = (s) => {
    const g = next();
    assert(g === s, `Expected \`${s}\`, got \`${g}\``);
  };
  const define = (name) => {
    assert(name.startsWith('%'), `SSA binding must start with %: ${name}`);
    assert(!defined.has(name), `Duplicate SSA definition: ${name}`);
    defined.add(name);
  };
  const parseOperand = () => {
    const t = next();
    if (t.startsWith('%')) return { kind: 'var', name: t };
    assert(/^-?\d+$/.test(t), `Invalid operand: ${t}`);
    const big = BigInt(t);
    return { kind: 'int', value: Number(big), big };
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
        define(dst);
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
    if (expectYield) assert(yieldOp !== null, 'Expected yield in if branch');
    return { stmts, yieldOp };
  };

  expect('fn');
  const fnName = next();
  expect('(');
  const params = [];
  while (peek() !== ')') {
    const p = next();
    define(p);
    expect(':');
    expect('i64');
    params.push(p);
    if (peek() === ',') next();
  }
  expect(')');
  expect('->');
  expect('i64');
  const body = parseBlock(false);
  assert(pos === toks.length, `Trailing tokens after function: ${toks.slice(pos).join(' ')}`);
  return { fnName, params, body };
}

function analyzeSsaFull(ast, taskId = 'check') {
  let opCount = 0;
  const opsUsed = new Set();
  const constsUsed = new Set();
  const usedVars = new Set();
  const definedLocals = new Set();
  const depthMap = new Map();
  const boolMap = new Map();
  const defIndex = new Map();
  const lastUseIndex = new Map();
  let stmtCounter = 0;

  for (const p of ast.params) {
    depthMap.set(p, 0);
    boolMap.set(p, false);
    defIndex.set(p, 0);
  }

  const recordUse = (op, idx) => {
    if (op.kind === 'var') {
      usedVars.add(op.name);
      const prev = lastUseIndex.get(op.name) ?? -1;
      if (idx > prev) lastUseIndex.set(op.name, idx);
    }
  };

  const checkOperand = (op, dmap, idx) => {
    if (op.kind === 'var') {
      assert(dmap.has(op.name), `${taskId}: undefined SSA variable ${op.name}`);
      recordUse(op, idx);
      return dmap.get(op.name);
    }
    assert(
      Number.isSafeInteger(op.value) && BigInt(op.value) === op.big && SHARED_CONST_SET.has(op.value),
      `${taskId}: constant ${op.big.toString()} outside 17-constant pool`
    );
    constsUsed.add(op.value);
    return 0;
  };

  let retDepth = null;
  function walk(stmts, dmap, bmap) {
    for (const s of stmts) {
      stmtCounter += 1;
      const curIdx = stmtCounter;
      if (s.kind === 'assign') {
        assert(SHARED_OP_SET.has(s.op) && s.op !== 'if', `${taskId}: disallowed op ${s.op}`);
        const expectedArity = s.op === 'i64.neg' ? 1 : 2;
        assert(s.args.length === expectedArity, `${taskId}: op ${s.op} arity mismatch`);
        opsUsed.add(s.op);
        opCount += 1;
        let maxD = 0;
        for (const a of s.args) maxD = Math.max(maxD, checkOperand(a, dmap, curIdx));
        dmap.set(s.dst, maxD + 1);
        bmap.set(s.dst, s.op === 'i64.lt' || s.op === 'i64.eq');
        definedLocals.add(s.dst);
        defIndex.set(s.dst, curIdx);
      } else if (s.kind === 'if') {
        opsUsed.add('if');
        opCount += 1;
        assert(
          s.cond.kind === 'var' && bmap.get(s.cond.name) === true,
          `${taskId}: if condition must be produced by i64.lt or i64.eq`
        );
        const cd = checkOperand(s.cond, dmap, curIdx);
        const td = new Map(dmap);
        const tb = new Map(bmap);
        walk(s.thenBlk.stmts, td, tb);
        stmtCounter += 1;
        const tyD = checkOperand(s.thenBlk.yieldOp, td, stmtCounter);
        const ed = new Map(dmap);
        const eb = new Map(bmap);
        walk(s.elseBlk.stmts, ed, eb);
        stmtCounter += 1;
        const eyD = checkOperand(s.elseBlk.yieldOp, ed, stmtCounter);
        dmap.set(s.dst, 1 + Math.max(cd, tyD, eyD));
        bmap.set(s.dst, false);
        definedLocals.add(s.dst);
        defIndex.set(s.dst, stmtCounter);
      } else if (s.kind === 'ret') {
        retDepth = checkOperand(s.value, dmap, curIdx);
      }
    }
  }
  walk(ast.body.stmts, depthMap, boolMap);
  assert(retDepth !== null, `${taskId}: missing ret statement`);

  const deadParams = ast.params.filter((p) => !usedVars.has(p));
  const deadLocals = [...definedLocals].filter((v) => !usedVars.has(v));

  // Exact backward SSA liveness analysis
  let peakLiveVars = 0;
  function livenessBlock(blk, liveOutAfter) {
    let live = new Set(liveOutAfter);
    if (blk.yieldOp && blk.yieldOp.kind === 'var') {
      live.add(blk.yieldOp.name);
    }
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
        for (const a of s.args) {
          if (a.kind === 'var') live.add(a.name);
        }
        peakLiveVars = Math.max(peakLiveVars, live.size);
      } else if (s.kind === 'if') {
        peakLiveVars = Math.max(peakLiveVars, live.size);
        const afterIf = new Set(live);
        afterIf.delete(s.dst);
        const liveThen = livenessBlock(s.thenBlk, afterIf);
        const liveElse = livenessBlock(s.elseBlk, afterIf);
        live = new Set([...liveThen, ...liveElse]);
        if (s.cond.kind === 'var') live.add(s.cond.name);
        peakLiveVars = Math.max(peakLiveVars, live.size);
      }
    }
    return live;
  }
  livenessBlock(ast.body, new Set());

  let maxDefUseDist = 0;
  for (const [v, uIdx] of lastUseIndex.entries()) {
    const dIdx = defIndex.get(v) ?? 0;
    if (uIdx - dIdx > maxDefUseDist) maxDefUseDist = uIdx - dIdx;
  }

  return {
    opCount,
    depth: retDepth,
    opsUsed,
    constsUsed,
    deadParams,
    deadLocals,
    peakLiveVars,
    maxDefUseDist,
  };
}

function evalSsa(ast, inputTuple, branchCov = null) {
  const env = new Map();
  for (let i = 0; i < ast.params.length; i++) {
    env.set(ast.params[i], toI64(inputTuple[i]));
  }
  const getVal = (op, e) => (op.kind === 'var' ? e.get(op.name) : toI64(op.big));
  let retVal = null;
  function exec(stmts, e) {
    for (const s of stmts) {
      if (s.kind === 'assign') {
        const vals = s.args.map((a) => getVal(a, e));
        e.set(s.dst, evalOp(s.op, vals));
      } else if (s.kind === 'if') {
        if (branchCov && !branchCov.has(s.dst)) branchCov.set(s.dst, { then: 0, else: 0 });
        const cv = getVal(s.cond, e);
        if (cv !== 0n) {
          if (branchCov) branchCov.get(s.dst).then += 1;
          const te = new Map(e);
          exec(s.thenBlk.stmts, te);
          e.set(s.dst, getVal(s.thenBlk.yieldOp, te));
        } else {
          if (branchCov) branchCov.get(s.dst).else += 1;
          const ee = new Map(e);
          exec(s.elseBlk.stmts, ee);
          e.set(s.dst, getVal(s.elseBlk.yieldOp, ee));
        }
      } else if (s.kind === 'ret') {
        retVal = getVal(s.value, e);
      }
    }
  }
  exec(ast.body.stmts, env);
  return retVal;
}

// ---------------------------------------------------------------------------
// Shared Semantic Equivalence Probe Suite (EXACT match to validate-hw44-corpus.mjs)
// ---------------------------------------------------------------------------
const SCALAR_PROBES = [
  0n, 1n, -1n, 2n, -2n, 3n, 5n, 7n, 8n, 11n, 13n, 15n, 16n, 26n, 31n, 32n,
  63n, 64n, 65n, 127n, 128n, 254n, 255n, 256n, -64n, -255n, -256n, 1024n,
  -1024n, 65536n, 0x123456n, -0x123456n,
];

function buildSharedProbes(arity) {
  const probes = [];
  for (let i = 0; i < 32; i++) {
    const row = [];
    for (let k = 0; k < arity; k++) {
      if (i === 0) row.push(0n);
      else if (i === 1) row.push(1n);
      else if (i === 2) row.push(-1n);
      else if (i === 3) row.push(64n);
      else if (i === 4) row.push(255n);
      else {
        const idx = (i * 7 + k * 11 + k * k * 3) % SCALAR_PROBES.length;
        row.push(SCALAR_PROBES[idx]);
      }
    }
    probes.push(row);
  }
  return probes;
}

const SHARED_PROBES_BY_ARITY = {};
for (let a = 1; a <= 8; ++a) SHARED_PROBES_BY_ARITY[a] = buildSharedProbes(a);

function computeSemanticSignature(ast) {
  const arity = ast.params.length;
  const probes = SHARED_PROBES_BY_ARITY[arity];
  const outs = probes.map((p) => evalSsa(ast, p, null).toString());
  return `${arity}|${outs.join(',')}`;
}

// ---------------------------------------------------------------------------
// Varied Natural-Language Verbalizer (100% Unambiguous, Multi-Style Paraphrasing)
// ---------------------------------------------------------------------------
const CONST_WORDS = {
  0: ['zero', '0'],
  1: ['one', '1', 'unity'],
  2: ['two', '2'],
  3: ['three', '3'],
  4: ['four', '4'],
  5: ['five', '5'],
  7: ['seven', '7'],
  8: ['eight', '8'],
  11: ['eleven', '11'],
  13: ['thirteen', '13'],
  16: ['sixteen', '16'],
  26: ['twenty-six', '26'],
  31: ['thirty-one', '31'],
  64: ['sixty-four', '64'],
  255: ['two hundred fifty-five', '255', 'the low-byte mask 255'],
  1024: ['one thousand twenty-four', '1024', 'one kibibyte (1024)'],
  65536: ['sixty-five thousand five hundred thirty-six', '65536', 'two to the sixteenth (65536)'],
};

function renderConst(c, style, rng) {
  const opts = CONST_WORDS[c] || [String(c)];
  if (style === 'paraphrase') return opts[0];
  if (style === 'numeric') return String(c);
  return rng.pick(opts);
}

function cleanVarName(v) {
  return v.startsWith('%') ? v.slice(1) : v;
}

const STAGE_LABELS = [
  'alpha', 'beta', 'gamma', 'delta', 'eps', 'zeta', 'eta', 'theta',
  'iota', 'kappa', 'lam', 'mu', 'nu', 'xi', 'rho', 'sigma', 'tau',
  'phi', 'chi', 'psi', 'omega', 'lane1', 'lane2', 'lane3', 'lane4',
  'mix1', 'mix2', 'mix3', 'acc1', 'acc2', 'acc3', 'guard', 'sel',
];

function verbalizeOpExpr(op, argExprs, rawArgs, style, rng) {
  const [x, y] = argExprs;
  const c1 = rawArgs[1] && rawArgs[1].kind === 'int' ? rawArgs[1].value : null;
  switch (op) {
    case 'i64.add':
      return rng.pick([
        `the wrapping sum of ${x} and ${y}`,
        `${x} increased by ${y}`,
        `adding ${y} to ${x}`,
        `${x} plus ${y}`,
      ]);
    case 'i64.sub':
      return rng.pick([
        `${x} minus ${y}`,
        `the difference obtained by subtracting ${y} from ${x}`,
        `${x} decreased by ${y}`,
      ]);
    case 'i64.mul':
      if (c1 === 2 && style !== 'numeric') return rng.pick([`twice ${x}`, `doubling ${x}`, `${x} multiplied by two`]);
      if (c1 === 3 && style !== 'numeric') return rng.pick([`three times ${x}`, `tripling ${x}`, `${x} scaled by three`]);
      return rng.pick([
        `the wrapping product of ${x} and ${y}`,
        `${x} multiplied by ${y}`,
        `${x} scaled by ${y}`,
      ]);
    case 'i64.neg':
      return rng.pick([
        `the two's-complement negation of ${x}`,
        `the additive opposite of ${x}`,
        `negating ${x}`,
      ]);
    case 'i64.xor':
      return rng.pick([
        `the bitwise exclusive-or of ${x} and ${y}`,
        `${x} combined via bitwise XOR with ${y}`,
        `toggling the bits of ${x} with ${y}`,
      ]);
    case 'i64.and':
      if (c1 === 255 && style !== 'numeric') {
        return rng.pick([
          `the lowest eight bits of ${x} (masking with two hundred fifty-five)`,
          `${x} masked with two hundred fifty-five`,
        ]);
      }
      if (c1 === 31 && style !== 'numeric') {
        return rng.pick([
          `the lowest five bits of ${x} (masking with thirty-one)`,
          `${x} masked with thirty-one`,
        ]);
      }
      if (c1 === 7 && style !== 'numeric') {
        return rng.pick([
          `the lowest three bits of ${x} (masking with seven)`,
          `${x} masked with seven`,
        ]);
      }
      return rng.pick([
        `the bitwise AND of ${x} and ${y}`,
        `${x} masked bitwise with ${y}`,
        `retaining only bits set in both ${x} and ${y}`,
      ]);
    case 'i64.or':
      return rng.pick([
        `the bitwise inclusive-or of ${x} and ${y}`,
        `the bitwise union of ${x} and ${y}`,
        `merging the set bits of ${x} with ${y}`,
      ]);
    case 'i64.shl': {
      const modClause = c1 === null ? ' (using the shift count masked modulo 64)' : '';
      return rng.pick([
        `${x} shifted left by ${y} bit positions${modClause}`,
        `displacing ${x} leftward by ${y} bits${modClause}`,
      ]);
    }
    case 'i64.shr': {
      const modClause = c1 === null ? ' (using the shift count masked modulo 64)' : '';
      return rng.pick([
        `${x} logically (unsigned) shifted right by ${y} bit positions${modClause}`,
        `an unsigned logical right shift of ${x} by ${y} bits${modClause}`,
      ]);
    }
    case 'i64.lt':
      return rng.pick([
        `the signed comparison indicator (one if ${x} is strictly less than ${y}, otherwise zero)`,
        `one when ${x} is strictly smaller than ${y} as signed integers and zero otherwise`,
      ]);
    case 'i64.eq':
      return rng.pick([
        `the equality indicator (one if ${x} equals ${y}, otherwise zero)`,
        `one when ${x} equals ${y} and zero otherwise`,
      ]);
    default:
      throw new Error(`Unknown op in verbalizer: ${op}`);
  }
}

function verbalizeCond(cmpStmt, nameMap, style, rng) {
  const renderOp = (o) =>
    o.kind === 'var' ? nameMap.get(o.name) : renderConst(o.value, style, rng);
  const lx = renderOp(cmpStmt.args[0]);
  const ly = renderOp(cmpStmt.args[1]);
  if (cmpStmt.op === 'i64.lt') {
    return rng.pick([
      `${lx} is strictly less than ${ly} (signed)`,
      `${lx} falls strictly below ${ly} under signed comparison`,
    ]);
  }
  return rng.pick([
    `${lx} equals ${ly}`,
    `${lx} is identically equal to ${ly}`,
  ]);
}

/**
 * Generates an unambiguous, natural, varied English specification directly from the
 * verified SSA AST without leaking ANY `%var`, `i64.*`, `yield`, or `ret` tokens.
 */
function generateSpecEnglishDev(ast, tier, rng) {
  const style = rng.pick(['paraphrase', 'mixed', 'mixed', 'numeric']);
  const paramNames = ast.params.map(cleanVarName);
  const paramList =
    paramNames.length === 1
      ? `a signed 64-bit integer ${paramNames[0]}`
      : `signed 64-bit integers ${paramNames.slice(0, -1).join(', ')} and ${paramNames[paramNames.length - 1]}`;

  const intro = rng.pick([
    `Given ${paramList}, perform the following 64-bit two's-complement wrapping computation:`,
    `Using 64-bit wrapping two's-complement arithmetic on ${paramList}, compute the final value as follows:`,
    `For ${paramList} (all arithmetic wrapping modulo 2^64, right shifts logical/unsigned):`,
    `Evaluate a 64-bit wrapping function of ${paramList} defined step by step:`,
  ]);

  // Identify comparison statements used exclusively as `if` conditions so we can inline them cleanly!
  const stmtUseCount = new Map();
  const cmpByDst = new Map();
  const ifConds = new Set();
  function scan(stmts) {
    for (const s of stmts) {
      if (s.kind === 'assign') {
        if (s.op === 'i64.lt' || s.op === 'i64.eq') cmpByDst.set(s.dst, s);
        for (const a of s.args) {
          if (a.kind === 'var') stmtUseCount.set(a.name, (stmtUseCount.get(a.name) || 0) + 1);
        }
      } else if (s.kind === 'if') {
        ifConds.add(s.cond.name);
        stmtUseCount.set(s.cond.name, (stmtUseCount.get(s.cond.name) || 0) + 1);
        scan(s.thenBlk.stmts);
        if (s.thenBlk.yieldOp.kind === 'var') {
          stmtUseCount.set(s.thenBlk.yieldOp.name, (stmtUseCount.get(s.thenBlk.yieldOp.name) || 0) + 1);
        }
        scan(s.elseBlk.stmts);
        if (s.elseBlk.yieldOp.kind === 'var') {
          stmtUseCount.set(s.elseBlk.yieldOp.name, (stmtUseCount.get(s.elseBlk.yieldOp.name) || 0) + 1);
        }
      } else if (s.kind === 'ret') {
        if (s.value.kind === 'var') {
          stmtUseCount.set(s.value.name, (stmtUseCount.get(s.value.name) || 0) + 1);
        }
      }
    }
  }
  scan(ast.body.stmts);

  // For T1 (1-2 ops, no if), produce a compact fluent single-sentence spec!
  if (tier === 1 && !ast.body.stmts.some((s) => s.kind === 'if')) {
    const exprMap = new Map();
    for (const p of ast.params) exprMap.set(p, cleanVarName(p));
    const renderO = (o) =>
      o.kind === 'var' ? exprMap.get(o.name) : renderConst(o.value, style, rng);
    let finalExpr = '';
    for (const s of ast.body.stmts) {
      if (s.kind === 'assign') {
        const renderedArgs = s.args.map(renderO);
        const e = verbalizeOpExpr(s.op, renderedArgs, s.args, style, rng);
        exprMap.set(s.dst, `(${e})`);
        finalExpr = e;
      } else if (s.kind === 'ret') {
        finalExpr = s.value.kind === 'var' ? exprMap.get(s.value.name).replace(/^\(|\)$/g, '') : renderO(s.value);
      }
    }
    const lead = rng.pick([
      `Given ${paramList}, compute ${finalExpr} in 64-bit wrapping two's-complement arithmetic.`,
      `For ${paramList}, produce ${finalExpr} using 64-bit two's-complement wrapping semantics.`,
      `Take ${paramList} and output ${finalExpr} (wrapping at 64 bits).`,
    ]);
    return lead;
  }

  // Multi-step verbalizer with clean prose names (avoiding any SSA syntax tokens!)
  const labelPool = rng.shuffle(STAGE_LABELS);
  let labelIdx = 0;
  const allocName = () => {
    if (labelIdx < labelPool.length) return labelPool[labelIdx++];
    return `qty${labelIdx++}`;
  };

  const nameMap = new Map();
  for (const p of ast.params) nameMap.set(p, cleanVarName(p));

  const renderOp = (o) =>
    o.kind === 'var' ? nameMap.get(o.name) : renderConst(o.value, style, rng);

  const sentences = [intro];
  const stepVerbs = ['set', 'let', 'compute', 'define', 'form'];

  function describeBranchBlock(blk) {
    const parts = [];
    for (const bs of blk.stmts) {
      if (bs.kind === 'assign') {
        if (ifConds.has(bs.dst) && stmtUseCount.get(bs.dst) === 1 && cmpByDst.has(bs.dst)) {
          continue;
        }
        const nm = allocName();
        nameMap.set(bs.dst, nm);
        const rhs = verbalizeOpExpr(bs.op, bs.args.map(renderOp), bs.args, style, rng);
        parts.push(`compute ${nm} as ${rhs}`);
      } else if (bs.kind === 'if') {
        const nm = allocName();
        nameMap.set(bs.dst, nm);
        const condText =
          cmpByDst.has(bs.cond.name) && stmtUseCount.get(bs.cond.name) === 1
            ? verbalizeCond(cmpByDst.get(bs.cond.name), nameMap, style, rng)
            : `${nameMap.get(bs.cond.name)} is nonzero`;
        const tDesc = describeBranchBlock(bs.thenBlk);
        const eDesc = describeBranchBlock(bs.elseBlk);
        parts.push(`choose ${nm} so that when ${condText}, ${tDesc}; otherwise, ${eDesc}`);
      }
    }
    const yStr = renderOp(blk.yieldOp);
    if (parts.length === 0) return `take ${yStr}`;
    return `${parts.join(', then ')}, and take ${yStr}`;
  }

  for (const s of ast.body.stmts) {
    if (s.kind === 'assign') {
      // Skip condition-only comparisons; inline them directly into the `if` sentence
      if (ifConds.has(s.dst) && stmtUseCount.get(s.dst) === 1 && cmpByDst.has(s.dst)) {
        continue;
      }
      const nm = allocName();
      nameMap.set(s.dst, nm);
      const rhs = verbalizeOpExpr(s.op, s.args.map(renderOp), s.args, style, rng);
      const verb = rng.pick(stepVerbs);
      if (verb === 'let') sentences.push(`Let ${nm} be ${rhs}.`);
      else if (verb === 'set') sentences.push(`Set ${nm} equal to ${rhs}.`);
      else if (verb === 'compute') sentences.push(`Compute ${nm} as ${rhs}.`);
      else if (verb === 'define') sentences.push(`Define ${nm} as ${rhs}.`);
      else sentences.push(`Form ${nm} as ${rhs}.`);
    } else if (s.kind === 'if') {
      const nm = allocName();
      nameMap.set(s.dst, nm);
      const condText =
        cmpByDst.has(s.cond.name) && stmtUseCount.get(s.cond.name) === 1
          ? verbalizeCond(cmpByDst.get(s.cond.name), nameMap, style, rng)
          : `${nameMap.get(s.cond.name)} is nonzero`;
      const tDesc = describeBranchBlock(s.thenBlk);
      const eDesc = describeBranchBlock(s.elseBlk);
      sentences.push(
        rng.pick([
          `Next, determine ${nm} conditionally: if ${condText}, ${tDesc}; otherwise, ${eDesc}.`,
          `Branch to obtain ${nm}: whenever ${condText}, ${tDesc}; else ${eDesc}.`,
          `Select ${nm} as follows: when ${condText}, ${tDesc}; otherwise ${eDesc}.`,
        ])
      );
    } else if (s.kind === 'ret') {
      const outName = renderOp(s.value);
      sentences.push(
        rng.pick([
          `Finally, output ${outName}.`,
          `The final answer is ${outName}.`,
          `Produce ${outName} as the function result.`,
        ])
      );
    }
  }

  return sentences.join(' ');
}

// ---------------------------------------------------------------------------
// SSA Program Builder & Tier-Specific Generators (T1..T6)
// ---------------------------------------------------------------------------
class SsaBuilder {
  constructor(fnName, params) {
    this.fnName = fnName;
    this.params = params;
    this.counter = 0;
    this.lines = [];
  }
  fresh(prefix = 'v') {
    return `%${prefix}${this.counter++}`;
  }
  emitAssign(op, args, prefix = 'v') {
    const dst = this.fresh(prefix);
    const rhs = args.map((a) => (typeof a === 'number' ? String(a) : a)).join(', ');
    this.lines.push(`  ${dst} = ${op} ${rhs}`);
    return dst;
  }
  emitIf(condVar, thenOpsFn, elseOpsFn, prefix = 'sel') {
    const dst = this.fresh(prefix);
    const thenLines = [];
    const elseLines = [];
    const subBuilder = (buf) => ({
      emitAssign: (op, args, pfx = 'b') => {
        const d = this.fresh(pfx);
        const rhs = args.map((a) => (typeof a === 'number' ? String(a) : a)).join(', ');
        buf.push(`    ${d} = ${op} ${rhs}`);
        return d;
      },
    });
    const thenYield = thenOpsFn(subBuilder(thenLines));
    const elseYield = elseOpsFn(subBuilder(elseLines));
    this.lines.push(`  ${dst} = if ${condVar} {`);
    for (const l of thenLines) this.lines.push(l);
    this.lines.push(`    yield ${thenYield}`);
    this.lines.push(`  } else {`);
    for (const l of elseLines) this.lines.push(l);
    this.lines.push(`    yield ${elseYield}`);
    this.lines.push(`  }`);
    return dst;
  }
  finish(outVar) {
    const hdr = `fn ${this.fnName}(${this.params.map((p) => `${p}: i64`).join(', ')}) -> i64 {`;
    return `${hdr}\n${this.lines.join('\n')}\n  ret ${outVar}\n}\n`;
  }
}

const BINARY_ARITH_BIT_OPS = [
  'i64.add',
  'i64.sub',
  'i64.mul',
  'i64.xor',
  'i64.and',
  'i64.or',
  'i64.shl',
  'i64.shr',
];

function isConstantValidForOp(op, c) {
  if (c === 0) return op === 'i64.lt' || op === 'i64.eq';
  if (op === 'i64.mul') return MUL_CONSTANTS.includes(c);
  if (op === 'i64.shl') return SHL_CONSTANTS.includes(c);
  if (op === 'i64.shr') return SHR_CONSTANTS.includes(c);
  return true;
}

function pickNonDegenerateConstForOp(op, rng, forcedConst = null) {
  if (forcedConst !== null && isConstantValidForOp(op, forcedConst)) return forcedConst;
  switch (op) {
    case 'i64.mul': return rng.pick(MUL_CONSTANTS);
    case 'i64.add':
    case 'i64.sub': return rng.pick(ADD_SUB_CONSTANTS);
    case 'i64.and': return rng.pick(BIT_MASK_CONSTANTS);
    case 'i64.xor':
    case 'i64.or': return rng.pick(XOR_OR_CONSTANTS);
    case 'i64.shl': return rng.pick(SHL_CONSTANTS);
    case 'i64.shr': return rng.pick(SHR_CONSTANTS);
    case 'i64.lt':
    case 'i64.eq': return rng.pick(CMP_CONSTANTS);
    default: return rng.pick(NONZERO_CONSTANTS);
  }
}

function emitRandomStep(builder, pool, rng, { allowCmp = false, preferVar = 0.55, forceVars = null } = {}) {
  const ops = allowCmp
    ? [...BINARY_ARITH_BIT_OPS, 'i64.neg', 'i64.lt', 'i64.eq']
    : [...BINARY_ARITH_BIT_OPS, 'i64.neg'];
  const op = rng.pick(ops);

  if (op === 'i64.neg') {
    const x = forceVars && forceVars.length > 0 ? forceVars[0] : rng.pick(pool);
    return builder.emitAssign('i64.neg', [x]);
  }

  let a;
  let b;
  if (forceVars && forceVars.length >= 2) {
    a = forceVars[0];
    b = forceVars[1];
  } else if (forceVars && forceVars.length === 1) {
    a = forceVars[0];
    if (pool.length > 1 && rng.chance(preferVar)) {
      const others = pool.filter((v) => v !== a);
      b = others.length > 0 ? rng.pick(others) : pickNonDegenerateConstForOp(op, rng);
    } else {
      b = pickNonDegenerateConstForOp(op, rng);
    }
  } else {
    a = rng.pick(pool);
    if (pool.length > 1 && rng.chance(preferVar)) {
      const others = pool.filter((v) => v !== a);
      b = others.length > 0 ? rng.pick(others) : pickNonDegenerateConstForOp(op, rng);
    } else {
      b = pickNonDegenerateConstForOp(op, rng);
    }
  }

  // Avoid trivial self-canceling ops (`x - x`, `x ^ x`, `x & x`, `x | x`, `x < x`, `x == x`)
  if (a === b && ['i64.sub', 'i64.xor', 'i64.and', 'i64.or', 'i64.lt', 'i64.eq'].includes(op)) {
    b = pickNonDegenerateConstForOp(op, rng);
  }
  // Occasionally put constant on left for sub/lt/eq/add/xor
  if (typeof b === 'number' && ['i64.sub', 'i64.lt'].includes(op) && rng.chance(0.25)) {
    return builder.emitAssign(op, [b, a]);
  }
  return builder.emitAssign(op, [a, b]);
}

function buildCandidateProgram(tierSpec, fnName, wantIf, rng, forcedConst = null) {
  const arity = rng.pick(tierSpec.arities);
  const paramSet = rng.pick(PARAM_NAME_SETS);
  const params = paramSet.slice(0, arity);
  const b = new SsaBuilder(fnName, params);

  const targetOps = rng.int(tierSpec.minOps, tierSpec.maxOps);

  // Special generator for Tier 6: Long-Range Live-Variable Pipelines (13..20 ops, 4..8 live vars!)
  if (tierSpec.tier === 6) {
    return buildTier6Candidate(b, params, targetOps, wantIf, rng, forcedConst);
  }

  // Tier 1: 1..2 ops
  if (tierSpec.tier === 1) {
    if (targetOps === 1) {
      if (arity === 1) {
        const op = forcedConst === 0
          ? rng.pick(['i64.lt', 'i64.eq'])
          : rng.pick([...BINARY_ARITH_BIT_OPS, 'i64.neg', 'i64.lt', 'i64.eq']);
        const out =
          op === 'i64.neg'
            ? b.emitAssign('i64.neg', [params[0]])
            : b.emitAssign(op, [params[0], pickNonDegenerateConstForOp(op, rng, forcedConst)]);
        return b.finish(out);
      } else {
        const op = rng.pick([...BINARY_ARITH_BIT_OPS, 'i64.lt', 'i64.eq']);
        const out = b.emitAssign(op, [params[0], params[1]]);
        return b.finish(out);
      }
    } else {
      // 2 ops
      if (arity === 1) {
        const v0 = emitRandomStep(b, [params[0]], rng, { allowCmp: false, preferVar: 0 });
        const op2 = forcedConst === 0
          ? rng.pick(['i64.lt', 'i64.eq'])
          : rng.pick([...BINARY_ARITH_BIT_OPS, 'i64.neg', 'i64.lt', 'i64.eq']);
        let out;
        if (op2 === 'i64.neg') out = b.emitAssign('i64.neg', [v0]);
        else if (forcedConst !== 0 && rng.chance(0.35)) out = b.emitAssign(op2, [v0, params[0]]);
        else out = b.emitAssign(op2, [v0, pickNonDegenerateConstForOp(op2, rng, forcedConst)]);
        return b.finish(out);
      } else {
        const op1 = rng.pick([...BINARY_ARITH_BIT_OPS, 'i64.neg']);
        let v0;
        if (op1 === 'i64.neg') v0 = b.emitAssign('i64.neg', [params[0]]);
        else if (rng.chance(0.5)) v0 = b.emitAssign(op1, [params[0], params[1]]);
        else v0 = b.emitAssign(op1, [params[0], pickNonDegenerateConstForOp(op1, rng, forcedConst)]);
        const op2 = rng.pick([...BINARY_ARITH_BIT_OPS, 'i64.lt', 'i64.eq']);
        const rhs = v0.includes('%v0') && b.lines[0].includes(params[1])
          ? (rng.chance(0.45) ? params[1] : pickNonDegenerateConstForOp(op2, rng))
          : params[1];
        const out = b.emitAssign(op2, [v0, rhs]);
        return b.finish(out);
      }
    }
  }

  // Tiers 2..5: Build DAG ensuring all params are used, no dead bindings, exact op count, optional structured if
  let opsLeft = targetOps;
  const unusedParams = new Set(params);
  const pool = [...params];
  const unconsumed = new Set(); // locals defined so far that haven't been used yet
  let usedForcedConst = forcedConst === null;

  const consume = (v) => {
    unusedParams.delete(v);
    unconsumed.delete(v);
  };

  const emitTracked = (op, args, targetBuilder = b) => {
    for (const a of args) {
      if (typeof a === 'string') consume(a);
    }
    const dst = targetBuilder.emitAssign(op, args);
    if (targetBuilder === b) {
      pool.push(dst);
      unconsumed.add(dst);
    }
    opsLeft -= 1;
    return dst;
  };

  // Reserve ops if we want a structured `if` (1 cmp + 1 if + 1..3 branch ops + 0..2 post ops)
  let ifReserve = 0;
  if (wantIf) {
    ifReserve = Math.min(opsLeft, rng.int(3, Math.min(6, opsLeft)));
  }
  const preOps = opsLeft - ifReserve;

  // 1. Pre-IF / straight-line DAG construction
  for (let step = 0; step < preOps; ++step) {
    const remainingTotal = opsLeft;
    const mustDrain = unusedParams.size + unconsumed.size;
    // Choose operands prioritizing unused params and unconsumed locals so nothing is dead!
    const pickPriority = () => {
      if (unusedParams.size > 0 && (rng.chance(0.65) || mustDrain >= remainingTotal)) {
        return rng.pick([...unusedParams]);
      }
      if (unconsumed.size > 0 && (rng.chance(0.75) || mustDrain >= remainingTotal)) {
        return rng.pick([...unconsumed]);
      }
      return rng.pick(pool);
    };

    const forceBinary = mustDrain > remainingTotal - 1;
    const op = forceBinary
      ? rng.pick(BINARY_ARITH_BIT_OPS)
      : rng.pick([...BINARY_ARITH_BIT_OPS, 'i64.neg']);

    if (op === 'i64.neg') {
      const x = pickPriority();
      emitTracked('i64.neg', [x]);
      continue;
    }

    const a = pickPriority();
    let arg2;
    const needSecondVar =
      (unusedParams.size + unconsumed.size - (unusedParams.has(a) || unconsumed.has(a) ? 1 : 0)) >=
      remainingTotal;

    // For i64.mul, prefer constant factors (Z3/Alive2 proves linear mul instantaneously) while still allowing var*var
    const preferVarHere = op === 'i64.mul' ? 0.18 : 0.55;
    if (!usedForcedConst && !needSecondVar && isConstantValidForOp(op, forcedConst) && rng.chance(0.5)) {
      arg2 = forcedConst;
      usedForcedConst = true;
    } else if (needSecondVar || rng.chance(preferVarHere)) {
      const cands = [
        ...[...unusedParams].filter((v) => v !== a),
        ...[...unconsumed].filter((v) => v !== a),
      ];
      if (cands.length > 0) arg2 = rng.pick(cands);
      else {
        const others = pool.filter((v) => v !== a);
        arg2 = others.length > 0 && rng.chance(preferVarHere) ? rng.pick(others) : pickNonDegenerateConstForOp(op, rng);
      }
    } else {
      arg2 = pickNonDegenerateConstForOp(op, rng);
    }

    if (a === arg2 && ['i64.sub', 'i64.xor', 'i64.and', 'i64.or'].includes(op)) {
      arg2 = pickNonDegenerateConstForOp(op, rng);
    }
    emitTracked(op, [a, arg2]);
  }

  // 2. Optional structured `if` block (with 1 cmp + 1 if + branch ops + post combine)
  if (wantIf && opsLeft >= 3) {
    const pickAny = () => {
      if (unusedParams.size > 0) return rng.pick([...unusedParams]);
      if (unconsumed.size > 0) return rng.pick([...unconsumed]);
      return rng.pick(pool);
    };
    const cmpOp = rng.chance(0.68) ? 'i64.lt' : 'i64.eq';
    const ca = pickAny();
    let cb;
    if (cmpOp === 'i64.eq') {
      cb = rng.chance(0.45) && pool.length > 1
        ? rng.pick(pool.filter((v) => v !== ca))
        : rng.pick([0, 1, 2, 3, 4, 7, 8, 16, 31, 64, 255]);
    } else {
      cb = rng.chance(0.55) && pool.length > 1
        ? rng.pick(pool.filter((v) => v !== ca))
        : rng.pick([0, 1, 4, 8, 16, 31, 64, 255]);
    }
    const condVar = emitTracked(cmpOp, [ca, cb]);
    // Unmark condVar from unconsumed since `if` consumes it immediately
    consume(condVar);

    // Budget remaining ops: 1 for `if`, some for then/else, some for post-if draining
    opsLeft -= 1; // for `if`
    const postOps = Math.min(opsLeft, Math.max(unusedParams.size + unconsumed.size > 0 ? 1 : 0, rng.int(0, Math.min(2, opsLeft))));
    const branchOpsTotal = opsLeft - postOps;
    const thenOps = branchOpsTotal > 0 ? rng.int(1, Math.max(1, Math.min(2, branchOpsTotal))) : 0;
    const elseOps = Math.max(0, branchOpsTotal - thenOps);

    const baseA = unconsumed.size > 0 ? rng.pick([...unconsumed]) : rng.pick(pool);
    const baseB = pool.filter((v) => v !== baseA)[0] || baseA;

    const selVar = b.emitIf(
      condVar,
      (tb) => {
        let cur = baseA;
        consume(cur);
        for (let k = 0; k < thenOps; ++k) {
          const op = rng.pick(['i64.add', 'i64.sub', 'i64.mul', 'i64.xor', 'i64.and', 'i64.or', 'i64.shl', 'i64.shr']);
          const rhs =
            unusedParams.size > 0
              ? (() => { const u = rng.pick([...unusedParams]); consume(u); return u; })()
              : rng.chance(0.45) && baseB !== cur
                ? (consume(baseB), baseB)
                : pickNonDegenerateConstForOp(op, rng);
          cur = tb.emitAssign(op, [cur, rhs], 't');
          opsLeft -= 1;
        }
        return cur;
      },
      (eb) => {
        let cur = rng.chance(0.5) ? baseB : baseA;
        consume(cur);
        if (elseOps === 0) {
          // Make sure else yields something distinct from then
          return cur === baseA && baseB !== baseA ? baseB : pickNonDegenerateConstForOp('i64.add', rng);
        }
        for (let k = 0; k < elseOps; ++k) {
          const op = rng.pick(['i64.sub', 'i64.add', 'i64.xor', 'i64.or', 'i64.mul', 'i64.shr']);
          const rhs =
            rng.chance(0.45) && baseA !== cur
              ? (consume(baseA), baseA)
              : pickNonDegenerateConstForOp(op, rng);
          cur = eb.emitAssign(op, [cur, rhs], 'e');
          opsLeft -= 1;
        }
        return cur;
      }
    );
    pool.push(selVar);
    unconsumed.add(selVar);

    // Drain any remaining ops/unconsumed values after `if`
    while (opsLeft > 0) {
      const op = rng.pick(['i64.add', 'i64.sub', 'i64.xor', 'i64.or', 'i64.mul', 'i64.and']);
      const a = unconsumed.size > 0 ? rng.pick([...unconsumed]) : rng.pick(pool);
      const others = [...unusedParams, ...unconsumed].filter((v) => v !== a);
      const rhs = others.length > 0 ? rng.pick(others) : pickNonDegenerateConstForOp(op, rng);
      emitTracked(op, [a, rhs]);
    }
  }

  // Final fold if multiple unconsumed locals or unused params remain (rare edge case — will be filtered if opCount overflows)
  while (unusedParams.size > 0 || unconsumed.size > 1) {
    const items = [...unconsumed, ...unusedParams];
    const a = items[0];
    const bArg = items[1] || rng.pick(pool.filter((v) => v !== a));
    const op = rng.pick(['i64.add', 'i64.sub', 'i64.xor']);
    emitTracked(op, [a, bArg]);
  }

  const finalOut = unconsumed.size === 1 ? [...unconsumed][0] : pool[pool.length - 1];
  return b.finish(finalOut);
}

/**
 * Tier 6 Generator (13..20 ops, 4..8 peak live variables, long-range recall >= 5):
 *   Stage 1 (Early Anchors): define 3..4 early SSA bindings from the 4..6 input params.
 *   Stage 2 (Middle Spine):  6..10 ops transforming working lanes (optionally with an `if`
 *                            branch) while the early anchors stay LIVE across the spine!
 *   Stage 3 (Late Recall):   recall all early anchors (now 6..16 statements away!) and
 *                            combine them with the middle spine into the final output.
 */
function buildTier6Candidate(b, params, targetOps, wantIf, rng, forcedConst) {
  let opsUsed = 0;
  let usedForcedConst = forcedConst === null;

  const emit = (op, args, pfx = 'v') => {
    opsUsed += 1;
    return b.emitAssign(op, args, pfx);
  };

  // Stage 1: Early anchor definitions (3..4 anchors, holding 4..6 live variables simultaneously!)
  const numAnchors = rng.int(3, Math.min(4, params.length));
  const anchors = [];
  const usedParams = new Set();

  for (let i = 0; i < numAnchors; ++i) {
    const p1 = params[i % params.length];
    const p2 = params[(i + 1) % params.length];
    usedParams.add(p1);
    const op = rng.pick(['i64.add', 'i64.sub', 'i64.xor', 'i64.mul', 'i64.and', 'i64.or', 'i64.shl', 'i64.shr']);
    let rhs;
    if (!usedForcedConst && i === 0 && isConstantValidForOp(op, forcedConst)) {
      rhs = forcedConst;
      usedForcedConst = true;
    } else if (rng.chance(0.55) && p1 !== p2) {
      rhs = p2;
      usedParams.add(p2);
    } else {
      rhs = pickNonDegenerateConstForOp(op, rng);
    }
    anchors.push(emit(op, [p1, rhs], 's'));
  }

  // Keep any remaining unused parameters alive as deferred anchors too!
  const deferredAnchors = [...anchors];
  for (const p of params) {
    if (!usedParams.has(p)) deferredAnchors.push(p);
  }
  // Pick 1 working channel to run through the middle spine, keeping the OTHER anchors live!
  let work = deferredAnchors.shift();
  // Also create a second live working lane so peak liveness hits 5..8 cleanly
  let lane2 = emit(
    rng.pick(['i64.xor', 'i64.add', 'i64.sub', 'i64.mul']),
    [params[0], pickNonDegenerateConstForOp('i64.add', rng)],
    'm'
  );

  // Reserve Stage 3 recall ops: we need at least `deferredAnchors.length + 1` ops at the end
  const recallOpsNeeded = deferredAnchors.length + 1; // combine lane2 + each deferred anchor
  const middleBudget = Math.max(4, targetOps - opsUsed - recallOpsNeeded);

  // Stage 2: Middle processing spine (4..11 ops, optionally with structured `if`)
  let didIf = false;
  let midLeft = middleBudget;
  while (midLeft > 0) {
    if (wantIf && !didIf && midLeft >= 4) {
      didIf = true;
      const cmpOp = rng.chance(0.7) ? 'i64.lt' : 'i64.eq';
      const cmpRhs = rng.chance(0.55) ? lane2 : rng.pick([0, 1, 8, 16, 31, 64, 255]);
      const cond = emit(cmpOp, [work, cmpRhs], 'c');
      midLeft -= 1;

      const thenCnt = rng.int(1, 2);
      const elseCnt = Math.min(2, Math.max(1, midLeft - 1 - thenCnt));
      const actualThen = Math.min(thenCnt, Math.max(1, midLeft - 2));
      const actualElse = Math.min(elseCnt, Math.max(1, midLeft - 1 - actualThen));

      opsUsed += 1; // for `if`
      midLeft -= 1;
      work = b.emitIf(
        cond,
        (tb) => {
          let cur = work;
          for (let k = 0; k < actualThen; ++k) {
            const op = rng.pick(['i64.add', 'i64.sub', 'i64.xor', 'i64.mul', 'i64.shl', 'i64.shr']);
            const rhs = k === 0 && rng.chance(0.5) ? lane2 : pickNonDegenerateConstForOp(op, rng);
            cur = tb.emitAssign(op, [cur, rhs], 't');
            opsUsed += 1;
            midLeft -= 1;
          }
          return cur;
        },
        (eb) => {
          let cur = lane2;
          for (let k = 0; k < actualElse; ++k) {
            const op = rng.pick(['i64.sub', 'i64.add', 'i64.xor', 'i64.or', 'i64.and', 'i64.shr']);
            const rhs = k === 0 && rng.chance(0.5) ? work : pickNonDegenerateConstForOp(op, rng);
            cur = eb.emitAssign(op, [cur, rhs], 'e');
            opsUsed += 1;
            midLeft -= 1;
          }
          return cur;
        }
      );
      continue;
    }

    const op = rng.pick([...BINARY_ARITH_BIT_OPS, 'i64.neg']);
    if (op === 'i64.neg') {
      if (rng.chance(0.5)) work = emit('i64.neg', [work], 'm');
      else lane2 = emit('i64.neg', [lane2], 'm');
      midLeft -= 1;
      continue;
    }
    if (rng.chance(0.55)) {
      const rhs = rng.chance(0.45) ? lane2 : pickNonDegenerateConstForOp(op, rng);
      work = emit(op, [work, rhs], 'm');
    } else {
      const rhs = rng.chance(0.45) ? work : pickNonDegenerateConstForOp(op, rng);
      lane2 = emit(op, [lane2, rhs], 'm');
    }
    midLeft -= 1;
  }

  // Stage 3: Late Recall & Recombination — recall ALL early deferred anchors!
  let acc = emit(rng.pick(['i64.add', 'i64.xor', 'i64.sub']), [work, lane2], 'r');
  for (let i = 0; i < deferredAnchors.length; ++i) {
    const anc = deferredAnchors[i];
    const op = rng.pick(['i64.add', 'i64.sub', 'i64.xor', 'i64.or', 'i64.mul']);
    acc = emit(op, [acc, anc], 'r');
  }
  // If we still have spare ops before targetOps, add 1..2 final mixing ops using an early param
  while (opsUsed < targetOps) {
    const op = rng.pick(['i64.add', 'i64.sub', 'i64.xor', 'i64.and', 'i64.shr']);
    const rhs = rng.chance(0.35) ? params[rng.int(0, params.length - 1)] : pickNonDegenerateConstForOp(op, rng);
    acc = emit(op, [acc, rhs], 'f');
  }

  return b.finish(acc);
}

// ---------------------------------------------------------------------------
// Diverse 12-Vector Safe-Integer Test Suite Picker (guarantees branch coverage!)
// ---------------------------------------------------------------------------
const BASE_INPUT_POOL = [
  0, 1, -1, 2, -2, 3, -3, 4, 5, 7, 8, -8, 11, 13, 15, 16, -16, 26, 31, 32,
  63, 64, -64, 127, 128, 255, 256, -255, 512, 1024, -1024, 4096, 65536,
];

function selectTestVectors(ast, rng) {
  const arity = ast.params.length;
  const candidateRows = [];

  // Structured deterministic seed rows
  const seeds = [
    new Array(arity).fill(0),
    new Array(arity).fill(1),
    new Array(arity).fill(-1),
    Array.from({ length: arity }, (_, k) => k + 1),
    Array.from({ length: arity }, (_, k) => (k % 2 === 0 ? 16 + k * 7 : -(8 + k * 3))),
    Array.from({ length: arity }, (_, k) => (k % 2 === 0 ? 255 - k * 13 : 31 + k * 8)),
    Array.from({ length: arity }, (_, k) => (k === 0 ? 64 : k === 1 ? 64 : k * 5)),
    Array.from({ length: arity }, (_, k) => (k === 0 ? -64 : 16 * (k + 1))),
    Array.from({ length: arity }, (_, k) => [7, 3, 15, 5, 11, 13][k % 6]),
    Array.from({ length: arity }, (_, k) => [-13, 26, -7, 31, 4, -2][k % 6]),
    Array.from({ length: arity }, (_, k) => [1024, 255, 16, 8, 3, 1][k % 6]),
    Array.from({ length: arity }, (_, k) => [31, -31, 64, -1, 255, 7][k % 6]),
  ];
  for (const r of seeds) candidateRows.push(r);

  // Additional randomized diverse rows
  for (let i = 0; i < 160; ++i) {
    const row = [];
    // Include equal-pair rows for i64.eq branch triggering!
    if (i % 7 === 0) {
      const v = rng.pick([0, 1, 2, 3, 4, 7, 8, 16, 31, 64, 255]);
      for (let k = 0; k < arity; ++k) row.push(k < 2 ? v : rng.pick(BASE_INPUT_POOL));
    } else if (i % 5 === 0) {
      // Small values to keep multiplications within JS safe integer range
      for (let k = 0; k < arity; ++k) row.push(rng.int(-16, 16));
    } else {
      for (let k = 0; k < arity; ++k) row.push(rng.pick(BASE_INPUT_POOL));
    }
    candidateRows.push(row);
  }

  // Evaluate candidates and keep only those with JS safe integer outputs
  const validRows = [];
  const seenKeys = new Set();
  for (const row of candidateRows) {
    const key = row.join(',');
    if (seenKeys.has(key)) continue;
    seenKeys.add(key);
    const cov = new Map();
    const outBig = evalSsa(ast, row, cov);
    const outNum = Number(outBig);
    if (!Number.isSafeInteger(outNum) || BigInt(outNum) !== outBig) continue;
    validRows.push({ row, outNum, cov });
  }
  if (validRows.length < 12) return null;

  // Greedily pick 12 rows ensuring every `if` node has BOTH then >= 2 and else >= 2 (or >= 1)
  const chosen = [];
  const chosenIdx = new Set();
  const aggCov = new Map();
  const addRow = (idx) => {
    chosenIdx.add(idx);
    chosen.push(validRows[idx]);
    for (const [k, c] of validRows[idx].cov.entries()) {
      if (!aggCov.has(k)) aggCov.set(k, { then: 0, else: 0 });
      aggCov.get(k).then += c.then;
      aggCov.get(k).else += c.else;
    }
  };

  // First, cover any `if` branches that need `then` or `else`
  const allIfKeys = new Set();
  for (const vr of validRows) for (const k of vr.cov.keys()) allIfKeys.add(k);

  for (const k of allIfKeys) {
    for (const dir of ['then', 'else']) {
      let count = 0;
      for (let idx = 0; idx < validRows.length && count < 2 && chosen.length < 12; ++idx) {
        if (chosenIdx.has(idx)) continue;
        const c = validRows[idx].cov.get(k);
        if (c && c[dir] > 0) {
          addRow(idx);
          count += 1;
        }
      }
    }
  }

  // Fill remaining slots up to 12 preferring diverse outputs
  const seenOuts = new Set(chosen.map((c) => c.outNum));
  for (let idx = 0; idx < validRows.length && chosen.length < 12; ++idx) {
    if (chosenIdx.has(idx)) continue;
    if (!seenOuts.has(validRows[idx].outNum)) {
      seenOuts.add(validRows[idx].outNum);
      addRow(idx);
    }
  }
  for (let idx = 0; idx < validRows.length && chosen.length < 12; ++idx) {
    if (chosenIdx.has(idx)) continue;
    addRow(idx);
  }

  if (chosen.length !== 12) return null;

  // Verify every `if` in the AST was hit in BOTH directions!
  for (const k of allIfKeys) {
    const c = aggCov.get(k);
    if (!c || c.then === 0 || c.else === 0) return null;
  }

  return {
    test_inputs: chosen.map((c) => c.row),
    expected_outputs: chosen.map((c) => c.outNum),
  };
}

/**
 * Checks that every parameter semantically affects the output and that the function
 * is non-constant across probes.
 */
function checkSemanticNonDegeneracy(ast) {
  const arity = ast.params.length;
  const probes = SHARED_PROBES_BY_ARITY[arity];
  const outs = probes.map((p) => evalSsa(ast, p, null));
  const distinctOuts = new Set(outs.map(String));
  // If top-level output is boolean (only 0/1), allow 2 distinct outputs; else require >= 6
  const isBoolTop = distinctOuts.size === 2 && distinctOuts.has('0') && distinctOuts.has('1');
  if (!isBoolTop && distinctOuts.size < 6) return false;

  // Check every parameter has real semantic sensitivity
  for (let k = 0; k < arity; ++k) {
    let sensitive = false;
    for (let i = 0; i < 16 && !sensitive; ++i) {
      const base = [...probes[i]];
      const y0 = evalSsa(ast, base, null);
      for (const alt of [base[k] + 1n, base[k] ^ 7n, -base[k] - 3n, 255n, 0n]) {
        if (alt === base[k]) continue;
        const mod = [...base];
        mod[k] = alt;
        if (evalSsa(ast, mod, null) !== y0) {
          sensitive = true;
          break;
        }
      }
    }
    if (!sensitive) return false;
  }
  return true;
}

// ---------------------------------------------------------------------------
// End-to-End Formal Verification (noble-gpu-lower + opt -O3 + Alive2 + Native)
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
  const rows = task.test_inputs
    .map((inp, idx) => {
      const vals = inp.map((x) => formatCInt64(BigInt(x)));
      const exp = formatCInt64(BigInt(task.expected_outputs[idx]));
      return `    {${vals.join(', ')}, ${exp}}`;
    })
    .join(',\n');

  return `#include <stdint.h>
#include <stdio.h>
#include <inttypes.h>

extern int64_t ${task.fn_name}(${sigArgs});

int main(void) {
  struct { int64_t ${fields}, exp; } vs[${task.test_inputs.length}] = {
${rows}
  };
  for (int i = 0; i < ${task.test_inputs.length}; ++i) {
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

async function verifyTaskEndToEnd(task, workDir, { throwOnFail = true } = {}) {
  const tag = `${task.id}_${Math.floor(Math.random() * 1e6)}`;
  const fail = (msg) => {
    if (throwOnFail) throw new Error(`ASSERTION FAILED: ${msg}`);
    return { ok: false, id: task.id, error: msg };
  };

  const lowRes = await runCmdAsync(LOWER_BIN, [], {
    input: JSON.stringify({ mode: 'lower-noble-ssa', ssa_source: task.reference_ssa }),
  });
  if (lowRes.status !== 0) {
    return fail(`${task.id}: noble-gpu-lower failed (${lowRes.status}): ${lowRes.stdout} ${lowRes.stderr}`);
  }
  const art = JSON.parse(lowRes.stdout);
  if (art.fn_name !== task.fn_name) return fail(`${task.id}: lowered fn_name=${art.fn_name} != ${task.fn_name}`);
  if (art.affine_cert?.proven_disjoint_buffers !== true) return fail(`${task.id}: affine_cert failed`);
  if (art.llvm_audit?.passed !== true) return fail(`${task.id}: llvm_audit failed`);

  const rawLl = path.join(workDir, `${tag}_raw.ll`);
  const o3Ll = path.join(workDir, `${tag}_o3.ll`);
  const objPath = path.join(workDir, `${tag}.o`);
  const cPath = path.join(workDir, `${tag}_harness.c`);
  const binPath = path.join(workDir, `${tag}_bin`);
  fs.writeFileSync(rawLl, art.llvm_x86_64_ir);

  const optRes = await runCmdAsync(`${LLVM21_BIN}/opt`, ['-passes=default<O3>', '-S', rawLl, '-o', o3Ll]);
  if (optRes.status !== 0) {
    for (const p of [rawLl, o3Ll]) { try { fs.unlinkSync(p); } catch {} }
    return fail(`${task.id}: opt -O3 failed: ${optRes.stderr}`);
  }

  const aliveRes = await runCmdAsync(
    ALIVE2_BIN,
    ['--disable-poison-input', '--disable-undef-input', rawLl, o3Ll],
    { timeoutMs: 25_000 }
  );
  const aliveSound =
    aliveRes.status === 0 &&
    aliveRes.stdout.includes('Transformation seems to be correct!') &&
    aliveRes.stdout.includes('0 incorrect transformations') &&
    aliveRes.stdout.includes('0 failed-to-prove transformations');
  if (!aliveSound) {
    for (const p of [rawLl, o3Ll]) { try { fs.unlinkSync(p); } catch {} }
    return fail(
      `${task.id}: Alive2 NOT SOUND (status=${aliveRes.status}): ${aliveRes.stdout.trim().slice(-300)}`
    );
  }

  const llcRes = await runCmdAsync(`${LLVM21_BIN}/llc`, ['-O2', '-filetype=obj', o3Ll, '-o', objPath]);
  if (llcRes.status !== 0) {
    for (const p of [rawLl, o3Ll, objPath]) { try { fs.unlinkSync(p); } catch {} }
    return fail(`${task.id}: llc -O2 failed: ${llcRes.stderr}`);
  }

  fs.writeFileSync(cPath, buildNativeHarnessC(task));
  const clangRes = await runCmdAsync(CLANG_BIN, ['-O2', cPath, objPath, '-o', binPath]);
  if (clangRes.status !== 0) {
    for (const p of [rawLl, o3Ll, objPath, cPath, binPath]) { try { fs.unlinkSync(p); } catch {} }
    return fail(`${task.id}: clang -O2 failed: ${clangRes.stderr}`);
  }

  const execRes = await runCmdAsync(binPath, [], { timeoutMs: 10_000 });
  for (const p of [rawLl, objPath, cPath, binPath]) {
    try { fs.unlinkSync(p); } catch {}
  }
  if (execRes.status !== 0) {
    try { fs.unlinkSync(o3Ll); } catch {}
    return fail(`${task.id}: native exec failed (${execRes.status}): ${execRes.stderr}`);
  }

  return {
    ok: true,
    id: task.id,
    alpha_blake3: art.alpha_normalized_blake3,
    o3Ll,
  };
}

// ---------------------------------------------------------------------------
// Synthetic Real-Alive2 CEGIS Counterexample-Repair Trace Generator (100 traces)
// ---------------------------------------------------------------------------
const OP_MUTATION_MAP = {
  'i64.add': ['i64.sub', 'i64.xor', 'i64.mul'],
  'i64.sub': ['i64.add', 'i64.xor'],
  'i64.mul': ['i64.add', 'i64.sub', 'i64.xor'],
  'i64.xor': ['i64.or', 'i64.and', 'i64.add'],
  'i64.and': ['i64.or', 'i64.xor'],
  'i64.or': ['i64.xor', 'i64.and', 'i64.add'],
  'i64.shl': ['i64.shr', 'i64.add'],
  'i64.shr': ['i64.shl', 'i64.and'],
  'i64.lt': ['i64.eq'],
  'i64.eq': ['i64.lt'],
};

const CONST_MUTATION_MAP = {
  0: [1, 2],
  1: [2, 3, 0],
  2: [3, 4, 1],
  3: [4, 5, 1],
  4: [5, 8, 2],
  5: [7, 4, 3],
  7: [8, 5, 3],
  8: [16, 4, 7],
  11: [13, 7, 8],
  13: [11, 16, 7],
  16: [8, 31, 4],
  26: [31, 16, 13],
  31: [16, 64, 7],
  64: [31, 255, 16],
  255: [31, 64, 1024],
  1024: [255, 65536, 64],
  65536: [1024, 255, 64],
};

function generateCandidateMutations(ssaSource) {
  const lines = ssaSource.split('\n');
  const mutations = [];

  for (let i = 0; i < lines.length; ++i) {
    const line = lines[i];
    // 1. Try 1-op swap
    const opM = line.match(/^(\s+%[A-Za-z0-9_]+\s*=\s*)(i64\.[a-z]+)(\s+.*)$/);
    if (opM && OP_MUTATION_MAP[opM[2]]) {
      for (const altOp of OP_MUTATION_MAP[opM[2]]) {
        const modLines = [...lines];
        modLines[i] = `${opM[1]}${altOp}${opM[3]}`;
        mutations.push({
          mutation_kind: 'op_swap',
          mutation_desc: `line ${i + 1}: ${opM[2]} -> ${altOp}`,
          buggy_ssa: modLines.join('\n'),
        });
      }
    }
    // 2. Try 1-constant swap
    if (opM) {
      const rest = opM[3];
      const constMatches = [...rest.matchAll(/(?<![%A-Za-z0-9_])(\d+)(?![A-Za-z0-9_])/g)];
      for (const cm of constMatches) {
        const origVal = Number(cm[1]);
        const alts = CONST_MUTATION_MAP[origVal];
        if (!alts) continue;
        for (const altVal of alts) {
          const newRest = rest.slice(0, cm.index) + String(altVal) + rest.slice(cm.index + cm[1].length);
          const modLines = [...lines];
          modLines[i] = `${opM[1]}${opM[2]}${newRest}`;
          mutations.push({
            mutation_kind: 'const_swap',
            mutation_desc: `line ${i + 1}: constant ${origVal} -> ${altVal}`,
            buggy_ssa: modLines.join('\n'),
          });
        }
      }
    }
  }
  return mutations;
}

function parseAlive2CexStrict(aliveStdout, task, refAst, buggyAst) {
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
  if (!matchedAny) {
    const allM = [...exampleBlock.matchAll(/i64\s+%\S+\s*=\s*#x([0-9a-fA-F]+)/g)];
    if (allM.length >= arity) {
      for (let k = 0; k < arity; ++k) inputs[k] = BigInt.asIntN(64, BigInt(`0x${allM[k][1]}`));
      matchedAny = true;
    }
  }
  if (!matchedAny) return null;
  for (let k = 0; k < arity; ++k) if (inputs[k] === null) inputs[k] = 0n;

  const srcValM = afterEx.match(/Source value:\s*#x([0-9a-fA-F]+)/);
  const tgtValM = afterEx.match(/Target value:\s*#x([0-9a-fA-F]+)/);
  if (!srcValM || !tgtValM) return null;

  const srcBig = BigInt.asIntN(64, BigInt(`0x${srcValM[1]}`));
  const tgtBig = BigInt.asIntN(64, BigInt(`0x${tgtValM[1]}`));
  const refEval = evalSsa(refAst, inputs, null);
  const bugEval = evalSsa(buggyAst, inputs, null);
  if (srcBig !== refEval || tgtBig !== bugEval || srcBig === tgtBig) return null;

  // Build concise authentic Alive2 counterexample excerpt
  const exLines = exampleBlock
    .split('\n')
    .map((l) => l.trimEnd())
    .filter((l) => l.trim().length > 0);
  const srcLine = afterEx.match(/Source value:[^\n]+/)?.[0]?.trim() || `Source value: #x${srcValM[1]} (${srcBig.toString()})`;
  const tgtLine = afterEx.match(/Target value:[^\n]+/)?.[0]?.trim() || `Target value: #x${tgtValM[1]} (${tgtBig.toString()})`;
  const cexRaw = [...exLines, srcLine, tgtLine].join('\n');

  const inputAssign = task.params.map((p, i) => `${p}=${inputs[i].toString()}`).join(', ');
  const formattedFeedback =
    `Alive2 formal equivalence verification found a counterexample:\n` +
    `  Inputs:   ${inputAssign}\n` +
    `  Expected: ${srcBig.toString()}\n` +
    `  Got:      ${tgtBig.toString()}\n` +
    `Raw Alive2 counterexample:\n${cexRaw}`;

  return {
    alive2_cex_raw: cexRaw,
    alive2_cex_parsed: {
      inputs: inputs.map((x) => x.toString()),
      expected: srcBig.toString(),
      got: tgtBig.toString(),
      formatted_feedback: formattedFeedback,
    },
  };
}

async function generateRealAlive2CegisTrace(task, refO3Path, workDir, preferConstSwap) {
  const refAst = parseSsaFunction(task.reference_ssa);
  let candidates = generateCandidateMutations(task.reference_ssa);
  if (preferConstSwap) {
    candidates.sort((a, b) => (a.mutation_kind === 'const_swap' ? -1 : 1) - (b.mutation_kind === 'const_swap' ? -1 : 1));
  } else {
    candidates.sort((a, b) => (a.mutation_kind === 'op_swap' ? -1 : 1) - (b.mutation_kind === 'op_swap' ? -1 : 1));
  }

  for (let idx = 0; idx < Math.min(candidates.length, 14); ++idx) {
    const mut = candidates[idx];
    let buggyAst;
    try {
      buggyAst = parseSsaFunction(mut.buggy_ssa);
      analyzeSsaFull(buggyAst, `${task.id}_mut${idx}`);
    } catch {
      continue;
    }

    const lowRes = await runCmdAsync(LOWER_BIN, [], {
      input: JSON.stringify({ mode: 'lower-noble-ssa', ssa_source: mut.buggy_ssa }),
      timeoutMs: 15_000,
    });
    if (lowRes.status !== 0) continue;
    const art = JSON.parse(lowRes.stdout);

    const bugRaw = path.join(workDir, `bug_${task.id}_${idx}_raw.ll`);
    const bugO3 = path.join(workDir, `bug_${task.id}_${idx}_o3.ll`);
    fs.writeFileSync(bugRaw, art.llvm_x86_64_ir);
    const optRes = await runCmdAsync(`${LLVM21_BIN}/opt`, ['-passes=default<O3>', '-S', bugRaw, '-o', bugO3]);
    try { fs.unlinkSync(bugRaw); } catch {}
    if (optRes.status !== 0) {
      try { fs.unlinkSync(bugO3); } catch {}
      continue;
    }

    const aliveRes = await runCmdAsync(
      ALIVE2_BIN,
      ['--disable-poison-input', '--disable-undef-input', '--smt-to=5000', refO3Path, bugO3],
      { timeoutMs: 12_000 }
    );
    try { fs.unlinkSync(bugO3); } catch {}

    if (
      !aliveRes.stdout.includes("Transformation doesn't verify!") &&
      !aliveRes.stdout.includes('ERROR: Value mismatch')
    ) {
      continue;
    }

    const parsed = parseAlive2CexStrict(aliveRes.stdout, task, refAst, buggyAst);
    if (!parsed) continue;

    return {
      task_id: task.id,
      tier: task.tier,
      fn_name: task.fn_name,
      params: task.params,
      spec_english_dev: task.spec_english_dev,
      mutation_kind: mut.mutation_kind,
      mutation_desc: mut.mutation_desc,
      buggy_ssa: mut.buggy_ssa,
      alive2_cex_raw: parsed.alive2_cex_raw,
      alive2_cex_parsed: parsed.alive2_cex_parsed,
      repaired_ssa: task.reference_ssa,
    };
  }

  throw new Error(`Failed to obtain real Alive2 counterexample for CEGIS trace on ${task.id}`);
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
  await Promise.all(Array.from({ length: Math.min(concurrency, items.length) }, () => worker()));
  return results;
}

function summarizeNums(arr) {
  const min = Math.min(...arr);
  const max = Math.max(...arr);
  const mean = arr.reduce((a, b) => a + b, 0) / arr.length;
  return { mean: Number(mean.toFixed(2)), min, max };
}

async function main() {
  const tStart = performance.now();
  assert(fs.existsSync(FROZEN_PATH), `Missing ${FROZEN_PATH}`);
  assert(fs.existsSync(HELDOUT_PATH), `Missing ${HELDOUT_PATH}`);
  assert(fs.existsSync(LOWER_BIN), `Missing ${LOWER_BIN}`);
  assert(fs.existsSync(`${LLVM21_BIN}/opt`), `Missing LLVM 21 opt`);
  assert(fs.existsSync(`${LLVM21_BIN}/llc`), `Missing LLVM 21 llc`);
  assert(fs.existsSync(CLANG_BIN), `Missing Clang 21`);
  assert(fs.existsSync(ALIVE2_BIN), `Missing Alive2 v21.0`);

  const frozenRaw = fs.readFileSync(FROZEN_PATH);
  const heldoutRaw = fs.readFileSync(HELDOUT_PATH);
  const frozenSha256 = crypto.createHash('sha256').update(frozenRaw).digest('hex');
  const heldoutSha256 = crypto.createHash('sha256').update(heldoutRaw).digest('hex');
  const frozenCorpus = JSON.parse(frozenRaw.toString('utf8'));
  const heldoutCorpus = JSON.parse(heldoutRaw.toString('utf8'));

  // Build forbidden semantic signature + fn_name + spec sets from BOTH eval splits (150 tasks)
  const forbiddenSigs = new Map();
  const forbiddenFnNames = new Set();
  const forbiddenSpecs = new Set();

  for (const t of frozenCorpus.tasks) {
    const ast = parseSsaFunction(t.reference_ssa);
    forbiddenSigs.set(computeSemanticSignature(ast), `frozen:${t.id}`);
    forbiddenFnNames.add(t.fn_name);
    forbiddenSpecs.add(t.spec_english);
  }
  for (const t of heldoutCorpus.tasks) {
    const ast = parseSsaFunction(t.reference_ssa);
    forbiddenSigs.set(computeSemanticSignature(ast), `heldout:${t.id}`);
    forbiddenFnNames.add(t.fn_name);
    forbiddenSpecs.add(t.spec_english_paraphrase);
  }

  const rng = makeRng(SEED);
  const tasks = [];
  const devSigs = new Map();
  const devFnNames = new Set();
  const devSpecs = new Set();
  const globalOpsUsed = new Set();
  const globalConstsUsed = new Set();

  function synthesizeOneTask(tierSpec, seqNum, wantIf, forcedConst) {
    const taskId = `D${tierSpec.tier}_${String(seqNum).padStart(2, '0')}`;
    const familyTag = FAMILY_TAGS[(tierSpec.tier * 7 + (seqNum - 1)) % FAMILY_TAGS.length];
    const fnName = `d${tierSpec.tier}_${String(seqNum).padStart(2, '0')}_${familyTag}`;
    assert(!forbiddenFnNames.has(fnName), `fnName collision: ${fnName}`);

    for (let attempt = 1; attempt <= 20_000; ++attempt) {
      let ssaSrc;
      try {
        ssaSrc = buildCandidateProgram(tierSpec, fnName, wantIf, rng, forcedConst);
      } catch {
        continue;
      }

      let ast;
      let analysis;
      try {
        ast = parseSsaFunction(ssaSrc);
        analysis = analyzeSsaFull(ast, taskId);
      } catch {
        continue;
      }

      if (analysis.deadParams.length > 0 || analysis.deadLocals.length > 0) continue;
      if (analysis.opCount < tierSpec.minOps || analysis.opCount > tierSpec.maxOps) continue;
      if (analysis.depth < tierSpec.minDepth || analysis.depth > tierSpec.maxDepth) continue;
      const hasIf = analysis.opsUsed.has('if');
      if (wantIf && !hasIf) continue;
      if (!wantIf && hasIf) continue;

      if (tierSpec.tier === 6) {
        if (analysis.peakLiveVars < tierSpec.minLiveVars || analysis.peakLiveVars > tierSpec.maxLiveVars) {
          continue;
        }
        if (analysis.maxDefUseDist < tierSpec.minDefUseDist) continue;
      }

      if (!checkSemanticNonDegeneracy(ast)) continue;

      const semSig = computeSemanticSignature(ast);
      if (forbiddenSigs.has(semSig) || devSigs.has(semSig)) continue;

      const vecs = selectTestVectors(ast, rng);
      if (!vecs) continue;

      const specEnglishDev = generateSpecEnglishDev(ast, tierSpec.tier, rng);
      if (/%[a-zA-Z0-9_]+|\bi64\.[a-z]+|\byield\b|\bret\b/.test(specEnglishDev)) continue;
      if (forbiddenSpecs.has(specEnglishDev) || devSpecs.has(specEnglishDev)) continue;

      devSigs.set(semSig, taskId);
      devFnNames.add(fnName);
      devSpecs.add(specEnglishDev);
      for (const o of analysis.opsUsed) globalOpsUsed.add(o);
      for (const c of analysis.constsUsed) globalConstsUsed.add(c);

      return {
        attempts: attempt,
        semSig,
        task: {
          id: taskId,
          tier: tierSpec.tier,
          family_tag: familyTag,
          fn_name: fnName,
          params: ast.params,
          spec_english_dev: specEnglishDev,
          reference_ssa: ssaSrc,
          ref_op_count: analysis.opCount,
          ref_depth: analysis.depth,
          peak_live_vars: analysis.peakLiveVars,
          max_def_use_distance: analysis.maxDefUseDist,
          has_structured_if: hasIf,
          ops_used: [...analysis.opsUsed].sort(),
          consts_used: [...analysis.constsUsed].sort((a, b) => a - b),
          ref_bpe_tokens_est: Math.ceil(ssaSrc.length / 3.4),
          test_inputs: vecs.test_inputs,
          expected_outputs: vecs.expected_outputs,
        },
      };
    }
    throw new Error(`Exceeded synthesis attempts on ${taskId}`);
  }

  console.log(`Generating 300 0%-overlap DEV tasks across T1..T6 (seed=0x${SEED.toString(16)})...`);
  const slotMeta = [];

  for (const tierSpec of TIER_SPECS) {
    let ifInTier = 0;
    let totalAttempts = 0;
    for (let i = 0; i < tierSpec.count; ++i) {
      const seqNum = i + 1;
      const wantIf = ifInTier < tierSpec.ifTarget && (
        tierSpec.count - i <= tierSpec.ifTarget - ifInTier || rng.chance(0.32)
      );
      const missingConsts = SHARED_CONSTANTS.filter((c) => !globalConstsUsed.has(c));
      const forcedConst = missingConsts.length > 0 && i % 2 === 0 ? missingConsts[0] : null;
      const res = synthesizeOneTask(tierSpec, seqNum, wantIf, forcedConst);
      totalAttempts += res.attempts;
      if (wantIf) ifInTier += 1;
      tasks.push(res.task);
      slotMeta.push({ tierSpec, seqNum, wantIf, semSig: res.semSig });
    }
    console.log(`  Tier ${tierSpec.tier}: generated 50/50 (${ifInTier} with if, ${totalAttempts} candidates tried)`);
  }

  // Full end-to-end formal verification of ALL 300 tasks (auto-regenerating any Alive2 Z3 timeout slot!)
  const workDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble-hw46-dev-gen-'));
  const concurrency = Math.max(4, Math.min(16, os.cpus().length));
  const verResults = new Array(tasks.length);
  let cegisTraces;

  try {
    console.log(`Verifying ALL 300/300 tasks via noble-gpu-lower + opt -O3 + Alive2 v21.0 + native x86_64 (concurrency=${concurrency})...`);
    let pendingIndices = tasks.map((_, i) => i);
    let repairPass = 0;
    while (pendingIndices.length > 0) {
      repairPass += 1;
      assert(repairPass <= 10, `Too many Alive2 regeneration passes (${repairPass})`);
      const batchRes = await mapPool(pendingIndices, concurrency, async (idx) => ({
        idx,
        ver: await verifyTaskEndToEnd(tasks[idx], workDir, { throwOnFail: false }),
      }));
      const failed = [];
      for (const { idx, ver } of batchRes) {
        if (ver.ok) {
          verResults[idx] = ver;
        } else {
          failed.push({ idx, err: ver.error });
        }
      }
      if (failed.length === 0) break;
      console.log(`  Pass ${repairPass}: ${failed.length} task(s) hit Alive2 timeout/retry; regenerating those slots cleanly...`);
      for (const { idx } of failed) {
        const meta = slotMeta[idx];
        devSigs.delete(meta.semSig);
        devSpecs.delete(tasks[idx].spec_english_dev);
        const res = synthesizeOneTask(meta.tierSpec, meta.seqNum, meta.wantIf, null);
        tasks[idx] = res.task;
        meta.semSig = res.semSig;
      }
      pendingIndices = failed.map((f) => f.idx);
    }

    // Recompute exact global op/const coverage & verify 100% invariants after any slot replacement
    globalOpsUsed.clear();
    globalConstsUsed.clear();
    const seenAlpha = new Set();
    const seenFinalSigs = new Set();
    for (let i = 0; i < tasks.length; ++i) {
      const t = tasks[i];
      const vr = verResults[i];
      assert(vr && vr.ok, `Task ${t.id} missing verified result`);
      assert(!seenAlpha.has(vr.alpha_blake3), `Duplicate alpha_blake3 on ${t.id}`);
      seenAlpha.add(vr.alpha_blake3);
      const ast = parseSsaFunction(t.reference_ssa);
      const sig = computeSemanticSignature(ast);
      assert(!forbiddenSigs.has(sig), `Overlap violation on ${t.id}`);
      assert(!seenFinalSigs.has(sig), `Intra-DEV duplicate on ${t.id}`);
      seenFinalSigs.add(sig);
      for (const o of t.ops_used) globalOpsUsed.add(o);
      for (const c of t.consts_used) globalConstsUsed.add(c);
      t.alpha_normalized_blake3 = vr.alpha_blake3;
    }
    assert(
      globalOpsUsed.size === SHARED_OPS.length,
      `Missing ops in DEV corpus: ${SHARED_OPS.filter((o) => !globalOpsUsed.has(o)).join(', ')}`
    );
    assert(
      globalConstsUsed.size === SHARED_CONSTANTS.length,
      `Missing constants in DEV corpus: ${SHARED_CONSTANTS.filter((c) => !globalConstsUsed.has(c)).join(', ')}`
    );

    const o3ById = new Map(verResults.map((vr) => [vr.id, vr.o3Ll]));

    // Select 100 stratified tasks across T1..T6 for REAL Alive2 CEGIS repair traces
    const cegisSelected = [];
    for (const tierSpec of TIER_SPECS) {
      const tierTasks = tasks.filter((t) => t.tier === tierSpec.tier);
      // Evenly spread across the 50 tasks in the tier (including both straight-line and `if` tasks!)
      for (let k = 0; k < tierSpec.cegisTarget; ++k) {
        const pickIdx = Math.floor((k * tierTasks.length) / tierSpec.cegisTarget);
        cegisSelected.push({
          task: tierTasks[pickIdx],
          preferConstSwap: k % 2 === 1,
        });
      }
    }
    assert(cegisSelected.length === 100, `Expected 100 CEGIS trace tasks, got ${cegisSelected.length}`);

    console.log(`Generating 100 REAL Alive2 v21.0 CEGIS counterexample-repair traces (concurrency=${concurrency})...`);
    cegisTraces = await mapPool(cegisSelected, concurrency, async ({ task, preferConstSwap }) =>
      generateRealAlive2CegisTrace(task, o3ById.get(task.id), workDir, preferConstSwap)
    );
  } finally {
    fs.rmSync(workDir, { recursive: true, force: true });
  }

  // Embed `cegis_repair_trace` link flag on tasks + full 100-trace array at top level
  const traceById = new Map(cegisTraces.map((tr) => [tr.task_id, tr]));
  for (const t of tasks) {
    if (traceById.has(t.id)) {
      t.cegis_repair_trace = {
        mutation_kind: traceById.get(t.id).mutation_kind,
        mutation_desc: traceById.get(t.id).mutation_desc,
        buggy_ssa: traceById.get(t.id).buggy_ssa,
        alive2_cex_raw: traceById.get(t.id).alive2_cex_raw,
        alive2_cex_parsed: traceById.get(t.id).alive2_cex_parsed,
        repaired_ssa: traceById.get(t.id).repaired_ssa,
      };
    }
  }

  const totalIfT2toT6 = tasks.filter((t) => t.tier >= 2 && t.has_structured_if).length;
  const opSwaps = cegisTraces.filter((tr) => tr.mutation_kind === 'op_swap').length;
  const constSwaps = cegisTraces.filter((tr) => tr.mutation_kind === 'const_swap').length;

  const corpusObj = {
    schema: 'noble-hw46-dev-corpus/1',
    milestone: 'GPU-HW-46B',
    description:
      '0%-overlap formally verified 300-task DEV training corpus (6 tiers x 50 tasks, including T6 13-20 ops with 4-8 live variables for recurrent-state recall testing) + 100 real Alive2 v21.0 CEGIS counterexample-repair traces.',
    generator_seed: `0x${SEED.toString(16)}`,
    overlap_proof: {
      probe_suite: '32-vector deterministic per-arity 64-bit behavioral probes',
      eval_split_a_path: 'verification/gpu-lower/crossover-corpus-100.json',
      eval_split_a_sha256: frozenSha256,
      eval_split_a_overlap_count: 0,
      eval_split_b_path: 'verification/gpu-lower/hw44-heldout-paraphrased-50.json',
      eval_split_b_sha256: heldoutSha256,
      eval_split_b_overlap_count: 0,
      intra_dev_overlap_count: 0,
    },
    verification_summary: {
      tasks_total: 300,
      noble_gpu_lower_passed: 300,
      alive2_v21_sound: 300,
      native_x86_64_bit_exact_vectors: 3600,
      native_x86_64_vectors_total: 3600,
      cegis_repair_traces_total: cegisTraces.length,
      cegis_repair_traces_op_swap: opSwaps,
      cegis_repair_traces_const_swap: constSwaps,
      structured_if_t2_to_t6: totalIfT2toT6,
      structured_if_t2_to_t6_pct: Number(((totalIfT2toT6 / 250) * 100).toFixed(1)),
      ops_covered: globalOpsUsed.size,
      constants_covered: globalConstsUsed.size,
    },
    grammar: {
      ops: SHARED_OPS,
      constants: SHARED_CONSTANTS,
    },
    tiers: TIER_SPECS.map((ts) => ({
      tier: ts.tier,
      count: ts.count,
      op_count_range: [ts.minOps, ts.maxOps],
      depth_range: [ts.minDepth, ts.maxDepth],
      ...(ts.minLiveVars ? { peak_live_vars_range: [ts.minLiveVars, ts.maxLiveVars] } : {}),
      description: ts.description,
    })),
    tasks,
    cegis_repair_traces: cegisTraces,
  };

  const outJson = `${JSON.stringify(corpusObj, null, 2)}\n`;
  fs.writeFileSync(OUT_PATH, outJson, 'utf8');
  const devSha256 = crypto.createHash('sha256').update(Buffer.from(outJson, 'utf8')).digest('hex');

  // Re-read & independent sanity pass on written JSON
  const reRead = JSON.parse(fs.readFileSync(OUT_PATH, 'utf8'));
  assert(reRead.tasks.length === 300, 'Re-read task count != 300');
  assert(reRead.cegis_repair_traces.length === 100, 'Re-read CEGIS trace count != 100');

  const elapsedSec = ((performance.now() - tStart) / 1000).toFixed(2);
  console.log('');
  console.log('=== GPU-HW-46B Formally Verified DEV Corpus Generation & Verification Report ===');
  console.log(`output_path:          ${OUT_PATH}`);
  console.log(`corpus_bytes:         ${Buffer.byteLength(outJson, 'utf8')}`);
  console.log(`dev_corpus_sha256:    ${devSha256}`);
  console.log(`split_a_sha256:       ${frozenSha256} (0/100 overlap)`);
  console.log(`split_b_sha256:       ${heldoutSha256} (0/50 overlap)`);
  console.log(`intra_dev_overlap:    0/300`);
  console.log(`grammar_coverage:     ${globalOpsUsed.size}/${SHARED_OPS.length} ops, ${globalConstsUsed.size}/${SHARED_CONSTANTS.length} constants`);
  console.log(`structured_if_T2..T6: ${totalIfT2toT6}/250 (${((totalIfT2toT6 / 250) * 100).toFixed(1)}%)`);
  console.log(`verified_tasks:       300/300 PASS (noble-gpu-lower + opt -O3 + Alive2 v21.0 SOUND + 3,600/3,600 native x86_64 bit-exact)`);
  console.log(`cegis_repair_traces:  ${cegisTraces.length}/100 REAL Alive2 v21.0 counterexamples (${opSwaps} op_swap, ${constSwaps} const_swap)`);
  console.log(`elapsed_sec:          ${elapsedSec}s (concurrency=${concurrency})`);
  console.log('');
  console.log('Per-Tier Summary:');
  console.log('Tier | Count | if | CEGIS | ref_op_count (mean / min..max) | peak_live_vars (mean / min..max) | max_def_use (mean / min..max)');
  console.log('-----|-------|----|-------|--------------------------------|----------------------------------|------------------------------');
  for (const ts of TIER_SPECS) {
    const bucket = tasks.filter((t) => t.tier === ts.tier);
    const ifCnt = bucket.filter((t) => t.has_structured_if).length;
    const cegCnt = cegisTraces.filter((tr) => tr.tier === ts.tier).length;
    const ops = summarizeNums(bucket.map((t) => t.ref_op_count));
    const liv = summarizeNums(bucket.map((t) => t.peak_live_vars));
    const dist = summarizeNums(bucket.map((t) => t.max_def_use_distance));
    console.log(
      `  T${ts.tier} |    ${String(bucket.length).padStart(2)} | ${String(ifCnt).padStart(2)} |    ${String(cegCnt).padStart(2)} | ${ops.mean.toFixed(2).padStart(5)} (${ops.min}..${ops.max})${' '.repeat(Math.max(1, 18 - `${ops.min}..${ops.max}`.length))} | ${liv.mean.toFixed(2).padStart(5)} (${liv.min}..${liv.max})${' '.repeat(Math.max(1, 20 - `${liv.min}..${liv.max}`.length))} | ${dist.mean.toFixed(2).padStart(5)} (${dist.min}..${dist.max})`
    );
  }
  console.log('');
  console.log('ALL 300/300 DEV TASKS PASSED (100% Alive2 v21.0 SOUND, 3,600/3,600 native x86_64 bit-exact, 100/100 real Alive2 CEGIS traces, 0% overlap).');
}

main().catch((err) => {
  console.error(err?.stack || String(err));
  process.exit(1);
});
