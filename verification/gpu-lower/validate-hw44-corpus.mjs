#!/usr/bin/env bun
/**
 * GPU-HW-44: Mechanical Validation Harness for the 50-Task Family-Held-Out Paraphrased
 * Benchmark Corpus (`verification/gpu-lower/hw44-heldout-paraphrased-50.json`).
 *
 * Verifies:
 * 1. Corpus schema (`noble-hw44-heldout-corpus/1`), 50 tasks, 10 families (F01..F10) x 5,
 *    10 tasks per tier (T1..T5), 1 task per (family, tier) cell, unique IDs/fn_names/specs,
 *    zero SSA syntax leaks in `spec_english_paraphrase`.
 * 2. Strict grammar & constant pool adherence (12 ops, 17 shared constants — zero leaks),
 *    exact `ref_op_count` & `ref_depth` matching tier bounds, full 12/12 op & 17/17 constant
 *    coverage, 15..20 tasks with structured `if` across T2..T5, both branches covered.
 * 3. Zero behavioral duplicates within the 50 held-out tasks AND zero behavioral duplicates
 *    against all 100 tasks in `verification/gpu-lower/crossover-corpus-100.json` on a shared
 *    32-vector per-arity 64-bit probe suite.
 * 4. For ALL 50/50 tasks:
 *    - `noble-gpu-lower` (`lower-noble-ssa`): clean lowering + affine cert + LLVM UB audit.
 *    - LLVM 21 `opt -passes=default<O3>` + Alive2 v21.0 (`--disable-poison-input --disable-undef-input`):
 *      proves `raw.ll -> o3.ll` SOUND (50/50).
 *    - LLVM 21 `llc -O2` + Clang 21 `-O2`: compiles native x86_64 binary and verifies
 *      100% bit-exact 64-bit `int64_t` match against ALL 12 `test_inputs` (600/600 vectors).
 * 5. Prints `heldout_corpus_sha256`, per-tier/per-family summaries, and a lexical-leakage
 *    comparison (fraction of reference constants/ops appearing verbatim in spec text) vs
 *    `verification/gpu-lower/crossover-corpus-100.json`.
 */

import { spawn } from 'node:child_process';
import crypto from 'node:crypto';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { performance } from 'node:perf_hooks';

const WORKSPACE = path.resolve(import.meta.dir, '../..');
const HELDOUT_PATH = path.join(WORKSPACE, 'verification/gpu-lower/hw44-heldout-paraphrased-50.json');
const FROZEN_PATH = path.join(WORKSPACE, 'verification/gpu-lower/crossover-corpus-100.json');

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

const EXPECTED_OPS = [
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
const EXPECTED_CONSTANTS = [0, 1, 2, 3, 4, 5, 7, 8, 11, 13, 16, 26, 31, 64, 255, 1024, 65536];
const OP_SET = new Set(EXPECTED_OPS);
const CONST_SET = new Set(EXPECTED_CONSTANTS);

const TIER_BOUNDS = {
  1: { minOps: 1, maxOps: 2, minDepth: 1, maxDepth: 2 },
  2: { minOps: 3, maxOps: 4, minDepth: 2, maxDepth: 3 },
  3: { minOps: 5, maxOps: 6, minDepth: 3, maxDepth: 4 },
  4: { minOps: 7, maxOps: 8, minDepth: 4, maxDepth: 5 },
  5: { minOps: 9, maxOps: 12, minDepth: 5, maxDepth: 7 },
};

const EXPECTED_FAMILIES = [
  'F01', 'F02', 'F03', 'F04', 'F05',
  'F06', 'F07', 'F08', 'F09', 'F10',
];

function assert(cond, msg) {
  if (!cond) throw new Error(`ASSERTION FAILED: ${msg}`);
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
// Independent noble-ssa/0 Parser, Grammar Checker, & 64-bit Wrapping Evaluator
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

function analyzeAndCheckSsa(ast, taskId) {
  let opCount = 0;
  const opsUsed = new Set();
  const constsUsed = new Set();
  const usedVars = new Set();
  const depthMap = new Map();
  const boolMap = new Map();
  for (const p of ast.params) {
    depthMap.set(p, 0);
    boolMap.set(p, false);
  }

  const checkOperand = (op, dmap) => {
    if (op.kind === 'var') {
      assert(dmap.has(op.name), `${taskId}: undefined SSA variable ${op.name}`);
      usedVars.add(op.name);
      return dmap.get(op.name);
    }
    assert(
      Number.isSafeInteger(op.value) && BigInt(op.value) === op.big && CONST_SET.has(op.value),
      `${taskId}: constant ${op.big.toString()} is outside the 17-constant shared pool`
    );
    constsUsed.add(op.value);
    return 0;
  };

  let retDepth = null;
  function walk(stmts, dmap, bmap) {
    for (const s of stmts) {
      if (s.kind === 'assign') {
        assert(OP_SET.has(s.op) && s.op !== 'if', `${taskId}: disallowed op ${s.op}`);
        const expectedArity = s.op === 'i64.neg' ? 1 : 2;
        assert(
          s.args.length === expectedArity,
          `${taskId}: op ${s.op} arity ${s.args.length} != ${expectedArity}`
        );
        opsUsed.add(s.op);
        opCount += 1;
        let maxD = 0;
        for (const a of s.args) maxD = Math.max(maxD, checkOperand(a, dmap));
        dmap.set(s.dst, maxD + 1);
        bmap.set(s.dst, s.op === 'i64.lt' || s.op === 'i64.eq');
      } else if (s.kind === 'if') {
        opsUsed.add('if');
        opCount += 1;
        assert(
          s.cond.kind === 'var' && bmap.get(s.cond.name) === true,
          `${taskId}: if condition must be produced by i64.lt or i64.eq`
        );
        const cd = checkOperand(s.cond, dmap);
        const td = new Map(dmap);
        const tb = new Map(bmap);
        walk(s.thenBlk.stmts, td, tb);
        const tyD = checkOperand(s.thenBlk.yieldOp, td);
        const ed = new Map(dmap);
        const eb = new Map(bmap);
        walk(s.elseBlk.stmts, ed, eb);
        const eyD = checkOperand(s.elseBlk.yieldOp, ed);
        dmap.set(s.dst, 1 + Math.max(cd, tyD, eyD));
        bmap.set(s.dst, false);
      } else if (s.kind === 'ret') {
        retDepth = checkOperand(s.value, dmap);
      }
    }
  }
  walk(ast.body.stmts, depthMap, boolMap);
  assert(retDepth !== null, `${taskId}: missing ret statement`);
  for (const p of ast.params) {
    assert(usedVars.has(p), `${taskId}: unused/dead parameter ${p}`);
  }
  return { opCount, depth: retDepth, opsUsed, constsUsed };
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
// Shared Semantic Equivalence Probe Suite (per arity 1..4)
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
      // Deterministic permutation across args ensuring equal/less/greater patterns too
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

const SHARED_PROBES_BY_ARITY = {
  1: buildSharedProbes(1),
  2: buildSharedProbes(2),
  3: buildSharedProbes(3),
  4: buildSharedProbes(4),
};

function computeSemanticSignature(ast) {
  const arity = ast.params.length;
  const probes = SHARED_PROBES_BY_ARITY[arity];
  const outs = probes.map((p) => evalSsa(ast, p, null).toString());
  return `${arity}|${outs.join(',')}`;
}

// ---------------------------------------------------------------------------
// Lexical-Leakage Comparison (verbatim constants & raw op keywords/symbols)
// ---------------------------------------------------------------------------
const VERBATIM_OP_PATTERNS = {
  'i64.add': /\s\+\s|\badd(?:ed|ing|s)?\b|\bplus\b/i,
  'i64.sub': /\s-\s|\bsub(?:tract(?:ed|ing|s)?)?\b|\bminus\b/i,
  'i64.mul': /\s\*\s|\bmul(?:tiply|tiplied|tiplying)?\b/i,
  'i64.neg': /(?:^|[\s(])-[a-zA-Z0-9]|\bneg(?:ate|ated|ation)?\b/i,
  'i64.xor': /\^|\bxor\b/i,
  'i64.and': /&|\bAND\b|\bbitwise[- ]and\b/,
  'i64.or': /\||\bOR\b|\bbitwise[- ]or\b/,
  'i64.shl': /<<|\bshl\b|\bshift(?:ed|ing)?\s+left\b/i,
  'i64.shr': />>|\bshr\b|\bshift(?:ed|ing)?\s+right\b/i,
  'i64.lt': /\s<\s|\blt\b|\bless\s+than\b/i,
  'i64.eq': /==|\beq\b|\bequals?\b/i,
  'if': /\bif\b/i,
};

function measureLexicalLeakage(tasks, specField) {
  let constTotal = 0;
  let constLeaked = 0;
  let opTotal = 0;
  let opLeaked = 0;
  let tasksWithAnyDigit = 0;

  for (const t of tasks) {
    const spec = t[specField];
    if (/\d/.test(spec)) tasksWithAnyDigit += 1;
    const ast = parseSsaFunction(t.reference_ssa);
    const { opsUsed, constsUsed } = analyzeAndCheckSsa(ast, t.id);

    for (const c of constsUsed) {
      constTotal += 1;
      const re = new RegExp(`(?<![0-9a-zA-Z_])${c}(?![0-9a-zA-Z_])`);
      if (re.test(spec)) constLeaked += 1;
    }
    for (const op of opsUsed) {
      opTotal += 1;
      if (VERBATIM_OP_PATTERNS[op].test(spec)) opLeaked += 1;
    }
  }
  return {
    constLeaked,
    constTotal,
    constRate: constTotal ? constLeaked / constTotal : 0,
    opLeaked,
    opTotal,
    opRate: opTotal ? opLeaked / opTotal : 0,
    combinedLeaked: constLeaked + opLeaked,
    combinedTotal: constTotal + opTotal,
    combinedRate: (constTotal + opTotal) ? (constLeaked + opLeaked) / (constTotal + opTotal) : 0,
    tasksWithAnyDigit,
    taskCount: tasks.length,
  };
}

// ---------------------------------------------------------------------------
// Per-Task End-to-End Lowering + Alive2 v21.0 + Native x86_64 Execution Check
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

async function verifyTaskEndToEnd(task, workDir) {
  const t0 = performance.now();
  const tag = task.id;

  // 1. Lower via noble-gpu-lower (lower-noble-ssa)
  const lowRes = await runCmdAsync(LOWER_BIN, [], {
    input: JSON.stringify({ mode: 'lower-noble-ssa', ssa_source: task.reference_ssa }),
  });
  assert(
    lowRes.status === 0,
    `${tag}: noble-gpu-lower failed (${lowRes.status}): ${lowRes.stdout} ${lowRes.stderr}`
  );
  const art = JSON.parse(lowRes.stdout);
  assert(art.fn_name === task.fn_name, `${tag}: lowered fn_name=${art.fn_name} != ${task.fn_name}`);
  assert(art.affine_cert?.proven_disjoint_buffers === true, `${tag}: affine_cert failed`);
  assert(art.llvm_audit?.passed === true, `${tag}: llvm_audit failed`);

  const rawLl = path.join(workDir, `${tag}_raw.ll`);
  const o3Ll = path.join(workDir, `${tag}_o3.ll`);
  const objPath = path.join(workDir, `${tag}.o`);
  const cPath = path.join(workDir, `${tag}_harness.c`);
  const binPath = path.join(workDir, `${tag}_bin`);
  fs.writeFileSync(rawLl, art.llvm_x86_64_ir);

  // 2. Optimize via LLVM 21 opt -passes=default<O3>
  const optRes = await runCmdAsync(`${LLVM21_BIN}/opt`, [
    '-passes=default<O3>',
    '-S',
    rawLl,
    '-o',
    o3Ll,
  ]);
  assert(optRes.status === 0, `${tag}: opt -O3 failed: ${optRes.stderr}`);

  // 3. Formal Alive2 v21.0 equivalence check raw.ll -> o3.ll
  const aliveRes = await runCmdAsync(
    ALIVE2_BIN,
    ['--disable-poison-input', '--disable-undef-input', rawLl, o3Ll],
    { timeoutMs: 30_000 }
  );
  const aliveSound =
    aliveRes.status === 0 &&
    aliveRes.stdout.includes('Transformation seems to be correct!') &&
    aliveRes.stdout.includes('0 incorrect transformations') &&
    aliveRes.stdout.includes('0 failed-to-prove transformations');
  assert(
    aliveSound,
    `${tag}: Alive2 NOT SOUND (status=${aliveRes.status}): ${aliveRes.stdout.trim().slice(0, 400)} ${aliveRes.stderr.trim().slice(0, 200)}`
  );

  // 4. Native compilation via llc -O2 + clang -O2 & bit-exact execution on all 12 test vectors
  const llcRes = await runCmdAsync(`${LLVM21_BIN}/llc`, [
    '-O2',
    '-filetype=obj',
    o3Ll,
    '-o',
    objPath,
  ]);
  assert(llcRes.status === 0, `${tag}: llc -O2 failed: ${llcRes.stderr}`);

  fs.writeFileSync(cPath, buildNativeHarnessC(task));
  const clangRes = await runCmdAsync(CLANG_BIN, ['-O2', cPath, objPath, '-o', binPath]);
  assert(clangRes.status === 0, `${tag}: clang -O2 failed: ${clangRes.stderr}`);

  const execRes = await runCmdAsync(binPath, [], { timeoutMs: 10_000 });
  assert(
    execRes.status === 0,
    `${tag}: native execution failed (${execRes.status}): ${execRes.stderr}`
  );

  return {
    id: task.id,
    tier: task.tier,
    family_id: task.family_id,
    elapsed_ms: Number((performance.now() - t0).toFixed(1)),
    alpha_blake3: art.alpha_normalized_blake3,
  };
}

function summarizeNums(arr) {
  const min = Math.min(...arr);
  const max = Math.max(...arr);
  const mean = arr.reduce((a, b) => a + b, 0) / arr.length;
  return { mean: Number(mean.toFixed(2)), min, max };
}

async function main() {
  const tStart = performance.now();
  assert(fs.existsSync(HELDOUT_PATH), `Held-out corpus file not found: ${HELDOUT_PATH}`);
  assert(fs.existsSync(FROZEN_PATH), `Frozen corpus file not found: ${FROZEN_PATH}`);
  assert(fs.existsSync(LOWER_BIN), `noble-gpu-lower not found: ${LOWER_BIN}`);
  assert(fs.existsSync(`${LLVM21_BIN}/opt`), `LLVM 21 opt not found in ${LLVM21_BIN}`);
  assert(fs.existsSync(`${LLVM21_BIN}/llc`), `LLVM 21 llc not found in ${LLVM21_BIN}`);
  assert(fs.existsSync(CLANG_BIN), `Clang 21 not found: ${CLANG_BIN}`);
  assert(fs.existsSync(ALIVE2_BIN), `Alive2 v21.0 not found: ${ALIVE2_BIN}`);

  const rawBytes = fs.readFileSync(HELDOUT_PATH);
  const heldoutSha256 = crypto.createHash('sha256').update(rawBytes).digest('hex');
  const corpus = JSON.parse(rawBytes.toString('utf8'));
  const frozenCorpus = JSON.parse(fs.readFileSync(FROZEN_PATH, 'utf8'));

  // Schema & grammar checks
  assert(
    corpus.schema === 'noble-hw44-heldout-corpus/1',
    `Unexpected schema: ${corpus.schema}`
  );
  assert(
    JSON.stringify(corpus.grammar?.ops) === JSON.stringify(EXPECTED_OPS),
    'corpus.grammar.ops does not match required 12-op shared grammar'
  );
  assert(
    JSON.stringify(corpus.grammar?.constants) === JSON.stringify(EXPECTED_CONSTANTS),
    'corpus.grammar.constants does not match required 17-constant shared pool'
  );
  assert(Array.isArray(corpus.tasks), 'corpus.tasks must be an array');
  assert(corpus.tasks.length === 50, `Expected exactly 50 tasks, got ${corpus.tasks.length}`);

  // Precompute semantic signatures & fn_names from crossover-corpus-100.json
  const frozenSigMap = new Map();
  const frozenFnNames = new Set();
  for (const ft of frozenCorpus.tasks) {
    frozenFnNames.add(ft.fn_name);
    const fast = parseSsaFunction(ft.reference_ssa);
    const sig = computeSemanticSignature(fast);
    frozenSigMap.set(sig, ft.id);
  }

  const tierBuckets = { 1: [], 2: [], 3: [], 4: [], 5: [] };
  const familyBuckets = Object.fromEntries(EXPECTED_FAMILIES.map((f) => [f, []]));
  const familyNameById = new Map();
  const seenFamilyTierCells = new Set();
  const seenIds = new Set();
  const seenFns = new Set();
  const seenSpecs = new Set();
  const seenHeldoutSigs = new Map();
  const globalOpsUsed = new Set();
  const globalConstsUsed = new Set();
  let tasksWithIf = 0;

  for (const task of corpus.tasks) {
    assert(typeof task.id === 'string' && /^H[1-5]_(0[1-9]|10)$/.test(task.id), `Bad id: ${task.id}`);
    assert(!seenIds.has(task.id), `Duplicate id: ${task.id}`);
    seenIds.add(task.id);

    assert(Number.isInteger(task.tier) && task.tier >= 1 && task.tier <= 5, `Bad tier on ${task.id}`);
    assert(task.id.startsWith(`H${task.tier}_`), `ID/tier mismatch on ${task.id}`);
    tierBuckets[task.tier].push(task);

    assert(
      typeof task.family_id === 'string' && EXPECTED_FAMILIES.includes(task.family_id),
      `Bad family_id on ${task.id}: ${task.family_id}`
    );
    assert(typeof task.family_name === 'string' && task.family_name.length >= 5, `Bad family_name on ${task.id}`);
    if (familyNameById.has(task.family_id)) {
      assert(
        familyNameById.get(task.family_id) === task.family_name,
        `Inconsistent family_name for ${task.family_id}: ${task.family_name}`
      );
    } else {
      familyNameById.set(task.family_id, task.family_name);
    }
    familyBuckets[task.family_id].push(task);

    const cell = `${task.family_id}:T${task.tier}`;
    assert(!seenFamilyTierCells.has(cell), `Duplicate (family, tier) cell ${cell} on ${task.id}`);
    seenFamilyTierCells.add(cell);

    assert(typeof task.fn_name === 'string' && /^[a-zA-Z_][a-zA-Z0-9_]*$/.test(task.fn_name), `Bad fn_name on ${task.id}`);
    assert(!seenFns.has(task.fn_name), `Duplicate fn_name: ${task.fn_name}`);
    assert(!frozenFnNames.has(task.fn_name), `fn_name collides with crossover-corpus-100: ${task.fn_name}`);
    seenFns.add(task.fn_name);

    assert(
      typeof task.spec_english_paraphrase === 'string' && task.spec_english_paraphrase.length >= 20,
      `Bad spec_english_paraphrase on ${task.id}`
    );
    assert(!seenSpecs.has(task.spec_english_paraphrase), `Duplicate spec_english_paraphrase on ${task.id}`);
    seenSpecs.add(task.spec_english_paraphrase);
    assert(
      !/%[a-zA-Z0-9_]+|\bi64\.[a-z]+|\byield\b|\bret\b/.test(task.spec_english_paraphrase),
      `SSA syntax leaked into spec_english_paraphrase on ${task.id}: ${task.spec_english_paraphrase}`
    );

    assert(Array.isArray(task.params) && task.params.length >= 1 && task.params.length <= 4, `Bad params on ${task.id}`);
    assert(typeof task.reference_ssa === 'string', `Missing reference_ssa on ${task.id}`);

    const ast = parseSsaFunction(task.reference_ssa);
    assert(ast.fnName === task.fn_name, `${task.id}: SSA fn_name mismatch`);
    assert(
      JSON.stringify(ast.params) === JSON.stringify(task.params),
      `${task.id}: SSA params mismatch`
    );

    const { opCount, depth, opsUsed, constsUsed } = analyzeAndCheckSsa(ast, task.id);
    assert(opCount === task.ref_op_count, `${task.id}: ref_op_count=${task.ref_op_count} != parsed ${opCount}`);
    assert(depth === task.ref_depth, `${task.id}: ref_depth=${task.ref_depth} != parsed ${depth}`);
    const tb = TIER_BOUNDS[task.tier];
    assert(
      opCount >= tb.minOps && opCount <= tb.maxOps,
      `${task.id}: opCount=${opCount} outside tier ${task.tier} range [${tb.minOps}, ${tb.maxOps}]`
    );
    assert(
      depth >= tb.minDepth && depth <= tb.maxDepth,
      `${task.id}: depth=${depth} outside tier ${task.tier} range [${tb.minDepth}, ${tb.maxDepth}]`
    );
    if (opsUsed.has('if')) {
      assert(task.tier >= 2, `${task.id}: structured if should be in T2..T5`);
      tasksWithIf += 1;
    }
    for (const o of opsUsed) globalOpsUsed.add(o);
    for (const c of constsUsed) globalConstsUsed.add(c);

    assert(Array.isArray(task.test_inputs) && task.test_inputs.length === 12, `${task.id}: expected 12 test_inputs`);
    assert(Array.isArray(task.expected_outputs) && task.expected_outputs.length === 12, `${task.id}: expected 12 expected_outputs`);

    const branchCov = new Map();
    for (let i = 0; i < 12; i++) {
      const inp = task.test_inputs[i];
      assert(Array.isArray(inp) && inp.length === task.params.length, `${task.id}: input ${i} arity mismatch`);
      for (const v of inp) {
        assert(typeof v === 'number' && Number.isSafeInteger(v), `${task.id}: input ${i} non-safe integer: ${v}`);
      }
      const expRaw = task.expected_outputs[i];
      assert(
        typeof expRaw === 'number' && Number.isSafeInteger(expRaw),
        `${task.id}: expected_output ${i} non-safe integer: ${expRaw}`
      );
      const got = evalSsa(ast, inp, branchCov);
      const exp = BigInt.asIntN(64, BigInt(expRaw));
      assert(
        got === exp,
        `${task.id}: evaluator mismatch on input ${i}: eval=${got} vs expected=${exp}`
      );
    }
    for (const [ifVar, cov] of branchCov.entries()) {
      assert(
        cov.then > 0 && cov.else > 0,
        `${task.id}: branch ${ifVar} not covered in both directions (then=${cov.then}, else=${cov.else})`
      );
    }

    // Check behavioral uniqueness on shared 32-vector per-arity probe suite
    const semSig = computeSemanticSignature(ast);
    assert(
      !seenHeldoutSigs.has(semSig),
      `${task.id}: behavioral duplicate of held-out task ${seenHeldoutSigs.get(semSig)}`
    );
    assert(
      !frozenSigMap.has(semSig),
      `${task.id}: behavioral duplicate of frozen corpus task ${frozenSigMap.get(semSig)}`
    );
    seenHeldoutSigs.set(semSig, task.id);
  }

  for (let tier = 1; tier <= 5; tier++) {
    assert(
      tierBuckets[tier].length === 10,
      `Tier ${tier} must have exactly 10 tasks, got ${tierBuckets[tier].length}`
    );
  }
  for (const fam of EXPECTED_FAMILIES) {
    assert(
      familyBuckets[fam].length === 5,
      `Family ${fam} must have exactly 5 tasks, got ${familyBuckets[fam].length}`
    );
  }
  assert(
    tasksWithIf >= 15 && tasksWithIf <= 20,
    `Expected 15..20 tasks with structured if across T2..T5, got ${tasksWithIf}`
  );
  assert(
    globalOpsUsed.size === EXPECTED_OPS.length,
    `Expected all ${EXPECTED_OPS.length} ops covered, got ${globalOpsUsed.size}`
  );
  assert(
    globalConstsUsed.size === EXPECTED_CONSTANTS.length,
    `Expected all ${EXPECTED_CONSTANTS.length} constants covered, got ${globalConstsUsed.size}`
  );

  // Measure lexical leakage vs crossover-corpus-100.json
  const heldoutLeak = measureLexicalLeakage(corpus.tasks, 'spec_english_paraphrase');
  const frozenLeak = measureLexicalLeakage(frozenCorpus.tasks, 'spec_english');

  // Run full compiler + Alive2 v21.0 + native x86_64 execution verification across all 50 tasks
  const workDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble-hw44-corpus-val-'));
  const concurrency = Math.max(2, Math.min(8, os.cpus().length));
  const results = new Array(corpus.tasks.length);
  let nextIdx = 0;

  try {
    async function worker() {
      while (true) {
        const idx = nextIdx++;
        if (idx >= corpus.tasks.length) break;
        results[idx] = await verifyTaskEndToEnd(corpus.tasks[idx], workDir);
      }
    }
    await Promise.all(Array.from({ length: concurrency }, () => worker()));
  } finally {
    fs.rmSync(workDir, { recursive: true, force: true });
  }

  const elapsedSec = ((performance.now() - tStart) / 1000).toFixed(2);
  console.log('=== GPU-HW-44 Held-Out Paraphrased Corpus Validation Report ===');
  console.log(`corpus_path:          ${HELDOUT_PATH}`);
  console.log(`corpus_bytes:         ${rawBytes.length}`);
  console.log(`heldout_corpus_sha256: ${heldoutSha256}`);
  console.log(`schema:               ${corpus.schema}`);
  console.log(`families:             ${EXPECTED_FAMILIES.length} x 5 tasks (50/50 unique family x tier cells)`);
  console.log(`structured_if_tasks:  ${tasksWithIf}/50 (all branches covered in both directions)`);
  console.log(`grammar_ops:          ${globalOpsUsed.size}/${EXPECTED_OPS.length} covered`);
  console.log(`constant_pool:        ${globalConstsUsed.size}/${EXPECTED_CONSTANTS.length} covered`);
  console.log(`duplicate_check:      0 intra-heldout duplicates, 0 duplicates vs crossover-corpus-100 (32-vector shared probe)`);
  console.log(`verified_tasks:       ${results.length}/50 PASS (lower-noble-ssa + opt -O3 + Alive2 v21.0 SOUND + llc -O2 + clang -O2 600/600 vectors)`);
  console.log(`elapsed_sec:          ${elapsedSec}s (concurrency=${concurrency})`);
  console.log('');
  console.log('Lexical-Leakage Comparison (verbatim reference constants & raw op tokens in spec text):');
  console.log(`  crossover-corpus-100 (spec_english):`);
  console.log(`    constants verbatim: ${frozenLeak.constLeaked}/${frozenLeak.constTotal} (${(frozenLeak.constRate * 100).toFixed(1)}%)`);
  console.log(`    ops verbatim:       ${frozenLeak.opLeaked}/${frozenLeak.opTotal} (${(frozenLeak.opRate * 100).toFixed(1)}%)`);
  console.log(`    combined verbatim:  ${frozenLeak.combinedLeaked}/${frozenLeak.combinedTotal} (${(frozenLeak.combinedRate * 100).toFixed(1)}%)`);
  console.log(`    specs with digits:  ${frozenLeak.tasksWithAnyDigit}/${frozenLeak.taskCount} (${((frozenLeak.tasksWithAnyDigit / frozenLeak.taskCount) * 100).toFixed(1)}%)`);
  console.log(`  hw44-heldout-paraphrased-50 (spec_english_paraphrase):`);
  console.log(`    constants verbatim: ${heldoutLeak.constLeaked}/${heldoutLeak.constTotal} (${(heldoutLeak.constRate * 100).toFixed(1)}%)`);
  console.log(`    ops verbatim:       ${heldoutLeak.opLeaked}/${heldoutLeak.opTotal} (${(heldoutLeak.opRate * 100).toFixed(1)}%)`);
  console.log(`    combined verbatim:  ${heldoutLeak.combinedLeaked}/${heldoutLeak.combinedTotal} (${(heldoutLeak.combinedRate * 100).toFixed(1)}%)`);
  console.log(`    specs with digits:  ${heldoutLeak.tasksWithAnyDigit}/${heldoutLeak.taskCount} (${((heldoutLeak.tasksWithAnyDigit / heldoutLeak.taskCount) * 100).toFixed(1)}%)`);
  console.log('');
  console.log('Per-Tier Summary:');
  console.log('Tier | Count | if | ref_op_count (mean / min..max) | ref_depth (mean / min..max) | params (mean / min..max)');
  console.log('-----|-------|----|--------------------------------|-----------------------------|-------------------------');
  for (let tier = 1; tier <= 5; tier++) {
    const ts = tierBuckets[tier];
    const ifCnt = ts.filter((x) => x.reference_ssa.includes('= if ')).length;
    const ops = summarizeNums(ts.map((x) => x.ref_op_count));
    const dep = summarizeNums(ts.map((x) => x.ref_depth));
    const par = summarizeNums(ts.map((x) => x.params.length));
    console.log(
      `  T${tier} |    ${String(ts.length).padStart(2)} | ${String(ifCnt).padStart(2)} | ${String(ops.mean.toFixed(2)).padStart(5)} (${ops.min}..${ops.max})${' '.repeat(18 - `${ops.min}..${ops.max}`.length)} | ${String(dep.mean.toFixed(2)).padStart(5)} (${dep.min}..${dep.max})${' '.repeat(15 - `${dep.min}..${dep.max}`.length)} | ${String(par.mean.toFixed(2)).padStart(4)} (${par.min}..${par.max})`
    );
  }
  console.log('');
  console.log('Per-Family Summary:');
  for (const fam of EXPECTED_FAMILIES) {
    const fsTasks = familyBuckets[fam];
    const ifCnt = fsTasks.filter((x) => x.reference_ssa.includes('= if ')).length;
    console.log(`  ${fam} (${familyNameById.get(fam)}): ${fsTasks.length} tasks (T1..T5), ${ifCnt} with if`);
  }
  console.log('');
  console.log('ALL 50/50 TASKS PASSED (100% Alive2 v21.0 SOUND, 600/600 native x86_64 bit-exact).');
}

main().catch((err) => {
  console.error(err?.stack || String(err));
  process.exit(1);
});
