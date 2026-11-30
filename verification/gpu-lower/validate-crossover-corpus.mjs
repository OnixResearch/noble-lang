#!/usr/bin/env bun
/**
 * GPU-HW-43B: Mechanical Validation Harness for the Pre-Registered Stratified 100-Task
 * Enumeration Crossover Corpus (`verification/gpu-lower/crossover-corpus-100.json`).
 *
 * Verifies:
 * 1. Corpus structure, stratification (exactly 100 tasks, 20 per tier 1..5), unique IDs,
 *    unique `fn_name`s, unique pure-math `spec_english` (zero SSA hints), unique semantics.
 * 2. Strict grammar & constant pool adherence (12 ops, 17 shared constants — zero leaks),
 *    exact `ref_op_count` & `ref_depth` matching tier bounds, full op/constant/branch coverage.
 * 3. For ALL 100/100 tasks:
 *    - `noble-gpu-lower` (`lower-noble-ssa`): clean lowering + affine cert + LLVM UB audit.
 *    - LLVM 21 `opt -passes=default<O3>` + Alive2 v21.0 (`--disable-poison-input --disable-undef-input`):
 *      proves `raw.ll -> o3.ll` SOUND (100/100).
 *    - LLVM 21 `llc -O2` + Clang 21 `-O2`: compiles native x86_64 binary and verifies
 *      100% bit-exact 64-bit `int64_t` match against ALL 12 `test_inputs` (1,200/1,200 vectors).
 * 4. Prints `corpus_sha256` and per-tier statistics.
 */

import { spawn } from 'node:child_process';
import crypto from 'node:crypto';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { performance } from 'node:perf_hooks';

const WORKSPACE = path.resolve(import.meta.dir, '../..');
const CORPUS_PATH = path.join(WORKSPACE, 'verification/gpu-lower/crossover-corpus-100.json');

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

function evalSsa(ast, inputTuple, branchCov) {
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
        if (!branchCov.has(s.dst)) branchCov.set(s.dst, { then: 0, else: 0 });
        const cv = getVal(s.cond, e);
        if (cv !== 0n) {
          branchCov.get(s.dst).then += 1;
          const te = new Map(e);
          exec(s.thenBlk.stmts, te);
          e.set(s.dst, getVal(s.thenBlk.yieldOp, te));
        } else {
          branchCov.get(s.dst).else += 1;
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
  assert(fs.existsSync(CORPUS_PATH), `Corpus file not found: ${CORPUS_PATH}`);
  assert(fs.existsSync(LOWER_BIN), `noble-gpu-lower not found: ${LOWER_BIN}`);
  assert(fs.existsSync(`${LLVM21_BIN}/opt`), `LLVM 21 opt not found in ${LLVM21_BIN}`);
  assert(fs.existsSync(`${LLVM21_BIN}/llc`), `LLVM 21 llc not found in ${LLVM21_BIN}`);
  assert(fs.existsSync(CLANG_BIN), `Clang 21 not found: ${CLANG_BIN}`);
  assert(fs.existsSync(ALIVE2_BIN), `Alive2 v21.0 not found: ${ALIVE2_BIN}`);

  const rawBytes = fs.readFileSync(CORPUS_PATH);
  const corpusSha256 = crypto.createHash('sha256').update(rawBytes).digest('hex');
  const corpus = JSON.parse(rawBytes.toString('utf8'));

  // Grammar metadata checks
  assert(
    JSON.stringify(corpus.grammar?.ops) === JSON.stringify(EXPECTED_OPS),
    'corpus.grammar.ops does not match required 12-op shared grammar'
  );
  assert(
    JSON.stringify(corpus.grammar?.constants) === JSON.stringify(EXPECTED_CONSTANTS),
    'corpus.grammar.constants does not match required 17-constant shared pool'
  );
  assert(Array.isArray(corpus.tasks), 'corpus.tasks must be an array');
  assert(corpus.tasks.length === 100, `Expected exactly 100 tasks, got ${corpus.tasks.length}`);

  const tierBuckets = { 1: [], 2: [], 3: [], 4: [], 5: [] };
  const seenIds = new Set();
  const seenFns = new Set();
  const seenSpecs = new Set();
  const seenBehaviors = new Set();
  const globalOpsUsed = new Set();
  const globalConstsUsed = new Set();

  for (const task of corpus.tasks) {
    assert(typeof task.id === 'string' && /^T[1-5]_(0[1-9]|1[0-9]|20)$/.test(task.id), `Bad id: ${task.id}`);
    assert(!seenIds.has(task.id), `Duplicate id: ${task.id}`);
    seenIds.add(task.id);

    assert(Number.isInteger(task.tier) && task.tier >= 1 && task.tier <= 5, `Bad tier on ${task.id}`);
    assert(task.id.startsWith(`T${task.tier}_`), `ID/tier mismatch on ${task.id}`);
    tierBuckets[task.tier].push(task);

    assert(typeof task.fn_name === 'string' && /^[a-zA-Z_][a-zA-Z0-9_]*$/.test(task.fn_name), `Bad fn_name on ${task.id}`);
    assert(!seenFns.has(task.fn_name), `Duplicate fn_name: ${task.fn_name}`);
    seenFns.add(task.fn_name);

    assert(typeof task.spec_english === 'string' && task.spec_english.length >= 15, `Bad spec_english on ${task.id}`);
    assert(!seenSpecs.has(task.spec_english), `Duplicate spec_english on ${task.id}`);
    seenSpecs.add(task.spec_english);
    assert(
      !/%[a-zA-Z0-9_]+|\bi64\.[a-z]+|\byield\b|\bret\b/.test(task.spec_english),
      `SSA syntax leaked into spec_english on ${task.id}: ${task.spec_english}`
    );

    assert(Array.isArray(task.params) && task.params.length >= 1 && task.params.length <= 4, `Bad params on ${task.id}`);
    assert(typeof task.reference_ssa === 'string', `Missing reference_ssa on ${task.id}`);
    assert(Number.isInteger(task.ref_bpe_tokens_est) && task.ref_bpe_tokens_est > 0, `Bad ref_bpe_tokens_est on ${task.id}`);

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
    for (const o of opsUsed) globalOpsUsed.add(o);
    for (const c of constsUsed) globalConstsUsed.add(c);

    assert(Array.isArray(task.test_inputs) && task.test_inputs.length === 12, `${task.id}: expected 12 test_inputs`);
    assert(Array.isArray(task.expected_outputs) && task.expected_outputs.length === 12, `${task.id}: expected 12 expected_outputs`);

    const branchCov = new Map();
    const outSigs = [];
    for (let i = 0; i < 12; i++) {
      const inp = task.test_inputs[i];
      assert(Array.isArray(inp) && inp.length === task.params.length, `${task.id}: input ${i} arity mismatch`);
      const got = evalSsa(ast, inp, branchCov);
      const exp = BigInt.asIntN(64, BigInt(task.expected_outputs[i]));
      assert(
        got === exp,
        `${task.id}: evaluator mismatch on input ${i}: eval=${got} vs expected=${exp}`
      );
      outSigs.push(exp.toString());
    }
    for (const [ifVar, cov] of branchCov.entries()) {
      assert(
        cov.then > 0 && cov.else > 0,
        `${task.id}: branch ${ifVar} not covered in both directions (then=${cov.then}, else=${cov.else})`
      );
    }
    const behKey = `${task.params.length}|${outSigs.join(',')}`;
    assert(!seenBehaviors.has(behKey), `${task.id}: duplicate mathematical behavior`);
    seenBehaviors.add(behKey);
  }

  for (let tier = 1; tier <= 5; tier++) {
    assert(
      tierBuckets[tier].length === 20,
      `Tier ${tier} must have exactly 20 tasks, got ${tierBuckets[tier].length}`
    );
  }
  assert(
    globalOpsUsed.size === EXPECTED_OPS.length,
    `Expected all ${EXPECTED_OPS.length} ops covered, got ${globalOpsUsed.size}`
  );
  assert(
    globalConstsUsed.size === EXPECTED_CONSTANTS.length,
    `Expected all ${EXPECTED_CONSTANTS.length} constants covered, got ${globalConstsUsed.size}`
  );

  // Run full compiler + Alive2 v21.0 + native x86_64 execution verification across all 100 tasks
  const workDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble-crossover-corpus-val-'));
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
  console.log('=== GPU-HW-43B Crossover Corpus Validation Report ===');
  console.log(`corpus_path:     ${CORPUS_PATH}`);
  console.log(`corpus_bytes:    ${rawBytes.length}`);
  console.log(`corpus_sha256:   ${corpusSha256}`);
  console.log(`grammar_ops:     ${globalOpsUsed.size}/${EXPECTED_OPS.length} covered`);
  console.log(`constant_pool:   ${globalConstsUsed.size}/${EXPECTED_CONSTANTS.length} covered`);
  console.log(`verified_tasks:  ${results.length}/100 PASS (lower-noble-ssa + opt -O3 + Alive2 v21.0 SOUND + llc -O2 + clang -O2 1200/1200 vectors)`);
  console.log(`elapsed_sec:     ${elapsedSec}s (concurrency=${concurrency})`);
  console.log('');
  console.log('Per-Tier Summary:');
  console.log('Tier | Count | ref_op_count (mean / min..max) | ref_depth (mean / min..max) | params (mean / min..max) | bpe_est (mean / min..max)');
  console.log('-----|-------|--------------------------------|-----------------------------|--------------------------|--------------------------');

  const tierStats = {};
  for (let tier = 1; tier <= 5; tier++) {
    const ts = tierBuckets[tier];
    const ops = summarizeNums(ts.map((x) => x.ref_op_count));
    const dep = summarizeNums(ts.map((x) => x.ref_depth));
    const par = summarizeNums(ts.map((x) => x.params.length));
    const bpe = summarizeNums(ts.map((x) => x.ref_bpe_tokens_est));
    tierStats[`T${tier}`] = { count: ts.length, ref_op_count: ops, ref_depth: dep, params: par, ref_bpe_tokens_est: bpe };
    console.log(
      `  T${tier} |    ${String(ts.length).padStart(2)} | ${String(ops.mean.toFixed(2)).padStart(5)} (${ops.min}..${ops.max})${' '.repeat(18 - `${ops.min}..${ops.max}`.length)} | ${String(dep.mean.toFixed(2)).padStart(5)} (${dep.min}..${dep.max})${' '.repeat(15 - `${dep.min}..${dep.max}`.length)} | ${String(par.mean.toFixed(2)).padStart(4)} (${par.min}..${par.max})${' '.repeat(13 - `${par.min}..${par.max}`.length)} | ${String(bpe.mean.toFixed(1)).padStart(5)} (${bpe.min}..${bpe.max})`
    );
  }

  console.log('');
  console.log('ALL 100/100 TASKS PASSED (100% Alive2 v21.0 SOUND, 1200/1200 native x86_64 bit-exact).');
}

main().catch((err) => {
  console.error(err?.stack || String(err));
  process.exit(1);
});
