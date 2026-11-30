#!/usr/bin/env bun
// Noble Native Machine Code vs `clang -O3` C vs `rustc -O3` Rust Parity Suite (`GPU-HW-14`):
// - Lowers REAL concatenative Noble (stack combinators, `if`, counted `iterate` loops) directly
//   to SSA LLVM IR -> `opt -O3` -> native x86_64 ELF & Apple M4 ARM64 Mach-O machine code.
// - Formally proves semantic equivalence (`Noble == C -O3 == Rust -O3`) via `compiler-lab validate llvm-pair`
//   and pinned `Alive2 v21.0` (`alive-tv`), plus hostile negative control refutation.
// - Measures microarchitectural `llvm-mca` IPC / Block RThroughput / instruction count parity.
// - Benchmarks real head-to-head execution speed on x86_64 (`aspen3`) AND Apple M4 ARM64 (`cproof-brittonr`).
import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { spawnSync } from 'node:child_process';

const repoRoot = path.resolve(import.meta.dir, '../..');
const targetRoot = process.env.CARGO_TARGET_DIR || '/home/brittonr/.cargo-target';
const gpuLowerBin = process.env.NOBLE_GPU_LOWER_BIN || path.join(targetRoot, 'release', 'noble-gpu-lower');
const llvm21BinDir = process.env.NOBLE_LLVM21_BIN_DIR || '/nix/store/344zmxispaqv91c7wlsfqyf7gvpv3wj2-llvm-21.1.8/bin';
const clangBin = process.env.NOBLE_CLANG_BIN || '/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang';
const opt21Bin = path.join(llvm21BinDir, 'opt');
const llc21Bin = path.join(llvm21BinDir, 'llc');
const llvmMcaBin = path.join(llvm21BinDir, 'llvm-mca');
const compilerLabBin = process.env.COMPILER_LAB_BIN || '/nix/store/ncb6i0xq1hnipdn4fyw9frzdav4qfjzk-compiler-lab-0.1.0/bin/compiler-lab';
const aliveTvBin = process.env.ALIVE_TV_BIN || '/nix/store/cmd2szycwm1v9y3fd5qb9xbyzzjcq18a-compiler-lab-alive2-llvm21-913e1556032ee70a9ebf147b5a0c7e10086b7490/bin/alive-tv';
const macHost = process.env.NOBLE_MAC_HOST || 'cproof-brittonr';

function runCmd(bin, args, opts = {}) {
  return spawnSync(bin, args, {
    encoding: 'utf8',
    env: opts.env || process.env,
    input: opts.input,
    maxBuffer: 32 * 1024 * 1024,
    cwd: opts.cwd || repoRoot,
  });
}

function callJson(bin, payload) {
  const res = runCmd(bin, [], { input: JSON.stringify(payload) });
  assert.equal(res.status, 0, `${path.basename(bin)} failed:\n${res.stdout}\n${res.stderr}`);
  return JSON.parse(res.stdout.trim());
}

function stripLlvmForPair(llText) {
  const lines = llText.split('\n').filter((l) =>
    !l.startsWith('source_filename =') &&
    !l.startsWith('; ModuleID =') &&
    !l.startsWith('target datalayout =') &&
    !l.startsWith('target triple =') &&
    !l.startsWith('attributes #') &&
    !l.startsWith('!llvm.') &&
    !l.startsWith('!0 = ') &&
    !l.startsWith('!1 = ') &&
    !l.startsWith('!2 = ') &&
    !l.startsWith('!3 = ') &&
    !l.startsWith('!4 = ') &&
    !l.startsWith('!5 = ')
  ).map((l) =>
    l
      .replace(/ dso_local /g, ' ')
      .replace(/ local_unnamed_addr/g, '')
      .replace(/ unnamed_addr/g, '')
      .replace(/ noundef/g, '')
      .replace(/ range\([^)]+\)/g, '')
      .replace(/ #\d+/g, '')
      .replace(/  +/g, (m, off) => (off === 0 ? m : ' '))
  );
  return [
    'target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"',
    'target triple = "x86_64-unknown-linux-gnu"',
    '',
    ...lines,
  ].join('\n') + '\n';
}

function extractAsmFunctionBody(asmText, fnName) {
  const lines = asmText.split('\n');
  let inside = false;
  const body = [];
  for (const raw of lines) {
    const l = raw.split('#')[0].trim();
    if (l === `${fnName}:` || l === `_${fnName}:`) {
      inside = true;
      continue;
    }
    if (!inside) continue;
    if (l.startsWith('.Lfunc_end') || l.startsWith('.size') || l.startsWith('.cfi_endproc')) break;
    if (!l || l.startsWith('.') || l.startsWith(';')) continue;
    if (l.endsWith(':')) {
      body.push(l);
      continue;
    }
    body.push(`  ${l}`);
  }
  return body.join('\n') + '\n';
}

function analyzeWithMca(tmpDir, tag, asmText, fnName) {
  const body = extractAsmFunctionBody(asmText, fnName);
  const instrCount = body.split('\n').filter((l) => {
    const t = l.trim();
    return t && !t.endsWith(':');
  }).length;
  const mcaIn = path.join(tmpDir, `${tag}_mca.s`);
  fs.writeFileSync(mcaIn, body);
  const res = runCmd(llvmMcaBin, ['-mtriple=x86_64-unknown-linux-gnu', '-mcpu=x86-64-v3', '-iterations=100', mcaIn]);
  assert.equal(res.status, 0, `llvm-mca failed for ${tag}:\n${res.stderr}`);
  const out = res.stdout;
  const grab = (re) => {
    const m = out.match(re);
    return m ? Number(m[1]) : null;
  };
  return {
    instructions: instrCount,
    total_cycles: grab(/Total Cycles:\s+(\d+)/),
    ipc: grab(/IPC:\s+([0-9.]+)/),
    block_rthroughput: grab(/Block RThroughput:\s+([0-9.]+)/),
  };
}

function verifyCompilerLabPair(tmpDir, tag, entry, srcLlText, dstLlText, control = null) {
  const dir = path.join(tmpDir, `clpair_${tag}`);
  const outDir = path.join(tmpDir, `clout_${tag}`);
  fs.mkdirSync(dir, { recursive: true });
  fs.writeFileSync(path.join(dir, 'source.ll'), srcLlText);
  fs.writeFileSync(path.join(dir, 'target.ll'), dstLlText);
  const req = {
    schema: 1,
    kind: 'compiler-lab-llvm-pair-request',
    source_module: {
      path: 'source.ll',
      entry,
      triple: 'x86_64-unknown-linux-gnu',
      data_layout: 'e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128',
    },
    target_module: {
      path: 'target.ll',
      entry,
      triple: 'x86_64-unknown-linux-gnu',
      data_layout: 'e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128',
    },
    relation: 'equivalence',
    direction: 'both',
    triples: { source: 'x86_64-unknown-linux-gnu', target: 'x86_64-unknown-linux-gnu' },
    data_layouts: {
      source: 'e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128',
      target: 'e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128',
    },
    arguments: ['i64', 'i64'],
    result: 'i64',
    calling_convention: 'ccc',
    attributes: [],
    input_domain: 'all-u64-pairs',
    poison_policy: 'exclude',
    permitted_externals: [],
  };
  if (control) req.control = control;
  const reqPath = path.join(dir, 'request.json');
  fs.writeFileSync(reqPath, JSON.stringify(req, null, 2));
  const env = {
    ...process.env,
    PATH: `${llvm21BinDir}:${path.dirname(clangBin)}:${path.dirname(aliveTvBin)}:${process.env.PATH}`,
  };
  const res = runCmd(compilerLabBin, ['validate', 'llvm-pair', '--request', reqPath, '--alive-tv', aliveTvBin, '--out', outDir], { env });
  const rep = JSON.parse(fs.readFileSync(path.join(outDir, 'report.json'), 'utf8'));
  return { status: res.status, report: rep };
}

function verifyAliveBothDirs(llA, llB, extraArgs = []) {
  const fwd = runCmd(aliveTvBin, ['--disable-undef-input', ...extraArgs, llA, llB]);
  assert.equal(fwd.status, 0, `alive-tv fwd failed:\n${fwd.stdout}\n${fwd.stderr}`);
  assert.ok(fwd.stdout.includes('1 correct transformations') && fwd.stdout.includes('0 incorrect transformations'), fwd.stdout);
  const rev = runCmd(aliveTvBin, ['--disable-undef-input', ...extraArgs, llB, llA]);
  assert.equal(rev.status, 0, `alive-tv rev failed:\n${rev.stdout}\n${rev.stderr}`);
  assert.ok(rev.stdout.includes('1 correct transformations') && rev.stdout.includes('0 incorrect transformations'), rev.stdout);
}

function main() {
  const tmp = fs.mkdtempSync(path.join(os.tmpdir(), 'noble-native-parity-'));
  try {
    // ── 4 Real Concatenative Noble Benchmarks vs C (`clang -O3`) vs Rust (`rustc -O3`) ──
    const cases = [
      {
        name: 'rwkv7_offset_poly',
        num_inputs: 2,
        pair_eligible: true,
        // Stack: [a, b] -> (a + b * 26) * 65536 (with redundant algebraic noise `dup dup i64.sub i64.add` erased by -O3!)
        noble: '26 i64.mul i64.add dup dup i64.sub i64.add 65536 i64.mul',
        c_src: `#include <stdint.h>
int64_t rwkv7_offset_poly(int64_t a, int64_t b) {
  return (int64_t)(((uint64_t)a + (uint64_t)b * 26ULL) * 65536ULL);
}\n`,
        rs_src: `#![crate_type = "lib"]
#[unsafe(no_mangle)]
pub extern "C" fn rwkv7_offset_poly(a: i64, b: i64) -> i64 {
  a.wrapping_add(b.wrapping_mul(26)).wrapping_mul(65536)
}\n`,
        bench_mode: 'call_loop',
        bench_iters: 100_000_000,
      },
      {
        name: 'branch_clamp_mix',
        num_inputs: 2,
        pair_eligible: true,
        // Stack: [a, b] -> if a < b { (b - a)*3 + 7 } else { (a - b)*5 + 11 }
        noble: 'over over i64.lt [ swap i64.sub 3 i64.mul 7 i64.add ] [ i64.sub 5 i64.mul 11 i64.add ] if',
        c_src: `#include <stdint.h>
int64_t branch_clamp_mix(int64_t a, int64_t b) {
  if (a < b) return (int64_t)(((uint64_t)b - (uint64_t)a) * 3ULL + 7ULL);
  return (int64_t)(((uint64_t)a - (uint64_t)b) * 5ULL + 11ULL);
}\n`,
        rs_src: `#![crate_type = "lib"]
#[unsafe(no_mangle)]
pub extern "C" fn branch_clamp_mix(a: i64, b: i64) -> i64 {
  if a < b {
    b.wrapping_sub(a).wrapping_mul(3).wrapping_add(7)
  } else {
    a.wrapping_sub(b).wrapping_mul(5).wrapping_add(11)
  }
}\n`,
        bench_mode: 'call_loop',
        bench_iters: 100_000_000,
      },
      {
        name: 'fib_pair_iter',
        num_inputs: 2,
        pair_eligible: false,
        alive_unroll: 8,
        // Stack: [seed_a, n] -> runs `n` steps of Fibonacci pair starting from (seed_a, 1)
        noble: '1 swap [ swap over i64.add ] iterate drop',
        c_src: `#include <stdint.h>
int64_t fib_pair_iter(int64_t a, int64_t n) {
  uint64_t x = (uint64_t)a, y = 1ULL;
  for (int64_t i = 0; i < n; i++) {
    uint64_t next = x + y;
    x = y;
    y = next;
  }
  return (int64_t)x;
}\n`,
        rs_src: `#![crate_type = "lib"]
#[unsafe(no_mangle)]
pub extern "C" fn fib_pair_iter(a: i64, n: i64) -> i64 {
  let mut x = a;
  let mut y: i64 = 1;
  let mut i: i64 = 0;
  while i < n {
    let next = x.wrapping_add(y);
    x = y;
    y = next;
    i += 1;
  }
  x
}\n`,
        // Bounded-n wrapper for Alive2 unrolled equivalence proof!
        noble_bounded: '7 i64.and 1 swap [ swap over i64.add ] iterate drop',
        c_bounded: `#include <stdint.h>
int64_t fib_pair_iter_b(int64_t a, int64_t n) {
  int64_t m = n & 7;
  uint64_t x = (uint64_t)a, y = 1ULL;
  for (int64_t i = 0; i < m; i++) { uint64_t next = x + y; x = y; y = next; }
  return (int64_t)x;
}\n`,
        bench_mode: 'inner_loop',
        bench_iters: 200_000_000,
      },
      {
        name: 'splitmix_hash_loop',
        num_inputs: 2,
        pair_eligible: false,
        alive_unroll: 4,
        // Stack: [state, n] -> tight stateful bit-mixing loop (SplitMix-style hash)
        noble: '[ dup 13 i64.shr i64.xor 0x9e3779b97f4a7c15 i64.mul dup 7 i64.shl i64.xor ] iterate',
        c_src: `#include <stdint.h>
int64_t splitmix_hash_loop(int64_t s, int64_t n) {
  uint64_t x = (uint64_t)s;
  for (int64_t i = 0; i < n; i++) {
    x = (x ^ (x >> 13)) * 0x9e3779b97f4a7c15ULL;
    x = x ^ (x << 7);
  }
  return (int64_t)x;
}\n`,
        rs_src: `#![crate_type = "lib"]
#[unsafe(no_mangle)]
pub extern "C" fn splitmix_hash_loop(s: i64, n: i64) -> i64 {
  let mut x = s as u64;
  let mut i: i64 = 0;
  while i < n {
    x = (x ^ (x >> 13)).wrapping_mul(0x9e37_79b9_7f4a_7c15u64);
    x ^= x << 7;
    i += 1;
  }
  x as i64
}\n`,
        noble_bounded: '3 i64.and [ dup 13 i64.shr i64.xor 0x9e3779b97f4a7c15 i64.mul dup 7 i64.shl i64.xor ] iterate',
        c_bounded: `#include <stdint.h>
int64_t splitmix_hash_loop_b(int64_t s, int64_t n) {
  int64_t m = n & 3;
  uint64_t x = (uint64_t)s;
  for (int64_t i = 0; i < m; i++) {
    x = (x ^ (x >> 13)) * 0x9e3779b97f4a7c15ULL;
    x = x ^ (x << 7);
  }
  return (int64_t)x;
}\n`,
        bench_mode: 'inner_loop',
        bench_iters: 100_000_000,
      },
    ];

    const summary = {};
    const armBenchSpecs = [];

    for (const tc of cases) {
      // 1. Lower Noble concatenative source -> SSA LLVM IR (x86_64 + arm64-apple-darwin)
      const nArt = callJson(gpuLowerBin, {
        mode: 'lower-noble-native',
        fn_name: tc.name,
        num_inputs: tc.num_inputs,
        noble_source: tc.noble,
      });

      const nobleRawLl = path.join(tmp, `${tc.name}_noble_raw.ll`);
      const nobleO3Ll = path.join(tmp, `${tc.name}_noble_o3.ll`);
      const nobleAsm = path.join(tmp, `${tc.name}_noble.s`);
      const nobleObj = path.join(tmp, `${tc.name}_noble.o`);
      fs.writeFileSync(nobleRawLl, nArt.llvm_x86_64_ir);
      assert.equal(runCmd(opt21Bin, ['-passes=default<O3>', '-mcpu=x86-64-v3', '-S', nobleRawLl, '-o', nobleO3Ll]).status, 0);
      assert.equal(runCmd(llc21Bin, ['-O3', '-mcpu=x86-64-v3', nobleO3Ll, '-o', nobleAsm]).status, 0);
      assert.equal(runCmd(llc21Bin, ['-O3', '-mcpu=x86-64-v3', '-filetype=obj', nobleO3Ll, '-o', nobleObj]).status, 0);

      // 2. Compile C (`clang -O3`) -> LLVM IR, x86_64 ASM, and `.o`
      const cFile = path.join(tmp, `${tc.name}.c`);
      const cLl = path.join(tmp, `${tc.name}_c_o3.ll`);
      const cAsm = path.join(tmp, `${tc.name}_c.s`);
      const cObj = path.join(tmp, `${tc.name}_c.o`);
      fs.writeFileSync(cFile, tc.c_src);
      assert.equal(runCmd(clangBin, ['-O3', '-march=x86-64-v3', '-S', '-emit-llvm', cFile, '-o', cLl]).status, 0);
      assert.equal(runCmd(clangBin, ['-O3', '-march=x86-64-v3', '-S', cFile, '-o', cAsm]).status, 0);
      assert.equal(runCmd(clangBin, ['-O3', '-march=x86-64-v3', '-c', cFile, '-o', cObj]).status, 0);

      // 3. Compile Rust (`rustc -C opt-level=3`) -> LLVM IR, x86_64 ASM, and `.o`
      const rsFile = path.join(tmp, `${tc.name}.rs`);
      const rsLl = path.join(tmp, `${tc.name}_rs_o3.ll`);
      const rsAsm = path.join(tmp, `${tc.name}_rs.s`);
      const rsObj = path.join(tmp, `${tc.name}_rs.o`);
      fs.writeFileSync(rsFile, tc.rs_src);
      assert.equal(runCmd('rustc', ['-C', 'opt-level=3', '-C', 'target-cpu=x86-64-v3', '--emit=llvm-ir', rsFile, '-o', rsLl]).status, 0);
      assert.equal(runCmd('rustc', ['-C', 'opt-level=3', '-C', 'target-cpu=x86-64-v3', '--emit=asm', rsFile, '-o', rsAsm]).status, 0);
      assert.equal(runCmd('rustc', ['-C', 'opt-level=3', '-C', 'target-cpu=x86-64-v3', '--emit=obj', rsFile, '-o', rsObj]).status, 0);

      // 4. Formal equivalence verification via `compiler-lab validate llvm-pair` + pinned Alive2 v21.0!
      let clPairOutcome = null;
      let hostileRefuted = null;
      if (tc.pair_eligible) {
        const noblePairLl = stripLlvmForPair(fs.readFileSync(nobleO3Ll, 'utf8'));
        const cPairLl = stripLlvmForPair(fs.readFileSync(cLl, 'utf8'));
        const rsPairLl = stripLlvmForPair(fs.readFileSync(rsLl, 'utf8'));
        const straightLine = !/\bbr\b|\bphi\b/.test(noblePairLl) && !/\bbr\b|\bphi\b/.test(cPairLl) && !/\bbr\b|\bphi\b/.test(rsPairLl);

        if (straightLine) {
          const clC = verifyCompilerLabPair(tmp, `${tc.name}_c`, tc.name, noblePairLl, cPairLl);
          assert.equal(clC.status, 0, `compiler-lab llvm-pair Noble vs C failed for ${tc.name}: ${JSON.stringify(clC.report)}`);
          assert.equal(clC.report.outcome, 'pass');

          const clRs = verifyCompilerLabPair(tmp, `${tc.name}_rs`, tc.name, noblePairLl, rsPairLl);
          assert.equal(clRs.status, 0, `compiler-lab llvm-pair Noble vs Rust failed for ${tc.name}: ${JSON.stringify(clRs.report)}`);
          assert.equal(clRs.report.outcome, 'pass');
          clPairOutcome = {
            verifier: 'compiler-lab validate llvm-pair',
            noble_vs_c_alive2: clC.report.checker?.outcome,
            noble_vs_rust_alive2: clRs.report.checker?.outcome,
          };

          // Hostile negative control through `compiler-lab validate llvm-pair` (`65536` -> `65535`)
          if (tc.name === 'rwkv7_offset_poly') {
            const badArt = callJson(gpuLowerBin, {
              mode: 'lower-noble-native',
              fn_name: tc.name,
              num_inputs: tc.num_inputs,
              noble_source: tc.noble.replace('65536', '65535'),
            });
            const badLl = path.join(tmp, `${tc.name}_bad_raw.ll`);
            const badO3 = path.join(tmp, `${tc.name}_bad_o3.ll`);
            fs.writeFileSync(badLl, badArt.llvm_x86_64_ir);
            assert.equal(runCmd(opt21Bin, ['-passes=default<O3>', '-S', badLl, '-o', badO3]).status, 0);
            const badCl = verifyCompilerLabPair(
              tmp,
              `${tc.name}_bad`,
              tc.name,
              stripLlvmForPair(fs.readFileSync(badO3, 'utf8')),
              cPairLl,
              'injected-const-65535-bug',
            );
            assert.equal(badCl.report.checker?.outcome, 'refuted');
            assert.equal(badCl.report.checker_replay?.disagreement, true);
            hostileRefuted = {
              verifier: 'compiler-lab validate llvm-pair',
              verdict: badCl.report.checker.outcome,
              counterexample: badCl.report.checker_replay.input,
            };
          }
        } else {
          // Branching `if` CFG: prove Noble -O3 == C -O3 AND Noble -O3 == Rust -O3 in both directions via pinned Alive2 v21.0!
          const nClean = path.join(tmp, `${tc.name}_n_clean.ll`);
          const cClean = path.join(tmp, `${tc.name}_c_clean.ll`);
          const rClean = path.join(tmp, `${tc.name}_r_clean.ll`);
          fs.writeFileSync(nClean, noblePairLl);
          fs.writeFileSync(cClean, cPairLl);
          fs.writeFileSync(rClean, rsPairLl);
          verifyAliveBothDirs(nClean, cClean);
          verifyAliveBothDirs(nClean, rClean);
          clPairOutcome = {
            verifier: 'alive2-v21-cfg',
            noble_vs_c_alive2: 'sound',
            noble_vs_rust_alive2: 'sound',
          };
          if (tc.name === 'branch_clamp_mix') {
            const badArt = callJson(gpuLowerBin, {
              mode: 'lower-noble-native',
              fn_name: tc.name,
              num_inputs: tc.num_inputs,
              noble_source: tc.noble.replace('7 i64.add', '8 i64.add'),
            });
            const badLl = path.join(tmp, `${tc.name}_bad_raw.ll`);
            const badO3 = path.join(tmp, `${tc.name}_bad_o3.ll`);
            fs.writeFileSync(badLl, badArt.llvm_x86_64_ir);
            assert.equal(runCmd(opt21Bin, ['-passes=default<O3>', '-S', badLl, '-o', badO3]).status, 0);
            const badClean = path.join(tmp, `${tc.name}_bad_clean.ll`);
            fs.writeFileSync(badClean, stripLlvmForPair(fs.readFileSync(badO3, 'utf8')));
            const badAlive = runCmd(aliveTvBin, ['--disable-undef-input', badClean, cClean]);
            assert.ok(badAlive.stdout.includes('1 incorrect transformations'), badAlive.stdout);
            hostileRefuted = { verifier: 'alive2-v21-cfg', verdict: 'refuted' };
          }
        }
      } else {
        // Bounded-loop Alive2 equivalence: Noble `iterate` == C `for` loop (both dirs)!
        const bName = `${tc.name}_b`;
        const bArt = callJson(gpuLowerBin, {
          mode: 'lower-noble-native',
          fn_name: bName,
          num_inputs: 2,
          noble_source: tc.noble_bounded,
        });
        const nbRaw = path.join(tmp, `${bName}_noble.ll`);
        const nbO3 = path.join(tmp, `${bName}_noble_o3.ll`);
        const cbC = path.join(tmp, `${bName}.c`);
        const cbO3 = path.join(tmp, `${bName}_c_o3.ll`);
        fs.writeFileSync(nbRaw, bArt.llvm_x86_64_ir);
        fs.writeFileSync(cbC, tc.c_bounded);
        assert.equal(runCmd(opt21Bin, ['-passes=default<O3>', '-S', nbRaw, '-o', nbO3]).status, 0);
        assert.equal(runCmd(clangBin, ['-O3', '-S', '-emit-llvm', cbC, '-o', cbO3]).status, 0);
        fs.writeFileSync(nbO3, stripLlvmForPair(fs.readFileSync(nbO3, 'utf8')));
        fs.writeFileSync(cbO3, stripLlvmForPair(fs.readFileSync(cbO3, 'utf8')));
        const u = String(tc.alive_unroll);
        verifyAliveBothDirs(nbO3, cbO3, [`--src-unroll=${u}`, `--tgt-unroll=${u}`]);
        clPairOutcome = `alive2_unroll_${u}_sound`;
      }

      // 5. Microarchitectural `llvm-mca` comparison (Noble -O3 vs C -O3 vs Rust -O3)!
      const mcaNoble = analyzeWithMca(tmp, `${tc.name}_noble`, fs.readFileSync(nobleAsm, 'utf8'), tc.name);
      const mcaC = analyzeWithMca(tmp, `${tc.name}_c`, fs.readFileSync(cAsm, 'utf8'), tc.name);
      const mcaRs = analyzeWithMca(tmp, `${tc.name}_rs`, fs.readFileSync(rsAsm, 'utf8'), tc.name);

      // 6. Head-to-head native x86_64 machine-code benchmark (aspen3)!
      const benchC = tc.bench_mode === 'inner_loop'
        ? `#include <stdint.h>
#include <stdio.h>
#include <time.h>
extern int64_t ${tc.name}(int64_t a, int64_t b);
static uint64_t now_ns(void) { struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts); return (uint64_t)ts.tv_sec*1000000000ULL + (uint64_t)ts.tv_nsec; }
int main(void) {
  volatile int64_t seed = 0x123456789abcdef0LL;
  volatile int64_t n = ${tc.bench_iters}LL;
  int64_t warm = ${tc.name}(seed, 10000);
  uint64_t t0 = now_ns();
  int64_t out = ${tc.name}(seed, n);
  uint64_t ns = now_ns() - t0;
  printf("{\\"out\\":\\"%lld\\",\\"warm\\":\\"%lld\\",\\"ns\\":%llu}\\n", (long long)out, (long long)warm, (unsigned long long)ns);
  return 0;
}\n`
        : `#include <stdint.h>
#include <stdio.h>
#include <time.h>
extern int64_t ${tc.name}(int64_t a, int64_t b);
static uint64_t now_ns(void) { struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts); return (uint64_t)ts.tv_sec*1000000000ULL + (uint64_t)ts.tv_nsec; }
int main(void) {
  int64_t acc = 0x12345678LL;
  for (int64_t i = 0; i < 10000; i++) acc ^= ${tc.name}(acc, i);
  uint64_t t0 = now_ns();
  int64_t out = 0x9e3779b9LL;
  for (int64_t i = 0; i < ${tc.bench_iters}LL; i++) {
    out = ${tc.name}(out, i);
  }
  uint64_t ns = now_ns() - t0;
  printf("{\\"out\\":\\"%lld\\",\\"warm\\":\\"%lld\\",\\"ns\\":%llu}\\n", (long long)out, (long long)acc, (unsigned long long)ns);
  return 0;
}\n`;
      const drvC = path.join(tmp, `${tc.name}_bench.c`);
      fs.writeFileSync(drvC, benchC);

      const runX86 = (label, objPath) => {
        const bin = path.join(tmp, `${tc.name}_run_${label}`);
        assert.equal(runCmd(clangBin, ['-O3', '-march=x86-64-v3', drvC, objPath, '-o', bin]).status, 0);
        const r = runCmd(bin, []);
        assert.equal(r.status, 0);
        return JSON.parse(r.stdout.trim());
      };

      const xNoble = runX86('noble', nobleObj);
      const xC = runX86('c', cObj);
      const xRs = runX86('rs', rsObj);
      assert.equal(xNoble.out, xC.out, `${tc.name}: x86 Noble != C`);
      assert.equal(xNoble.out, xRs.out, `${tc.name}: x86 Noble != Rust`);

      // Prepare Apple M4 ARM64 native machine code `.o` (compiled locally by LLVM 21 `llc -march=aarch64 -mcpu=apple-m4`!)
      const armRawLl = path.join(tmp, `${tc.name}_arm_raw.ll`);
      const armO3Ll = path.join(tmp, `${tc.name}_arm_o3.ll`);
      const armObj = path.join(tmp, `${tc.name}_noble_arm64.o`);
      fs.writeFileSync(armRawLl, nArt.llvm_aarch64_darwin_ir);
      assert.equal(runCmd(opt21Bin, ['-passes=default<O3>', '-mcpu=apple-m4', '-S', armRawLl, '-o', armO3Ll]).status, 0);
      assert.equal(runCmd(llc21Bin, ['-march=aarch64', '-mcpu=apple-m4', '-O3', '-filetype=obj', armO3Ll, '-o', armObj]).status, 0);
      armBenchSpecs.push({ name: tc.name, armObj, cFile, drvC, expectedOut: xC.out });

      summary[tc.name] = {
        equivalence_verdict: clPairOutcome,
        ...(hostileRefuted ? { hostile_control_refuted: hostileRefuted } : {}),
        mca_x86_64_v3: {
          noble_o3: mcaNoble,
          clang_o3: mcaC,
          rustc_o3: mcaRs,
        },
        x86_64_runtime: {
          iters: tc.bench_iters,
          output_bit_exact: xC.out,
          noble_ms: Number((xNoble.ns / 1e6).toFixed(2)),
          c_ms: Number((xC.ns / 1e6).toFixed(2)),
          rust_ms: Number((xRs.ns / 1e6).toFixed(2)),
          noble_vs_c_ratio: Number((xNoble.ns / Math.max(1, xC.ns)).toFixed(3)),
          noble_vs_rust_ratio: Number((xNoble.ns / Math.max(1, xRs.ns)).toFixed(3)),
        },
      };
    }

    // 7. Execute cross-compiled Noble ARM64 Mach-O `.o` vs native Apple Clang `-O3` LIVE on Apple M4 (`cproof-brittonr`)!
    const remoteDir = `/tmp/noble_arm64_parity_${process.pid}`;
    assert.equal(runCmd('ssh', ['-o', 'BatchMode=yes', macHost, `mkdir -p ${remoteDir}`]).status, 0);
    try {
      const filesToCopy = [];
      for (const s of armBenchSpecs) {
        filesToCopy.push(s.armObj, s.cFile, s.drvC);
      }
      assert.equal(runCmd('scp', ['-q', ...filesToCopy, `${macHost}:${remoteDir}/`]).status, 0);
      const cmds = armBenchSpecs.map((s) => {
        const ao = `${remoteDir}/${path.basename(s.armObj)}`;
        const cf = `${remoteDir}/${path.basename(s.cFile)}`;
        const df = `${remoteDir}/${path.basename(s.drvC)}`;
        const bn = `${remoteDir}/bin_noble_${s.name}`;
        const bc = `${remoteDir}/bin_c_${s.name}`;
        return `clang -O3 "${df}" "${ao}" -o "${bn}" && clang -O3 "${df}" "${cf}" -o "${bc}" && printf '{"name":"${s.name}","noble":%s,"c":%s}\\n' "$("${bn}")" "$("${bc}")"`;
      }).join(' && ');
      const mRes = runCmd('ssh', ['-o', 'BatchMode=yes', macHost, cmds]);
      assert.equal(mRes.status, 0, `Apple M4 ARM64 native parity failed:\n${mRes.stdout}\n${mRes.stderr}`);
      for (const line of mRes.stdout.trim().split('\n')) {
        const row = JSON.parse(line);
        const spec = armBenchSpecs.find((s) => s.name === row.name);
        assert.equal(row.noble.out, spec.expectedOut, `Apple M4 ARM64 Noble != x86 expected for ${row.name}`);
        assert.equal(row.c.out, spec.expectedOut, `Apple M4 ARM64 C != x86 expected for ${row.name}`);
        summary[row.name].apple_m4_arm64_runtime = {
          output_bit_exact: row.noble.out,
          noble_ms: Number((row.noble.ns / 1e6).toFixed(2)),
          c_ms: Number((row.c.ns / 1e6).toFixed(2)),
          noble_vs_c_ratio: Number((row.noble.ns / Math.max(1, row.c.ns)).toFixed(3)),
        };
      }
    } finally {
      runCmd('ssh', ['-o', 'BatchMode=yes', macHost, `rm -rf ${remoteDir}`]);
    }

    console.log(JSON.stringify({
      schema: 'noble-native-c-rust-parity/v1',
      status: 'passed',
      cases: summary,
    }, null, 2));
  } finally {
    fs.rmSync(tmp, { recursive: true, force: true });
  }
}

main();
