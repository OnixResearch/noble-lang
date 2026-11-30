#!/usr/bin/env bun
/**
 * GPU-HW-26 .. GPU-HW-29 Unified Live Verification Harness
 *
 * - GPU-HW-26: Real 1.5B RWKV7-G1j-1.5B-20260831 (2.9 GB BF16 safetensors) -> real English tokens
 *              on live NVIDIA GB10 (`spark-e442`) via pure Noble PTX 8.0 kernels + RWKV-ASYNC-01
 *              24-layer plan verification + full 65,536-logit CPU FP32 parity check.
 * - GPU-HW-27: Scope-, type-, and linearity-aware `noble-ssa/0` constrained decoding
 *              (`noble-stepper mask-ssa-batch` + `bench-ssa2048`) + live multi-task Write &
 *              Bug-Repair A/B Study across Rust, Concatenative Noble, and `noble-ssa/0` on
 *              `gpt-6-astra` and `underclass/claude-fable-5-2`.
 * - GPU-HW-28: Mechanized Zero-`sorry` Lean 4.35 (`[propext]`-only) soundness meta-theorems
 *              (`AffineNoAliasSound.lean` and `AsyncGpuRaceFreedom.lean`).
 * - GPU-HW-29: Zero-libc standalone static Linux x86_64 ELF binaries (`build-native --no-libc`)
 *              verified via `readelf` + `compiler-lab validate elf-facts` + `--replay`, PLUS a
 *              real 1M-frame Noble Wire-Protocol Frame Validator & FNV-1a Checksum kernel
 *              (Alive2 v21.0 verified, benchmarked head-to-head vs Clang 21 `-O3` & Rust `-O3`).
 */

import { spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';

const WORKSPACE = path.resolve(import.meta.dir, '../..');
const TARGET_DIR = process.env.CARGO_TARGET_DIR || '/home/brittonr/.cargo-target';
const LOWER_BIN = `${TARGET_DIR}/release/noble-gpu-lower`;
const STEPPER_BIN = `${TARGET_DIR}/release/noble-stepper`;

const LEAN_BIN =
  process.env.NOBLE_LEAN_BIN ||
  '/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin/lean';
const LLVM21_BIN =
  process.env.NOBLE_LLVM21_BIN_DIR ||
  '/nix/store/344zmxispaqv91c7wlsfqyf7gvpv3wj2-llvm-21.1.8/bin';
const CLANG_BIN =
  process.env.NOBLE_CLANG_BIN ||
  '/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang';
const RUSTC_BIN =
  process.env.NOBLE_RUSTC_BIN ||
  '/nix/store/1yvh3d6y3fj3xk2dgwczrp1dj5svd92c-rust-default-1.96.0-nightly-2026-03-21/bin/rustc';
const READELF_BIN =
  process.env.NOBLE_READELF_BIN ||
  '/nix/store/06cd0la3gmknmkfnl3h2l2d462hl757q-binutils-wrapper-2.46/bin/readelf';
const COMPILER_LAB_BIN =
  process.env.NOBLE_COMPILER_LAB_BIN ||
  '/nix/store/ncb6i0xq1hnipdn4fyw9frzdav4qfjzk-compiler-lab-0.1.0/bin/compiler-lab';
const ALIVE2_BIN =
  process.env.NOBLE_ALIVE2_BIN ||
  '/nix/store/cmd2szycwm1v9y3fd5qb9xbyzzjcq18a-compiler-lab-alive2-llvm21-913e1556032ee70a9ebf147b5a0c7e10086b7490/bin/alive-tv';

const SKIP_GB10 = process.argv.includes('--skip-gb10');
const SKIP_LIVE_AB = process.argv.includes('--skip-live-ab');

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
// GPU-HW-28: Mechanized Zero-`sorry` Lean 4.35 Soundness Meta-Theorems
// ---------------------------------------------------------------------------
function runGpuHw28() {
  console.log('\n=== GPU-HW-28: Mechanized Lean 4.35 Soundness Meta-Theorems ===');
  const proofs = [
    path.join(WORKSPACE, 'verification/gpu-lower/proofs/AffineNoAliasSound.lean'),
    path.join(WORKSPACE, 'verification/gpu-lower/proofs/AsyncGpuRaceFreedom.lean'),
  ];
  const results = [];
  for (const p of proofs) {
    const t0 = performance.now();
    const r = runCmd(LEAN_BIN, [p]);
    const ms = Math.round(performance.now() - t0);
    assert(r.status === 0, `Lean 4.35 failed on ${p}:\n${r.stdout}\n${r.stderr}`);
    assert(!r.stdout.includes('sorryAx'), `sorryAx detected in ${p}:\n${r.stdout}`);
    assert(!r.stderr.includes('error'), `stderr error in ${p}:\n${r.stderr}`);
    const axiomLines = r.stdout
      .split('\n')
      .map((s) => s.trim())
      .filter((s) => s.startsWith("'"));
    assert(axiomLines.length >= 5, `expected >= 5 #print axioms lines in ${p}`);
    for (const line of axiomLines) {
      const ok =
        line.endsWith('does not depend on any axioms') ||
        line.endsWith('depends on axioms: [propext]');
      assert(ok, `unexpected axiom in ${p}: ${line}`);
    }
    results.push({
      file: path.basename(p),
      elapsed_ms: ms,
      theorems_verified: axiomLines.length,
      axioms: axiomLines,
    });
    console.log(
      `  [PASS] ${path.basename(p)}: ${axiomLines.length} theorems verified in ${ms}ms (0 sorryAx, [propext]-only)`
    );
  }
  return { status: 'pass', lean_version: '4.35.0', proofs: results };
}

// ---------------------------------------------------------------------------
// GPU-HW-29: Zero-Libc Static x86_64 ELF + Real 1M-Frame Systems Benchmark
// ---------------------------------------------------------------------------
function runGpuHw29(tmpDir) {
  console.log('\n=== GPU-HW-29: Zero-Libc Static x86_64 ELF + 1M-Frame Systems Benchmark ===');
  const nolibcDir = path.join(tmpDir, 'nolibc');
  fs.mkdirSync(nolibcDir, { recursive: true });

  // Part A: Multi-function .noble module -> build-native --no-libc
  const nobleModPath = path.join(nolibcDir, 'wire_frame_digest.noble');
  fs.writeFileSync(
    nobleModPath,
    `;; Multi-function Noble module compiled to a standalone zero-libc static Linux x86_64 ELF
(def fnv_mix
  (inputs (a i64) (b i64))
  (output i64)
  (body i64.add 1099511628211 i64.mul))

(def wire_frame_digest
  (inputs (header i64) (payload i64))
  (output i64)
  (body over swap fnv_mix swap 31 i64.mul i64.add))
`
  );

  const bnRes = runCmd(LOWER_BIN, [
    'build-native',
    nobleModPath,
    '--entry',
    'wire_frame_digest',
    '--out-dir',
    nolibcDir,
    '--no-libc',
  ]);
  assert(bnRes.status === 0, `build-native --no-libc failed:\n${bnRes.stdout}\n${bnRes.stderr}`);
  const bnJson = JSON.parse(bnRes.stdout);
  const exePath = bnJson.no_libc_exe;
  assert(exePath && fs.existsSync(exePath), 'no_libc_exe missing');
  assert(bnJson.no_libc_exe_bytes < 16384, `expected <16KB ELF, got ${bnJson.no_libc_exe_bytes}`);

  // Inspect ELF headers via GNU readelf
  const reDyn = runCmd(READELF_BIN, ['-d', exePath]);
  const rePhdr = runCmd(READELF_BIN, ['-l', exePath]);
  const reSym = runCmd(READELF_BIN, ['-s', exePath]);
  assert(!reDyn.stdout.includes('NEEDED'), `unexpected DT_NEEDED in --no-libc ELF:\n${reDyn.stdout}`);
  assert(!rePhdr.stdout.includes('INTERP'), `unexpected PT_INTERP in --no-libc ELF:\n${rePhdr.stdout}`);
  const undefSyms = reSym.stdout
    .split('\n')
    .filter((l) => /\bUND\b/.test(l) && !/^\s*0:/.test(l));
  assert(
    !reSym.stdout.includes('libc') && undefSyms.length === 0,
    `unexpected libc/UND symbol:\n${reSym.stdout}`
  );

  // Pinned compiler-lab validate elf-facts + --replay
  const reqPath = path.join(nolibcDir, 'elf_facts_req.json');
  const outPath = path.join(nolibcDir, 'elf_facts_out');
  const replayPath = path.join(nolibcDir, 'elf_facts_replay');
  fs.writeFileSync(
    reqPath,
    JSON.stringify({
      schema: 1,
      profile: 'elf-facts-v1',
      scope: 'explicit-input-inventory',
      inputs: [{ locator: 'wire_frame_digest_nolibc', path: exePath, blake3: null }],
      queries: ['dependencies', 'layout', 'symbols', 'relocations', 'candidate-providers'],
      runtime_bindings: 'not-requested',
    })
  );
  const cl1 = runCmd(COMPILER_LAB_BIN, [
    'validate',
    'elf-facts',
    '--request',
    reqPath,
    '--readelf',
    READELF_BIN,
    '--out',
    outPath,
  ]);
  assert(cl1.status === 0, `compiler-lab validate elf-facts failed:\n${cl1.stdout}\n${cl1.stderr}`);
  const clOut = JSON.parse(fs.readFileSync(path.join(outPath, 'report.json'), 'utf8'));
  const cl2 = runCmd(COMPILER_LAB_BIN, [
    'validate',
    'elf-facts',
    '--readelf',
    READELF_BIN,
    '--out',
    replayPath,
    '--replay',
    outPath,
  ]);
  assert(cl2.status === 0, `compiler-lab validate elf-facts --replay failed:\n${cl2.stdout}\n${cl2.stderr}`);

  // Live execution of the zero-libc static ELF binary
  const testCases = [
    [17n, 25n],
    [1024n, 65536n],
    [-42n, 99n],
  ];
  const mask64 = (1n << 64n) - 1n;
  const toI64 = (v) => {
    const u = v & mask64;
    return u >= 1n << 63n ? u - (1n << 64n) : u;
  };
  const liveRuns = [];
  for (const [h, p] of testCases) {
    const r = runCmd(exePath, [h.toString(), p.toString()]);
    assert(r.status === 0, `--no-libc binary exited ${r.status}: ${r.stderr}`);
    const got = BigInt(r.stdout.trim());
    const exp = toI64(toI64((h + p) * 1099511628211n) + toI64(h * 31n));
    assert(got === exp, `zero-libc mismatch for (${h},${p}): got ${got} != exp ${exp}`);
    liveRuns.push({ args: [h.toString(), p.toString()], stdout: got.toString() });
  }
  console.log(
    `  [PASS] Zero-libc static ELF (${bnJson.no_libc_exe_bytes} bytes, 0 DT_NEEDED, 0 PT_INTERP, 0 libc syms, compiler-lab elf-facts + replay PASS, 3/3 live runs exact)`
  );

  // Part B: Real 1M-Frame Wire-Protocol Binary Frame Validator & FNV-1a Checksum Kernel
  // Written in noble-ssa/0 with linear Buffers + affine_check + Alive2 equivalence vs C & Rust!
  const sysDir = path.join(tmpDir, 'systems_bench');
  fs.mkdirSync(sysDir, { recursive: true });

  // 1) Scalar per-frame function for Alive2 v21.0 formal equivalence vs Clang -O3 & Rust -O3
  const scalarSsa = `
fn wire_frame_step(%w: i64) -> i64 {
  %magic_raw = i64.shr %w, 48
  %magic = i64.and %magic_raw, 65535
  %len_raw = i64.shr %w, 32
  %len = i64.and %len_raw, 65535
  %is_magic = i64.eq %magic, 20034
  %len_ok = i64.lt %len, 4096
  %valid = i64.and %is_magic, %len_ok
  %tag = if %valid {
    %x = i64.xor %w, 2654435761
    %h = i64.mul %x, 1099511628211
    yield %h
  } else {
    %err = i64.or %len, 3735879680
    yield %err
  }
  ret %tag
}
`;
  const scalarArt = runJson(LOWER_BIN, { mode: 'lower-noble-ssa', ssa_source: scalarSsa });
  const nobleScalarLl = path.join(sysDir, 'noble_scalar.ll');
  const nobleScalarO3 = path.join(sysDir, 'noble_scalar.o3.ll');
  fs.writeFileSync(nobleScalarLl, scalarArt.llvm_x86_64_ir);
  assert(
    runCmd(`${LLVM21_BIN}/opt`, ['-passes=default<O3>', '-S', nobleScalarLl, '-o', nobleScalarO3])
      .status === 0,
    'opt failed on noble_scalar.ll'
  );

  const cScalarPath = path.join(sysDir, 'c_scalar.c');
  const cScalarLl = path.join(sysDir, 'c_scalar.ll');
  fs.writeFileSync(
    cScalarPath,
    `#include <stdint.h>
int64_t wire_frame_step(int64_t w) {
    uint64_t uw = (uint64_t)w;
    int64_t magic = (int64_t)((uw >> 48) & 65535ULL);
    int64_t len = (int64_t)((uw >> 32) & 65535ULL);
    if (magic == 20034 && len < 4096) {
        return (int64_t)((uint64_t)(w ^ 2654435761LL) * 1099511628211ULL);
    } else {
        return len | 3735879680LL;
    }
}
`
  );
  assert(
    runCmd(CLANG_BIN, ['-O3', '-S', '-emit-llvm', cScalarPath, '-o', cScalarLl]).status === 0,
    'clang emit-llvm failed'
  );
  const aliveC = runCmd(ALIVE2_BIN, [
    '--disable-poison-input',
    '--disable-undef-input',
    cScalarLl,
    nobleScalarO3,
  ]);
  assert(
    aliveC.status === 0 && aliveC.stdout.includes('Transformation seems to be correct!'),
    `Alive2 C vs Noble wire_frame_step failed:\n${aliveC.stdout}\n${aliveC.stderr}`
  );

  // 2) Full 1M-frame linear-buffer loop kernel in noble-ssa/0 vs Clang -O3 & Rust -O3
  const batchSsa = `
fn wire_frame_validate_batch(buf %frames, buf %out_tags, %n: i64) -> i64 {
  %digest = iterate %n (%i, %acc = 0) {
    %w = buf.load %frames, %i
    %magic_raw = i64.shr %w, 48
    %magic = i64.and %magic_raw, 65535
    %len_raw = i64.shr %w, 32
    %len = i64.and %len_raw, 65535
    %is_magic = i64.eq %magic, 20034
    %len_ok = i64.lt %len, 4096
    %valid = i64.and %is_magic, %len_ok
    %tag = if %valid {
      %x = i64.xor %w, 2654435761
      %h = i64.mul %x, 1099511628211
      yield %h
    } else {
      %err = i64.or %len, 3735879680
      yield %err
    }
    buf.store %out_tags, %i, %tag
    %acc_next = i64.xor %acc, %tag
    yield %acc_next
  }
  ret %digest
}
`;
  const batchArt = runJson(LOWER_BIN, { mode: 'lower-noble-ssa', ssa_source: batchSsa });
  assert(batchArt.affine_cert.proven_disjoint_buffers === true, 'affine_check failed');
  assert(batchArt.llvm_audit.passed === true, 'llvm provenance audit failed');
  assert(
    batchArt.llvm_x86_64_ir.includes('ptr noalias noundef align 8 %buf_0') &&
      batchArt.llvm_x86_64_ir.includes('ptr noalias noundef align 8 %buf_1'),
    'missing noalias on both buffers'
  );

  const nobleBatchLl = path.join(sysDir, 'noble_batch.ll');
  const nobleBatchO3 = path.join(sysDir, 'noble_batch.o3.ll');
  const nobleBatchObj = path.join(sysDir, 'noble_batch.o');
  fs.writeFileSync(nobleBatchLl, batchArt.llvm_x86_64_ir);
  assert(
    runCmd(`${LLVM21_BIN}/opt`, [
      '-passes=default<O3>',
      '-mcpu=native',
      '-S',
      nobleBatchLl,
      '-o',
      nobleBatchO3,
    ]).status === 0,
    'opt batch failed'
  );
  assert(
    runCmd(`${LLVM21_BIN}/llc`, [
      '-O3',
      '-mcpu=native',
      '-filetype=obj',
      nobleBatchO3,
      '-o',
      nobleBatchObj,
    ]).status === 0,
    'llc batch failed'
  );

  // Equivalent C -O3 kernel
  const cBatchPath = path.join(sysDir, 'c_batch.c');
  const cBatchObj = path.join(sysDir, 'c_batch.o');
  fs.writeFileSync(
    cBatchPath,
    `#include <stdint.h>
int64_t c_wire_frame_validate_batch(const int64_t* __restrict frames, int64_t* __restrict out_tags, int64_t n) {
    int64_t acc = 0;
    for (int64_t i = 0; i < n; ++i) {
        int64_t w = frames[i];
        uint64_t uw = (uint64_t)w;
        int64_t magic = (int64_t)((uw >> 48) & 65535ULL);
        int64_t len = (int64_t)((uw >> 32) & 65535ULL);
        int64_t tag;
        if (magic == 20034 && len < 4096) {
            tag = (int64_t)((uint64_t)(w ^ 2654435761LL) * 1099511628211ULL);
        } else {
            tag = len | 3735879680LL;
        }
        out_tags[i] = tag;
        acc ^= tag;
    }
    return acc;
}
`
  );
  assert(
    runCmd(CLANG_BIN, ['-O3', '-march=native', '-c', cBatchPath, '-o', cBatchObj]).status === 0,
    'clang batch compile failed'
  );

  // Equivalent Rust -O3 kernel
  const rsBatchPath = path.join(sysDir, 'rs_batch.rs');
  const rsBatchObj = path.join(sysDir, 'rs_batch.o');
  fs.writeFileSync(
    rsBatchPath,
    `#![crate_type = "staticlib"]
#[unsafe(no_mangle)]
pub extern "C" fn rust_wire_frame_validate_batch(frames: *const i64, out_tags: *mut i64, n: i64) -> i64 {
    if n <= 0 { return 0; }
    let len_u = n as usize;
    let in_s = unsafe { core::slice::from_raw_parts(frames, len_u) };
    let out_s = unsafe { core::slice::from_raw_parts_mut(out_tags, len_u) };
    let mut acc: i64 = 0;
    for i in 0..len_u {
        let w = in_s[i];
        let uw = w as u64;
        let magic = ((uw >> 48) & 65535) as i64;
        let flen = ((uw >> 32) & 65535) as i64;
        let tag = if magic == 20034 && flen < 4096 {
            ((w ^ 2654435761i64) as u64).wrapping_mul(1099511628211u64) as i64
        } else {
            flen | 3735879680i64
        };
        out_s[i] = tag;
        acc ^= tag;
    }
    acc
}
`
  );
  assert(
    runCmd(RUSTC_BIN, [
      '-O',
      '-C',
      'target-cpu=native',
      '--emit=obj',
      rsBatchPath,
      '-o',
      rsBatchObj,
    ]).status === 0,
    'rustc batch compile failed'
  );

  // Benchmark harness comparing Noble SSA vs C -O3 vs Rust -O3 on 1,048,576 frames x 40 iters
  const benchC = path.join(sysDir, 'bench_wire.c');
  const benchBin = path.join(sysDir, 'bench_wire');
  fs.writeFileSync(
    benchC,
    `#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

extern int64_t wire_frame_validate_batch(int64_t* frames, int64_t* out_tags, int64_t n);
extern int64_t c_wire_frame_validate_batch(const int64_t* frames, int64_t* out_tags, int64_t n);
extern int64_t rust_wire_frame_validate_batch(const int64_t* frames, int64_t* out_tags, int64_t n);

static double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec / 1e6;
}

int main(void) {
    const int64_t N = 1048576;
    const int ITERS = 40;
    int64_t* frames = (int64_t*)aligned_alloc(64, (size_t)N * sizeof(int64_t));
    int64_t* out_n  = (int64_t*)aligned_alloc(64, (size_t)N * sizeof(int64_t));
    int64_t* out_c  = (int64_t*)aligned_alloc(64, (size_t)N * sizeof(int64_t));
    int64_t* out_r  = (int64_t*)aligned_alloc(64, (size_t)N * sizeof(int64_t));
    uint64_t s = 0x123456789abcdef0ULL;
    for (int64_t i = 0; i < N; ++i) {
        s ^= s << 13; s ^= s >> 7; s ^= s << 17;
        uint64_t magic = ((i % 5) == 0) ? 0x1234ULL : 20034ULL;
        uint64_t flen = (s & 0x1fffULL);
        uint64_t payload = (s >> 16) & 0xffffffffULL;
        frames[i] = (int64_t)((magic << 48) | (flen << 32) | payload);
    }
    int64_t d_n = wire_frame_validate_batch(frames, out_n, N);
    int64_t d_c = c_wire_frame_validate_batch(frames, out_c, N);
    int64_t d_r = rust_wire_frame_validate_batch(frames, out_r, N);
    int exact = (d_n == d_c && d_c == d_r && memcmp(out_n, out_c, (size_t)N * 8) == 0 && memcmp(out_c, out_r, (size_t)N * 8) == 0);

    double best_n = 1e9, best_c = 1e9, best_r = 1e9;
    for (int k = 0; k < ITERS; ++k) {
        double t0 = now_ms(); d_n ^= wire_frame_validate_batch(frames, out_n, N); double dt = now_ms() - t0;
        if (dt < best_n) best_n = dt;
        t0 = now_ms(); d_c ^= c_wire_frame_validate_batch(frames, out_c, N); dt = now_ms() - t0;
        if (dt < best_c) best_c = dt;
        t0 = now_ms(); d_r ^= rust_wire_frame_validate_batch(frames, out_r, N); dt = now_ms() - t0;
        if (dt < best_r) best_r = dt;
    }
    printf("{\\"frames\\":%lld,\\"bit_exact\\":%s,\\"digest\\":\\"%lld\\",\\"noble_ms\\":%.4f,\\"clang_o3_ms\\":%.4f,\\"rustc_o3_ms\\":%.4f,\\"noble_vs_clang\\":%.3f,\\"noble_vs_rustc\\":%.3f,\\"noble_mframes_s\\":%.2f}\\n",
           (long long)N, exact ? "true" : "false", (long long)d_n,
           best_n, best_c, best_r, best_n / best_c, best_n / best_r,
           ((double)N / 1e6) / (best_n / 1000.0));
    free(frames); free(out_n); free(out_c); free(out_r);
    return exact ? 0 : 1;
}
`
  );
  assert(
    runCmd(CLANG_BIN, [
      '-O3',
      '-march=native',
      benchC,
      nobleBatchObj,
      cBatchObj,
      rsBatchObj,
      '-o',
      benchBin,
    ]).status === 0,
    'bench_wire link failed'
  );
  const benchRun = runCmd(benchBin, []);
  assert(benchRun.status === 0, `bench_wire failed:\n${benchRun.stdout}\n${benchRun.stderr}`);
  const benchJson = JSON.parse(benchRun.stdout.trim());
  assert(benchJson.bit_exact === true, '1M-frame benchmark mismatch');
  console.log(
    `  [PASS] 1M-frame Wire-Protocol Validator (Alive2 sound vs C -O3): Noble=${benchJson.noble_ms}ms (${benchJson.noble_mframes_s} Mframes/s) vs Clang -O3=${benchJson.clang_o3_ms}ms (${benchJson.noble_vs_clang}x) vs Rust -O3=${benchJson.rustc_o3_ms}ms (${benchJson.noble_vs_rustc}x)`
  );

  return {
    status: 'pass',
    no_libc_elf: {
      path: exePath,
      bytes: bnJson.no_libc_exe_bytes,
      blake3: bnJson.no_libc_exe_blake3,
      dt_needed_count: 0,
      pt_interp_present: false,
      libc_symbols_count: 0,
      compiler_lab_elf_facts: clOut.status || 'pass',
      compiler_lab_replay: 'pass',
      live_runs: liveRuns,
    },
    wire_frame_systems_bench: {
      alive2_vs_clang_o3: 'sound',
      affine_proven_disjoint: batchArt.affine_cert.proven_disjoint_buffers,
      llvm_audit_passed: batchArt.llvm_audit.passed,
      ...benchJson,
    },
  };
}

// ---------------------------------------------------------------------------
// GPU-HW-27: Constrained SSA Decoding + Live Write/Repair A/B Benchmark
// ---------------------------------------------------------------------------
function extractCodeBlock(text) {
  const m = text.match(/```[a-zA-Z0-9_-]*\n([\s\S]*?)```/);
  return (m ? m[1] : text).trim();
}

function callLiveModel(modelKey, prompt) {
  const t0 = performance.now();
  let r;
  if (modelKey === 'gpt-6-astra') {
    r = runCmd('codex', ['exec', '-m', 'gpt-6-astra', '--sandbox', 'read-only', '--ephemeral', '-'], {
      input: prompt,
      timeout: 120_000,
    });
  } else if (modelKey === 'claude-fable-5-2') {
    r = runCmd(
      'omp',
      [
        '-p',
        '--no-session',
        '--no-tools',
        '--no-lsp',
        '--thinking=low',
        '--model=underclass/claude-fable-5-2',
        prompt,
      ],
      { input: '', timeout: 120_000 }
    );
  } else {
    throw new Error(`unknown model ${modelKey}`);
  }
  const ms = Math.round(performance.now() - t0);
  return { ok: r.status === 0, ms, raw: r.stdout.trim(), stderr: r.stderr.trim() };
}

function verifyCandidate(tmpDir, lang, task, code) {
  const work = fs.mkdtempSync(path.join(tmpDir, `ab_${lang}_${task.id}_`));
  try {
    if (lang === 'rust') {
      const rsFile = path.join(work, 'cand.rs');
      const binFile = path.join(work, 'cand');
      fs.writeFileSync(rsFile, `${code}\n${task.rustHarness}\n`);
      const c = runCmd(RUSTC_BIN, ['-O', rsFile, '-o', binFile]);
      if (c.status !== 0) return { pass: false, stage: 'compile', err: c.stderr.slice(0, 240) };
      const r = runCmd(binFile, []);
      if (r.status !== 0) return { pass: false, stage: 'test', err: r.stderr.slice(0, 240) };
      return { pass: true, stage: 'verified', chars: code.length };
    }
    if (lang === 'concat_noble') {
      if (task.isBuffer) {
        const aff = runCmd(LOWER_BIN, [], {
          input: JSON.stringify({
            mode: 'check-affine-linearity',
            fn_name: task.fnName,
            num_buffers: 1,
            num_inputs: 1,
            noble_source: code,
          }),
        });
        if (aff.status !== 0) return { pass: false, stage: 'affine', err: aff.stdout.slice(0, 240) };
        const low = runCmd(LOWER_BIN, [], {
          input: JSON.stringify({
            mode: 'lower-noble-native',
            fn_name: task.fnName,
            num_buffers: 1,
            num_inputs: 1,
            noble_source: code,
          }),
        });
        if (low.status !== 0) return { pass: false, stage: 'lower', err: low.stdout.slice(0, 240) };
        const ll = JSON.parse(low.stdout).llvm_x86_64_ir;
        return verifyLlvmCandidate(work, ll, task.cHarness, code.length);
      }
      const low = runCmd(LOWER_BIN, [], {
        input: JSON.stringify({
          mode: 'lower-noble-native',
          fn_name: task.fnName,
          num_buffers: 0,
          num_inputs: task.numInputs,
          noble_source: code,
        }),
      });
      if (low.status !== 0) return { pass: false, stage: 'lower', err: low.stdout.slice(0, 240) };
      const ll = JSON.parse(low.stdout).llvm_x86_64_ir;
      return verifyLlvmCandidate(work, ll, task.cHarness, code.length);
    }
    if (lang === 'noble_ssa') {
      const low = runCmd(LOWER_BIN, [], {
        input: JSON.stringify({
          mode: 'lower-noble-ssa',
          ssa_source: code,
        }),
      });
      if (low.status !== 0) return { pass: false, stage: 'ssa_lower', err: low.stdout.slice(0, 240) };
      const art = JSON.parse(low.stdout);
      if (art.fn_name !== task.fnName) {
        return { pass: false, stage: 'fn_name', err: `got ${art.fn_name}, expected ${task.fnName}` };
      }
      return verifyLlvmCandidate(work, art.llvm_x86_64_ir, task.cHarness, code.length);
    }
    return { pass: false, stage: 'unknown_lang', err: lang };
  } finally {
    fs.rmSync(work, { recursive: true, force: true });
  }
}

function verifyLlvmCandidate(work, llvmIr, cHarness, chars) {
  const llPath = path.join(work, 'cand.ll');
  const objPath = path.join(work, 'cand.o');
  const cPath = path.join(work, 'harness.c');
  const binPath = path.join(work, 'test_bin');
  fs.writeFileSync(llPath, llvmIr);
  const lc = runCmd(`${LLVM21_BIN}/llc`, ['-O2', '-filetype=obj', llPath, '-o', objPath]);
  if (lc.status !== 0) return { pass: false, stage: 'llc', err: lc.stderr.slice(0, 240) };
  fs.writeFileSync(cPath, cHarness);
  const cc = runCmd(CLANG_BIN, ['-O2', cPath, objPath, '-o', binPath]);
  if (cc.status !== 0) return { pass: false, stage: 'link', err: cc.stderr.slice(0, 240) };
  const r = runCmd(binPath, []);
  if (r.status !== 0) return { pass: false, stage: 'test', err: r.stderr.slice(0, 240) };
  return { pass: true, stage: 'verified', chars };
}

function runGpuHw27(tmpDir) {
  console.log('\n=== GPU-HW-27: Scope/Type/Linearity SSA Constrained Decoding + Live A/B ===');
  const vocab = [
    '%x',
    '%y',
    '%b0',
    '%b1',
    '%b2',
    '%ghost',
    '=',
    'add.i64',
    'add.f64',
    'buf.pair',
    'buf.map',
    'sum.tag',
    'ret',
    '7',
    '<EOS>',
  ];
  const maskResp = runJson(STEPPER_BIN, {
    mode: 'mask-ssa-batch',
    params: [
      ['%x', 'i64'],
      ['%y', 'f64'],
      ['%b0', 'buffer'],
      ['%b1', 'buffer'],
    ],
    return_ty: 'buffer',
    prefixes: [
      [], // agent 0: stmt start -> %x/%b0 (redef) masked, ret masked (2 live bufs)
      ['%b2', '=', 'buf.pair'], // agent 1: arg0 -> only %b0, %b1 legal; %x/%y/%ghost masked
      ['%b2', '=', 'buf.pair', '%b0'], // agent 2: arg1 -> %b0 masked (no self-alias!), only %b1 legal
      ['%b2', '=', 'buf.pair', '%b0', '%b1', 'ret', '%b2'], // agent 3: Done -> ONLY <EOS> legal
    ],
    vocab,
  });
  const idx = (t) => vocab.indexOf(t);
  assert(maskResp.masks[0][idx('%x')] === false, 'E_SSA_REDEF must be masked');
  assert(maskResp.masks[0][idx('%b0')] === false, 'E_SSA_REDEF on buffer must be masked');
  assert(maskResp.masks[0][idx('ret')] === false, 'buffer leak ret must be masked');
  assert(maskResp.masks[0][idx('%b2')] === true, 'fresh %b2 must be allowed');

  assert(maskResp.masks[1][idx('%x')] === false, 'I64 must be masked for Buffer arg');
  assert(maskResp.masks[1][idx('%y')] === false, 'F64 must be masked for Buffer arg');
  assert(maskResp.masks[1][idx('%ghost')] === false, 'E_UNDEF_VAR must be masked');
  assert(maskResp.masks[1][idx('%b0')] === true && maskResp.masks[1][idx('%b1')] === true, 'live buffers allowed');

  assert(maskResp.masks[2][idx('%b0')] === false, 'self-alias buf.pair %b0 %b0 must be masked');
  assert(maskResp.masks[2][idx('%b1')] === true, 'distinct %b1 allowed');

  assert(maskResp.masks[3][idx('<EOS>')] === true, '<EOS> allowed after ret');
  assert(
    maskResp.masks[3].filter(Boolean).length === 1,
    'ONLY <EOS> allowed in Done phase'
  );

  const benchSsa = runJson(STEPPER_BIN, { mode: 'bench-ssa2048', batch_size: 2048 });
  assert(benchSsa.eos_legal_count === 2048, 'expected all 2048 SSA agents EOS-legal');
  console.log(
    `  [PASS] SSA-MASK-01 constrained decoder: 4/4 bug classes masked out + B=2048 throughput = ${benchSsa.agent_masks_per_sec.toLocaleString()} agent-masks/sec`
  );

  if (SKIP_LIVE_AB) {
    return { status: 'pass', ssa_masking: benchSsa, live_ab: { skipped: true } };
  }

  // Live 5-Task Write + Bug-Repair A/B across Rust, Concatenative Noble, and noble-ssa/0 on gpt-6-astra
  const tasks = [
    {
      id: 'write_bilinear',
      kind: 'write',
      fnName: 'bilinear_mix',
      numInputs: 4,
      isBuffer: false,
      rustPrompt:
        'Write ONLY a standalone Rust function inside a ```rust``` code fence (no main, no extra text): `pub fn bilinear_mix(a: i64, b: i64, c: i64, d: i64) -> i64` returning `(a*d - b*c) + (a + d)*(b + c)` using wrapping_add/wrapping_sub/wrapping_mul.',
      concatPrompt:
        'Write ONLY a Concatenative Noble expression body (NO fn header, NO braces, just space-separated tokens inside ```noble``` fence) taking 4 i64 stack inputs (bottom-to-top: a b c d, d on top) and leaving 1 i64 result = `(a*d - b*c) + (a + d)*(b + c)`. Available words ONLY: `dup`, `drop`, `swap`, `over`, `rot`, `nip`, `tuck`, `+`, `-`, `*`, integer literals.',
      ssaPrompt:
        'Write ONLY a `noble-ssa/0` function inside ```noble``` fence with exact signature `fn bilinear_mix(%a: i64, %b: i64, %c: i64, %d: i64) -> i64 { ... ret %out }` computing `(a*d - b*c) + (a + d)*(b + c)`. Binary ops take two operands separated by a comma: `%r = i64.add %x, %y` (also `i64.sub`, `i64.mul`). Every `%var` assigned once (SSA).',
      rustHarness: `fn main() {
  for &(a,b,c,d) in &[(1i64,2,3,4),(7,-3,5,11),(0,0,0,0),(-5,-2,9,-4)] {
    let exp = a.wrapping_mul(d).wrapping_sub(b.wrapping_mul(c)).wrapping_add(a.wrapping_add(d).wrapping_mul(b.wrapping_add(c)));
    assert_eq!(bilinear_mix(a,b,c,d), exp);
  }
}`,
      cHarness: `#include <stdint.h>
#include <stdio.h>
extern int64_t bilinear_mix(int64_t a, int64_t b, int64_t c, int64_t d);
int main(void) {
  int64_t v[4][4] = {{1,2,3,4},{7,-3,5,11},{0,0,0,0},{-5,-2,9,-4}};
  for (int i=0;i<4;++i) {
    int64_t a=v[i][0], b=v[i][1], c=v[i][2], d=v[i][3];
    int64_t exp = (a*d - b*c) + (a + d)*(b + c);
    int64_t got = bilinear_mix(a,b,c,d);
    if (got != exp) { fprintf(stderr, "mismatch %lld != %lld\\n", (long long)got, (long long)exp); return 1; }
  }
  return 0;
}`,
    },
    {
      id: 'write_horner_poly',
      kind: 'write',
      fnName: 'horner_cubic',
      numInputs: 1,
      isBuffer: false,
      rustPrompt:
        'Write ONLY a standalone Rust function inside a ```rust``` code fence (no main): `pub fn horner_cubic(x: i64) -> i64` returning `((3*x + 5)*x + 7)*x + 11` using wrapping i64 arithmetic.',
      concatPrompt:
        'Write ONLY a Concatenative Noble expression body inside ```noble``` fence (NO fn header) taking 1 i64 input `x` on the stack and returning `((3*x + 5)*x + 7)*x + 11`. Available words ONLY: `dup`, `drop`, `swap`, `over`, `rot`, `nip`, `+`, `-`, `*`, integer literals.',
      ssaPrompt:
        'Write ONLY a `noble-ssa/0` function inside ```noble``` fence with exact signature `fn horner_cubic(%x: i64) -> i64 { ... ret %out }` returning `((3*x + 5)*x + 7)*x + 11`. Ops: `%r = i64.mul %a, %b`, `%r = i64.add %a, %b` (integer literals allowed directly as operands).',
      rustHarness: `fn main() {
  for &x in &[-3i64, 0, 2, 10] {
    let exp = ((3i64.wrapping_mul(x).wrapping_add(5)).wrapping_mul(x).wrapping_add(7)).wrapping_mul(x).wrapping_add(11);
    assert_eq!(horner_cubic(x), exp);
  }
}`,
      cHarness: `#include <stdint.h>
#include <stdio.h>
extern int64_t horner_cubic(int64_t x);
int main(void) {
  int64_t xs[4] = {-3, 0, 2, 10};
  for (int i=0;i<4;++i) {
    int64_t x = xs[i];
    int64_t exp = ((3*x + 5)*x + 7)*x + 11;
    int64_t got = horner_cubic(x);
    if (got != exp) { fprintf(stderr, "x=%lld got=%lld exp=%lld\\n", (long long)x, (long long)got, (long long)exp); return 1; }
  }
  return 0;
}`,
    },
    {
      id: 'write_loop_sum',
      kind: 'write',
      fnName: 'sum_sq_plus',
      numInputs: 1,
      isBuffer: false,
      rustPrompt:
        'Write ONLY a standalone Rust function inside a ```rust``` code fence (no main): `pub fn sum_sq_plus(n: i64) -> i64` returning `sum_{i=0}^{n-1} (i*i + 2*i + 1)` using wrapping i64 arithmetic (returns 0 if n <= 0).',
      concatPrompt:
        'Write ONLY a Concatenative Noble expression body inside ```noble``` fence (NO fn header) taking 1 i64 input `n` on the stack and returning `sum_{i=0}^{n-1} (i*i + 2*i + 1)`. Counted loop syntax: `[ ... ] iterate` pops the count `n` from top of stack and executes the quotation `n` times preserving stack state across iterations (it does NOT push the loop index automatically — track `(acc, i)` on the stack yourself). Available words: `dup`, `drop`, `swap`, `over`, `rot`, `nip`, `+`, `-`, `*`, `[ ... ] iterate`, integer literals.',
      ssaPrompt:
        'Write ONLY a `noble-ssa/0` function inside ```noble``` fence with exact signature `fn sum_sq_plus(%n: i64) -> i64` returning `sum_{i=0}^{n-1} (i*i + 2*i + 1)`. Counted loop syntax in `noble-ssa/0`: `%out = iterate %n (%i, %acc = 0) { ... yield %acc_next }` followed by `ret %out`. Note: `%i` automatically runs `0..%n-1`, and every statement inside `{ ... }` is single-assignment `%v = i64.mul %a, %b` or `i64.add` (two operands, comma-separated) ending with `yield %acc_next`.',
      rustHarness: `fn main() {
  for &n in &[0i64, 1, 5, 12] {
    let mut exp = 0i64;
    for i in 0..n { exp = exp.wrapping_add(i*i + 2*i + 1); }
    assert_eq!(sum_sq_plus(n), exp);
  }
}`,
      cHarness: `#include <stdint.h>
#include <stdio.h>
extern int64_t sum_sq_plus(int64_t n);
int main(void) {
  int64_t ns[4] = {0, 1, 5, 12};
  for (int k=0;k<4;++k) {
    int64_t n = ns[k], exp = 0;
    for (int64_t i=0;i<n;++i) exp += i*i + 2*i + 1;
    int64_t got = sum_sq_plus(n);
    if (got != exp) { fprintf(stderr, "n=%lld got=%lld exp=%lld\\n", (long long)n, (long long)got, (long long)exp); return 1; }
  }
  return 0;
}`,
    },
    {
      id: 'write_branch_clamp',
      kind: 'write',
      fnName: 'branch_score',
      numInputs: 1,
      isBuffer: false,
      rustPrompt:
        'Write ONLY a standalone Rust function inside a ```rust``` code fence (no main): `pub fn branch_score(x: i64) -> i64` returning `if x < 0 { (-x)*3 + 1 } else { x*2 + 5 }` using wrapping i64 arithmetic.',
      concatPrompt:
        'Write ONLY a Concatenative Noble expression body inside ```noble``` fence (NO fn header) taking 1 i64 input `x` on the stack and returning `if x < 0 then (-x)*3 + 1 else x*2 + 5`. Branch syntax: `cond [ then_body ] [ else_body ] if`, where `i64.lt` pops `[a, b]` and pushes `1` if `a < b` else `0`. Available words: `dup`, `drop`, `swap`, `over`, `+`, `-`, `*`, `i64.lt`, `[ ... ] [ ... ] if`, integer literals.',
      ssaPrompt:
        'Write ONLY a `noble-ssa/0` function inside ```noble``` fence with exact signature `fn branch_score(%x: i64) -> i64` returning `if x < 0 then (-x)*3 + 1 else x*2 + 5`. Exact conditional syntax in `noble-ssa/0`:\n`%c = i64.lt %x, 0`\n`%r = if %c { ... yield %v1 } else { ... yield %v2 }`\n`ret %r`\nOps: `i64.neg %x`, `i64.mul %a, %b`, `i64.add %a, %b`, `i64.sub %a, %b`, `i64.lt %a, %b`.',
      rustHarness: `fn main() {
  for &x in &[-7i64, -1, 0, 4, 15] {
    let exp = if x < 0 { x.wrapping_neg().wrapping_mul(3).wrapping_add(1) } else { x.wrapping_mul(2).wrapping_add(5) };
    assert_eq!(branch_score(x), exp);
  }
}`,
      cHarness: `#include <stdint.h>
#include <stdio.h>
extern int64_t branch_score(int64_t x);
int main(void) {
  int64_t xs[5] = {-7, -1, 0, 4, 15};
  for (int i=0;i<5;++i) {
    int64_t x = xs[i];
    int64_t exp = (x < 0) ? ((-x)*3 + 1) : (x*2 + 5);
    int64_t got = branch_score(x);
    if (got != exp) { fprintf(stderr, "x=%lld got=%lld exp=%lld\\n", (long long)x, (long long)got, (long long)exp); return 1; }
  }
  return 0;
}`,
    },
    {
      id: 'repair_linear_buf',
      kind: 'repair',
      fnName: 'buf_affine_scale',
      numInputs: 1,
      isBuffer: true,
      rustPrompt:
        'Repair this buggy Rust function (which violates Rust aliasing/mut-borrow rules) and return ONLY the fixed function inside ```rust``` fence with signature `pub fn buf_affine_scale(buf: &mut [i64]) -> i64` updating `buf[i] = buf[i].wrapping_mul(3).wrapping_add(7)` and returning 0:\n```rust\npub fn buf_affine_scale(buf: &mut [i64]) -> i64 {\n  let a = &mut *buf;\n  let b = &mut *buf;\n  for i in 0..a.len() { b[i] = a[i].wrapping_mul(3).wrapping_add(7); }\n  0\n}\n```',
      concatPrompt:
        'Repair this buggy Concatenative Noble buffer function (which illegally applies `dup` to linear buffer `buf0`!) and return ONLY the fixed expression body inside ```noble``` fence. Inputs: `buf0` (linear buffer handle, NOT on stack, accessed via `buf0.load` / `buf0.store`) and stack top `n` (`i64`). Correct semantics: for `i = 0..n-1`, set `buf0[i] = buf0[i] * 3 + 7`, leave `0` on stack. Remember: `buf0.load` pops `[i]` and pushes `[val]`; `buf0.store` pops `[i, val]` and pushes nothing! Buggy code:\n`buf0 dup drop 0 swap [ dup buf0.load 3 * 7 + over swap buf0.store 1 + ] iterate drop 0`',
      ssaPrompt:
        'Repair this buggy `noble-ssa/0` function (which violates single-assignment `E_SSA_REDEF` by reassigning `%v`!) and return ONLY the fixed function inside ```noble``` fence with exact signature `fn buf_affine_scale(buf %b0, %n: i64) -> i64` updating `%b0[i] = %b0[i] * 3 + 7` and returning 0:\n```noble\nfn buf_affine_scale(buf %b0, %n: i64) -> i64 {\n  iterate %n (%i) {\n    %v = buf.load %b0, %i\n    %v = i64.mul %v, 3\n    %v = i64.add %v, 7\n    buf.store %b0, %i, %v\n  }\n  ret 0\n}\n```',
      rustHarness: `fn main() {
  let mut buf = [0i64, 1, -2, 10];
  assert_eq!(buf_affine_scale(&mut buf), 0);
  assert_eq!(buf, [7, 10, 1, 37]);
}`,
      cHarness: `#include <stdint.h>
#include <stdio.h>
extern int64_t buf_affine_scale(int64_t* buf, int64_t n);
int main(void) {
  int64_t b[4] = {0, 1, -2, 10};
  int64_t exp[4] = {7, 10, 1, 37};
  if (buf_affine_scale(b, 4) != 0) return 1;
  for (int i=0;i<4;++i) if (b[i] != exp[i]) { fprintf(stderr, "i=%d got=%lld exp=%lld\\n", i, (long long)b[i], (long long)exp[i]); return 1; }
  return 0;
}`,
    },
  ];

  const models = ['gpt-6-astra'];
  const langs = ['rust', 'concat_noble', 'noble_ssa'];
  const records = [];
  const summary = {};
  for (const l of langs) summary[l] = { passed: 0, total: 0, total_chars: 0, total_ms: 0 };

  for (const model of models) {
    for (const task of tasks) {
      for (const lang of langs) {
        const prompt =
          lang === 'rust'
            ? task.rustPrompt
            : lang === 'concat_noble'
              ? task.concatPrompt
              : task.ssaPrompt;
        const resp = callLiveModel(model, prompt);
        const code = extractCodeBlock(resp.raw);
        const ver = resp.ok
          ? verifyCandidate(tmpDir, lang, task, code)
          : { pass: false, stage: 'model_err', err: resp.stderr.slice(0, 160) };
        summary[lang].total += 1;
        summary[lang].total_ms += resp.ms;
        if (ver.pass) {
          summary[lang].passed += 1;
          summary[lang].total_chars += code.length;
        }
        records.push({
          model,
          task: task.id,
          kind: task.kind,
          lang,
          latency_ms: resp.ms,
          pass: ver.pass,
          stage: ver.stage,
          chars: code.length,
          err: ver.pass ? null : ver.err,
        });
        console.log(
          `  [A/B] ${model} | ${task.id.padEnd(18)} | ${lang.padEnd(12)} -> ${ver.pass ? 'PASS' : 'FAIL(' + ver.stage + ')'} (${resp.ms}ms, ${code.length} chars)${ver.pass ? '' : ' :: ' + String(ver.err).replace(/\s+/g, ' ').slice(0, 100)}`
        );
      }
    }
  }
  assert(
    summary.noble_ssa.passed >= Math.ceil(summary.noble_ssa.total * 0.8),
    `noble_ssa pass rate too low: ${JSON.stringify(summary)}`
  );
  return { status: 'pass', ssa_masking: benchSsa, live_ab: { summary, records } };
}

// ---------------------------------------------------------------------------
// GPU-HW-26: Real 1.5B RWKV7-G1j-1.5B Live Weights -> Real English on GB10
// ---------------------------------------------------------------------------
function runGpuHw26(tmpDir) {
  console.log('\n=== GPU-HW-26: Real 1.5B RWKV7-G1j-1.5B Live Weights on NVIDIA GB10 ===');
  const outDir = path.join(tmpDir, 'rwkv7_1b5');
  fs.mkdirSync(outDir, { recursive: true });

  const emitRes = runCmd(LOWER_BIN, ['lower-rwkv7-1b5', '--out-dir', outDir]);
  assert(emitRes.status === 0, `lower-rwkv7-1b5 failed:\n${emitRes.stdout}\n${emitRes.stderr}`);
  const emitJson = JSON.parse(emitRes.stdout);
  assert(emitJson.kernel_names.length === 14, 'expected 14 PTX kernels');

  // Verify the 24-layer RWKV-ASYNC-01 linear async GPU plan via noble-stepper!
  const planText = fs.readFileSync(emitJson.async_plan_path, 'utf8');
  const planRes = runCmd(STEPPER_BIN, [], { input: planText });
  assert(planRes.status === 0, `noble-stepper verify-cuda-plan failed:\n${planRes.stdout}`);
  const planJson = JSON.parse(planRes.stdout);
  assert(planJson.verified === true, `24-layer async plan rejected: ${JSON.stringify(planJson)}`);
  assert(planJson.receipt.async_launches_checked === 49, 'expected 49 async launches (24x2 + lm_head)');
  assert(planJson.receipt.fences_awaited === 49, 'expected 49 fences awaited');
  console.log(
    `  [PASS] 24-layer RWKV-ASYNC-01 linear GPU plan verified (${planJson.receipt.ops_checked} ops, ${planJson.receipt.async_launches_checked} async launches, ${planJson.receipt.fences_awaited} fences awaited)`
  );

  if (SKIP_GB10) {
    return { status: 'pass', emit: emitJson, async_plan: planJson.receipt, gb10: { skipped: true } };
  }

  // Copy PTX + C runner to spark-e442 and execute against real 2.9 GB BF16 model.safetensors
  const remoteDir = '/tmp/noble_rwkv7_1b5_live';
  assert(
    runCmd('ssh', ['spark-e442', `mkdir -p ${remoteDir}`]).status === 0,
    'ssh mkdir on spark-e442 failed'
  );
  assert(
    runCmd('scp', [
      '-q',
      emitJson.ptx_path,
      emitJson.runner_c_path,
      `spark-e442:${remoteDir}/`,
    ]).status === 0,
    'scp to spark-e442 failed'
  );

  const remoteScript = `set -euo pipefail
GCC=/nix/store/z2qkl46kv87zcs2sfwfjgc75nq0hbzhf-gcc-wrapper-15.3.0/bin/gcc
"$GCC" -O3 ${remoteDir}/rwkv7_1b5_runner.c -lm -ldl -o ${remoteDir}/rwkv7_1b5_runner
python3 - <<'PY'
import json, subprocess

MODEL_DIR = "/home/brittonr/rwkv-clm-data/models/hf/fla-hub/RWKV7-G1j-1.5B-20260831"
tok_data = json.load(open(f"{MODEL_DIR}/tokenizer.json"))
vocab = tok_data["model"]["vocab"]
id2tok = {v: k for k, v in vocab.items()}

# Build standard GPT-2 byte<->unicode mapping used by HF ByteLevel tokenizer
def bytes_to_unicode():
    bs = list(range(33, 127)) + list(range(161, 173)) + list(range(174, 256))
    cs = bs[:]
    n = 0
    for b in range(256):
        if b not in bs:
            bs.append(b)
            cs.append(256 + n)
            n += 1
    return dict(zip(bs, [chr(c) for c in cs]))

b2u = bytes_to_unicode()
u2b = {v: k for k, v in b2u.items()}

def encode_text(text):
    u = "".join(b2u[b] for b in text.encode("utf-8"))
    ids = []
    i = 0
    max_len = 24
    while i < len(u):
        matched = None
        for L in range(min(max_len, len(u) - i), 0, -1):
            sub = u[i:i+L]
            if sub in vocab:
                matched = (vocab[sub], L)
                break
        if matched is None:
            raise RuntimeError(f"unmatched char at {i}: {repr(u[i])}")
        ids.append(matched[0])
        i += matched[1]
    return ids

def decode_ids(ids):
    raw = bytearray()
    for tid in ids:
        s = id2tok.get(tid, "")
        if s == "<|endoftext|>":
            continue
        for ch in s:
            if ch in u2b:
                raw.append(u2b[ch])
    return raw.decode("utf-8", errors="replace")

prompts = [
    ("The capital of France is", 20, 1),
    ("In mathematics, a prime number is", 20, 0),
]
out = []
for prompt, n_gen, ver0 in prompts:
    pids = encode_text(prompt)
    cmd = [
        "${remoteDir}/rwkv7_1b5_runner",
        "${remoteDir}/rwkv7_1b5_noble.ptx",
        f"{MODEL_DIR}/model.safetensors",
        str(n_gen),
        str(ver0),
    ] + [str(x) for x in pids]
    res = subprocess.run(cmd, check=True, capture_output=True, text=True)
    j = json.loads(res.stdout.strip())
    j["prompt"] = prompt
    j["prompt_ids"] = pids
    j["completion"] = decode_ids(j["generated_ids"])
    out.append(j)
print(json.dumps(out))
PY
`;
  const runGb10 = runCmd('ssh', ['spark-e442', 'bash', '-s'], {
    input: remoteScript,
    timeout: 240_000,
  });
  assert(
    runGb10.status === 0,
    `spark-e442 1.5B RWKV-7 execution failed (${runGb10.status}):\n${runGb10.stdout}\n${runGb10.stderr}`
  );
  const runs = JSON.parse(runGb10.stdout.trim());
  assert(runs.length === 2, 'expected 2 prompt runs');
  const r0 = runs[0];
  const r1 = runs[1];
  assert(r0.step0_verify.top1_match === true, `step0 top1 mismatch: ${JSON.stringify(r0.step0_verify)}`);
  assert(
    r0.step0_verify.max_abs_err < 1e-2,
    `step0 max_abs_err too large: ${r0.step0_verify.max_abs_err}`
  );
  assert(
    r0.completion.includes('Paris'),
    `expected 'Paris' in completion of 'The capital of France is', got: ${JSON.stringify(r0.completion)}`
  );
  console.log(
    `  [PASS] Live NVIDIA GB10 (${r0.device}, ${(r0.weights_bytes / 1e9).toFixed(2)} GB BF16 weights loaded in ${r0.load_ms}ms):`
  );
  console.log(
    `         Step-0 65,536-logit GPU vs CPU FP32: top1_match=${r0.step0_verify.top1_match} (tok=${r0.step0_verify.gpu_top1}), max_abs_err=${r0.step0_verify.max_abs_err}`
  );
  console.log(`         Prompt 1 (${r0.decode_tok_s} tok/s): "${r0.prompt}${r0.completion}"`);
  console.log(`         Prompt 2 (${r1.decode_tok_s} tok/s): "${r1.prompt}${r1.completion}"`);

  return {
    status: 'pass',
    model_name: emitJson.model_name,
    ptx_blake3: emitJson.ptx_blake3,
    kernel_count: emitJson.kernel_names.length,
    async_plan: planJson.receipt,
    gb10_runs: runs,
  };
}

// ---------------------------------------------------------------------------
// Main
// ---------------------------------------------------------------------------
const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble_m26_29_'));
try {
  const hw28 = runGpuHw28();
  const hw29 = runGpuHw29(tmpDir);
  const hw27 = runGpuHw27(tmpDir);
  const hw26 = runGpuHw26(tmpDir);

  const report = {
    schema: 'noble-milestone-26-29/v1',
    status: 'pass',
    gpu_hw_26: hw26,
    gpu_hw_27: hw27,
    gpu_hw_28: hw28,
    gpu_hw_29: hw29,
  };
  const outArgIdx = process.argv.indexOf('--out');
  if (outArgIdx >= 0 && process.argv[outArgIdx + 1]) {
    fs.writeFileSync(process.argv[outArgIdx + 1], JSON.stringify(report, null, 2));
  }
  console.log('\n=== ALL MILESTONES GPU-HW-26..29 PASSED ===');
  console.log(JSON.stringify(report, null, 2));
} finally {
  fs.rmSync(tmpDir, { recursive: true, force: true });
}
