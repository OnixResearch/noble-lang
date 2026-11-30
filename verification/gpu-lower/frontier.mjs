#!/usr/bin/env bun
// Frontier Verification Suite (`GPU-HW-15`..`GPU-HW-17`):
// - GPU-HW-15: 2D Shared-Memory Tiled GEMM (`16x16` tile) on Live NVIDIA GB10 (`addrspace(3)` + `barrier0`),
//              Live Apple M4 Metal (`threadgroup` + `threadgroup_barrier`), AMDGPU `gfx90a` LDS, and MLIR x86_64
//              with `NGRAPH-ERR-01` matrix error bounds + hostile live-GPU bug detection (256x256 & 512x512).
// - GPU-HW-16: Full Noble ADTs (`inl`/`inr`/`case`), Tuples (`pair`/`unpair`), and Mutable Buffers (`buf0.load`/`store`)
//              lowered to zero-allocation native machine code at C/Rust `-O3` speed (Alive2 + llvm-mca + x86_64 & M4).
// - GPU-HW-17: Last-mile binary verification via `compiler-lab validate elf-facts` (GNU readelf 2.46) + `--replay`
//              + exact `.text` x86_64 machine-code byte equality comparison against `rustc -O3`.
import assert from 'node:assert/strict';
import crypto from 'node:crypto';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { spawnSync } from 'node:child_process';

const repoRoot = path.resolve(import.meta.dir, '../..');
const targetRoot = process.env.CARGO_TARGET_DIR || '/home/brittonr/.cargo-target';
const gpuLowerBin = process.env.NOBLE_GPU_LOWER_BIN || path.join(targetRoot, 'release', 'noble-gpu-lower');
const mlirBinDir = process.env.NOBLE_MLIR_BIN_DIR || '/nix/store/5ir3bbxm9nbg8a3knhppv7w3hnakv3f5-triton-llvm-23.0.0-unstable-2026-06-16/bin';
const llvm21BinDir = process.env.NOBLE_LLVM21_BIN_DIR || '/nix/store/344zmxispaqv91c7wlsfqyf7gvpv3wj2-llvm-21.1.8/bin';
const clangBin = process.env.NOBLE_CLANG_BIN || '/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang';
const mlirOptBin = path.join(mlirBinDir, 'mlir-opt');
const mlirTranslateBin = path.join(mlirBinDir, 'mlir-translate');
const opt21Bin = path.join(llvm21BinDir, 'opt');
const llc21Bin = path.join(llvm21BinDir, 'llc');
const llvmMcaBin = path.join(llvm21BinDir, 'llvm-mca');
const llvmObjdumpBin = path.join(llvm21BinDir, 'llvm-objdump');
const readelf246Bin = process.env.NOBLE_READELF_246 || '/nix/store/06cd0la3gmknmkfnl3h2l2d462hl757q-binutils-wrapper-2.46/bin/readelf';
const compilerLabBin = process.env.COMPILER_LAB_BIN || '/nix/store/ncb6i0xq1hnipdn4fyw9frzdav4qfjzk-compiler-lab-0.1.0/bin/compiler-lab';
const aliveTvBin = process.env.ALIVE_TV_BIN || '/nix/store/cmd2szycwm1v9y3fd5qb9xbyzzjcq18a-compiler-lab-alive2-llvm21-913e1556032ee70a9ebf147b5a0c7e10086b7490/bin/alive-tv';

const sparkHost = process.env.NOBLE_SPARK_HOST || 'spark-e442';
const sparkGcc = process.env.NOBLE_SPARK_GCC || '/nix/store/z2qkl46kv87zcs2sfwfjgc75nq0hbzhf-gcc-wrapper-15.3.0/bin/gcc';
const macHost = process.env.NOBLE_MAC_HOST || 'cproof-brittonr';
const macMlxPython = process.env.NOBLE_MAC_MLX_PYTHON || '/Users/brittonr/.local/share/laya-mlx/venv/bin/python';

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

function stripLlvm(llText) {
  return [
    'target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"',
    'target triple = "x86_64-unknown-linux-gnu"',
    '',
    ...llText.split('\n').filter((l) =>
      !l.startsWith('source_filename =') &&
      !l.startsWith('; ModuleID =') &&
      !l.startsWith('target datalayout =') &&
      !l.startsWith('target triple =') &&
      !l.startsWith('attributes #') &&
      !l.startsWith('!llvm.') &&
      !l.startsWith('!0 = ') && !l.startsWith('!1 = ') && !l.startsWith('!2 = ') &&
      !l.startsWith('!3 = ') && !l.startsWith('!4 = ') && !l.startsWith('!5 = ')
    ).map((l) =>
      l
        .replace(/ dso_local /g, ' ')
        .replace(/ local_unnamed_addr/g, '')
        .replace(/ unnamed_addr/g, '')
        .replace(/ noundef/g, '')
        .replace(/ range\([^)]+\)/g, '')
        .replace(/ #\d+/g, '')
    ),
  ].join('\n') + '\n';
}

function verifyAliveBothDirs(llA, llB, extraArgs = []) {
  const flags = ['--disable-undef-input', '--disable-poison-input', ...extraArgs];
  const fwd = runCmd(aliveTvBin, [...flags, llA, llB]);
  assert.equal(fwd.status, 0, `alive-tv fwd failed:\n${fwd.stdout}\n${fwd.stderr}`);
  assert.ok(fwd.stdout.includes('1 correct transformations') && fwd.stdout.includes('0 incorrect transformations'), fwd.stdout);
  const rev = runCmd(aliveTvBin, [...flags, llB, llA]);
  assert.equal(rev.status, 0, `alive-tv rev failed:\n${rev.stdout}\n${rev.stderr}`);
  assert.ok(rev.stdout.includes('1 correct transformations') && rev.stdout.includes('0 incorrect transformations'), rev.stdout);
}

function extractAsmBody(asmText, fnName) {
  const lines = asmText.split('\n');
  let inside = false;
  const body = [];
  for (const raw of lines) {
    const l = raw.split('#')[0].trim();
    if (l === `${fnName}:` || l === `_${fnName}:`) { inside = true; continue; }
    if (!inside) continue;
    if (l.startsWith('.Lfunc_end') || l.startsWith('.size') || l.startsWith('.cfi_endproc')) break;
    if (!l || l.startsWith('.') || l.startsWith(';')) continue;
    body.push(l.endsWith(':') ? l : `  ${l}`);
  }
  return body.join('\n') + '\n';
}

function analyzeMca(tmpDir, tag, asmText, fnName) {
  const body = extractAsmBody(asmText, fnName);
  const instrs = body.split('\n').filter((l) => { const t = l.trim(); return t && !t.endsWith(':'); }).length;
  const p = path.join(tmpDir, `${tag}_mca.s`);
  fs.writeFileSync(p, body);
  const res = runCmd(llvmMcaBin, ['-mtriple=x86_64-unknown-linux-gnu', '-mcpu=x86-64-v3', '-iterations=100', p]);
  assert.equal(res.status, 0, `llvm-mca failed for ${tag}:\n${res.stderr}`);
  const grab = (re) => { const m = res.stdout.match(re); return m ? Number(m[1]) : null; };
  return {
    instructions: instrs,
    total_cycles: grab(/Total Cycles:\s+(\d+)/),
    ipc: grab(/IPC:\s+([0-9.]+)/),
    block_rthroughput: grab(/Block RThroughput:\s+([0-9.]+)/),
  };
}

function runGemmM4Metal(M, K, N, seed, iters, mslSource) {
  const genC = `#include <math.h>
#include <stdint.h>
#include <string.h>
static uint64_t splitmix64(uint64_t* st) {
  *st += 0x9e3779b97f4a7c15ULL; uint64_t z = *st;
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL; z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
  return z ^ (z >> 31);
}
static float dm(uint64_t u) { return (float)((int)(u >> 53) - 1024) * (1.0f / 1024.0f); }
static uint32_t cb(float f) { if (f == 0.0f) return 0u; uint32_t b = 0; memcpy(&b, &f, 4); return b; }
void gen_ab(uint64_t seed, int64_t M, int64_t K, int64_t N, float* A, float* B) {
  uint64_t st = seed ^ 0x6a09e667f3bcc908ULL;
  for (int64_t i = 0; i < M * K; i++) A[i] = dm(splitmix64(&st));
  for (int64_t i = 0; i < K * N; i++) B[i] = dm(splitmix64(&st));
}
void check_c(int64_t M, int64_t K, int64_t N, const float* A, const float* B, const float* C, uint64_t* out_csum, double* out_err) {
  uint64_t csum = 0xcbf29ce484222325ULL; double me = 0.0;
  for (int64_t i = 0; i < M; i++) {
    for (int64_t j = 0; j < N; j++) {
      double acc = 0.0;
      for (int64_t kk = 0; kk < K; kk++) acc += (double)A[i*K+kk] * (double)B[kk*N+j];
      float cv = C[i*N+j];
      csum ^= (uint64_t)cb(cv); csum *= 0x100000001b3ULL;
      double e = fabs((double)cv - acc); if (e > me) me = e;
    }
  }
  *out_csum = csum; *out_err = me;
}`;
  const py = [
    'import ctypes, json, os, subprocess, sys, tempfile, time',
    'import numpy as np',
    'import mlx.core as mx',
    'req = json.load(sys.stdin)',
    'M, K, N, seed, iters = req["M"], req["K"], req["N"], req["seed"], req["iters"]',
    'with tempfile.TemporaryDirectory() as td:',
    '    cp = os.path.join(td, "g.c"); sp = os.path.join(td, "g.dylib")',
    '    open(cp, "w").write(req["gen_c"])',
    '    subprocess.check_call(["clang", "-O3", "-shared", "-fPIC", cp, "-o", sp])',
    '    lib = ctypes.CDLL(sp)',
    '    vp = lambda a: a.ctypes.data_as(ctypes.c_void_p)',
    '    A = np.empty((M, K), dtype=np.float32); B = np.empty((K, N), dtype=np.float32)',
    '    lib.gen_ab(ctypes.c_uint64(seed), ctypes.c_int64(M), ctypes.c_int64(K), ctypes.c_int64(N), vp(A), vp(B))',
    '    mA, mB = mx.array(A), mx.array(B)',
    '    kern = mx.fast.metal_kernel(name="noble_msl_gemm16", input_names=["A","B"], output_names=["C"], source=req["msl_src"])',
    '    gx = ((N + 15) // 16) * 16; gy = ((M + 15) // 16) * 16',
    '    (mC,) = kern(inputs=[mA, mB], grid=(gx, gy, 1), threadgroup=(16, 16, 1), output_shapes=[(M, N)], output_dtypes=[mx.float32])',
    '    mx.eval(mC)',
    '    t0 = time.perf_counter_ns()',
    '    for _ in range(iters):',
    '        (mC,) = kern(inputs=[mA, mB], grid=(gx, gy, 1), threadgroup=(16, 16, 1), output_shapes=[(M, N)], output_dtypes=[mx.float32])',
    '        mx.eval(mC)',
    '    msl_us = (time.perf_counter_ns() - t0) // (iters * 1000)',
    '    # Also benchmark MLX native mx.matmul for reference!',
    '    mRef = mx.matmul(mA, mB); mx.eval(mRef)',
    '    t1 = time.perf_counter_ns()',
    '    for _ in range(iters):',
    '        mRef = mx.matmul(mA, mB); mx.eval(mRef)',
    '    mm_us = (time.perf_counter_ns() - t1) // (iters * 1000)',
    '    C_np = np.ascontiguousarray(np.array(mC, dtype=np.float32))',
    '    cs = ctypes.c_uint64(); me = ctypes.c_double()',
    '    lib.check_c(ctypes.c_int64(M), ctypes.c_int64(K), ctypes.c_int64(N), vp(A), vp(B), vp(C_np), ctypes.byref(cs), ctypes.byref(me))',
    '    flops = 2.0 * M * K * N',
    '    print(json.dumps({"device": str(mx.default_device()), "checksum_str": str(cs.value), "max_err": me.value, "msl_avg_us": int(msl_us), "msl_gflops": round(flops / (max(1, msl_us) * 1000.0), 2), "mx_matmul_avg_us": int(mm_us), "mx_matmul_gflops": round(flops / (max(1, mm_us) * 1000.0), 2)}))',
  ].join('\n');
  const b64 = Buffer.from(py, 'utf8').toString('base64');
  const res = runCmd(
    'ssh',
    ['-o', 'BatchMode=yes', macHost, `${macMlxPython} -c "import base64; exec(base64.b64decode('${b64}').decode())"`],
    { input: JSON.stringify({ M, K, N, seed, iters, gen_c: genC, msl_src: mslSource }) },
  );
  assert.equal(res.status, 0, `Apple M4 Metal GEMM ${M}x${K}x${N} failed:\n${res.stdout}\n${res.stderr}`);
  return JSON.parse(res.stdout.trim());
}

function main() {
  const tmp = fs.mkdtempSync(path.join(os.tmpdir(), 'noble-frontier-'));
  const results = {};
  try {
    // ═══════════════════════════════════════════════════════════════════════
    // GPU-HW-15: 2D Shared-Memory Tiled GEMM (`16x16` tile) across 5 Stacks + NGRAPH-ERR-01
    // ═══════════════════════════════════════════════════════════════════════
    {
      // Fail-closed control: omitted input_relation MUST be refused!
      const badGemm = runCmd(gpuLowerBin, [], {
        input: JSON.stringify({ mode: 'lower-tiled-gemm', m: 256, k: 256, n: 256, seed: 1, input_relation: null, max_abs_a: 1.0, max_abs_b: 1.0 }),
      });
      assert.notEqual(badGemm.status, 0, 'GEMM with omitted input_relation must be refused');

      const g256 = callJson(gpuLowerBin, {
        mode: 'lower-tiled-gemm',
        m: 256, k: 256, n: 256, seed: 2026,
        input_relation: { kind: 'exact-dyadic' },
        max_abs_a: 1.0, max_abs_b: 1.0,
      });
      const g512 = callJson(gpuLowerBin, {
        mode: 'lower-tiled-gemm',
        m: 512, k: 512, n: 512, seed: 2026,
        input_relation: { kind: 'exact-dyadic' },
        max_abs_a: 1.0, max_abs_b: 1.0,
      });
      const bound256 = g256.error_cert.max_abs_rounding_error;
      const bound512 = g512.error_cert.max_abs_rounding_error;

      // 1. Real MLIR tiled `scf.for` -> LLVM -> x86_64 execution on 256x256
      const mlirPath = path.join(tmp, 'gemm.mlir');
      const llvmMlir = path.join(tmp, 'gemm.llvm.mlir');
      const mlirLl = path.join(tmp, 'gemm_mlir.ll');
      const mlirObj = path.join(tmp, 'gemm_mlir.o');
      const mlirDrv = path.join(tmp, 'gemm_mlir_drv.c');
      const mlirBin = path.join(tmp, 'gemm_mlir_bin');
      fs.writeFileSync(mlirPath, g256.mlir_source);
      assert.equal(runCmd(mlirOptBin, [mlirPath, '--convert-scf-to-cf', '--convert-arith-to-llvm', '--convert-func-to-llvm', '--finalize-memref-to-llvm', '--convert-cf-to-llvm', '--reconcile-unrealized-casts', '-o', llvmMlir]).status, 0);
      assert.equal(runCmd(mlirTranslateBin, ['--mlir-to-llvmir', llvmMlir, '-o', mlirLl]).status, 0);
      assert.equal(runCmd(llc21Bin, ['-filetype=obj', '-O2', '--fp-contract=off', mlirLl, '-o', mlirObj]).status, 0);
      fs.writeFileSync(mlirDrv, g256.mlir_host_driver_c);
      assert.equal(runCmd(clangBin, ['-O2', '-ffp-contract=off', mlirDrv, mlirObj, '-lm', '-o', mlirBin]).status, 0);
      const x86Gemm256 = JSON.parse(runCmd(mlirBin, [], { input: '2026 256 256 256 2\n' }).stdout.trim());
      assert.ok(x86Gemm256.max_err <= bound256, `MLIR x86 GEMM error ${x86Gemm256.max_err} > ${bound256}`);

      // 2. Real NVPTX64 16x16 Shared-Memory (`addrspace(3)` + `barrier0`) -> LIVE NVIDIA GB10 (256x256 & 512x512)!
      const ptxLl = path.join(tmp, 'gemm_nvptx.ll');
      const ptxPath = path.join(tmp, 'gemm_tiled16.ptx');
      const cudaC = path.join(tmp, 'gemm_cuda.c');
      fs.writeFileSync(ptxLl, g256.nvptx_kernel_ir);
      assert.equal(runCmd(llc21Bin, ['-march=nvptx64', '-mcpu=sm_80', '-O2', '--fp-contract=off', ptxLl, '-o', ptxPath]).status, 0);
      const ptxText = fs.readFileSync(ptxPath, 'utf8');
      assert.ok(ptxText.includes('.shared') && ptxText.includes('bar.sync'), 'PTX missing .shared memory or bar.sync!');
      fs.writeFileSync(cudaC, g256.cuda_driver_runner_c);

      const runGb10Gemm = (tag, ptxFile, stdinStr) => {
        const rp = `/tmp/noble_gemm_${process.pid}_${tag}.ptx`;
        const rc = `/tmp/noble_gemm_${process.pid}_${tag}.c`;
        const rb = `/tmp/noble_gemm_${process.pid}_${tag}`;
        assert.equal(runCmd('scp', ['-q', ptxFile, `${sparkHost}:${rp}`]).status, 0);
        assert.equal(runCmd('scp', ['-q', cudaC, `${sparkHost}:${rc}`]).status, 0);
        const r = runCmd('ssh', ['-o', 'BatchMode=yes', sparkHost, `${sparkGcc} -O2 ${rc} -ldl -lm -o ${rb} && ${rb} ${rp}; st=$?; rm -f ${rp} ${rc} ${rb}; exit $st`], { input: stdinStr });
        assert.equal(r.status, 0, `GB10 GEMM ${tag} failed:\n${r.stdout}\n${r.stderr}`);
        return JSON.parse(r.stdout.trim());
      };

      const gb256 = runGb10Gemm('256', ptxPath, '2026 256 256 256 20\n');
      assert.equal(gb256.checksum_str, x86Gemm256.checksum_str, 'GB10 256x256 GEMM != MLIR x86_64 bit-exact!');
      assert.ok(gb256.max_err <= bound256);

      const gb512 = runGb10Gemm('512', ptxPath, '2026 512 512 512 20\n');
      assert.ok(gb512.max_err <= bound512, `GB10 512x512 GEMM error ${gb512.max_err} > ${bound512}`);

      // Hostile negative control on LIVE GB10: corrupt inner tile accumulation (`fadd` -> `fsub`)
      const badLl = path.join(tmp, 'gemm_bad.ll');
      const badPtx = path.join(tmp, 'gemm_bad.ptx');
      fs.writeFileSync(badLl, g256.nvptx_kernel_ir.replace('fadd float %acc_cur, %prod', 'fsub float %acc_cur, %prod'));
      assert.equal(runCmd(llc21Bin, ['-march=nvptx64', '-mcpu=sm_80', '-O2', '--fp-contract=off', badLl, '-o', badPtx]).status, 0);
      const gbBad = runGb10Gemm('bad', badPtx, '2026 256 256 256 1\n');
      assert.ok(gbBad.max_err > bound256, `Hostile GEMM bug (${gbBad.max_err}) was not caught by NGRAPH-ERR-01 bound (${bound256})`);

      // 3. Real AMDGPU CDNA2 (`gfx90a`) LDS Shared-Memory ISA!
      const amdLl = path.join(tmp, 'gemm_amd.ll');
      const amdS = path.join(tmp, 'gemm_amd.s');
      fs.writeFileSync(amdLl, g256.amdgpu_kernel_ir);
      assert.equal(runCmd(llc21Bin, ['-march=amdgcn', '-mcpu=gfx90a', '-O2', '--fp-contract=off', amdLl, '-o', amdS]).status, 0);
      const amdIsa = fs.readFileSync(amdS, 'utf8');
      assert.ok(amdIsa.includes('s_barrier') && amdIsa.includes('ds_write_b32') && amdIsa.includes('ds_read_b32') && amdIsa.includes('s_endpgm'), 'AMDGPU GEMM ISA missing LDS/barrier instructions');

      // 4. Live Apple M4 Metal (`cproof-brittonr`, `threadgroup float As[16][16], Bs[16][16]` + `threadgroup_barrier`)!
      const m4_256 = runGemmM4Metal(256, 256, 256, 2026, 20, g256.mlx_metal_kernel_source);
      assert.ok(m4_256.max_err <= bound256, `Apple M4 256x256 Metal GEMM error ${m4_256.max_err} > ${bound256}`);
      const m4_512 = runGemmM4Metal(512, 512, 512, 2026, 20, g512.mlx_metal_kernel_source);
      assert.ok(m4_512.max_err <= bound512, `Apple M4 512x512 Metal GEMM error ${m4_512.max_err} > ${bound512}`);

      results['GPU-HW-15'] = {
        status: 'passed',
        tile: '16x16 shared/threadgroup/LDS',
        omitted_relation_refused: true,
        gemm_256x256: {
          ngraph_err01_bound: bound256,
          mlir_x86_avg_us: x86Gemm256.avg_us,
          nvidia_gb10_avg_us: gb256.avg_us,
          nvidia_gb10_gflops: gb256.gflops,
          nvidia_gb10_bit_exact_with_x86: true,
          nvidia_gb10_max_err: gb256.max_err,
          nvidia_gb10_hostile_bug_err: gbBad.max_err,
          apple_m4_msl_avg_us: m4_256.msl_avg_us,
          apple_m4_msl_gflops: m4_256.msl_gflops,
          apple_m4_msl_max_err: m4_256.max_err,
          apple_m4_mx_matmul_gflops: m4_256.mx_matmul_gflops,
        },
        gemm_512x512: {
          ngraph_err01_bound: bound512,
          nvidia_gb10_avg_us: gb512.avg_us,
          nvidia_gb10_gflops: gb512.gflops,
          nvidia_gb10_max_err: gb512.max_err,
          apple_m4_msl_avg_us: m4_512.msl_avg_us,
          apple_m4_msl_gflops: m4_512.msl_gflops,
          apple_m4_msl_max_err: m4_512.max_err,
          apple_m4_mx_matmul_gflops: m4_512.mx_matmul_gflops,
        },
        amdgpu_gfx90a_lds_isa_bytes: amdIsa.length,
        amdgpu_has_lds_and_barrier: true,
      };
    }

    // ═══════════════════════════════════════════════════════════════════════
    // GPU-HW-16: Full Noble ADTs (`inl`/`inr`/`case`), Tuples (`pair`/`unpair`), & Mutable Buffers (`buf0.load`/`store`) at C/Rust `-O3` Speed
    // ═══════════════════════════════════════════════════════════════════════
    const elfCandidates = [];
    {
      // A. Sum ADT (`inl`/`inr`/`case`) vs Rust `enum` + `match` vs C tagged `struct`
      const adtNobleSrc = 'over over i64.lt [ i64.sub inl ] [ i64.add inr ] if [ 4 i64.mul 7 i64.add ] [ 8 i64.mul 11 i64.add ] case';
      const adtArt = callJson(gpuLowerBin, { mode: 'lower-noble-native', fn_name: 'adt_sum_dispatch', num_inputs: 2, noble_source: adtNobleSrc });
      const adtCSrc = `#include <stdint.h>
typedef struct { int tag; int64_t val; } Either;
int64_t adt_sum_dispatch(int64_t a, int64_t b) {
  Either e = (a < b) ? (Either){0, (int64_t)((uint64_t)a - (uint64_t)b)}
                     : (Either){1, (int64_t)((uint64_t)a + (uint64_t)b)};
  return e.tag == 0 ? (int64_t)((uint64_t)e.val * 4ULL + 7ULL)
                    : (int64_t)((uint64_t)e.val * 8ULL + 11ULL);
}\n`;
      const adtRsSrc = `#![crate_type = "lib"]
enum Either { Left(i64), Right(i64) }
#[unsafe(no_mangle)]
pub extern "C" fn adt_sum_dispatch(a: i64, b: i64) -> i64 {
  let e = if a < b { Either::Left(a.wrapping_sub(b)) } else { Either::Right(a.wrapping_add(b)) };
  match e {
    Either::Left(v) => v.wrapping_mul(4).wrapping_add(7),
    Either::Right(v) => v.wrapping_mul(8).wrapping_add(11),
  }
}\n`;
      const adtNRaw = path.join(tmp, 'adt_n_raw.ll');
      const adtNO3 = path.join(tmp, 'adt_n_o3.ll');
      const adtNAsm = path.join(tmp, 'adt_n.s');
      const adtNObj = path.join(tmp, 'adt_noble.o');
      fs.writeFileSync(adtNRaw, adtArt.llvm_x86_64_ir);
      assert.equal(runCmd(opt21Bin, ['-passes=default<O3>', '-mcpu=x86-64-v3', '-S', adtNRaw, '-o', adtNO3]).status, 0);
      assert.equal(runCmd(llc21Bin, ['-O3', '-mcpu=x86-64-v3', adtNO3, '-o', adtNAsm]).status, 0);
      assert.equal(runCmd(llc21Bin, ['-O3', '-mcpu=x86-64-v3', '-filetype=obj', adtNO3, '-o', adtNObj]).status, 0);

      const adtCF = path.join(tmp, 'adt.c'), adtCLl = path.join(tmp, 'adt_c.ll'), adtCAsm = path.join(tmp, 'adt_c.s'), adtCObj = path.join(tmp, 'adt_c.o');
      fs.writeFileSync(adtCF, adtCSrc);
      assert.equal(runCmd(clangBin, ['-O3', '-march=x86-64-v3', '-S', '-emit-llvm', adtCF, '-o', adtCLl]).status, 0);
      assert.equal(runCmd(clangBin, ['-O3', '-march=x86-64-v3', '-S', adtCF, '-o', adtCAsm]).status, 0);
      assert.equal(runCmd(clangBin, ['-O3', '-march=x86-64-v3', '-c', adtCF, '-o', adtCObj]).status, 0);

      const adtRsF = path.join(tmp, 'adt.rs'), adtRsLl = path.join(tmp, 'adt_rs.ll'), adtRsAsm = path.join(tmp, 'adt_rs.s'), adtRsObj = path.join(tmp, 'adt_rust.o');
      fs.writeFileSync(adtRsF, adtRsSrc);
      assert.equal(runCmd('rustc', ['-C', 'opt-level=3', '-C', 'target-cpu=x86-64-v3', '--emit=llvm-ir', adtRsF, '-o', adtRsLl]).status, 0);
      assert.equal(runCmd('rustc', ['-C', 'opt-level=3', '-C', 'target-cpu=x86-64-v3', '--emit=asm', adtRsF, '-o', adtRsAsm]).status, 0);
      assert.equal(runCmd('rustc', ['-C', 'opt-level=3', '-C', 'target-cpu=x86-64-v3', '--emit=obj', adtRsF, '-o', adtRsObj]).status, 0);

      // Alive2 formal proof: Noble `inl`/`inr`/`case` == C tagged struct == Rust `enum` + `match`!
      const nClean = path.join(tmp, 'adt_n_clean.ll'), cClean = path.join(tmp, 'adt_c_clean.ll'), rClean = path.join(tmp, 'adt_r_clean.ll');
      fs.writeFileSync(nClean, stripLlvm(fs.readFileSync(adtNO3, 'utf8')));
      fs.writeFileSync(cClean, stripLlvm(fs.readFileSync(adtCLl, 'utf8')));
      fs.writeFileSync(rClean, stripLlvm(fs.readFileSync(adtRsLl, 'utf8')));
      verifyAliveBothDirs(nClean, cClean);
      verifyAliveBothDirs(nClean, rClean);

      const mcaAdtN = analyzeMca(tmp, 'adt_n', fs.readFileSync(adtNAsm, 'utf8'), 'adt_sum_dispatch');
      const mcaAdtR = analyzeMca(tmp, 'adt_r', fs.readFileSync(adtRsAsm, 'utf8'), 'adt_sum_dispatch');
      elfCandidates.push({ name: 'adt_sum_dispatch', nobleObj: adtNObj, rustObj: adtRsObj });

      const adtDrv = path.join(tmp, 'adt_drv.c');
      fs.writeFileSync(adtDrv, `#include <stdint.h>
#include <stdio.h>
#include <time.h>
extern int64_t adt_sum_dispatch(int64_t a, int64_t b);
static uint64_t now_ns(void){struct timespec ts;clock_gettime(CLOCK_MONOTONIC,&ts);return (uint64_t)ts.tv_sec*1000000000ULL+(uint64_t)ts.tv_nsec;}
int main(void){
  int64_t out = 0x12345678LL;
  for(int64_t i=0;i<10000;i++) out = adt_sum_dispatch(out, i);
  uint64_t t0 = now_ns();
  for(int64_t i=0;i<100000000LL;i++) out = adt_sum_dispatch(out, i);
  uint64_t ns = now_ns()-t0;
  printf("{\\"out\\":\\"%lld\\",\\"ns\\":%llu}\\n",(long long)out,(unsigned long long)ns);
  return 0;
}\n`);
      const runAdt = (lbl, o) => {
        const b = path.join(tmp, `adt_bin_${lbl}`);
        assert.equal(runCmd(clangBin, ['-O3', '-march=x86-64-v3', adtDrv, o, '-o', b]).status, 0);
        return JSON.parse(runCmd(b, []).stdout.trim());
      };
      const adtXN = runAdt('n', adtNObj), adtXC = runAdt('c', adtCObj), adtXR = runAdt('r', adtRsObj);
      assert.equal(adtXN.out, adtXC.out);
      assert.equal(adtXN.out, adtXR.out);

      // B. In-place 4,194,304-element Mutable Buffer + Sum ADT Transform (`buf0.load`/`buf0.store` + `inl`/`inr`/`case` + `iterate`)!
      // Stack input: [len] with `ptr %buf_0` -> loop idx = 0..len: x = buf0[idx]; classify x < 0 ? Left(x) : Right(x); transform; buf0[idx] = y; return final checksum/count
      const bufNobleSrc =
        '0 swap [ dup buf0.load dup 0 i64.lt [ 3 i64.mul 1 i64.add inl ] [ 5 i64.mul 7 i64.sub inr ] if [ 1 i64.xor ] [ 2 i64.add ] case over swap buf0.store 1 i64.add ] iterate';
      const bufArt = callJson(gpuLowerBin, {
        mode: 'lower-noble-native',
        fn_name: 'buffer_adt_transform',
        num_buffers: 1,
        num_inputs: 1,
        noble_source: bufNobleSrc,
      });
      const bufCSrc = `#include <stdint.h>
int64_t buffer_adt_transform(int64_t* buf, int64_t len) {
  for (int64_t i = 0; i < len; i++) {
    int64_t x = buf[i];
    int64_t y = (x < 0) ? (((int64_t)((uint64_t)x * 3ULL + 1ULL)) ^ 1LL)
                        : ((int64_t)((uint64_t)x * 5ULL - 7ULL + 2ULL));
    buf[i] = y;
  }
  return len;
}\n`;
      const bufRsSrc = `#![crate_type = "lib"]
enum Class { Neg(i64), NonNeg(i64) }
#[unsafe(no_mangle)]
pub extern "C" fn buffer_adt_transform(buf: *mut i64, len: i64) -> i64 {
  let mut i: i64 = 0;
  while i < len {
    unsafe {
      let x = *buf.offset(i as isize);
      let c = if x < 0 { Class::Neg(x.wrapping_mul(3).wrapping_add(1)) } else { Class::NonNeg(x.wrapping_mul(5).wrapping_sub(7)) };
      let y = match c { Class::Neg(v) => v ^ 1, Class::NonNeg(v) => v.wrapping_add(2) };
      *buf.offset(i as isize) = y;
    }
    i += 1;
  }
  len
}\n`;
      const bNRaw = path.join(tmp, 'buf_n_raw.ll'), bNO3 = path.join(tmp, 'buf_n_o3.ll'), bNObj = path.join(tmp, 'buf_n.o');
      fs.writeFileSync(bNRaw, bufArt.llvm_x86_64_ir);
      assert.equal(runCmd(opt21Bin, ['-passes=default<O3>', '-mcpu=x86-64-v3', '-S', bNRaw, '-o', bNO3]).status, 0);
      assert.equal(runCmd(llc21Bin, ['-O3', '-mcpu=x86-64-v3', '-filetype=obj', bNO3, '-o', bNObj]).status, 0);

      const bCF = path.join(tmp, 'buf.c'), bCObj = path.join(tmp, 'buf_c.o');
      fs.writeFileSync(bCF, bufCSrc);
      assert.equal(runCmd(clangBin, ['-O3', '-march=x86-64-v3', '-c', bCF, '-o', bCObj]).status, 0);
      const bRsF = path.join(tmp, 'buf.rs'), bRsObj = path.join(tmp, 'buf_rs.o');
      fs.writeFileSync(bRsF, bufRsSrc);
      assert.equal(runCmd('rustc', ['-C', 'opt-level=3', '-C', 'target-cpu=x86-64-v3', '--emit=obj', bRsF, '-o', bRsObj]).status, 0);

      const bufDrv = path.join(tmp, 'buf_drv.c');
      fs.writeFileSync(bufDrv, `#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
extern int64_t buffer_adt_transform(int64_t* buf, int64_t len);
static uint64_t sm(uint64_t* st){*st+=0x9e3779b97f4a7c15ULL;uint64_t z=*st;z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;z=(z^(z>>27))*0x94d049bb133111ebULL;return z^(z>>31);}
static uint64_t now_ns(void){struct timespec ts;clock_gettime(CLOCK_MONOTONIC,&ts);return (uint64_t)ts.tv_sec*1000000000ULL+(uint64_t)ts.tv_nsec;}
int main(void){
  int64_t n = 4194304LL;
  int64_t* a = (int64_t*)malloc((size_t)n * sizeof(int64_t));
  uint64_t st = 20261129ULL;
  for(int64_t i=0;i<n;i++) a[i] = (int64_t)sm(&st);
  buffer_adt_transform(a, n);
  uint64_t t0 = now_ns();
  for(int it=0;it<5;it++) buffer_adt_transform(a, n);
  uint64_t avg_us = (now_ns()-t0)/(5ULL*1000ULL);
  uint64_t csum = 0xcbf29ce484222325ULL;
  for(int64_t i=0;i<n;i++){ csum ^= (uint64_t)a[i]; csum *= 0x100000001b3ULL; }
  printf("{\\"csum\\":\\"%llu\\",\\"avg_us\\":%llu}\\n",(unsigned long long)csum,(unsigned long long)avg_us);
  return 0;
}\n`);
      const runBuf = (lbl, o) => {
        const b = path.join(tmp, `buf_bin_${lbl}`);
        assert.equal(runCmd(clangBin, ['-O3', '-march=x86-64-v3', bufDrv, o, '-o', b]).status, 0);
        return JSON.parse(runCmd(b, []).stdout.trim());
      };
      const bufXN = runBuf('n', bNObj), bufXC = runBuf('c', bCObj), bufXR = runBuf('r', bRsObj);
      assert.equal(bufXN.csum, bufXC.csum, '4M buffer ADT Noble != C');
      assert.equal(bufXN.csum, bufXR.csum, '4M buffer ADT Noble != Rust');

      // Cross-compile Noble 4M Buffer+ADT to Apple M4 ARM64 Mach-O `.o` and run live vs Apple Clang `-O3`!
      const bArmRaw = path.join(tmp, 'buf_arm_raw.ll'), bArmO3 = path.join(tmp, 'buf_arm_o3.ll'), bArmObj = path.join(tmp, 'buf_arm.o');
      fs.writeFileSync(bArmRaw, bufArt.llvm_aarch64_darwin_ir);
      assert.equal(runCmd(opt21Bin, ['-passes=default<O3>', '-mcpu=apple-m4', '-S', bArmRaw, '-o', bArmO3]).status, 0);
      assert.equal(runCmd(llc21Bin, ['-march=aarch64', '-mcpu=apple-m4', '-O3', '-filetype=obj', bArmO3, '-o', bArmObj]).status, 0);
      const rDir = `/tmp/noble_hw16_${process.pid}`;
      assert.equal(runCmd('ssh', ['-o', 'BatchMode=yes', macHost, `mkdir -p ${rDir}`]).status, 0);
      assert.equal(runCmd('scp', ['-q', bArmObj, bCF, bufDrv, `${macHost}:${rDir}/`]).status, 0);
      const m16 = runCmd(
        'ssh',
        ['-o', 'BatchMode=yes', macHost, `clang -O3 ${rDir}/buf_drv.c ${rDir}/buf_arm.o -o ${rDir}/bn && clang -O3 ${rDir}/buf_drv.c ${rDir}/buf.c -o ${rDir}/bc && printf '{"noble":%s,"c":%s}\\n' "$(${rDir}/bn)" "$(${rDir}/bc)"; st=$?; rm -rf ${rDir}; exit $st`],
      );
      assert.equal(m16.status, 0, `Apple M4 buffer ADT failed:\n${m16.stdout}\n${m16.stderr}`);
      const m16Json = JSON.parse(m16.stdout.trim());
      assert.equal(m16Json.noble.csum, bufXC.csum);
      assert.equal(m16Json.c.csum, bufXC.csum);

      // C. Tuple (`pair`/`unpair`) carried across `iterate` loop (zero heap/stack alloc)
      const tupSrc = '0 1 pair swap [ unpair swap over i64.add pair ] iterate unpair drop';
      const tupArt = callJson(gpuLowerBin, { mode: 'lower-noble-native', fn_name: 'tuple_fib', num_inputs: 1, noble_source: tupSrc });
      const tRaw = path.join(tmp, 'tup_raw.ll'), tO3 = path.join(tmp, 'tup_o3.ll');
      fs.writeFileSync(tRaw, tupArt.llvm_x86_64_ir);
      assert.equal(runCmd(opt21Bin, ['-passes=default<O3>', '-mcpu=x86-64-v3', '-S', tRaw, '-o', tO3]).status, 0);
      assert.ok(!fs.readFileSync(tO3, 'utf8').includes('alloca'), 'tuple_fib must have ZERO stack alloca!');

      results['GPU-HW-16'] = {
        status: 'passed',
        adt_sum_dispatch: {
          alive2_noble_vs_c_and_rust: 'sound',
          mca_noble: mcaAdtN,
          mca_rust: mcaAdtR,
          x86_noble_ms: Number((adtXN.ns / 1e6).toFixed(2)),
          x86_c_ms: Number((adtXC.ns / 1e6).toFixed(2)),
          x86_rust_ms: Number((adtXR.ns / 1e6).toFixed(2)),
          noble_vs_c_ratio: Number((adtXN.ns / Math.max(1, adtXC.ns)).toFixed(3)),
          noble_vs_rust_ratio: Number((adtXN.ns / Math.max(1, adtXR.ns)).toFixed(3)),
        },
        tuple_pair_fib_zero_alloca: true,
        buffer_adt_4M_transform: {
          elements: 4194304,
          checksum_bit_exact: bufXC.csum,
          x86_noble_us: bufXN.avg_us,
          x86_c_us: bufXC.avg_us,
          x86_rust_us: bufXR.avg_us,
          x86_noble_vs_c_ratio: Number((bufXN.avg_us / Math.max(1, bufXC.avg_us)).toFixed(3)),
          x86_noble_vs_rust_ratio: Number((bufXN.avg_us / Math.max(1, bufXR.avg_us)).toFixed(3)),
          apple_m4_noble_us: m16Json.noble.avg_us,
          apple_m4_c_us: m16Json.c.avg_us,
          apple_m4_noble_vs_c_ratio: Number((m16Json.noble.avg_us / Math.max(1, m16Json.c.avg_us)).toFixed(3)),
        },
      };
    }

    // ═══════════════════════════════════════════════════════════════════════
    // GPU-HW-17: Last-Mile Machine-Code Binary Verification via `compiler-lab validate elf-facts` (GNU readelf 2.46) + `--replay` + Exact `.text` Byte Comparison vs `rustc -O3`
    // ═══════════════════════════════════════════════════════════════════════
    {
      // Compile `rwkv7_offset_poly` from both Noble and Rust into ELF `.o` files
      const polyArt = callJson(gpuLowerBin, {
        mode: 'lower-noble-native',
        fn_name: 'rwkv7_offset_poly',
        num_inputs: 2,
        noble_source: '26 i64.mul i64.add 65536 i64.mul',
      });
      const pNRaw = path.join(tmp, 'elf_poly_n.ll'), pNO3 = path.join(tmp, 'elf_poly_n_o3.ll'), pNObj = path.join(tmp, 'rwkv7_noble.o');
      fs.writeFileSync(pNRaw, polyArt.llvm_x86_64_ir);
      assert.equal(runCmd(opt21Bin, ['-passes=default<O3>', '-mcpu=x86-64-v3', '-S', pNRaw, '-o', pNO3]).status, 0);
      assert.equal(runCmd(llc21Bin, ['-O3', '-mcpu=x86-64-v3', '-filetype=obj', pNO3, '-o', pNObj]).status, 0);

      const pRsF = path.join(tmp, 'elf_poly.rs'), pRsObj = path.join(tmp, 'rwkv7_rust.o');
      fs.writeFileSync(pRsF, `#![crate_type = "lib"]
#[unsafe(no_mangle)]
pub extern "C" fn rwkv7_offset_poly(a: i64, b: i64) -> i64 {
  a.wrapping_add(b.wrapping_mul(26)).wrapping_mul(65536)
}\n`);
      assert.equal(runCmd('rustc', ['-C', 'opt-level=3', '-C', 'target-cpu=x86-64-v3', '--emit=obj', pRsF, '-o', pRsObj]).status, 0);
      elfCandidates.unshift({ name: 'rwkv7_offset_poly', nobleObj: pNObj, rustObj: pRsObj });

      const elfReqPath = path.join(tmp, 'elf_facts_req.json');
      const elfOutDir = path.join(tmp, 'elf_facts_out');
      const elfReplayDir = path.join(tmp, 'elf_facts_replay');
      const inputs = [];
      for (const c of elfCandidates) {
        inputs.push({ locator: `${c.name}_noble.o`, path: c.nobleObj, blake3: null });
        inputs.push({ locator: `${c.name}_rust.o`, path: c.rustObj, blake3: null });
      }
      fs.writeFileSync(elfReqPath, JSON.stringify({
        schema: 1,
        profile: 'elf-facts-v1',
        scope: 'explicit-input-inventory',
        inputs,
        queries: ['dependencies', 'layout', 'symbols', 'relocations', 'candidate-providers'],
        runtime_bindings: 'not-requested',
      }, null, 2));

      const efRes = runCmd(compilerLabBin, ['validate', 'elf-facts', '--request', elfReqPath, '--readelf', readelf246Bin, '--out', elfOutDir]);
      assert.equal(efRes.status, 0, `compiler-lab validate elf-facts failed:\n${efRes.stdout}\n${efRes.stderr}`);
      const efRep = JSON.parse(fs.readFileSync(path.join(elfOutDir, 'report.json'), 'utf8'));
      assert.equal(efRep.outcome, 'pass', `elf-facts outcome != pass: ${JSON.stringify(efRep)}`);

      // Producer-free `--replay` verification!
      const efReplay = runCmd(compilerLabBin, ['validate', 'elf-facts', '--replay', elfOutDir, '--readelf', readelf246Bin, '--out', elfReplayDir]);
      assert.equal(efReplay.status, 0, `compiler-lab validate elf-facts --replay failed:\n${efReplay.stdout}\n${efReplay.stderr}`);
      const efReplayRep = JSON.parse(fs.readFileSync(path.join(elfReplayDir, 'report.json'), 'utf8'));
      assert.equal(efReplayRep.outcome, 'pass');

      // Extract exact `.text` machine-code bytes from `elf-facts` layout & compare Noble ELF vs Rust ELF byte-for-byte!
      const extractTextBytes = (objPath, fnName) => {
        const od = runCmd(llvmObjdumpBin, ['-d', `--disassemble-symbols=${fnName}`, objPath]);
        assert.equal(od.status, 0, `llvm-objdump failed:\n${od.stderr}`);
        const bytes = [];
        for (const line of od.stdout.split('\n')) {
          const m = line.match(/^\s*[0-9a-f]+:\s+((?:[0-9a-f]{2}\s+)+)/);
          if (m) {
            for (const b of m[1].trim().split(/\s+/)) bytes.push(b);
          }
        }
        return bytes.join(' ');
      };

      const layoutQuery = efRep.queries.find((q) => q.id === 'layout');
      const relocQuery = efRep.queries.find((q) => q.id === 'relocations');
      const byteComparisons = {};
      for (const c of elfCandidates) {
        const nHex = extractTextBytes(c.nobleObj, c.name);
        const rHex = extractTextBytes(c.rustObj, c.name);
        const nRelocs = relocQuery.rows.filter((r) => r.locator === `${c.name}_noble.o` && r.relocation?.section !== '.eh_frame').length;
        const nTextSec = layoutQuery.rows.find((r) => r.locator === `${c.name}_noble.o` && r.section?.name === '.text');
        assert.equal(nRelocs, 0, `Noble ${c.name} must have 0 non-eh_frame relocations`);
        byteComparisons[c.name] = {
          noble_text_hex: nHex,
          rust_text_hex: rHex,
          noble_bytes_len: nHex.split(' ').filter(Boolean).length,
          rust_bytes_len: rHex.split(' ').filter(Boolean).length,
          byte_for_byte_identical_to_rustc_o3: nHex === rHex,
          noble_non_eh_relocations: nRelocs,
          noble_text_section_bytes: nTextSec ? (nTextSec.file_range.end_exclusive - nTextSec.file_range.start) : null,
        };
      }
      assert.equal(byteComparisons.rwkv7_offset_poly.byte_for_byte_identical_to_rustc_o3, true, 'expected rwkv7_offset_poly .text to be byte-for-byte identical to rustc -O3!');

      results['GPU-HW-17'] = {
        status: 'passed',
        compiler_lab_elf_facts_outcome: efRep.outcome,
        compiler_lab_elf_facts_replay_outcome: efReplayRep.outcome,
        readelf_tool: readelf246Bin,
        byte_level_comparisons: byteComparisons,
      };
    }

    console.log(JSON.stringify({ schema: 'noble-frontier-verification/v1', status: 'passed', cases: results }, null, 2));
  } finally {
    fs.rmSync(tmp, { recursive: true, force: true });
  }
}

main();
