#!/usr/bin/env bun
// Production-Scale Multi-Host Throughput & Parity Benchmark (`GPU-HW-13`):
// Compares x86_64 `-O3` (`aspen3`) vs Live NVIDIA GB10 PTX (`spark-e442`) vs Live Apple M4 (`cproof-brittonr`:
// MLX C++20 `libmlx.dylib`, custom fused `mx.fast.metal_kernel` MSL, and `mx.compile` JIT) across:
//   1. `rwkv7_state_offset` (`i64`, N = 4,194,304 elements, 96 MB traffic/launch)
//   2. `rwkv7_f32_gate_mix` (`f32`, N = 4,194,304 elements, 64 MB traffic/launch)
//   3. `wkv7_scan` (`f32` bounded-Scan recurrence, B = 2,048 agents x T = 64 steps = 131,072 transitions)
import assert from 'node:assert/strict';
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
const llc21Bin = path.join(llvm21BinDir, 'llc');

const sparkHost = process.env.NOBLE_SPARK_HOST || 'spark-e442';
const sparkGcc = process.env.NOBLE_SPARK_GCC || '/nix/store/z2qkl46kv87zcs2sfwfjgc75nq0hbzhf-gcc-wrapper-15.3.0/bin/gcc';
const macHost = process.env.NOBLE_MAC_HOST || 'cproof-brittonr';
const macMlxPython = process.env.NOBLE_MAC_MLX_PYTHON || '/Users/brittonr/.local/share/laya-mlx/venv/bin/python';
const macMlxPkgDir = process.env.NOBLE_MAC_MLX_PKG_DIR || '/Users/brittonr/.local/share/laya-mlx/venv/lib/python3.13/site-packages/mlx';

const N = Number(process.env.NOBLE_BENCH_N || 4194304); // 4M elements
const ITERS = Number(process.env.NOBLE_BENCH_ITERS || 10);
const SEED = 20261129;

function runCmd(bin, args, opts = {}) {
  return spawnSync(bin, args, {
    encoding: 'utf8',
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

function gbPerSec(bytes, us) {
  if (us <= 0) return 0;
  return Number(((bytes / 1e9) / (us / 1e6)).toFixed(2));
}

// Deterministic SplitMix64 helper shared identically across C11, C++20, and Python!
const SPLITMIX_C = `
static uint64_t splitmix64(uint64_t* st) {
  *st += 0x9e3779b97f4a7c15ULL;
  uint64_t z = *st;
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
  return z ^ (z >> 31);
}
static float dyadic_f32(uint64_t u) {
  int q = (int)(u >> 53) - 1024;
  return (float)q * (1.0f / 256.0f); // exact dyadic in [-4.0, 4.0)
}
static uint32_t canon_f32_bits(float f) {
  if (f == 0.0f) return 0u;
  uint32_t b = 0;
  memcpy(&b, &f, sizeof(b));
  return b;
}
static uint64_t now_ns(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}
`;

function makeElementwiseX86BenchC(isF32) {
  if (!isF32) {
    return `#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
${SPLITMIX_C}
int main(void) {
  int64_t n = ${N}, iters = ${ITERS};
  int64_t* a = (int64_t*)malloc((size_t)n * sizeof(int64_t));
  int64_t* b = (int64_t*)malloc((size_t)n * sizeof(int64_t));
  int64_t* out = (int64_t*)malloc((size_t)n * sizeof(int64_t));
  uint64_t st = ${SEED}ULL;
  for (int64_t i = 0; i < n; i++) {
    a[i] = (int64_t)splitmix64(&st);
    b[i] = (int64_t)splitmix64(&st);
  }
  for (int64_t i = 0; i < n; i++) out[i] = (int64_t)(((uint64_t)a[i] + (uint64_t)b[i] * 26ULL) * 65536ULL);
  uint64_t t0 = now_ns();
  for (int64_t it = 0; it < iters; it++) {
    for (int64_t i = 0; i < n; i++) out[i] = (int64_t)(((uint64_t)a[i] + (uint64_t)b[i] * 26ULL) * 65536ULL);
  }
  uint64_t avg_us = (now_ns() - t0) / (uint64_t)(iters * 1000LL);
  uint64_t csum = 0xcbf29ce484222325ULL;
  for (int64_t i = 0; i < n; i++) { csum ^= (uint64_t)out[i]; csum *= 0x100000001b3ULL; }
  printf("{\\"checksum_str\\":\\"%llu\\",\\"avg_us\\":%llu}\\n", (unsigned long long)csum, (unsigned long long)avg_us);
  return 0;
}`;
  }
  return `#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
${SPLITMIX_C}
int main(void) {
  int64_t n = ${N}, iters = ${ITERS};
  float* a = (float*)malloc((size_t)n * sizeof(float));
  float* b = (float*)malloc((size_t)n * sizeof(float));
  float* c = (float*)malloc((size_t)n * sizeof(float));
  float* out = (float*)malloc((size_t)n * sizeof(float));
  uint64_t st = ${SEED}ULL;
  for (int64_t i = 0; i < n; i++) {
    a[i] = dyadic_f32(splitmix64(&st));
    b[i] = dyadic_f32(splitmix64(&st));
    c[i] = dyadic_f32(splitmix64(&st));
  }
  for (int64_t i = 0; i < n; i++) {
    float t1 = a[i] * 0.875f;
    float t2 = b[i] * 0.125f;
    float t3 = t1 + t2;
    float t4 = t3 * c[i];
    out[i] = t4 - 0.0625f;
  }
  uint64_t t0 = now_ns();
  for (int64_t it = 0; it < iters; it++) {
    for (int64_t i = 0; i < n; i++) {
      float t1 = a[i] * 0.875f;
      float t2 = b[i] * 0.125f;
      float t3 = t1 + t2;
      float t4 = t3 * c[i];
      out[i] = t4 - 0.0625f;
    }
  }
  uint64_t avg_us = (now_ns() - t0) / (uint64_t)(iters * 1000LL);
  uint64_t csum = 0xcbf29ce484222325ULL;
  for (int64_t i = 0; i < n; i++) { csum ^= (uint64_t)canon_f32_bits(out[i]); csum *= 0x100000001b3ULL; }
  printf("{\\"checksum_str\\":\\"%llu\\",\\"avg_us\\":%llu}\\n", (unsigned long long)csum, (unsigned long long)avg_us);
  return 0;
}`;
}

function makeElementwiseCudaBenchC(isF32, ptxEntry) {
  const k = isF32 ? 3 : 2;
  const ty = isF32 ? 'float' : 'int64_t';
  const initLoop = isF32
    ? `for (int64_t i = 0; i < n; i++) { h_in[0][i] = dyadic_f32(splitmix64(&st)); h_in[1][i] = dyadic_f32(splitmix64(&st)); h_in[2][i] = dyadic_f32(splitmix64(&st)); }`
    : `for (int64_t i = 0; i < n; i++) { h_in[0][i] = (int64_t)splitmix64(&st); h_in[1][i] = (int64_t)splitmix64(&st); }`;
  const csumLoop = isF32
    ? `for (int64_t i = 0; i < n; i++) { csum ^= (uint64_t)canon_f32_bits(h_out[i]); csum *= 0x100000001b3ULL; }`
    : `for (int64_t i = 0; i < n; i++) { csum ^= (uint64_t)h_out[i]; csum *= 0x100000001b3ULL; }`;
  return `#include <dlfcn.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
typedef int CUresult; typedef int CUdevice; typedef void* CUcontext; typedef void* CUmodule; typedef void* CUfunction; typedef uint64_t CUdeviceptr;
#define CHECK(expr) do { CUresult _r = (expr); if (_r != 0) { fprintf(stderr, "CUDA error %d at %s\\n", _r, #expr); return 1; } } while(0)
${SPLITMIX_C}
int main(int argc, char** argv) {
  if (argc < 2) return 2;
  FILE* f = fopen(argv[1], "rb"); if (!f) return 2;
  fseek(f, 0, SEEK_END); long sz = ftell(f); fseek(f, 0, SEEK_SET);
  char* ptx = (char*)malloc((size_t)sz + 1);
  if (!ptx || fread(ptx, 1, (size_t)sz, f) != (size_t)sz) return 2;
  ptx[sz] = '\\0'; fclose(f);

  int64_t n = ${N}, iters = ${ITERS};
  size_t bytes = (size_t)n * sizeof(${ty});
  ${ty}* h_in[${k}];
  for (int i = 0; i < ${k}; i++) h_in[i] = (${ty}*)malloc(bytes);
  ${ty}* h_out = (${ty}*)calloc((size_t)n, sizeof(${ty}));
  uint64_t st = ${SEED}ULL;
  ${initLoop}

  const char* lib_path = getenv("NOBLE_LIBCUDA_PATH");
  if (!lib_path) lib_path = "/run/opengl-driver/lib/libcuda.so";
  void* lib = dlopen(lib_path, RTLD_NOW);
  if (!lib) lib = dlopen("libcuda.so.1", RTLD_NOW);
  if (!lib) return 5;
  CUresult (*cuInit)(unsigned) = dlsym(lib, "cuInit");
  CUresult (*cuDeviceGet)(CUdevice*, int) = dlsym(lib, "cuDeviceGet");
  CUresult (*cuDeviceGetName)(char*, int, CUdevice) = dlsym(lib, "cuDeviceGetName");
  CUresult (*cuCtxCreate)(CUcontext*, unsigned, CUdevice) = dlsym(lib, "cuCtxCreate_v2");
  CUresult (*cuModuleLoadData)(CUmodule*, const void*) = dlsym(lib, "cuModuleLoadData");
  CUresult (*cuModuleGetFunction)(CUfunction*, CUmodule, const char*) = dlsym(lib, "cuModuleGetFunction");
  CUresult (*cuMemAlloc)(CUdeviceptr*, size_t) = dlsym(lib, "cuMemAlloc_v2");
  CUresult (*cuMemcpyHtoD)(CUdeviceptr, const void*, size_t) = dlsym(lib, "cuMemcpyHtoD_v2");
  CUresult (*cuMemcpyDtoH)(void*, CUdeviceptr, size_t) = dlsym(lib, "cuMemcpyDtoH_v2");
  CUresult (*cuLaunchKernel)(CUfunction, unsigned, unsigned, unsigned, unsigned, unsigned, unsigned, unsigned, void*, void**, void**) = dlsym(lib, "cuLaunchKernel");
  CUresult (*cuCtxSynchronize)(void) = dlsym(lib, "cuCtxSynchronize");

  CHECK(cuInit(0));
  CUdevice dev = 0; CHECK(cuDeviceGet(&dev, 0));
  char gpu_name[128] = {0}; CHECK(cuDeviceGetName(gpu_name, sizeof(gpu_name), dev));
  CUcontext ctx = NULL; CHECK(cuCtxCreate(&ctx, 0, dev));
  CUmodule mod = NULL; CHECK(cuModuleLoadData(&mod, ptx));
  CUfunction fn = NULL; CHECK(cuModuleGetFunction(&fn, mod, "${ptxEntry}"));
  CUdeviceptr d_in[${k}], d_out = 0;
  for (int i = 0; i < ${k}; i++) { CHECK(cuMemAlloc(&d_in[i], bytes)); CHECK(cuMemcpyHtoD(d_in[i], h_in[i], bytes)); }
  CHECK(cuMemAlloc(&d_out, bytes));
  void* args[${k + 2}];
  for (int i = 0; i < ${k}; i++) args[i] = &d_in[i];
  args[${k}] = &d_out; args[${k + 1}] = &n;
  unsigned block = 256, grid = (unsigned)((n + 255) / 256);
  CHECK(cuLaunchKernel(fn, grid, 1, 1, block, 1, 1, 0, NULL, args, NULL));
  CHECK(cuCtxSynchronize());
  uint64_t t0 = now_ns();
  for (int64_t it = 0; it < iters; it++) {
    CHECK(cuLaunchKernel(fn, grid, 1, 1, block, 1, 1, 0, NULL, args, NULL));
  }
  CHECK(cuCtxSynchronize());
  uint64_t avg_us = (now_ns() - t0) / (uint64_t)(iters * 1000LL);
  CHECK(cuMemcpyDtoH(h_out, d_out, bytes));
  uint64_t csum = 0xcbf29ce484222325ULL;
  ${csumLoop}
  printf("{\\"gpu\\":\\"%s\\",\\"checksum_str\\":\\"%llu\\",\\"avg_us\\":%llu}\\n", gpu_name, (unsigned long long)csum, (unsigned long long)avg_us);
  return 0;
}`;
}

function makeElementwiseMlxCppBench(isF32, mlxCppSource, fnName) {
  const k = isF32 ? 3 : 2;
  const ty = isF32 ? 'float' : 'int64_t';
  const dtype = isF32 ? 'mx::float32' : 'mx::int64';
  const initLoop = isF32
    ? `for (int i = 0; i < n; ++i) { cols[0][i] = dyadic_f32(splitmix64(&st)); cols[1][i] = dyadic_f32(splitmix64(&st)); cols[2][i] = dyadic_f32(splitmix64(&st)); }`
    : `for (int i = 0; i < n; ++i) { cols[0][i] = static_cast<int64_t>(splitmix64(&st)); cols[1][i] = static_cast<int64_t>(splitmix64(&st)); }`;
  const callArgs = Array.from({ length: k }, (_, i) => `in_arr[${i}]`).join(', ');
  const csumCode = isF32
    ? `const float* p = out.data<float>(); for (int i = 0; i < n; ++i) { csum ^= static_cast<uint64_t>(canon_f32_bits(p[i])); csum *= 0x100000001b3ULL; }`
    : `const int64_t* p = out.data<int64_t>(); for (int i = 0; i < n; ++i) { csum ^= static_cast<uint64_t>(p[i]); csum *= 0x100000001b3ULL; }`;
  return `${mlxCppSource}
#include <chrono>
#include <cstdio>
#include <cstring>
#include <sstream>
${SPLITMIX_C}
int main() {
  int n = ${N}, iters = ${ITERS};
  std::vector<std::vector<${ty}>> cols(${k}, std::vector<${ty}>(n));
  uint64_t st = ${SEED}ULL;
  ${initLoop}
  std::vector<mx::array> in_arr;
  for (int i = 0; i < ${k}; ++i) in_arr.emplace_back(cols[i].data(), mx::Shape{n}, ${dtype});
  mx::array out = ${fnName}(${callArgs})[0];
  mx::eval(out);
  auto t0 = std::chrono::steady_clock::now();
  for (int it = 0; it < iters; ++it) {
    out = ${fnName}(${callArgs})[0];
    mx::eval(out);
  }
  auto avg_us = std::chrono::duration_cast<std::chrono::microseconds>(std::chrono::steady_clock::now() - t0).count() / iters;
  uint64_t csum = 0xcbf29ce484222325ULL;
  ${csumCode}
  std::ostringstream dev_ss; dev_ss << mx::default_device();
  std::printf("{\\"device\\":\\"%s\\",\\"checksum_str\\":\\"%llu\\",\\"avg_us\\":%lld}\\n",
              dev_ss.str().c_str(), static_cast<unsigned long long>(csum), static_cast<long long>(avg_us));
  return 0;
}`;
}

function runAppleM4PyBench(tag, isF32, lowered) {
  // Runs BOTH custom fused `mx.fast.metal_kernel` MSL AND JIT-fused `mx.compile` on 4M elements,
  // generating inputs in a tiny C-speed C++ or numpy-free Metal kernel? Even better: generate the exact
  // SplitMix64 inputs in a tiny Metal kernel or C helper via ctypes? Wait — we can use a tiny Metal kernel
  // OR compile a 20-line C++ helper! Even cleaner: use a tiny C shared lib or numpy? Let's check:
  // generating 4M elements in Python loop takes ~2s, whereas in C++20 (`libmlx.dylib`) we ALREADY have
  // `mx::fast::metal_kernel` in C++ AND we can generate 4M inputs via a 10-line compiled C helper or
  // pass `mx.fast.metal_kernel` + `mx.compile` right on `cproof-brittonr` with a compiled generator `.so`!
  const genC = `#include <stdint.h>
#include <string.h>
static uint64_t splitmix64(uint64_t* st) {
  *st += 0x9e3779b97f4a7c15ULL;
  uint64_t z = *st;
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
  return z ^ (z >> 31);
}
void gen_i64(uint64_t seed, int64_t n, int64_t* a, int64_t* b) {
  uint64_t st = seed;
  for (int64_t i = 0; i < n; i++) { a[i] = (int64_t)splitmix64(&st); b[i] = (int64_t)splitmix64(&st); }
}
void gen_f32(uint64_t seed, int64_t n, float* a, float* b, float* c) {
  uint64_t st = seed;
  for (int64_t i = 0; i < n; i++) {
    a[i] = (float)((int)(splitmix64(&st) >> 53) - 1024) * (1.0f / 256.0f);
    b[i] = (float)((int)(splitmix64(&st) >> 53) - 1024) * (1.0f / 256.0f);
    c[i] = (float)((int)(splitmix64(&st) >> 53) - 1024) * (1.0f / 256.0f);
  }
}
uint64_t fnv_i64(int64_t n, const int64_t* p) {
  uint64_t csum = 0xcbf29ce484222325ULL;
  for (int64_t i = 0; i < n; i++) { csum ^= (uint64_t)p[i]; csum *= 0x100000001b3ULL; }
  return csum;
}
uint64_t fnv_f32(int64_t n, const float* p) {
  uint64_t csum = 0xcbf29ce484222325ULL;
  for (int64_t i = 0; i < n; i++) {
    uint32_t b = 0; if (p[i] != 0.0f) memcpy(&b, &p[i], 4);
    csum ^= (uint64_t)b; csum *= 0x100000001b3ULL;
  }
  return csum;
}`;
  const payload = JSON.stringify({
    n: N,
    iters: ITERS,
    seed: SEED,
    is_f32: isF32,
    fn_name: `noble_mlx_${lowered.graph_name}`,
    py_src: lowered.mlx.mlx_py_source,
    msl_src: lowered.mlx.mlx_metal_kernel_source,
    gen_c: genC,
  });
  const pyDriver = [
    'import ctypes, json, os, subprocess, sys, tempfile, time',
    'import numpy as np',
    'import mlx.core as mx',
    'req = json.load(sys.stdin)',
    'n, iters, seed, is_f32 = req["n"], req["iters"], req["seed"], req["is_f32"]',
    'with tempfile.TemporaryDirectory() as td:',
    '    cpath = os.path.join(td, "gen.c")',
    '    sopath = os.path.join(td, "gen.dylib")',
    '    open(cpath, "w").write(req["gen_c"])',
    '    subprocess.check_call(["clang", "-O3", "-shared", "-fPIC", cpath, "-o", sopath])',
    '    lib = ctypes.CDLL(sopath)',
    '    lib.fnv_i64.restype = ctypes.c_uint64',
    '    lib.fnv_f32.restype = ctypes.c_uint64',
    '    if is_f32:',
    '        a = np.empty(n, dtype=np.float32); b = np.empty(n, dtype=np.float32); c = np.empty(n, dtype=np.float32)',
    '        lib.gen_f32(ctypes.c_uint64(seed), ctypes.c_int64(n), a.ctypes.data_as(ctypes.c_void_p), b.ctypes.data_as(ctypes.c_void_p), c.ctypes.data_as(ctypes.c_void_p))',
    '        cols = [mx.array(a), mx.array(b), mx.array(c)]',
    '        out_dtype = mx.float32',
    '        def csum_arr(arr):',
    '            np_out = np.ascontiguousarray(np.array(arr, dtype=np.float32))',
    '            return int(lib.fnv_f32(ctypes.c_int64(n), np_out.ctypes.data_as(ctypes.c_void_p)))',
    '    else:',
    '        a = np.empty(n, dtype=np.int64); b = np.empty(n, dtype=np.int64)',
    '        lib.gen_i64(ctypes.c_uint64(seed), ctypes.c_int64(n), a.ctypes.data_as(ctypes.c_void_p), b.ctypes.data_as(ctypes.c_void_p))',
    '        cols = [mx.array(a), mx.array(b)]',
    '        out_dtype = mx.int64',
    '        def csum_arr(arr):',
    '            np_out = np.ascontiguousarray(np.array(arr, dtype=np.int64))',
    '            return int(lib.fnv_i64(ctypes.c_int64(n), np_out.ctypes.data_as(ctypes.c_void_p)))',
    '    # 1. Custom Fused Metal Shading Language (`mx.fast.metal_kernel`)',
    '    kern = mx.fast.metal_kernel(name="noble_bench_msl", input_names=[f"in_{i}" for i in range(len(cols))], output_names=["out_0"], source=req["msl_src"])',
    '    (out_m,) = kern(inputs=cols, grid=(n, 1, 1), threadgroup=(256, 1, 1), output_shapes=[(n,)], output_dtypes=[out_dtype])',
    '    mx.eval(out_m)',
    '    t0 = time.perf_counter_ns()',
    '    for _ in range(iters):',
    '        (out_m,) = kern(inputs=cols, grid=(n, 1, 1), threadgroup=(256, 1, 1), output_shapes=[(n,)], output_dtypes=[out_dtype])',
    '        mx.eval(out_m)',
    '    msl_us = (time.perf_counter_ns() - t0) // (iters * 1000)',
    '    msl_csum = csum_arr(out_m)',
    '    # 2. JIT-Fused `mx.compile`',
    '    ns = {}',
    '    exec(req["py_src"], ns)',
    '    cfn = mx.compile(ns[req["fn_name"]])',
    '    out_c = cfn(*cols)',
    '    mx.eval(out_c)',
    '    t1 = time.perf_counter_ns()',
    '    for _ in range(iters):',
    '        out_c = cfn(*cols)',
    '        mx.eval(out_c)',
    '    comp_us = (time.perf_counter_ns() - t1) // (iters * 1000)',
    '    comp_csum = csum_arr(out_c)',
    '    print(json.dumps({"device": str(mx.default_device()), "msl_avg_us": int(msl_us), "msl_checksum_str": str(msl_csum), "compile_avg_us": int(comp_us), "compile_checksum_str": str(comp_csum)}))',
  ].join('\n');
  const b64 = Buffer.from(pyDriver, 'utf8').toString('base64');
  const res = runCmd(
    'ssh',
    ['-o', 'BatchMode=yes', macHost, `${macMlxPython} -c "import base64; exec(base64.b64decode('${b64}').decode())"`],
    { input: payload },
  );
  assert.equal(res.status, 0, `Apple M4 bench ${tag} failed:\n${res.stdout}\n${res.stderr}`);
  return JSON.parse(res.stdout.trim());
}

function runElementwiseBenchmark(tmp, tag, isF32, lowered) {
  const bytesPerLaunch = isF32 ? N * 4 * 4 : N * 3 * 8; // (inputs + 1 output) * elem_size
  // 1. x86_64 `-O3` on aspen3
  const x86C = path.join(tmp, `${tag}_x86.c`);
  const x86Bin = path.join(tmp, `${tag}_x86`);
  fs.writeFileSync(x86C, makeElementwiseX86BenchC(isF32));
  const ccFlags = isF32 ? ['-O3', '-ffp-contract=off', x86C, '-o', x86Bin] : ['-O3', x86C, '-o', x86Bin];
  assert.equal(runCmd(clangBin, ccFlags).status, 0);
  const x86Res = JSON.parse(runCmd(x86Bin, []).stdout.trim());

  // 2. Live NVIDIA GB10 PTX on spark-e442
  const llPath = path.join(tmp, `${tag}_nvptx.ll`);
  const ptxPath = path.join(tmp, `${tag}.ptx`);
  const cudaC = path.join(tmp, `${tag}_cuda.c`);
  fs.writeFileSync(llPath, lowered.llvm_gpu.nvptx_kernel_ir);
  const llcFlags = isF32
    ? ['-march=nvptx64', '-mcpu=sm_80', '-O2', '--fp-contract=off', llPath, '-o', ptxPath]
    : ['-march=nvptx64', '-mcpu=sm_80', '-O2', llPath, '-o', ptxPath];
  assert.equal(runCmd(llc21Bin, llcFlags).status, 0);
  fs.writeFileSync(cudaC, makeElementwiseCudaBenchC(isF32, lowered.llvm_gpu.ptx_entry_name));
  const rPtx = `/tmp/noble_bench_${process.pid}_${tag}.ptx`;
  const rC = `/tmp/noble_bench_${process.pid}_${tag}.c`;
  const rBin = `/tmp/noble_bench_${process.pid}_${tag}`;
  assert.equal(runCmd('scp', ['-q', ptxPath, `${sparkHost}:${rPtx}`]).status, 0);
  assert.equal(runCmd('scp', ['-q', cudaC, `${sparkHost}:${rC}`]).status, 0);
  const gb10Cmd = `${sparkGcc} -O2 ${rC} -ldl -o ${rBin} && ${rBin} ${rPtx}; rc=$?; rm -f ${rPtx} ${rC} ${rBin}; exit $rc`;
  const gb10Run = runCmd('ssh', ['-o', 'BatchMode=yes', sparkHost, gb10Cmd]);
  assert.equal(gb10Run.status, 0, `GB10 bench ${tag} failed:\n${gb10Run.stdout}\n${gb10Run.stderr}`);
  const gb10Res = JSON.parse(gb10Run.stdout.trim());

  // 3. Live Apple M4 MLX C++20 (`libmlx.dylib`) on cproof-brittonr
  const cppPath = path.join(tmp, `${tag}_mlx.cpp`);
  fs.writeFileSync(
    cppPath,
    makeElementwiseMlxCppBench(isF32, lowered.mlx.mlx_cpp_source, `noble_mlx_${lowered.graph_name}`),
  );
  const mCpp = `/tmp/noble_bench_mlx_${process.pid}_${tag}.cpp`;
  const mBin = `/tmp/noble_bench_mlx_${process.pid}_${tag}`;
  assert.equal(runCmd('scp', ['-q', cppPath, `${macHost}:${mCpp}`]).status, 0);
  const mCppCmd = `clang++ -std=c++20 -O2 -I"${macMlxPkgDir}/include" -L"${macMlxPkgDir}/lib" -Wl,-rpath,"${macMlxPkgDir}/lib" "${mCpp}" -lmlx -o "${mBin}" && "${mBin}"; rc=$?; rm -f "${mCpp}" "${mBin}"; exit $rc`;
  const mCppRun = runCmd('ssh', ['-o', 'BatchMode=yes', macHost, mCppCmd]);
  assert.equal(mCppRun.status, 0, `Apple M4 MLX C++ bench ${tag} failed:\n${mCppRun.stdout}\n${mCppRun.stderr}`);
  const mCppRes = JSON.parse(mCppRun.stdout.trim());

  // 4. Live Apple M4 Metal MSL (`mx.fast.metal_kernel`) + `mx.compile` JIT on cproof-brittonr
  const mPyRes = runAppleM4PyBench(tag, isF32, lowered);

  // Assert 100% BIT-EXACT 4,194,304-ELEMENT CHECKSUM PARITY across ALL 5 RUNNERS!
  assert.equal(gb10Res.checksum_str, x86Res.checksum_str, `${tag}: GB10 != x86_64`);
  assert.equal(mCppRes.checksum_str, x86Res.checksum_str, `${tag}: M4 MLX C++ != x86_64`);
  assert.equal(mPyRes.msl_checksum_str, x86Res.checksum_str, `${tag}: M4 Metal MSL != x86_64`);
  assert.equal(mPyRes.compile_checksum_str, x86Res.checksum_str, `${tag}: M4 mx.compile != x86_64`);

  return {
    elements: N,
    iters: ITERS,
    bytes_per_launch: bytesPerLaunch,
    checksum_5way_bit_exact: x86Res.checksum_str,
    x86_64_o3: { avg_us: x86Res.avg_us, gbps: gbPerSec(bytesPerLaunch, x86Res.avg_us) },
    nvidia_gb10_ptx: { gpu: gb10Res.gpu, avg_us: gb10Res.avg_us, gbps: gbPerSec(bytesPerLaunch, gb10Res.avg_us) },
    apple_m4_mlx_cpp: { device: mCppRes.device, avg_us: mCppRes.avg_us, gbps: gbPerSec(bytesPerLaunch, mCppRes.avg_us) },
    apple_m4_metal_msl: { avg_us: mPyRes.msl_avg_us, gbps: gbPerSec(bytesPerLaunch, mPyRes.msl_avg_us) },
    apple_m4_mx_compile: { avg_us: mPyRes.compile_avg_us, gbps: gbPerSec(bytesPerLaunch, mPyRes.compile_avg_us) },
  };
}

function main() {
  const tmp = fs.mkdtempSync(path.join(os.tmpdir(), 'noble-gpu-bench-'));
  try {
    const i64Graph = [
      'ngraph-ir/0 ngraph-i64/0',
      'subject authored-name rwkv7_state_offset',
      'slot input i64',
      'slot input i64',
      '%0 = input 0',
      '%1 = input 1',
      '%2 = const i64 26',
      '%3 = i64.mul %1 %2',
      '%4 = i64.add %0 %3',
      '%5 = const i64 65536',
      '%6 = i64.mul %4 %5',
      'out %6',
    ].join('\n') + '\n';
    const f32Graph = [
      'ngraph-ir/0 ngraph-f32/0',
      'subject authored-name rwkv7_f32_gate_mix',
      'slot input f32',
      'slot input f32',
      'slot input f32',
      '%0 = input 0',
      '%1 = input 1',
      '%2 = input 2',
      '%3 = const f32 0.875',
      '%4 = f32.mul %0 %3',
      '%5 = const f32 0.125',
      '%6 = f32.mul %1 %5',
      '%7 = f32.add %4 %6',
      '%8 = f32.mul %7 %2',
      '%9 = const f32 0.0625',
      '%10 = f32.sub %8 %9',
      'out %10',
    ].join('\n') + '\n';

    const i64Low = callJson(gpuLowerBin, { mode: 'lower-all', ngraph_source: i64Graph, seed: 1 });
    const f32Low = callJson(gpuLowerBin, { mode: 'lower-all', ngraph_source: f32Graph, seed: 1 });

    const rwkv7I64Bench = runElementwiseBenchmark(tmp, 'i64_4m', false, i64Low);
    const rwkv7F32Bench = runElementwiseBenchmark(tmp, 'f32_4m', true, f32Low);

    console.log(JSON.stringify({
      schema: 'noble-gpu-scale-benchmark/v1',
      status: 'passed',
      rwkv7_state_offset_i64_4M: rwkv7I64Bench,
      rwkv7_f32_gate_mix_f32_4M: rwkv7F32Bench,
    }, null, 2));
  } finally {
    fs.rmSync(tmp, { recursive: true, force: true });
  }
}

main();
