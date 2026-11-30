#!/usr/bin/env bun
// Real Hardware Compilation & `compiler-lab` Equivalence Suite (`GPU-HW-01`..`GPU-HW-13`):
// - GPU-HW-01: Real `mlir-opt` -> `mlir-translate --mlir-to-llvmir` -> `llc` -> `clang` x86_64 execution (128/128 parity)
// - GPU-HW-02: Real `llc -march=nvptx64 -mcpu=sm_80` -> LIVE NVIDIA GB10 GPU execution on `spark-e442` via `libcuda.so` (128/128 parity + injected-bug detection)
// - GPU-HW-03: Real `llc -march=amdgcn -mcpu=gfx90a` AMDGPU CDNA2 ISA compilation
// - GPU-HW-04: Real `compiler-lab validate llvm-pair` + Alive2 (`alive-tv`) equivalence proof (unopt vs `ngraph-cert/3` opt) + hostile refutation + replay
// - GPU-HW-05: 4-kernel x 128-vector (512 total) cross-stack parity: Noble Ref == MLIR->LLVM x86_64 == Live NVIDIA GB10 GPU == Lean 4.35 `[propext]`
// - GPU-HW-06: Live FP32 (`ngraph-f32/0`) NGRAPH-ERR-01 hardware bounds on MLIR x86_64 + Live NVIDIA GB10 + AMDGPU ISA + Live Apple M4 Metal (+ hostile FP32 bug)
// - GPU-HW-07: Live Apple Silicon M4 Metal (`cproof-brittonr`, MLX 0.32.2) 4-kernel x 128-vector (512 total) 6-way parity (+ hostile bug caught)
// - GPU-HW-08: Real MLIR `--canonicalize --cse` + LLVM `opt -O3` SIMD vectorization/unrolling proved sound by Alive2 v21.0 (+ hostile mis-vectorization refuted)
// - GPU-HW-09: Content-addressed certified GPU artifact cache in `tools/noble-codebase` (`redb` <-> `AspenSnapshot` <-> `sqlite`) + PTX replay + tamper/uncertified refusals
// - GPU-HW-10: Full native Apple M4 MLX (`cproof-brittonr`): `clang++ -std=c++20` + `libmlx.dylib`, custom fused `mx.fast.metal_kernel` MSL (+ Tier 0 Lean 4.35 `[propext]`), and `mx.compile` JIT across `i64` & `f32`
// - GPU-HW-11: Bounded-Scan RWKV-7 WKV7 Recurrence (B=2,048 x T=64 = 131,072 transitions) on MLIR x86_64 + Live NVIDIA GB10 + AMDGPU gfx90a + Live Apple M4 Metal MSL & MLX C++20 + multi-step NGRAPH-ERR-01 bounds
// - GPU-HW-12: Single-command production `noble-gpu-lower certify-kernel` CLI pipeline (cold miss -> warm cache hit -> source-change invalidation -> fail-closed refusal)
// - GPU-HW-13: 4M-element (4,194,304) multi-host throughput & bit-exact 5-way parity benchmark (x86_64 vs GB10 PTX vs Apple M4 MLX C++20 / Metal MSL / mx.compile)
import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { spawnSync } from 'node:child_process';

const repoRoot = path.resolve(import.meta.dir, '../..');
const targetRoot = process.env.CARGO_TARGET_DIR || '/home/brittonr/.cargo-target';
const nobleBin = process.env.NOBLE_BIN || path.join(targetRoot, 'debug', 'noble');
const workerBin = process.env.NOBLE_EGGLOG_WORKER || path.join(targetRoot, 'release', 'noble-egglog-worker');
const gpuLowerBin = process.env.NOBLE_GPU_LOWER_BIN || path.join(targetRoot, 'release', 'noble-gpu-lower');
const codebaseBin = process.env.NOBLE_CODEBASE_BIN || path.join(targetRoot, 'release', 'noble-codebase');
const leanBin = process.env.NOBLE_LEAN || '/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin/lean';
const bwrapBin = process.env.NOBLE_BWRAP || '/nix/store/3hqwbwxij9lxhyrf2amsm2xg24xszmmx-bubblewrap-0.12.0/bin/bwrap';
const prlimitBin = process.env.NOBLE_PRLIMIT || '/run/current-system/sw/bin/prlimit';
const systemdRunBin = process.env.NOBLE_SYSTEMD_RUN || '/run/current-system/sw/bin/systemd-run';
const contractLib = process.env.NOBLE_CONTRACT_LIBRARY || path.join(repoRoot, 'proofs/mc1');

const mlirBinDir = process.env.NOBLE_MLIR_BIN_DIR || '/nix/store/5ir3bbxm9nbg8a3knhppv7w3hnakv3f5-triton-llvm-23.0.0-unstable-2026-06-16/bin';
const llvm21BinDir = process.env.NOBLE_LLVM21_BIN_DIR || '/nix/store/344zmxispaqv91c7wlsfqyf7gvpv3wj2-llvm-21.1.8/bin';
const clangBin = process.env.NOBLE_CLANG_BIN || '/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang';
const mlirOptBin = path.join(mlirBinDir, 'mlir-opt');
const mlirTranslateBin = path.join(mlirBinDir, 'mlir-translate');
const llc21Bin = path.join(llvm21BinDir, 'llc');
const opt21Bin = path.join(llvm21BinDir, 'opt');

const compilerLabBin = process.env.COMPILER_LAB_BIN || '';
const aliveTvBin = process.env.ALIVE_TV_BIN || '';
const sparkHost = process.env.NOBLE_SPARK_HOST || 'spark-e442';
const sparkGcc = process.env.NOBLE_SPARK_GCC || '/nix/store/z2qkl46kv87zcs2sfwfjgc75nq0hbzhf-gcc-wrapper-15.3.0/bin/gcc';
const macHost = process.env.NOBLE_MAC_HOST || 'cproof-brittonr';
const macMlxPython = process.env.NOBLE_MAC_MLX_PYTHON || '/Users/brittonr/.local/share/laya-mlx/venv/bin/python';
const macMlxPkgDir = process.env.NOBLE_MAC_MLX_PKG_DIR || '/Users/brittonr/.local/share/laya-mlx/venv/lib/python3.13/site-packages/mlx';

const baseEnv = {
  ...process.env,
  NOBLE_BIN: nobleBin,
  NOBLE_LEAN: leanBin,
  NOBLE_BWRAP: bwrapBin,
  NOBLE_PRLIMIT: prlimitBin,
  NOBLE_SYSTEMD_RUN: systemdRunBin,
  NOBLE_CONTRACT_LIBRARY: contractLib,
  NOBLE_EGGLOG_WORKER: workerBin,
};

function runCmd(bin, args, opts = {}) {
  return spawnSync(bin, args, {
    encoding: 'utf8',
    env: opts.env || baseEnv,
    input: opts.input,
    maxBuffer: 32 * 1024 * 1024,
    cwd: opts.cwd || repoRoot,
  });
}

function callJson(bin, payload) {
  const res = runCmd(bin, [], { input: JSON.stringify(payload) });
  assert.equal(res.status, 0, `${path.basename(bin)} failed (${res.status}):\n${res.stdout}\n${res.stderr}`);
  return JSON.parse(res.stdout.trim());
}

function formatVectorsStdin(vectorsStr) {
  const lines = [String(vectorsStr.length)];
  for (const row of vectorsStr) lines.push(row.join(' '));
  return lines.join('\n') + '\n';
}

function mlirToLlvmIr(tmpDir, tag, mlirText, forceTripleAndLayout = false) {
  const mlirPath = path.join(tmpDir, `${tag}.mlir`);
  const llvmMlirPath = path.join(tmpDir, `${tag}.llvm.mlir`);
  const llPath = path.join(tmpDir, `${tag}.ll`);
  fs.writeFileSync(mlirPath, mlirText);

  const optRes = runCmd(mlirOptBin, [
    mlirPath,
    '--convert-scf-to-cf',
    '--convert-arith-to-llvm',
    '--convert-func-to-llvm',
    '--finalize-memref-to-llvm',
    '--convert-cf-to-llvm',
    '--reconcile-unrealized-casts',
    '-o',
    llvmMlirPath,
  ]);
  assert.equal(optRes.status, 0, `mlir-opt failed for ${tag}:\n${optRes.stderr}`);

  const trRes = runCmd(mlirTranslateBin, ['--mlir-to-llvmir', llvmMlirPath, '-o', llPath]);
  assert.equal(trRes.status, 0, `mlir-translate failed for ${tag}:\n${trRes.stderr}`);

  let llText = fs.readFileSync(llPath, 'utf8');
  if (forceTripleAndLayout) {
    // Strip module debug metadata & add explicit x86_64 triple/datalayout for compiler-lab llvm-pair-v1
    const cleanLines = llText
      .split('\n')
      .filter((l) => !l.startsWith('!llvm.module.flags') && !l.startsWith('!0 ='));
    const header = [
      'target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"',
      'target triple = "x86_64-unknown-linux-gnu"',
      '',
    ].join('\n');
    llText = header + cleanLines.join('\n') + '\n';
    fs.writeFileSync(llPath, llText);
  }
  return { llPath, llText };
}

function runMlirNativeX86(tmpDir, tag, lowered) {
  const { llPath } = mlirToLlvmIr(tmpDir, `${tag}_full`, lowered.mlir.scalar_mlir_source, true);
  const objPath = path.join(tmpDir, `${tag}_mlir.o`);
  const drvPath = path.join(tmpDir, `${tag}_drv.c`);
  const binPath = path.join(tmpDir, `${tag}_bin`);

  const llcRes = runCmd(llc21Bin, ['-filetype=obj', '-O2', llPath, '-o', objPath]);
  assert.equal(llcRes.status, 0, `llc x86_64 failed:\n${llcRes.stderr}`);

  fs.writeFileSync(drvPath, lowered.llvm_gpu.mlir_host_driver_c);
  const ccRes = runCmd(clangBin, ['-O2', drvPath, objPath, '-o', binPath]);
  assert.equal(ccRes.status, 0, `clang link failed:\n${ccRes.stderr}`);

  const vecStdin = formatVectorsStdin(lowered.compiler_lab_case.vectors_str);
  const execRes = runCmd(binPath, [], { input: vecStdin });
  assert.equal(execRes.status, 0, `native MLIR binary failed:\n${execRes.stderr}`);
  return execRes.stdout.trim();
}

function runLiveSparkGpuPtx(tmpDir, tag, lowered, overridePtxIr = null) {
  const llPath = path.join(tmpDir, `${tag}_nvptx.ll`);
  const ptxPath = path.join(tmpDir, `${tag}.ptx`);
  const runnerPath = path.join(tmpDir, `${tag}_runner.c`);
  fs.writeFileSync(llPath, overridePtxIr || lowered.llvm_gpu.nvptx_kernel_ir);

  const llcRes = runCmd(llc21Bin, ['-march=nvptx64', '-mcpu=sm_80', '-O2', llPath, '-o', ptxPath]);
  assert.equal(llcRes.status, 0, `llc nvptx64 failed:\n${llcRes.stderr}`);
  const ptxText = fs.readFileSync(ptxPath, 'utf8');
  assert.ok(ptxText.includes('.visible .entry '), 'PTX missing .visible .entry');

  fs.writeFileSync(runnerPath, lowered.llvm_gpu.cuda_driver_runner_c);
  const remoteBase = `/tmp/noble_gpu_hw_${process.pid}_${tag}`;
  const scpRes = runCmd('scp', ['-q', ptxPath, runnerPath, `${sparkHost}:/tmp/`]);
  assert.equal(scpRes.status, 0, `scp to ${sparkHost} failed:\n${scpRes.stderr}`);

  const remotePtx = `/tmp/${path.basename(ptxPath)}`;
  const remoteRunner = `/tmp/${path.basename(runnerPath)}`;
  const vecStdin = formatVectorsStdin(lowered.compiler_lab_case.vectors_str);
  const sshCmd = `${sparkGcc} -O2 ${remoteRunner} -ldl -o ${remoteBase} && ${remoteBase} ${remotePtx}; rc=$?; rm -f ${remoteBase} ${remoteRunner} ${remotePtx}; exit $rc`;
  const sshRes = runCmd('ssh', ['-o', 'BatchMode=yes', sparkHost, sshCmd], { input: vecStdin });
  assert.equal(sshRes.status, 0, `live Spark GPU execution failed:\n${sshRes.stdout}\n${sshRes.stderr}`);
  const gpuOut = JSON.parse(sshRes.stdout.trim());
  return { ...gpuOut, ptx_bytes: ptxText.length };
}

function checkLeanStrict(tmpDir, tag, leanTheorem) {
  const leanFile = path.join(tmpDir, `${tag}.lean`);
  fs.writeFileSync(leanFile, `${leanTheorem}\n#print axioms egg_p1_bridge\n`);
  const res = runCmd(leanBin, [leanFile]);
  assert.equal(res.status, 0, `Lean 4.35 check failed for ${tag}:\n${res.stdout}\n${res.stderr}`);
  const out = (res.stdout + '\n' + res.stderr).trim();
  assert.ok(!out.includes('sorryAx'));
  return out;
}

function u32BitsToF32(u32) {
  const buf = new ArrayBuffer(4);
  const view = new DataView(buf);
  view.setUint32(0, u32 >>> 0, true);
  return view.getFloat32(0, true);
}

function runMlirNativeX86F32(tmpDir, tag, lowered) {
  const { llPath } = mlirToLlvmIr(tmpDir, `${tag}_f32`, lowered.mlir.scalar_mlir_source, true);
  const objPath = path.join(tmpDir, `${tag}_f32_mlir.o`);
  const drvPath = path.join(tmpDir, `${tag}_f32_drv.c`);
  const binPath = path.join(tmpDir, `${tag}_f32_bin`);

  const llcRes = runCmd(llc21Bin, ['-filetype=obj', '-O2', '--fp-contract=off', llPath, '-o', objPath]);
  assert.equal(llcRes.status, 0, `llc x86_64 f32 failed:\n${llcRes.stderr}`);

  fs.writeFileSync(drvPath, lowered.llvm_gpu.mlir_host_driver_c);
  const ccRes = runCmd(clangBin, ['-O2', '-ffp-contract=off', drvPath, objPath, '-o', binPath]);
  assert.equal(ccRes.status, 0, `clang f32 link failed:\n${ccRes.stderr}`);

  const vecStdin = formatVectorsStdin(lowered.f32_case.vectors_u32_bits.map((r) => r.map(String)));
  const execRes = runCmd(binPath, [], { input: vecStdin });
  assert.equal(execRes.status, 0, `native MLIR f32 binary failed:\n${execRes.stderr}`);
  return execRes.stdout.trim();
}

function runLiveSparkGpuPtxF32(tmpDir, tag, lowered, overridePtxIr = null) {
  const llPath = path.join(tmpDir, `${tag}_nvptx_f32.ll`);
  const ptxPath = path.join(tmpDir, `${tag}_f32.ptx`);
  const runnerPath = path.join(tmpDir, `${tag}_f32_runner.c`);
  fs.writeFileSync(llPath, overridePtxIr || lowered.llvm_gpu.nvptx_kernel_ir);

  const llcRes = runCmd(llc21Bin, ['-march=nvptx64', '-mcpu=sm_80', '-O2', '--fp-contract=off', llPath, '-o', ptxPath]);
  assert.equal(llcRes.status, 0, `llc nvptx64 f32 failed:\n${llcRes.stderr}`);
  const ptxText = fs.readFileSync(ptxPath, 'utf8');
  assert.ok(ptxText.includes('.visible .entry '), 'F32 PTX missing .visible .entry');

  fs.writeFileSync(runnerPath, lowered.llvm_gpu.cuda_driver_runner_c);
  const remoteBase = `/tmp/noble_gpu_hw_f32_${process.pid}_${tag}`;
  const scpRes = runCmd('scp', ['-q', ptxPath, runnerPath, `${sparkHost}:/tmp/`]);
  assert.equal(scpRes.status, 0, `scp f32 to ${sparkHost} failed:\n${scpRes.stderr}`);

  const remotePtx = `/tmp/${path.basename(ptxPath)}`;
  const remoteRunner = `/tmp/${path.basename(runnerPath)}`;
  const vecStdin = formatVectorsStdin(lowered.f32_case.vectors_u32_bits.map((r) => r.map(String)));
  const sshCmd = `${sparkGcc} -O2 ${remoteRunner} -ldl -o ${remoteBase} && ${remoteBase} ${remotePtx}; rc=$?; rm -f ${remoteBase} ${remoteRunner} ${remotePtx}; exit $rc`;
  const sshRes = runCmd('ssh', ['-o', 'BatchMode=yes', sparkHost, sshCmd], { input: vecStdin });
  assert.equal(sshRes.status, 0, `live Spark GPU f32 execution failed:\n${sshRes.stdout}\n${sshRes.stderr}`);
  const gpuOut = JSON.parse(sshRes.stdout.trim());
  return { ...gpuOut, ptx_bytes: ptxText.length, ptx_path: ptxPath };
}

function runLiveAppleMlxI64(lowered, overridePySource = null) {
  const fnName = `noble_mlx_${lowered.graph_name}`;
  const pySrc = overridePySource || lowered.mlx.mlx_py_source;
  const payload = JSON.stringify({
    py_src: pySrc,
    fn_name: fnName,
    vectors_str: lowered.compiler_lab_case.vectors_str,
  });
  const driver = [
    'import json, sys, time',
    'import mlx.core as mx',
    'req = json.load(sys.stdin)',
    'ns = {}',
    'exec(req["py_src"], ns)',
    'fn = ns[req["fn_name"]]',
    'rows = req["vectors_str"]',
    'k = len(rows[0])',
    'cols = [mx.array([int(r[i]) for r in rows], dtype=mx.int64) for i in range(k)]',
    't0 = time.perf_counter_ns()',
    'out = fn(*cols)',
    'mx.eval(out)',
    'elapsed_us = (time.perf_counter_ns() - t0) // 1000',
    'vals = out.tolist()',
    'csum = 0xcbf29ce484222325',
    'mask = 0xffffffffffffffff',
    'for v in vals:',
    '    csum = ((csum ^ (v & mask)) * 0x100000001b3) & mask',
    'print(json.dumps({"device": str(mx.default_device()), "mlx_version": mx.__version__, "vectors": len(vals), "checksum_str": str(csum), "kernel_us": int(elapsed_us)}))',
  ].join('\n');
  const b64 = Buffer.from(driver, 'utf8').toString('base64');
  const res = runCmd(
    'ssh',
    ['-o', 'BatchMode=yes', macHost, `${macMlxPython} -c "import base64; exec(base64.b64decode('${b64}').decode())"`],
    { input: payload },
  );
  assert.equal(res.status, 0, `live Apple M4 MLX i64 failed:\n${res.stdout}\n${res.stderr}`);
  return JSON.parse(res.stdout.trim());
}

function runLiveAppleMlxF32(lowered) {
  const fnName = `noble_mlx_${lowered.graph_name}`;
  const payload = JSON.stringify({
    py_src: lowered.mlx.mlx_py_source,
    fn_name: fnName,
    vectors_u32_bits: lowered.f32_case.vectors_u32_bits,
  });
  const driver = [
    'import json, struct, sys, time',
    'import mlx.core as mx',
    'req = json.load(sys.stdin)',
    'ns = {}',
    'exec(req["py_src"], ns)',
    'fn = ns[req["fn_name"]]',
    'rows = req["vectors_u32_bits"]',
    'k = len(rows[0])',
    'def u2f(u): return struct.unpack("<f", struct.pack("<I", u))[0]',
    'def f2u(f): return 0 if f == 0.0 else struct.unpack("<I", struct.pack("<f", f))[0]',
    'cols = [mx.array([u2f(r[i]) for r in rows], dtype=mx.float32) for i in range(k)]',
    't0 = time.perf_counter_ns()',
    'out = fn(*cols)',
    'mx.eval(out)',
    'elapsed_us = (time.perf_counter_ns() - t0) // 1000',
    'vals = out.tolist()',
    'bits = [f2u(v) for v in vals]',
    'csum = 0xcbf29ce484222325',
    'mask = 0xffffffffffffffff',
    'for b in bits:',
    '    csum = ((csum ^ b) * 0x100000001b3) & mask',
    'print(json.dumps({"device": str(mx.default_device()), "mlx_version": mx.__version__, "vectors": len(bits), "checksum_str": str(csum), "kernel_us": int(elapsed_us), "outputs_u32_bits": bits}))',
  ].join('\n');
  const b64 = Buffer.from(driver, 'utf8').toString('base64');
  const res = runCmd(
    'ssh',
    ['-o', 'BatchMode=yes', macHost, `${macMlxPython} -c "import base64; exec(base64.b64decode('${b64}').decode())"`],
    { input: payload },
  );
  assert.equal(res.status, 0, `live Apple M4 MLX f32 failed:\n${res.stdout}\n${res.stderr}`);
  return JSON.parse(res.stdout.trim());
}

function runCodebaseJson(args, expectOk = true) {
  const res = runCmd(codebaseBin, args);
  if (expectOk) {
    assert.equal(res.status, 0, `noble-codebase ${args.join(' ')} failed:\n${res.stdout}\n${res.stderr}`);
  }
  return { status: res.status, json: JSON.parse(res.stdout.trim()) };
}

function runLiveAppleMlxCpp(tmpDir, tag, lowered, isF32, overrideCppDriver = null) {
  const cppPath = path.join(tmpDir, `${tag}_mlx.cpp`);
  fs.writeFileSync(cppPath, overrideCppDriver || lowered.mlx.mlx_cpp_driver_source);
  const remoteCpp = `/tmp/noble_mlx_cpp_${process.pid}_${tag}.cpp`;
  const remoteBin = `/tmp/noble_mlx_cpp_${process.pid}_${tag}`;
  const scpRes = runCmd('scp', ['-q', cppPath, `${macHost}:${remoteCpp}`]);
  assert.equal(scpRes.status, 0, `scp MLX C++ to ${macHost} failed:\n${scpRes.stderr}`);

  const vecStdin = isF32
    ? formatVectorsStdin(lowered.f32_case.vectors_u32_bits.map((r) => r.map(String)))
    : formatVectorsStdin(lowered.compiler_lab_case.vectors_str);
  const sshCmd = [
    `clang++ -std=c++20 -O2 -I"${macMlxPkgDir}/include" -L"${macMlxPkgDir}/lib" -Wl,-rpath,"${macMlxPkgDir}/lib" "${remoteCpp}" -lmlx -o "${remoteBin}"`,
    `"${remoteBin}"`,
  ].join(' && ') + `; rc=$?; rm -f "${remoteCpp}" "${remoteBin}"; exit $rc`;
  const res = runCmd('ssh', ['-o', 'BatchMode=yes', macHost, sshCmd], { input: vecStdin });
  assert.equal(res.status, 0, `live Apple M4 MLX C++ failed:\n${res.stdout}\n${res.stderr}`);
  return JSON.parse(res.stdout.trim());
}

function runLiveAppleMlxMetalKernel(lowered, isF32, overrideMslSource = null) {
  const mslSrc = overrideMslSource || lowered.mlx.mlx_metal_kernel_source;
  const payload = JSON.stringify({
    name: `noble_msl_${lowered.graph_name}`,
    msl_src: mslSrc,
    is_f32: isF32,
    vectors: isF32 ? lowered.f32_case.vectors_u32_bits : lowered.compiler_lab_case.vectors_str,
  });
  const driver = [
    'import json, struct, sys, time',
    'import mlx.core as mx',
    'req = json.load(sys.stdin)',
    'rows = req["vectors"]',
    'n = len(rows)',
    'k = len(rows[0])',
    'is_f32 = req["is_f32"]',
    'def u2f(u): return struct.unpack("<f", struct.pack("<I", u))[0]',
    'def f2u(f): return 0 if f == 0.0 else struct.unpack("<I", struct.pack("<f", f))[0]',
    'if is_f32:',
    '    cols = [mx.array([u2f(r[i]) for r in rows], dtype=mx.float32) for i in range(k)]',
    '    out_dtype = mx.float32',
    'else:',
    '    cols = [mx.array([int(r[i]) for r in rows], dtype=mx.int64) for i in range(k)]',
    '    out_dtype = mx.int64',
    'kernel = mx.fast.metal_kernel(',
    '    name=req["name"],',
    '    input_names=[f"in_{i}" for i in range(k)],',
    '    output_names=["out_0"],',
    '    source=req["msl_src"],',
    ')',
    't0 = time.perf_counter_ns()',
    '(out,) = kernel(inputs=cols, grid=(n, 1, 1), threadgroup=(min(n, 128), 1, 1), output_shapes=[(n,)], output_dtypes=[out_dtype])',
    'mx.eval(out)',
    'elapsed_us = (time.perf_counter_ns() - t0) // 1000',
    'vals = out.tolist()',
    'csum = 0xcbf29ce484222325',
    'mask = 0xffffffffffffffff',
    'if is_f32:',
    '    bits = [f2u(v) for v in vals]',
    '    for b in bits: csum = ((csum ^ b) * 0x100000001b3) & mask',
    '    print(json.dumps({"device": str(mx.default_device()), "vectors": n, "checksum_str": str(csum), "kernel_us": int(elapsed_us), "outputs_u32_bits": bits}))',
    'else:',
    '    for v in vals: csum = ((csum ^ (v & mask)) * 0x100000001b3) & mask',
    '    print(json.dumps({"device": str(mx.default_device()), "vectors": n, "checksum_str": str(csum), "kernel_us": int(elapsed_us)}))',
  ].join('\n');
  const b64 = Buffer.from(driver, 'utf8').toString('base64');
  const res = runCmd(
    'ssh',
    ['-o', 'BatchMode=yes', macHost, `${macMlxPython} -c "import base64; exec(base64.b64decode('${b64}').decode())"`],
    { input: payload },
  );
  assert.equal(res.status, 0, `live Apple M4 mx.fast.metal_kernel failed:\n${res.stdout}\n${res.stderr}`);
  return JSON.parse(res.stdout.trim());
}

function runLiveAppleMlxCompiled(lowered, isF32) {
  const payload = JSON.stringify({
    py_src: lowered.mlx.mlx_py_source,
    fn_name: `noble_mlx_${lowered.graph_name}`,
    is_f32: isF32,
    vectors: isF32 ? lowered.f32_case.vectors_u32_bits : lowered.compiler_lab_case.vectors_str,
  });
  const driver = [
    'import json, struct, sys, time',
    'import mlx.core as mx',
    'req = json.load(sys.stdin)',
    'ns = {}',
    'exec(req["py_src"], ns)',
    'compiled_fn = mx.compile(ns[req["fn_name"]])',
    'rows = req["vectors"]',
    'k = len(rows[0])',
    'is_f32 = req["is_f32"]',
    'def u2f(u): return struct.unpack("<f", struct.pack("<I", u))[0]',
    'def f2u(f): return 0 if f == 0.0 else struct.unpack("<I", struct.pack("<f", f))[0]',
    'cols = [mx.array([u2f(r[i]) for r in rows], dtype=mx.float32) if is_f32 else mx.array([int(r[i]) for r in rows], dtype=mx.int64) for i in range(k)]',
    't0 = time.perf_counter_ns()',
    'out = compiled_fn(*cols)',
    'mx.eval(out)',
    'elapsed_us = (time.perf_counter_ns() - t0) // 1000',
    'vals = out.tolist()',
    'csum = 0xcbf29ce484222325',
    'mask = 0xffffffffffffffff',
    'if is_f32:',
    '    bits = [f2u(v) for v in vals]',
    '    for b in bits: csum = ((csum ^ b) * 0x100000001b3) & mask',
    '    print(json.dumps({"device": str(mx.default_device()), "vectors": len(bits), "checksum_str": str(csum), "kernel_us": int(elapsed_us), "outputs_u32_bits": bits}))',
    'else:',
    '    for v in vals: csum = ((csum ^ (v & mask)) * 0x100000001b3) & mask',
    '    print(json.dumps({"device": str(mx.default_device()), "vectors": len(vals), "checksum_str": str(csum), "kernel_us": int(elapsed_us)}))',
  ].join('\n');
  const b64 = Buffer.from(driver, 'utf8').toString('base64');
  const res = runCmd(
    'ssh',
    ['-o', 'BatchMode=yes', macHost, `${macMlxPython} -c "import base64; exec(base64.b64decode('${b64}').decode())"`],
    { input: payload },
  );
  assert.equal(res.status, 0, `live Apple M4 mx.compile failed:\n${res.stdout}\n${res.stderr}`);
  return JSON.parse(res.stdout.trim());
}

function main() {
  for (const [label, p] of [
    ['noble', nobleBin],
    ['egglog-worker', workerBin],
    ['noble-gpu-lower', gpuLowerBin],
    ['noble-codebase', codebaseBin],
    ['mlir-opt', mlirOptBin],
    ['mlir-translate', mlirTranslateBin],
    ['llc-21', llc21Bin],
    ['opt-21', opt21Bin],
    ['clang-21', clangBin],
  ]) {
    assert.ok(fs.existsSync(p), `missing required tool ${label} at ${p}`);
  }

  const tmp = fs.mkdtempSync(path.join(os.tmpdir(), 'noble-gpu-hw-'));
  const results = {};

  const rwkvOffsetGraph = [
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

  try {
    const lowered = callJson(gpuLowerBin, {
      mode: 'lower-all',
      ngraph_source: rwkvOffsetGraph,
      seed: 42,
    });
    const refSum = lowered.compiler_lab_case.reference_checksum_str;

    // ── GPU-HW-01: Real `mlir-opt` -> `mlir-translate` -> `llc` -> `clang` native x86_64 execution ──
    {
      // Also verify FULL MLIR (including `scf.for` + `memref` batch wrapper!) passes `mlir-opt` + `mlir-translate`!
      const fullMlir = mlirToLlvmIr(tmp, 'hw01_batch', lowered.mlir.mlir_source, false);
      assert.ok(fullMlir.llText.includes('define void @rwkv7_state_offset_batch('));
      const mlirSum = runMlirNativeX86(tmp, 'hw01', lowered);
      assert.equal(mlirSum, refSum, `MLIR->LLVM x86_64 checksum ${mlirSum} != Noble ref ${refSum}`);
      results['GPU-HW-01'] = {
        status: 'passed',
        mlir_full_batch_llvm_ir_bytes: fullMlir.llText.length,
        vectors_checked: 128,
        checksum: mlirSum,
        matches_noble_ref: true,
      };
    }

    // ── GPU-HW-02: Real LIVE NVIDIA GB10 GPU Execution on `spark-e442` via `llc -march=nvptx64` + `libcuda.so` ──
    {
      const gpuRes = runLiveSparkGpuPtx(tmp, 'hw02_good', lowered);
      assert.equal(gpuRes.checksum_str, refSum, `NVIDIA GB10 checksum ${gpuRes.checksum_str} != Noble ref ${refSum}`);
      assert.equal(gpuRes.vectors, 128);

      // Hostile control: inject subtle 1-bit bug into NVPTX kernel (`mul i64 %v4, 65535`) -> GPU MUST diverge!
      const badIr = lowered.llvm_gpu.nvptx_kernel_ir.replace('65536', '65535');
      const gpuBad = runLiveSparkGpuPtx(tmp, 'hw02_buggy', lowered, badIr);
      assert.notEqual(gpuBad.checksum_str, refSum, 'buggy PTX kernel must diverge on live GPU');

      results['GPU-HW-02'] = {
        status: 'passed',
        host: sparkHost,
        gpu: gpuRes.gpu,
        vectors_checked: gpuRes.vectors,
        kernel_us: gpuRes.kernel_us,
        ptx_bytes: gpuRes.ptx_bytes,
        checksum: gpuRes.checksum_str,
        matches_noble_ref: true,
        injected_bug_caught_on_gpu: true,
      };
    }

    // ── GPU-HW-03: Real AMDGPU CDNA2 (`gfx90a`) ISA compilation via `llc -march=amdgcn` ──
    {
      const amdLl = path.join(tmp, 'hw03_amdgpu.ll');
      const amdAsm = path.join(tmp, 'hw03_amdgpu.s');
      fs.writeFileSync(amdLl, lowered.llvm_gpu.amdgpu_kernel_ir);
      const amdRes = runCmd(llc21Bin, ['-march=amdgcn', '-mcpu=gfx90a', '-O2', amdLl, '-o', amdAsm]);
      assert.equal(amdRes.status, 0, `llc amdgcn failed:\n${amdRes.stderr}`);
      const isa = fs.readFileSync(amdAsm, 'utf8');
      assert.ok(isa.includes('s_endpgm'), 'AMDGPU ISA missing s_endpgm');
      assert.ok(isa.includes('noble_amdgpu_rwkv7_state_offset'), 'AMDGPU ISA missing kernel symbol');
      results['GPU-HW-03'] = {
        status: 'passed',
        target: 'amdgcn-amd-amdhsa (gfx90a)',
        isa_bytes: isa.length,
        has_endpgm: true,
      };
    }

    // ── GPU-HW-04: Real `compiler-lab validate llvm-pair` + Alive2 (`alive-tv`) equivalence & refutation ──
    {
      assert.ok(compilerLabBin && fs.existsSync(compilerLabBin), `COMPILER_LAB_BIN must point to built compiler-lab binary (got '${compilerLabBin}')`);
      assert.ok(aliveTvBin && fs.existsSync(aliveTvBin), `ALIVE_TV_BIN must point to built alive-tv binary (got '${aliveTvBin}')`);

      const unoptGraph = [
        'ngraph-ir/0 ngraph-i64/0',
        'subject authored-name algebra_kernel',
        'slot input i64',
        'slot input i64',
        '%0 = input 0',
        '%1 = input 1',
        '%2 = i64.add %0 %1',
        '%3 = const i64 0',
        '%4 = i64.add %2 %3',
        '%5 = const i64 1',
        '%6 = i64.mul %4 %5',
        '%7 = i64.sub %0 %0',
        '%8 = i64.add %6 %7',
        'out %8',
      ].join('\n') + '\n';

      const unoptPath = path.join(tmp, 'hw04_unopt.ngraph');
      const optPath = path.join(tmp, 'hw04_opt.ngraph');
      const certPath = path.join(tmp, 'hw04_opt.cert3');
      fs.writeFileSync(unoptPath, unoptGraph);
      const optRes = runCmd(nobleBin, ['ngraph', 'optimize', unoptPath, '--out', optPath, '--cert-out', certPath]);
      assert.equal(optRes.status, 0, optRes.stdout + optRes.stderr);

      const unoptLow = callJson(gpuLowerBin, { mode: 'lower-all', ngraph_source: unoptGraph, seed: 9 });
      const optLow = callJson(gpuLowerBin, {
        mode: 'lower-all',
        ngraph_source: fs.readFileSync(optPath, 'utf8'),
        seed: 9,
        name_override: unoptLow.graph_name,
      });

      const pairDir = path.join(tmp, 'hw04_pair');
      fs.mkdirSync(pairDir, { recursive: true });
      // Lower BOTH unoptimized and `ngraph-cert/3`-optimized MLIR via REAL `mlir-opt` + `mlir-translate`!
      const srcLl = mlirToLlvmIr(pairDir, 'source', unoptLow.mlir.scalar_mlir_source, true);
      const dstLl = mlirToLlvmIr(pairDir, 'target', optLow.mlir.scalar_mlir_source, true);

      const reqObj = {
        ...unoptLow.llvm_pair_template,
        source_module: { ...unoptLow.llvm_pair_template.source_module, path: 'source.ll' },
        target_module: { ...unoptLow.llvm_pair_template.target_module, path: 'target.ll' },
      };
      const reqPath = path.join(pairDir, 'request.json');
      fs.writeFileSync(reqPath, JSON.stringify(reqObj, null, 2));

      const outPassDir = path.join(tmp, 'hw04_out_pass');
      const clEnv = {
        ...baseEnv,
        PATH: `${llvm21BinDir}:${path.dirname(clangBin)}:${path.dirname(aliveTvBin)}:${process.env.PATH}`,
      };
      const clPass = runCmd(
        compilerLabBin,
        ['validate', 'llvm-pair', '--request', reqPath, '--alive-tv', aliveTvBin, '--out', outPassDir],
        { env: clEnv },
      );
      const passRepPath = path.join(outPassDir, 'report.json');
      const passRepRaw = fs.existsSync(passRepPath) ? fs.readFileSync(passRepPath, 'utf8') : '';
      assert.equal(clPass.status, 0, `compiler-lab llvm-pair failed:\n${clPass.stdout}\n${clPass.stderr}\nREPORT:\n${passRepRaw}`);
      const passRep = JSON.parse(passRepRaw);
      assert.equal(passRep.outcome, 'pass', `expected pass, got: ${JSON.stringify(passRep)}`);

      // Replay retained bundle without producer!
      const outReplayDir = path.join(tmp, 'hw04_out_replay');
      const clReplay = runCmd(
        compilerLabBin,
        ['validate', 'llvm-pair', '--replay', outPassDir, '--alive-tv', aliveTvBin, '--out', outReplayDir],
        { env: clEnv },
      );
      assert.equal(clReplay.status, 0, `compiler-lab llvm-pair replay failed:\n${clReplay.stdout}\n${clReplay.stderr}`);
      const replayRep = JSON.parse(fs.readFileSync(path.join(outReplayDir, 'report.json'), 'utf8'));
      assert.equal(replayRep.outcome, 'pass');

      // Negative control: corrupt target.ll (`add i64 %0, %1` -> `sub i64 %0, %1`) -> Alive2 MUST refute!
      const badDir = path.join(tmp, 'hw04_bad');
      fs.mkdirSync(badDir, { recursive: true });
      fs.writeFileSync(path.join(badDir, 'source.ll'), srcLl.llText);
      fs.writeFileSync(path.join(badDir, 'target.ll'), dstLl.llText.replace('add i64', 'sub i64'));
      const badReqPath = path.join(badDir, 'request.json');
      fs.writeFileSync(badReqPath, JSON.stringify({ ...reqObj, control: 'injected-sub-bug' }, null, 2));
      const outBadDir = path.join(tmp, 'hw04_out_bad');
      const clBad = runCmd(
        compilerLabBin,
        ['validate', 'llvm-pair', '--request', badReqPath, '--alive-tv', aliveTvBin, '--out', outBadDir],
        { env: clEnv },
      );
      // Note: a declared negative `control` passes the validation run when Alive2 refutes the buggy pair!
      const badRep = JSON.parse(fs.readFileSync(path.join(outBadDir, 'report.json'), 'utf8'));
      assert.equal(badRep.checker?.outcome, 'refuted', `expected Alive2 refutation on buggy target, got: ${JSON.stringify(badRep)}`);
      assert.equal(badRep.checker_replay?.disagreement, true, `expected clang counterexample replay disagreement, got: ${JSON.stringify(badRep.checker_replay)}`);
      assert.equal(badRep.outcome, 'pass', `expected declared negative control to pass on refutation, got: ${JSON.stringify(badRep)}`);

      results['GPU-HW-04'] = {
        status: 'passed',
        compiler_lab_outcome: passRep.outcome,
        alive2_outcome: passRep.checker?.outcome,
        replay_outcome: replayRep.outcome,
        buggy_control_checker_outcome: badRep.checker?.outcome,
        buggy_control_counterexample: badRep.checker_replay?.input,
        buggy_control_replay_disagreement: badRep.checker_replay?.disagreement,
        buggy_control_exit: clBad.status,
      };
    }

    // ── GPU-HW-05: 4-kernel x 128-vector (512 vectors) parity: Noble Ref == MLIR x86_64 == Live NVIDIA GB10 == Lean 4.35 ──
    {
      const kernels = [
        { name: 'rwkv7_state_offset', src: rwkvOffsetGraph },
        {
          name: 'zero_drift_gate',
          src: [
            'ngraph-ir/0 ngraph-i64/0',
            'subject authored-name zero_drift_gate',
            'slot input i64',
            'slot input i64',
            '%0 = input 0',
            '%1 = input 1',
            '%2 = const i64 0',
            '%3 = i64.mul %1 %2',
            '%4 = i64.add %0 %3',
            'out %4',
          ].join('\n') + '\n',
        },
        {
          name: 'telepathy_wire_bytes',
          src: [
            'ngraph-ir/0 ngraph-i64/0',
            'subject authored-name telepathy_wire_bytes',
            'slot input i64',
            '%0 = input 0',
            '%1 = const i64 256',
            '%2 = i64.mul %0 %1',
            'out %2',
          ].join('\n') + '\n',
        },
        {
          name: 'ring_poly_mix',
          src: [
            'ngraph-ir/0 ngraph-i64/0',
            'subject authored-name ring_poly_mix',
            'slot input i64',
            'slot input i64',
            '%0 = input 0',
            '%1 = input 1',
            '%2 = i64.add %0 %1',
            '%3 = i64.sub %0 %1',
            '%4 = i64.mul %2 %3',
            '%5 = const i64 7',
            '%6 = i64.add %4 %5',
            'out %6',
          ].join('\n') + '\n',
        },
      ];
      const rows = [];
      for (const k of kernels) {
        const low = callJson(gpuLowerBin, { mode: 'lower-all', ngraph_source: k.src, seed: 101 });
        const ref = low.compiler_lab_case.reference_checksum_str;
        const x86 = runMlirNativeX86(tmp, `hw05_${k.name}`, low);
        const gpu = runLiveSparkGpuPtx(tmp, `hw05_${k.name}`, low);
        const egg = callJson(workerBin, low.tier0_egg_p1_requests.mlir);
        assert.equal(egg.status, 'ok');
        const axioms = checkLeanStrict(tmp, `hw05_${k.name}`, egg.lean_theorem);
        assert.equal(x86, ref, `${k.name}: x86 != ref`);
        assert.equal(gpu.checksum_str, ref, `${k.name}: GB10 GPU != ref`);
        rows.push({
          kernel: k.name,
          vectors: 128,
          checksum: ref,
          mlir_x86_match: true,
          gb10_gpu_match: true,
          gb10_kernel_us: gpu.kernel_us,
          lean_axioms: axioms,
        });
      }
      results['GPU-HW-05'] = {
        status: 'passed',
        total_vectors_verified: rows.length * 128,
        kernels: rows,
      };
    }

    // ── GPU-HW-06: Live FP32 (`ngraph-f32/0`) NGRAPH-ERR-01 Bounds on MLIR x86_64 + Live NVIDIA GB10 + AMDGPU ISA + Live Apple M4 Metal ──
    let f32CacheArtifacts = null;
    {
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
      const f32Bounds = [
        { slot: 0, min_val: -4.0, max_val: 4.0 },
        { slot: 1, min_val: -4.0, max_val: 4.0 },
        { slot: 2, min_val: -4.0, max_val: 4.0 },
      ];

      const f32CertRes = callJson(gpuLowerBin, {
        mode: 'verify-f32-cert',
        ngraph_source: f32Graph,
        input_relation: { kind: 'exact-dyadic' },
        input_bounds: f32Bounds,
      });
      assert.equal(f32CertRes.certified, true, `NGRAPH-ERR-01 cert failed: ${JSON.stringify(f32CertRes)}`);
      const maxAllowedErr = f32CertRes.certificate.max_abs_rounding_error;

      const f32Low = callJson(gpuLowerBin, {
        mode: 'lower-all',
        ngraph_source: f32Graph,
        seed: 77,
        f32_input_bounds: f32Bounds,
      });
      const f32RefSum = f32Low.f32_case.ref_bits_checksum_str;
      const exactF64 = f32Low.f32_case.exact_f64_outputs;

      // 1. Real MLIR `arith.*f` -> LLVM -> x86_64 execution
      const x86F32Sum = runMlirNativeX86F32(tmp, 'hw06', f32Low);
      assert.equal(x86F32Sum, f32RefSum, `MLIR x86_64 f32 checksum ${x86F32Sum} != ref ${f32RefSum}`);

      // 2. Real NVPTX64 -> LIVE NVIDIA GB10 GPU on spark-e442
      const gb10F32 = runLiveSparkGpuPtxF32(tmp, 'hw06', f32Low);
      assert.equal(gb10F32.outputs_u32_bits.length, 128);
      let gb10MaxErr = 0;
      for (let i = 0; i < 128; i++) {
        const err = Math.abs(u32BitsToF32(gb10F32.outputs_u32_bits[i]) - exactF64[i]);
        if (err > gb10MaxErr) gb10MaxErr = err;
      }
      assert.ok(
        gb10MaxErr <= maxAllowedErr,
        `NVIDIA GB10 f32 error ${gb10MaxErr} exceeded NGRAPH-ERR-01 bound ${maxAllowedErr}`,
      );
      assert.equal(gb10F32.checksum_str, f32RefSum, `NVIDIA GB10 f32 checksum mismatch`);

      // Hostile FP32 negative control on LIVE GB10: corrupt `fsub float` -> `fadd float`
      const badF32Ir = f32Low.llvm_gpu.nvptx_kernel_ir.replace('fsub float', 'fadd float');
      assert.notEqual(badF32Ir, f32Low.llvm_gpu.nvptx_kernel_ir);
      const gb10Bad = runLiveSparkGpuPtxF32(tmp, 'hw06_bad', f32Low, badF32Ir);
      let badMaxErr = 0;
      for (let i = 0; i < 128; i++) {
        const err = Math.abs(u32BitsToF32(gb10Bad.outputs_u32_bits[i]) - exactF64[i]);
        if (err > badMaxErr) badMaxErr = err;
      }
      assert.ok(
        badMaxErr > maxAllowedErr,
        `Hostile FP32 bug (${badMaxErr}) was NOT caught by NGRAPH-ERR-01 bound (${maxAllowedErr})`,
      );

      // 3. Real AMDGPU CDNA2 (`gfx90a`) FP32 ISA compilation
      const amdF32Ll = path.join(tmp, 'hw06_amdgpu_f32.ll');
      const amdF32Asm = path.join(tmp, 'hw06_amdgpu_f32.s');
      fs.writeFileSync(amdF32Ll, f32Low.llvm_gpu.amdgpu_kernel_ir);
      const amdF32Res = runCmd(llc21Bin, ['-march=amdgcn', '-mcpu=gfx90a', '-O2', '--fp-contract=off', amdF32Ll, '-o', amdF32Asm]);
      assert.equal(amdF32Res.status, 0, `llc amdgcn f32 failed:\n${amdF32Res.stderr}`);
      const amdF32Isa = fs.readFileSync(amdF32Asm, 'utf8');
      assert.ok(amdF32Isa.includes('s_endpgm') && amdF32Isa.includes('noble_amdgpu_rwkv7_f32_gate_mix'));

      // 4. Real Apple M4 Metal GPU (`cproof-brittonr`, MLX 0.32.2) FP32 execution
      const m4F32 = runLiveAppleMlxF32(f32Low);
      assert.equal(m4F32.outputs_u32_bits.length, 128);
      let m4MaxErr = 0;
      for (let i = 0; i < 128; i++) {
        const err = Math.abs(u32BitsToF32(m4F32.outputs_u32_bits[i]) - exactF64[i]);
        if (err > m4MaxErr) m4MaxErr = err;
      }
      assert.ok(
        m4MaxErr <= maxAllowedErr,
        `Apple M4 Metal f32 error ${m4MaxErr} exceeded NGRAPH-ERR-01 bound ${maxAllowedErr}`,
      );

      const f32MlirPath = path.join(tmp, 'hw06_f32.mlir');
      const f32MlxPath = path.join(tmp, 'hw06_f32.mlx.py');
      const f32CertPath = path.join(tmp, 'hw06_err01_cert.json');
      fs.writeFileSync(f32MlirPath, f32Low.mlir.mlir_source);
      fs.writeFileSync(f32MlxPath, f32Low.mlx.mlx_py_source);
      fs.writeFileSync(f32CertPath, JSON.stringify(f32CertRes.certificate, null, 2));
      f32CacheArtifacts = {
        lowered: f32Low,
        source_blake3: f32Low.source_blake3,
        ptx_path: gb10F32.ptx_path,
        amdgpu_path: amdF32Asm,
        mlir_path: f32MlirPath,
        mlx_path: f32MlxPath,
        cert_path: f32CertPath,
        gb10_max_err: gb10MaxErr,
        m4_max_err: m4MaxErr,
        bound: maxAllowedErr,
      };

      results['GPU-HW-06'] = {
        status: 'passed',
        vectors_checked: 128,
        ngraph_err01_bound: maxAllowedErr,
        mlir_x86_bit_exact: true,
        nvidia_gb10_gpu: gb10F32.gpu,
        nvidia_gb10_kernel_us: gb10F32.kernel_us,
        nvidia_gb10_max_abs_err: gb10MaxErr,
        nvidia_gb10_bit_exact: gb10F32.checksum_str === f32RefSum,
        nvidia_gb10_injected_bug_err: badMaxErr,
        nvidia_gb10_injected_bug_caught: true,
        amdgpu_gfx90a_f32_isa_bytes: amdF32Isa.length,
        apple_m4_device: m4F32.device,
        apple_m4_mlx_version: m4F32.mlx_version,
        apple_m4_kernel_us: m4F32.kernel_us,
        apple_m4_max_abs_err: m4MaxErr,
        apple_m4_bit_exact: m4F32.checksum_str === f32RefSum,
      };
    }

    // ── GPU-HW-07: Live Apple M4 Metal (`cproof-brittonr`, MLX 0.32.2) 4-Kernel x 128-Vector (512 Vectors) 6-Way Parity ──
    {
      const m4Kernels = [
        { name: 'rwkv7_state_offset', src: rwkvOffsetGraph },
        {
          name: 'zero_drift_gate',
          src: [
            'ngraph-ir/0 ngraph-i64/0',
            'subject authored-name zero_drift_gate',
            'slot input i64',
            'slot input i64',
            '%0 = input 0',
            '%1 = input 1',
            '%2 = const i64 0',
            '%3 = i64.mul %1 %2',
            '%4 = i64.add %0 %3',
            'out %4',
          ].join('\n') + '\n',
        },
        {
          name: 'telepathy_wire_bytes',
          src: [
            'ngraph-ir/0 ngraph-i64/0',
            'subject authored-name telepathy_wire_bytes',
            'slot input i64',
            '%0 = input 0',
            '%1 = const i64 256',
            '%2 = i64.mul %0 %1',
            'out %2',
          ].join('\n') + '\n',
        },
        {
          name: 'ring_poly_mix',
          src: [
            'ngraph-ir/0 ngraph-i64/0',
            'subject authored-name ring_poly_mix',
            'slot input i64',
            'slot input i64',
            '%0 = input 0',
            '%1 = input 1',
            '%2 = i64.add %0 %1',
            '%3 = i64.sub %0 %1',
            '%4 = i64.mul %2 %3',
            '%5 = const i64 7',
            '%6 = i64.add %4 %5',
            'out %6',
          ].join('\n') + '\n',
        },
      ];
      const m4Rows = [];
      let mlxDevice = '';
      let mlxVer = '';
      for (const k of m4Kernels) {
        const low = callJson(gpuLowerBin, { mode: 'lower-all', ngraph_source: k.src, seed: 101 });
        const ref = low.compiler_lab_case.reference_checksum_str;
        const m4 = runLiveAppleMlxI64(low);
        assert.equal(m4.checksum_str, ref, `Apple M4 MLX ${k.name} mismatch: ${m4.checksum_str} != ${ref}`);
        mlxDevice = m4.device;
        mlxVer = m4.mlx_version;
        m4Rows.push({
          kernel: k.name,
          vectors: m4.vectors,
          checksum: ref,
          apple_m4_match: true,
          apple_m4_kernel_us: m4.kernel_us,
        });
      }
      // Hostile negative control on live Apple M4 Metal
      const badMlxPy = lowered.mlx.mlx_py_source.replace('return v6', 'return mx.add(v6, mx.array(1, dtype=mx.int64))');
      assert.notEqual(badMlxPy, lowered.mlx.mlx_py_source);
      const m4Bad = runLiveAppleMlxI64(lowered, badMlxPy);
      assert.notEqual(m4Bad.checksum_str, refSum, 'Apple M4 MLX failed to catch injected +1 bug');

      results['GPU-HW-07'] = {
        status: 'passed',
        host: macHost,
        device: mlxDevice,
        mlx_version: mlxVer,
        total_vectors_verified: m4Rows.length * 128,
        injected_bug_caught_on_m4: true,
        kernels: m4Rows,
      };
    }

    // ── GPU-HW-08: Real MLIR `--canonicalize --cse` + LLVM `opt -O3` SIMD Vectorization/Unrolling Proved by Alive2 v21.0 ──
    {
      const polyGraph = [
        'ngraph-ir/0 ngraph-i64/0',
        'subject authored-name mlir_o3_simd_kernel',
        'slot input i64',
        'slot input i64',
        '%0 = input 0',
        '%1 = input 1',
        '%2 = i64.add %0 %1',
        '%3 = i64.sub %0 %1',
        '%4 = i64.mul %2 %3',
        '%5 = i64.mul %1 %1',
        '%6 = i64.add %4 %5',
        '%7 = i64.mul %0 %0',
        '%8 = i64.sub %6 %7',
        '%9 = const i64 3',
        '%10 = i64.mul %0 %9',
        '%11 = i64.add %8 %10',
        '%12 = const i64 5',
        '%13 = i64.mul %1 %12',
        '%14 = i64.add %11 %13',
        'out %14',
      ].join('\n') + '\n';
      const polyLow = callJson(gpuLowerBin, { mode: 'lower-all', ngraph_source: polyGraph, seed: 55 });
      const polyRef = polyLow.compiler_lab_case.reference_checksum_str;

      // 1. Scalar MLIR -> unopt LLVM IR vs MLIR `--canonicalize --cse` + LLVM `opt -passes=default<O3>`
      const unoptScalar = mlirToLlvmIr(tmp, 'hw08_unopt_scalar', polyLow.mlir.scalar_mlir_source, true);
      const canonMlirPath = path.join(tmp, 'hw08_canon.mlir');
      const canonInPath = path.join(tmp, 'hw08_canon_in.mlir');
      fs.writeFileSync(canonInPath, polyLow.mlir.scalar_mlir_source);
      const mlirCanonRes = runCmd(mlirOptBin, [canonInPath, '--canonicalize', '--cse', '-o', canonMlirPath]);
      assert.equal(mlirCanonRes.status, 0, `mlir-opt --canonicalize --cse failed:\n${mlirCanonRes.stderr}`);
      const canonLl = mlirToLlvmIr(tmp, 'hw08_canon_scalar', fs.readFileSync(canonMlirPath, 'utf8'), true);

      const o3ScalarPath = path.join(tmp, 'hw08_o3_scalar.ll');
      const optScalarRes = runCmd(opt21Bin, ['-passes=default<O3>', '-S', canonLl.llPath, '-o', o3ScalarPath]);
      assert.equal(optScalarRes.status, 0, `opt -O3 scalar failed:\n${optScalarRes.stderr}`);

      // Verify BOTH directions with pinned Alive2 v21.0 (`alive-tv`)!
      const aliveScalarFwd = runCmd(aliveTvBin, ['--disable-undef-input', unoptScalar.llPath, o3ScalarPath]);
      assert.equal(aliveScalarFwd.status, 0, `alive-tv scalar fwd failed:\n${aliveScalarFwd.stdout}\n${aliveScalarFwd.stderr}`);
      assert.ok(aliveScalarFwd.stdout.includes('1 correct transformations'), aliveScalarFwd.stdout);
      assert.ok(aliveScalarFwd.stdout.includes('0 incorrect transformations'), aliveScalarFwd.stdout);

      const aliveScalarRev = runCmd(aliveTvBin, ['--disable-undef-input', o3ScalarPath, unoptScalar.llPath]);
      assert.equal(aliveScalarRev.status, 0, `alive-tv scalar rev failed:\n${aliveScalarRev.stdout}\n${aliveScalarRev.stderr}`);
      assert.ok(aliveScalarRev.stdout.includes('1 correct transformations'), aliveScalarRev.stdout);
      assert.ok(aliveScalarRev.stdout.includes('0 incorrect transformations'), aliveScalarRev.stdout);

      // Verify O3 scalar compiles & matches 128/128 vectors on x86_64!
      const o3Obj = path.join(tmp, 'hw08_o3_scalar.o');
      const o3Drv = path.join(tmp, 'hw08_o3_drv.c');
      const o3Bin = path.join(tmp, 'hw08_o3_bin');
      assert.equal(runCmd(llc21Bin, ['-filetype=obj', '-O3', o3ScalarPath, '-o', o3Obj]).status, 0);
      fs.writeFileSync(o3Drv, polyLow.llvm_gpu.mlir_host_driver_c);
      assert.equal(runCmd(clangBin, ['-O3', o3Drv, o3Obj, '-o', o3Bin]).status, 0);
      const o3Exec = runCmd(o3Bin, [], { input: formatVectorsStdin(polyLow.compiler_lab_case.vectors_str) });
      assert.equal(o3Exec.status, 0);
      assert.equal(o3Exec.stdout.trim(), polyRef, 'O3 scalar x86_64 mismatch');

      // 2. Bounded 4-lane batch loop -> LLVM `opt -passes=default<O3>` SIMD vectorization/unrolling -> Alive2 v21.0 proof!
      const batchSrcPath = path.join(tmp, 'hw08_batch4_src.ll');
      const batchO3Path = path.join(tmp, 'hw08_batch4_o3.ll');
      fs.writeFileSync(batchSrcPath, polyLow.llvm_gpu.llvm_batch4_ir);
      const optBatchRes = runCmd(opt21Bin, ['-passes=default<O3>', '-S', batchSrcPath, '-o', batchO3Path]);
      assert.equal(optBatchRes.status, 0, `opt -O3 batch4 failed:\n${optBatchRes.stderr}`);
      const batchO3Ir = fs.readFileSync(batchO3Path, 'utf8');
      const vectorizedOrUnrolled =
        batchO3Ir.includes('<4 x i64>') || batchO3Ir.includes('<2 x i64>') || !batchO3Ir.includes('phi i64');
      assert.ok(vectorizedOrUnrolled, `expected opt -O3 to vectorize or unroll batch4 loop:\n${batchO3Ir}`);

      const aliveBatchFwd = runCmd(aliveTvBin, ['--disable-undef-input', '--src-unroll=4', '--tgt-unroll=4', batchSrcPath, batchO3Path]);
      assert.equal(aliveBatchFwd.status, 0, `alive-tv batch4 fwd failed:\n${aliveBatchFwd.stdout}\n${aliveBatchFwd.stderr}`);
      assert.ok(aliveBatchFwd.stdout.includes('1 correct transformations'), aliveBatchFwd.stdout);
      assert.ok(aliveBatchFwd.stdout.includes('0 incorrect transformations'), aliveBatchFwd.stdout);

      const aliveBatchRev = runCmd(aliveTvBin, ['--disable-undef-input', '--src-unroll=4', '--tgt-unroll=4', batchO3Path, batchSrcPath]);
      assert.equal(aliveBatchRev.status, 0, `alive-tv batch4 rev failed:\n${aliveBatchRev.stdout}\n${aliveBatchRev.stderr}`);
      assert.ok(aliveBatchRev.stdout.includes('1 correct transformations'), aliveBatchRev.stdout);
      assert.ok(aliveBatchRev.stdout.includes('0 incorrect transformations'), aliveBatchRev.stdout);

      // Hostile mis-vectorization negative control: flip `add` -> `sub` in O3 batch4 IR -> Alive2 MUST refute!
      const badBatchO3Path = path.join(tmp, 'hw08_batch4_bad.ll');
      const badBatchIr = batchO3Ir.replace(/add (?:<4 x i64>|<2 x i64>|i64)/, (m) => m.replace('add', 'sub'));
      assert.notEqual(badBatchIr, batchO3Ir, 'failed to mutate batch4 O3 IR for negative control');
      fs.writeFileSync(badBatchO3Path, badBatchIr);
      const aliveBatchBad = runCmd(aliveTvBin, ['--disable-undef-input', '--src-unroll=4', '--tgt-unroll=4', batchSrcPath, badBatchO3Path]);
      assert.ok(
        aliveBatchBad.stdout.includes('1 incorrect transformations') && aliveBatchBad.stdout.includes("Transformation doesn't verify!"),
        `Alive2 failed to refute hostile batch4 mutation:\n${aliveBatchBad.stdout}\n${aliveBatchBad.stderr}`,
      );

      // 3. 2-lane scalar IR (`rwkv7_state_offset`) -> LLVM `opt -O3` SLP `<2 x i64>` SIMD vectorization + `shl` strength reduction -> Alive2 v21.0 proof!
      const simdSrcPath = path.join(tmp, 'hw08_simd2_src.ll');
      const simdO3Path = path.join(tmp, 'hw08_simd2_o3.ll');
      fs.writeFileSync(simdSrcPath, lowered.llvm_gpu.llvm_simd2_slp_ir);
      const optSimdRes = runCmd(opt21Bin, ['-passes=default<O3>', '-S', simdSrcPath, '-o', simdO3Path]);
      assert.equal(optSimdRes.status, 0, `opt -O3 simd2 failed:\n${optSimdRes.stderr}`);
      const simdO3Ir = fs.readFileSync(simdO3Path, 'utf8');
      assert.ok(simdO3Ir.includes('mul <2 x i64>') && simdO3Ir.includes('shl <2 x i64>'), `expected SLP <2 x i64> SIMD + shl in O3 IR:\n${simdO3Ir}`);

      const aliveSimdFwd = runCmd(aliveTvBin, ['--disable-undef-input', simdSrcPath, simdO3Path]);
      assert.equal(aliveSimdFwd.status, 0, `alive-tv simd2 fwd failed:\n${aliveSimdFwd.stdout}\n${aliveSimdFwd.stderr}`);
      assert.ok(aliveSimdFwd.stdout.includes('1 correct transformations'), aliveSimdFwd.stdout);

      const aliveSimdRev = runCmd(aliveTvBin, ['--disable-undef-input', simdO3Path, simdSrcPath]);
      assert.equal(aliveSimdRev.status, 0, `alive-tv simd2 rev failed:\n${aliveSimdRev.stdout}\n${aliveSimdRev.stderr}`);
      assert.ok(aliveSimdRev.stdout.includes('1 correct transformations'), aliveSimdRev.stdout);

      const badSimdPath = path.join(tmp, 'hw08_simd2_bad.ll');
      fs.writeFileSync(badSimdPath, simdO3Ir.replace('splat (i64 16)', 'splat (i64 15)'));
      const aliveSimdBad = runCmd(aliveTvBin, ['--disable-undef-input', simdSrcPath, badSimdPath]);
      assert.ok(aliveSimdBad.stdout.includes('1 incorrect transformations'), `Alive2 failed to refute hostile SIMD shift bug:\n${aliveSimdBad.stdout}`);

      results['GPU-HW-08'] = {
        status: 'passed',
        scalar_mlir_canon_o3_alive2_both_dirs: 'sound',
        scalar_o3_x86_128_match: true,
        batch4_o3_loop_unrolled: !batchO3Ir.includes('phi i64'),
        batch4_alive2_both_dirs: 'sound',
        hostile_batch4_mutation_refuted_by_alive2: true,
        slp_simd2_vectorized_mul_shl: true,
        slp_simd2_alive2_both_dirs: 'sound',
        hostile_simd2_shift_bug_refuted_by_alive2: true,
      };
    }

    // ── GPU-HW-09: Content-Addressed Certified GPU Artifact Cache (`tools/noble-codebase`: `redb` <-> `AspenSnapshot` <-> `sqlite`) ──
    {
      const redbPath = path.join(tmp, 'hw09_gpu_cache.redb');
      const sqlitePath = path.join(tmp, 'hw09_gpu_cache.sqlite');
      const snapPath = path.join(tmp, 'hw09_aspen_snapshot.json');
      const exportDir = path.join(tmp, 'hw09_sqlite_replay_export');

      // 1. Live TcbManifest from workspace
      const tcb = runCodebaseJson(['tcb-manifest', '--workspace', repoRoot]).json;
      assert.equal(tcb.status, 'ok');
      const tcbBlake3 = tcb.manifest.manifest_blake3;
      assert.ok(tcbBlake3 && tcbBlake3.length === 64, 'missing manifest_blake3');

      // Materialize real live artifacts & certificates for `rwkv7_state_offset`
      const ptxPath = path.join(tmp, 'hw02_good.ptx');
      const amdPath = path.join(tmp, 'hw03_amdgpu.s');
      const mlirPath = path.join(tmp, 'hw09_rwkv7.mlir');
      const mlxPath = path.join(tmp, 'hw09_rwkv7.mlx.py');
      const leanCertPath = path.join(tmp, 'hw05_rwkv7_state_offset.lean');
      const aliveCertPath = path.join(tmp, 'hw04_out_pass', 'report.json');
      fs.writeFileSync(mlirPath, lowered.mlir.mlir_source);
      fs.writeFileSync(mlxPath, lowered.mlx.mlx_py_source);

      // 2. Fail-closed control: uncertified bundle (empty certificate_files) MUST be refused!
      const uncertSpecPath = path.join(tmp, 'hw09_uncert_spec.json');
      fs.writeFileSync(
        uncertSpecPath,
        JSON.stringify({
          profile: 'ngraph-i64/0',
          source_blake3: lowered.source_blake3,
          tcb_manifest_blake3: tcbBlake3,
          target_files: { nvptx_ptx: ptxPath },
          certificate_files: {},
        }),
      );
      const uncertRes = runCodebaseJson(
        ['--backend', 'redb', '--db', redbPath, 'gpu-cache-put', 'uncertified_kernel', '--spec', uncertSpecPath],
        false,
      );
      assert.notEqual(uncertRes.status, 0, 'uncertified GPU bundle should have been refused');
      assert.equal(uncertRes.json.status, 'error');

      // 3. Ingest certified i64 kernel (`rwkv7_state_offset`) + certified f32 kernel (`rwkv7_f32_gate_mix`) into `redb`
      const i64SpecPath = path.join(tmp, 'hw09_i64_spec.json');
      fs.writeFileSync(
        i64SpecPath,
        JSON.stringify({
          profile: 'ngraph-i64/0',
          source_blake3: lowered.source_blake3,
          tcb_manifest_blake3: tcbBlake3,
          target_files: {
            nvptx_ptx: ptxPath,
            amdgpu_isa: amdPath,
            mlir: mlirPath,
            mlx_py: mlxPath,
          },
          certificate_files: {
            lean_4_35_proof: leanCertPath,
            alive2_v21_report: aliveCertPath,
          },
          hardware_verdicts: {
            nvidia_gb10: '128/128 exact match',
            apple_m4_mlx: '128/128 exact match',
            mlir_x86_64: '128/128 exact match',
            lean_4_35: '[propext]',
          },
        }),
      );
      const putI64 = runCodebaseJson([
        '--backend', 'redb', '--db', redbPath, 'gpu-cache-put', 'rwkv7_state_offset', '--spec', i64SpecPath,
      ]).json;
      assert.equal(putI64.status, 'ok');

      const f32SpecPath = path.join(tmp, 'hw09_f32_spec.json');
      fs.writeFileSync(
        f32SpecPath,
        JSON.stringify({
          profile: 'ngraph-f32/0',
          source_blake3: f32CacheArtifacts.source_blake3,
          tcb_manifest_blake3: tcbBlake3,
          target_files: {
            nvptx_ptx: f32CacheArtifacts.ptx_path,
            amdgpu_isa: f32CacheArtifacts.amdgpu_path,
            mlir: f32CacheArtifacts.mlir_path,
            mlx_py: f32CacheArtifacts.mlx_path,
          },
          certificate_files: {
            ngraph_err01_cert: f32CacheArtifacts.cert_path,
          },
          hardware_verdicts: {
            nvidia_gb10_f32: `max_err=${f32CacheArtifacts.gb10_max_err} <= ${f32CacheArtifacts.bound}`,
            apple_m4_f32: `max_err=${f32CacheArtifacts.m4_max_err} <= ${f32CacheArtifacts.bound}`,
          },
        }),
      );
      const putF32 = runCodebaseJson([
        '--backend', 'redb', '--db', redbPath, 'gpu-cache-put', 'rwkv7_f32_gate_mix', '--spec', f32SpecPath,
      ]).json;
      assert.equal(putF32.status, 'ok');

      // 4. Export BLAKE3-verified AspenSnapshot from `redb` -> import losslessly into `sqlite`!
      const snapExp = runCodebaseJson(['--backend', 'redb', '--db', redbPath, 'snapshot-export', '--out', snapPath]).json;
      assert.equal(snapExp.status, 'ok');
      const snapImp = runCodebaseJson(['--backend', 'sqlite', '--db', sqlitePath, 'snapshot-import', snapPath]).json;
      assert.equal(snapImp.status, 'ok');
      assert.equal(snapImp.root_blake3, snapExp.root_blake3);

      // 5. Verify & materialize cached bundle from `sqlite` and assert byte-for-byte PTX replay parity!
      const getI64 = runCodebaseJson([
        '--backend', 'sqlite', '--db', sqlitePath, 'gpu-cache-get', 'rwkv7_state_offset', '--export-dir', exportDir,
      ]).json;
      assert.equal(getI64.verified, true);
      assert.equal(getI64.report.bundle.bundle_blake3, putI64.bundle.bundle_blake3);
      const exportedPtxBytes = fs.readFileSync(getI64.report.exported_files['target:nvptx_ptx']);
      assert.deepEqual(exportedPtxBytes, fs.readFileSync(ptxPath), 'exported sqlite PTX bytes diverged from live GB10 PTX');

      const getF32 = runCodebaseJson([
        '--backend', 'sqlite', '--db', sqlitePath, 'gpu-cache-get', 'rwkv7_f32_gate_mix',
      ]).json;
      assert.equal(getF32.verified, true);
      assert.equal(getF32.report.bundle.bundle_blake3, putF32.bundle.bundle_blake3);

      // 6. Tamper detection control: flip 1 hex char in snapshot -> sqlite import MUST refuse!
      const tamperedSnap = JSON.parse(fs.readFileSync(snapPath, 'utf8'));
      const firstChunkKey = Object.keys(tamperedSnap.chunks_hex)[0];
      const origHex = tamperedSnap.chunks_hex[firstChunkKey];
      tamperedSnap.chunks_hex[firstChunkKey] = (origHex[0] === '0' ? '1' : '0') + origHex.slice(1);
      const tamperedPath = path.join(tmp, 'hw09_tampered_snapshot.json');
      fs.writeFileSync(tamperedPath, JSON.stringify(tamperedSnap));
      const badImp = runCodebaseJson(
        ['--backend', 'sqlite', '--db', path.join(tmp, 'hw09_bad.sqlite'), 'snapshot-import', tamperedPath],
        false,
      );
      assert.notEqual(badImp.status, 0, 'tampered AspenSnapshot chunk should have been refused');

      results['GPU-HW-09'] = {
        status: 'passed',
        tcb_manifest_blake3: tcbBlake3.slice(0, 16),
        i64_bundle_blake3: putI64.bundle.bundle_blake3.slice(0, 16),
        f32_bundle_blake3: putF32.bundle.bundle_blake3.slice(0, 16),
        aspen_snapshot_root_blake3: snapExp.root_blake3.slice(0, 16),
        redb_to_sqlite_chunks_verified: getI64.report.chunks_verified + getF32.report.chunks_verified,
        sqlite_ptx_byte_exact_replay: true,
        uncertified_bundle_refused: true,
        tampered_snapshot_refused: true,
      };
    }

    // ── GPU-HW-10: Full Native Apple M4 MLX (`cproof-brittonr`): `clang++` + `libmlx.dylib` C++20, `mx.fast.metal_kernel` MSL (+ Lean 4.35), & `mx.compile` JIT ──
    {
      const f32Low = f32CacheArtifacts.lowered;
      const f32RefSum = f32Low.f32_case.ref_bits_checksum_str;
      const exactF64 = f32Low.f32_case.exact_f64_outputs;
      const f32Bound = f32CacheArtifacts.bound;

      const maxF32Err = (bitsArr) => {
        let m = 0;
        for (let i = 0; i < bitsArr.length; i++) {
          const e = Math.abs(u32BitsToF32(bitsArr[i]) - exactF64[i]);
          if (e > m) m = e;
        }
        return m;
      };

      // 1. Native `clang++ -std=c++20 -O2` linked against `libmlx.dylib` on live Apple M4 GPU!
      const cppI64 = runLiveAppleMlxCpp(tmp, 'hw10_i64', lowered, false);
      assert.equal(cppI64.checksum_str, refSum, `Apple M4 MLX C++ i64 mismatch: ${cppI64.checksum_str} != ${refSum}`);
      const cppI64Bad = runLiveAppleMlxCpp(
        tmp,
        'hw10_i64_bad',
        lowered,
        false,
        lowered.mlx.mlx_cpp_driver_source.replace('65536LL', '65535LL'),
      );
      assert.notEqual(cppI64Bad.checksum_str, refSum, 'Apple M4 MLX C++ failed to catch injected 65535 bug');

      const cppF32 = runLiveAppleMlxCpp(tmp, 'hw10_f32', f32Low, true);
      const cppF32Err = maxF32Err(cppF32.outputs_u32_bits);
      assert.ok(cppF32Err <= f32Bound, `Apple M4 MLX C++ f32 error ${cppF32Err} > bound ${f32Bound}`);
      assert.equal(cppF32.checksum_str, f32RefSum, 'Apple M4 MLX C++ f32 checksum mismatch');

      // 2. Custom Fused Metal Shading Language (`MSL`) GPU kernel via `mx.fast.metal_kernel` + Tier 0 Lean 4.35 `[propext]` proof!
      const mslEgg = callJson(workerBin, lowered.tier0_egg_p1_requests.mlx_metal);
      assert.equal(mslEgg.status, 'ok');
      const mslLeanAxioms = checkLeanStrict(tmp, 'hw10_msl_i64', mslEgg.lean_theorem);

      const mslI64 = runLiveAppleMlxMetalKernel(lowered, false);
      assert.equal(mslI64.checksum_str, refSum, `Apple M4 Metal MSL i64 mismatch: ${mslI64.checksum_str} != ${refSum}`);
      const mslI64Bad = runLiveAppleMlxMetalKernel(
        lowered,
        false,
        lowered.mlx.mlx_metal_kernel_source.replace('65536LL', '65535LL'),
      );
      assert.notEqual(mslI64Bad.checksum_str, refSum, 'Apple M4 Metal MSL failed to catch injected 65535 bug');

      const mslF32 = runLiveAppleMlxMetalKernel(f32Low, true);
      const mslF32Err = maxF32Err(mslF32.outputs_u32_bits);
      assert.ok(mslF32Err <= f32Bound, `Apple M4 Metal MSL f32 error ${mslF32Err} > bound ${f32Bound}`);

      // 3. JIT-Fused `mx.compile(noble_mlx_*)` on live Apple M4 GPU!
      const compI64 = runLiveAppleMlxCompiled(lowered, false);
      assert.equal(compI64.checksum_str, refSum, `Apple M4 mx.compile i64 mismatch`);
      const compF32 = runLiveAppleMlxCompiled(f32Low, true);
      const compF32Err = maxF32Err(compF32.outputs_u32_bits);
      assert.ok(compF32Err <= f32Bound, `Apple M4 mx.compile f32 error ${compF32Err} > bound ${f32Bound}`);

      results['GPU-HW-10'] = {
        status: 'passed',
        host: macHost,
        device: cppI64.device,
        mlx_cpp_i64_match: true,
        mlx_cpp_i64_kernel_us: cppI64.kernel_us,
        mlx_cpp_i64_bug_caught: true,
        mlx_cpp_f32_bit_exact: cppF32.checksum_str === f32RefSum,
        mlx_cpp_f32_max_err: cppF32Err,
        mlx_metal_msl_lean_axioms: mslLeanAxioms,
        mlx_metal_msl_i64_match: true,
        mlx_metal_msl_i64_kernel_us: mslI64.kernel_us,
        mlx_metal_msl_i64_bug_caught: true,
        mlx_metal_msl_f32_bit_exact: mslF32.checksum_str === f32RefSum,
        mlx_metal_msl_f32_max_err: mslF32Err,
        mlx_compile_i64_match: true,
        mlx_compile_i64_kernel_us: compI64.kernel_us,
        mlx_compile_f32_bit_exact: compF32.checksum_str === f32RefSum,
        mlx_compile_f32_max_err: compF32Err,
      };
    }

    // ── GPU-HW-11: Real Bounded-Scan RWKV-7 WKV7 Recurrence (B=2,048 x T=64 = 131,072 Transitions) across 5 Stacks + Multi-Step NGRAPH-ERR-01 ──
    {
      const B = 2048;
      const T = 64;
      const wkvSeed = 7777;
      const wkvIters = 20;
      const wkvBounds = { max_abs_s0: 1.0, max_abs_w: 0.9375, max_abs_k: 1.0, max_abs_v: 1.0, max_abs_r: 1.0 };

      // Fail-closed control: omitted input_relation MUST be refused!
      const badRel = runCmd(gpuLowerBin, [], {
        input: JSON.stringify({
          mode: 'lower-wkv7-scan',
          batch_lanes: B,
          steps: T,
          seed: wkvSeed,
          input_relation: null,
          bounds: wkvBounds,
        }),
      });
      assert.notEqual(badRel.status, 0, 'WKV7 scan with omitted input_relation must be refused');

      const wkv = callJson(gpuLowerBin, {
        mode: 'lower-wkv7-scan',
        batch_lanes: B,
        steps: T,
        seed: wkvSeed,
        input_relation: { kind: 'exact-dyadic' },
        bounds: wkvBounds,
      });
      const yBound = wkv.error_cert.max_output_abs_err;
      const sBound = wkv.error_cert.max_state_abs_err;
      const wkvStdin = `${wkvSeed} ${B} ${T} ${wkvIters}\n`;

      // 1. Real MLIR `scf.for` -> LLVM -> x86_64 execution on aspen3
      const { llPath: wkvMlirLl } = mlirToLlvmIr(tmp, 'hw11_wkv7_mlir', wkv.mlir_source, true);
      const wkvObj = path.join(tmp, 'hw11_wkv7_mlir.o');
      const wkvDrvC = path.join(tmp, 'hw11_wkv7_mlir_drv.c');
      const wkvBin = path.join(tmp, 'hw11_wkv7_mlir_bin');
      assert.equal(runCmd(llc21Bin, ['-filetype=obj', '-O2', '--fp-contract=off', wkvMlirLl, '-o', wkvObj]).status, 0);
      fs.writeFileSync(wkvDrvC, wkv.mlir_host_driver_c);
      assert.equal(runCmd(clangBin, ['-O2', '-ffp-contract=off', wkvDrvC, wkvObj, '-lm', '-o', wkvBin]).status, 0);
      const wkvX86Run = runCmd(wkvBin, [], { input: wkvStdin });
      assert.equal(wkvX86Run.status, 0, `WKV7 MLIR x86_64 failed:\n${wkvX86Run.stderr}`);
      const wkvX86 = JSON.parse(wkvX86Run.stdout.trim());
      assert.equal(wkvX86.y_checksum_str, wkv.ref_y_checksum_str, 'WKV7 MLIR x86_64 y checksum mismatch');
      assert.equal(wkvX86.s_checksum_str, wkv.ref_s_checksum_str, 'WKV7 MLIR x86_64 s checksum mismatch');
      assert.ok(wkvX86.max_y_err <= yBound && wkvX86.max_s_err <= sBound);

      // 2. Real NVPTX64 -> LIVE NVIDIA GB10 GPU on spark-e442
      const wkvPtxLl = path.join(tmp, 'hw11_wkv7_nvptx.ll');
      const wkvPtx = path.join(tmp, 'hw11_wkv7.ptx');
      const wkvCudaC = path.join(tmp, 'hw11_wkv7_cuda.c');
      fs.writeFileSync(wkvPtxLl, wkv.nvptx_kernel_ir);
      assert.equal(runCmd(llc21Bin, ['-march=nvptx64', '-mcpu=sm_80', '-O2', '--fp-contract=off', wkvPtxLl, '-o', wkvPtx]).status, 0);
      fs.writeFileSync(wkvCudaC, wkv.cuda_driver_runner_c);
      const rWkvPtx = `/tmp/noble_hw11_${process.pid}.ptx`;
      const rWkvC = `/tmp/noble_hw11_${process.pid}.c`;
      const rWkvBin = `/tmp/noble_hw11_${process.pid}`;
      assert.equal(runCmd('scp', ['-q', wkvPtx, `${sparkHost}:${rWkvPtx}`]).status, 0);
      assert.equal(runCmd('scp', ['-q', wkvCudaC, `${sparkHost}:${rWkvC}`]).status, 0);
      const wkvGb10Run = runCmd(
        'ssh',
        ['-o', 'BatchMode=yes', sparkHost, `${sparkGcc} -O2 ${rWkvC} -ldl -lm -o ${rWkvBin} && ${rWkvBin} ${rWkvPtx}; rc=$?; rm -f ${rWkvPtx} ${rWkvC} ${rWkvBin}; exit $rc`],
        { input: wkvStdin },
      );
      assert.equal(wkvGb10Run.status, 0, `WKV7 GB10 failed:\n${wkvGb10Run.stdout}\n${wkvGb10Run.stderr}`);
      const wkvGb10 = JSON.parse(wkvGb10Run.stdout.trim());
      assert.equal(wkvGb10.y_checksum_str, wkv.ref_y_checksum_str, 'WKV7 GB10 y checksum mismatch');
      assert.equal(wkvGb10.s_checksum_str, wkv.ref_s_checksum_str, 'WKV7 GB10 s checksum mismatch');
      assert.ok(wkvGb10.max_y_err <= yBound && wkvGb10.max_s_err <= sBound);

      // Hostile recurrence bug on LIVE GB10: corrupt `fadd float %pw, %kv` -> `fsub float %pw, %kv`
      const wkvBadLl = path.join(tmp, 'hw11_wkv7_bad.ll');
      const wkvBadPtx = path.join(tmp, 'hw11_wkv7_bad.ptx');
      fs.writeFileSync(wkvBadLl, wkv.nvptx_kernel_ir.replace('fadd float %pw, %kv', 'fsub float %pw, %kv'));
      assert.equal(runCmd(llc21Bin, ['-march=nvptx64', '-mcpu=sm_80', '-O2', '--fp-contract=off', wkvBadLl, '-o', wkvBadPtx]).status, 0);
      const rBadPtx = `/tmp/noble_hw11_bad_${process.pid}.ptx`;
      assert.equal(runCmd('scp', ['-q', wkvBadPtx, `${sparkHost}:${rBadPtx}`]).status, 0);
      assert.equal(runCmd('scp', ['-q', wkvCudaC, `${sparkHost}:${rWkvC}`]).status, 0);
      const wkvBadRun = runCmd(
        'ssh',
        ['-o', 'BatchMode=yes', sparkHost, `${sparkGcc} -O2 ${rWkvC} -ldl -lm -o ${rWkvBin} && ${rWkvBin} ${rBadPtx}; rc=$?; rm -f ${rBadPtx} ${rWkvC} ${rWkvBin}; exit $rc`],
        { input: `${wkvSeed} ${B} ${T} 1\n` },
      );
      assert.equal(wkvBadRun.status, 0);
      const wkvBad = JSON.parse(wkvBadRun.stdout.trim());
      assert.ok(wkvBad.max_s_err > sBound, `Hostile WKV7 recurrence bug (${wkvBad.max_s_err}) not caught by NGRAPH-ERR-01 bound (${sBound})`);

      // 3. Real AMDGPU CDNA2 (`gfx90a`) WKV7 recurrence ISA
      const wkvAmdLl = path.join(tmp, 'hw11_wkv7_amd.ll');
      const wkvAmdS = path.join(tmp, 'hw11_wkv7_amd.s');
      fs.writeFileSync(wkvAmdLl, wkv.amdgpu_kernel_ir);
      assert.equal(runCmd(llc21Bin, ['-march=amdgcn', '-mcpu=gfx90a', '-O2', '--fp-contract=off', wkvAmdLl, '-o', wkvAmdS]).status, 0);
      const wkvAmdIsa = fs.readFileSync(wkvAmdS, 'utf8');
      assert.ok(wkvAmdIsa.includes('s_endpgm') && wkvAmdIsa.includes('noble_amdgpu_wkv7_scan'));

      // 4. Live Apple M4 Native MLX C++20 (`libmlx.dylib`) WKV7 scan
      const wkvCppPath = path.join(tmp, 'hw11_wkv7_mlx.cpp');
      fs.writeFileSync(wkvCppPath, wkv.mlx_cpp_driver_source);
      const mWkvCpp = `/tmp/noble_hw11_mlx_${process.pid}.cpp`;
      const mWkvBin = `/tmp/noble_hw11_mlx_${process.pid}`;
      assert.equal(runCmd('scp', ['-q', wkvCppPath, `${macHost}:${mWkvCpp}`]).status, 0);
      const wkvM4CppRun = runCmd(
        'ssh',
        ['-o', 'BatchMode=yes', macHost, `clang++ -std=c++20 -O2 -I"${macMlxPkgDir}/include" -L"${macMlxPkgDir}/lib" -Wl,-rpath,"${macMlxPkgDir}/lib" "${mWkvCpp}" -lmlx -o "${mWkvBin}" && "${mWkvBin}"; rc=$?; rm -f "${mWkvCpp}" "${mWkvBin}"; exit $rc`],
        { input: wkvStdin },
      );
      assert.equal(wkvM4CppRun.status, 0, `WKV7 Apple M4 MLX C++ failed:\n${wkvM4CppRun.stdout}\n${wkvM4CppRun.stderr}`);
      const wkvM4Cpp = JSON.parse(wkvM4CppRun.stdout.trim());
      assert.equal(wkvM4Cpp.y_checksum_str, wkv.ref_y_checksum_str, 'WKV7 M4 MLX C++ y checksum mismatch');
      assert.equal(wkvM4Cpp.s_checksum_str, wkv.ref_s_checksum_str, 'WKV7 M4 MLX C++ s checksum mismatch');
      assert.ok(wkvM4Cpp.max_y_err <= yBound && wkvM4Cpp.max_s_err <= sBound);

      // 5. Live Apple M4 Custom Fused Metal Shading Language (`mx.fast.metal_kernel`) WKV7 register-resident scan!
      const mslGenC = `#include <math.h>
#include <stdint.h>
#include <string.h>
static uint64_t splitmix64(uint64_t* st) {
  *st += 0x9e3779b97f4a7c15ULL; uint64_t z = *st;
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL; z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
  return z ^ (z >> 31);
}
static float dyadic_signed(uint64_t u) { return (float)(((int)(u >> 53) - 1024) * 4) * (1.0f / 4096.0f); }
static float dyadic_decay(uint64_t u) { return (float)(2048 + (int)((u >> 53) % 1793ULL)) * (1.0f / 4096.0f); }
static uint32_t cb(float f) { if (f == 0.0f) return 0u; uint32_t b = 0; memcpy(&b, &f, 4); return b; }
void gen_wkv7(uint64_t seed, int64_t B, int64_t T, float* s0, float* w, float* k, float* v, float* r) {
  uint64_t st = seed ^ 0x517cc1b727220a95ULL;
  for (int64_t b = 0; b < B; b++) s0[b] = dyadic_signed(splitmix64(&st));
  for (int64_t i = 0; i < B * T; i++) {
    w[i] = dyadic_decay(splitmix64(&st)); k[i] = dyadic_signed(splitmix64(&st));
    v[i] = dyadic_signed(splitmix64(&st)); r[i] = dyadic_signed(splitmix64(&st));
  }
}
void check_wkv7(int64_t B, int64_t T, const float* s0, const float* w, const float* k, const float* v, const float* r,
                const float* y, const float* so, uint64_t* out_y_csum, uint64_t* out_s_csum, double* out_my, double* out_ms) {
  uint64_t yc = 0xcbf29ce484222325ULL, sc = 0xcbf29ce484222325ULL;
  double my = 0.0, ms = 0.0;
  for (int64_t b = 0; b < B; b++) {
    double s64 = (double)s0[b];
    for (int64_t t = 0; t < T; t++) {
      int64_t idx = b * T + t;
      s64 = (double)w[idx] * s64 + (double)k[idx] * (double)v[idx];
      double y64 = (double)r[idx] * s64;
      yc ^= (uint64_t)cb(y[idx]); yc *= 0x100000001b3ULL;
      double ye = fabs((double)y[idx] - y64); if (ye > my) my = ye;
    }
    sc ^= (uint64_t)cb(so[b]); sc *= 0x100000001b3ULL;
    double se = fabs((double)so[b] - s64); if (se > ms) ms = se;
  }
  *out_y_csum = yc; *out_s_csum = sc; *out_my = my; *out_ms = ms;
}`;
      const mslPy = [
        'import ctypes, json, os, subprocess, sys, tempfile, time',
        'import numpy as np',
        'import mlx.core as mx',
        'req = json.load(sys.stdin)',
        'B, T, seed, iters = req["B"], req["T"], req["seed"], req["iters"]',
        'with tempfile.TemporaryDirectory() as td:',
        '    cp = os.path.join(td, "g.c"); sp = os.path.join(td, "g.dylib")',
        '    open(cp, "w").write(req["gen_c"])',
        '    subprocess.check_call(["clang", "-O3", "-shared", "-fPIC", cp, "-o", sp])',
        '    lib = ctypes.CDLL(sp)',
        '    s0 = np.empty(B, dtype=np.float32); w = np.empty((B, T), dtype=np.float32)',
        '    k = np.empty((B, T), dtype=np.float32); v = np.empty((B, T), dtype=np.float32); r = np.empty((B, T), dtype=np.float32)',
        '    vp = lambda a: a.ctypes.data_as(ctypes.c_void_p)',
        '    lib.gen_wkv7(ctypes.c_uint64(seed), ctypes.c_int64(B), ctypes.c_int64(T), vp(s0), vp(w), vp(k), vp(v), vp(r))',
        '    ins = [mx.array(s0), mx.array(w), mx.array(k), mx.array(v), mx.array(r)]',
        '    kern = mx.fast.metal_kernel(name="noble_msl_wkv7_scan", input_names=["s0","w","k","v","r"], output_names=["y","s_out"], source=req["msl_src"])',
        '    y_m, so_m = kern(inputs=ins, grid=(B,1,1), threadgroup=(128,1,1), output_shapes=[(B,T),(B,)], output_dtypes=[mx.float32, mx.float32])',
        '    mx.eval(y_m, so_m)',
        '    t0 = time.perf_counter_ns()',
        '    for _ in range(iters):',
        '        y_m, so_m = kern(inputs=ins, grid=(B,1,1), threadgroup=(128,1,1), output_shapes=[(B,T),(B,)], output_dtypes=[mx.float32, mx.float32])',
        '        mx.eval(y_m, so_m)',
        '    avg_us = (time.perf_counter_ns() - t0) // (iters * 1000)',
        '    y_np = np.ascontiguousarray(np.array(y_m, dtype=np.float32))',
        '    so_np = np.ascontiguousarray(np.array(so_m, dtype=np.float32))',
        '    yc = ctypes.c_uint64(); sc = ctypes.c_uint64(); my = ctypes.c_double(); ms = ctypes.c_double()',
        '    lib.check_wkv7(ctypes.c_int64(B), ctypes.c_int64(T), vp(s0), vp(w), vp(k), vp(v), vp(r), vp(y_np), vp(so_np), ctypes.byref(yc), ctypes.byref(sc), ctypes.byref(my), ctypes.byref(ms))',
        '    print(json.dumps({"device": str(mx.default_device()), "y_checksum_str": str(yc.value), "s_checksum_str": str(sc.value), "max_y_err": my.value, "max_s_err": ms.value, "avg_us": int(avg_us)}))',
      ].join('\n');
      const mslB64 = Buffer.from(mslPy, 'utf8').toString('base64');
      const wkvM4MslRun = runCmd(
        'ssh',
        ['-o', 'BatchMode=yes', macHost, `${macMlxPython} -c "import base64; exec(base64.b64decode('${mslB64}').decode())"`],
        { input: JSON.stringify({ B, T, seed: wkvSeed, iters: wkvIters, gen_c: mslGenC, msl_src: wkv.mlx_metal_kernel_source }) },
      );
      assert.equal(wkvM4MslRun.status, 0, `WKV7 Apple M4 Metal MSL failed:\n${wkvM4MslRun.stdout}\n${wkvM4MslRun.stderr}`);
      const wkvM4Msl = JSON.parse(wkvM4MslRun.stdout.trim());
      // Note: Metal MSL may fuse `w*s + k*v` via hardware FMA (reducing error even further!); assert NGRAPH-ERR-01 bound strictly!
      assert.ok(wkvM4Msl.max_y_err <= yBound && wkvM4Msl.max_s_err <= sBound, `WKV7 M4 Metal MSL exceeded NGRAPH-ERR-01 bound`);

      results['GPU-HW-11'] = {
        status: 'passed',
        batch_lanes: B,
        steps: T,
        total_state_transitions: B * T,
        ngraph_err01_output_bound: yBound,
        ngraph_err01_state_bound: sBound,
        omitted_relation_refused: true,
        mlir_x86_avg_us: wkvX86.avg_us,
        mlir_x86_bit_exact: true,
        nvidia_gb10_gpu: wkvGb10.gpu,
        nvidia_gb10_avg_us: wkvGb10.avg_us,
        nvidia_gb10_bit_exact: true,
        nvidia_gb10_max_s_err: wkvGb10.max_s_err,
        nvidia_gb10_hostile_recurrence_bug_err: wkvBad.max_s_err,
        nvidia_gb10_hostile_bug_caught: true,
        amdgpu_gfx90a_isa_bytes: wkvAmdIsa.length,
        apple_m4_mlx_cpp_avg_us: wkvM4Cpp.avg_us,
        apple_m4_mlx_cpp_bit_exact: true,
        apple_m4_metal_msl_avg_us: wkvM4Msl.avg_us,
        apple_m4_metal_msl_max_s_err: wkvM4Msl.max_s_err,
        apple_m4_metal_msl_within_err01: true,
      };
    }

    // ── GPU-HW-12: Single-Command Production `noble-gpu-lower certify-kernel` CLI (Cold Miss -> Warm Hit -> Source Invalidation -> Fail-Closed) ──
    {
      const certDb = path.join(tmp, 'hw12_cert_cache.redb');
      const certExport = path.join(tmp, 'hw12_exported');
      const certNgPath = path.join(tmp, 'hw12_rwkv7.ngraph');
      fs.writeFileSync(certNgPath, rwkvOffsetGraph);
      const certEnv = {
        ...baseEnv,
        NOBLE_CODEBASE_BIN: codebaseBin,
        COMPILER_LAB_BIN: compilerLabBin,
        ALIVE_TV_BIN: aliveTvBin,
      };

      // 1. Cold cache miss -> runs Lean 4.35 (MLIR + Metal MSL) + Alive2 v21.0 + llc (.ptx + .s) + commits to redb
      const coldRun = runCmd(
        gpuLowerBin,
        ['certify-kernel', certNgPath, '--db', certDb, '--backend', 'redb', '--workspace', repoRoot, '--export-dir', certExport],
        { env: certEnv },
      );
      assert.equal(coldRun.status, 0, `certify-kernel cold miss failed:\n${coldRun.stdout}\n${coldRun.stderr}`);
      const cold = JSON.parse(coldRun.stdout.trim());
      assert.equal(cold.status, 'ok');
      assert.equal(cold.cache_hit, false);
      assert.ok(cold.exported_files['target:nvptx_ptx'] && fs.existsSync(cold.exported_files['target:nvptx_ptx']));
      assert.ok(cold.exported_files['cert:alive2_v21_report'] && fs.existsSync(cold.exported_files['cert:alive2_v21_report']));

      // 2. Warm cache hit -> exact (source_blake3, tcb_manifest_blake3) match skips Lean/Alive2/llc!
      const warmRun = runCmd(
        gpuLowerBin,
        ['certify-kernel', certNgPath, '--db', certDb, '--backend', 'redb', '--workspace', repoRoot],
        { env: certEnv },
      );
      assert.equal(warmRun.status, 0, `certify-kernel warm hit failed:\n${warmRun.stdout}\n${warmRun.stderr}`);
      const warm = JSON.parse(warmRun.stdout.trim());
      assert.equal(warm.status, 'ok');
      assert.equal(warm.cache_hit, true, 'second certify-kernel call must be a cache hit');
      assert.equal(warm.bundle.bundle_blake3, cold.bundle.bundle_blake3);

      // 3. Modify 1 constant in `.ngraph` -> automatic cache invalidation & re-certification!
      fs.writeFileSync(certNgPath, rwkvOffsetGraph.replace('65536', '32768'));
      const invalRun = runCmd(
        gpuLowerBin,
        ['certify-kernel', certNgPath, '--db', certDb, '--backend', 'redb', '--workspace', repoRoot],
        { env: certEnv },
      );
      assert.equal(invalRun.status, 0, `certify-kernel invalidation failed:\n${invalRun.stdout}\n${invalRun.stderr}`);
      const inval = JSON.parse(invalRun.stdout.trim());
      assert.equal(inval.status, 'ok');
      assert.equal(inval.cache_hit, false, 'modified source must invalidate cache');
      assert.notEqual(inval.bundle.bundle_blake3, cold.bundle.bundle_blake3);

      // 4. Fail-closed control: unsupported piecewise `f32.relu` MUST be refused!
      const badF32Path = path.join(tmp, 'hw12_bad_relu.ngraph');
      fs.writeFileSync(
        badF32Path,
        'ngraph-ir/0 ngraph-f32/0\nsubject authored-name bad_relu\nslot input f32\n%0 = input 0\n%1 = f32.relu %0\nout %1\n',
      );
      const badCert = runCmd(
        gpuLowerBin,
        ['certify-kernel', badF32Path, '--db', certDb, '--backend', 'redb', '--workspace', repoRoot],
        { env: certEnv },
      );
      assert.notEqual(badCert.status, 0, 'certify-kernel must refuse unsupported f32.relu fail-closed');

      results['GPU-HW-12'] = {
        status: 'passed',
        cold_miss_ms: cold.elapsed_ms,
        warm_hit_ms: warm.elapsed_ms,
        cache_hit_speedup_x: Number((cold.elapsed_ms / Math.max(1, warm.elapsed_ms)).toFixed(1)),
        cold_bundle_blake3: cold.bundle.bundle_blake3.slice(0, 16),
        invalidated_bundle_blake3: inval.bundle.bundle_blake3.slice(0, 16),
        warm_cache_hit_verified: true,
        source_change_invalidation_verified: true,
        unsupported_f32_relu_refused: true,
      };
    }

    // ── GPU-HW-13: 4M-Element (4,194,304) Multi-Host Throughput & 5-Way Bit-Exact Parity Benchmark ──
    {
      const benchRes = runCmd('bun', [path.join(repoRoot, 'verification/gpu-lower/bench.mjs')], { env: baseEnv });
      assert.equal(benchRes.status, 0, `bench.mjs failed:\n${benchRes.stdout}\n${benchRes.stderr}`);
      const bench = JSON.parse(benchRes.stdout.trim());
      assert.equal(bench.status, 'passed');
      results['GPU-HW-13'] = {
        status: 'passed',
        rwkv7_state_offset_i64_4M: bench.rwkv7_state_offset_i64_4M,
        rwkv7_f32_gate_mix_f32_4M: bench.rwkv7_f32_gate_mix_f32_4M,
      };
    }

    // ── GPU-HW-14: Direct Concatenative Noble -> Native Machine Code vs `clang -O3` C vs `rustc -O3` Rust (`compiler-lab` + `llvm-mca`) ──
    {
      const natRes = runCmd('bun', [path.join(repoRoot, 'verification/gpu-lower/native-parity.mjs')], {
        env: { ...baseEnv, COMPILER_LAB_BIN: compilerLabBin, ALIVE_TV_BIN: aliveTvBin },
      });
      assert.equal(natRes.status, 0, `native-parity.mjs failed:\n${natRes.stdout}\n${natRes.stderr}`);
      const nat = JSON.parse(natRes.stdout.trim());
      assert.equal(nat.status, 'passed');
      results['GPU-HW-14'] = {
        status: 'passed',
        cases: nat.cases,
      };
    }

    // ── GPU-HW-15..17: 2D Shared-Memory Tiled GEMM + Noble ADTs/Tuples/4M Buffers + `compiler-lab validate elf-facts` & Byte-Exact `.text` vs `rustc -O3` ──
    {
      const frRes = runCmd('bun', [path.join(repoRoot, 'verification/gpu-lower/frontier.mjs')], {
        env: { ...baseEnv, COMPILER_LAB_BIN: compilerLabBin, ALIVE_TV_BIN: aliveTvBin },
      });
      assert.equal(frRes.status, 0, `frontier.mjs failed:\n${frRes.stdout}\n${frRes.stderr}`);
      const fr = JSON.parse(frRes.stdout.trim());
      assert.equal(fr.status, 'passed');
      results['GPU-HW-15'] = fr.cases['GPU-HW-15'];
      results['GPU-HW-16'] = fr.cases['GPU-HW-16'];
      results['GPU-HW-17'] = fr.cases['GPU-HW-17'];
    }

    // ── GPU-HW-18..21: Unified 4-Pillar Loop + Real `.noble` Native Compiler + Certified RWKV-7 Layer + Matrix-Unit GEMM & AVX-512 SIMD ──
    {
      const ufRes = runCmd('bun', [path.join(repoRoot, 'verification/gpu-lower/unified-frontier.mjs')], {
        env: { ...baseEnv, COMPILER_LAB_BIN: compilerLabBin, ALIVE_TV_BIN: aliveTvBin },
      });
      assert.equal(ufRes.status, 0, `unified-frontier.mjs failed:\n${ufRes.stdout}\n${ufRes.stderr}`);
      const uf = JSON.parse(ufRes.stdout.trim());
      assert.equal(uf.status, 'ok');
      results['GPU-HW-18'] = uf.GPU_HW_18;
      results['GPU-HW-19'] = uf.GPU_HW_19;
      results['GPU-HW-20'] = uf.GPU_HW_20;
      results['GPU-HW-21'] = uf.GPU_HW_21;
    }

    // ── GPU-HW-22: Host-Free Local CI Regression Gate + Mach-O ARM64 Binary Facts Verification ──
    {
      const ciRes = runCmd('bun', [path.join(repoRoot, 'verification/gpu-lower/ci-gate.mjs')], {
        env: { ...baseEnv, COMPILER_LAB_BIN: compilerLabBin, ALIVE_TV_BIN: aliveTvBin },
      });
      assert.equal(ciRes.status, 0, `ci-gate.mjs failed:\n${ciRes.stdout}\n${ciRes.stderr}`);
      const ci = JSON.parse(ciRes.stdout.trim());
      assert.equal(ci.status, 'ok');
      results['GPU-HW-22'] = ci;
    }

    // ── GPU-HW-23..25: Upstream Linear Affine Typing + Explicit `noble-ssa/0` View + Async GPU Completion Capabilities ──
    {
      const saaRes = runCmd('bun', [path.join(repoRoot, 'verification/gpu-lower/ssa-affine-async.mjs')], {
        env: { ...baseEnv, COMPILER_LAB_BIN: compilerLabBin, ALIVE_TV_BIN: aliveTvBin },
      });
      assert.equal(saaRes.status, 0, `ssa-affine-async.mjs failed:\n${saaRes.stdout}\n${saaRes.stderr}`);
      const saa = JSON.parse(saaRes.stdout.trim());
      assert.equal(saa.status, 'ok');
      results['GPU-HW-23'] = saa.GPU_HW_23;
      results['GPU-HW-24'] = saa.GPU_HW_24;
      results['GPU-HW-25'] = saa.GPU_HW_25;
    }

    // ── GPU-HW-26..29: Live 1.5B RWKV-7 on GB10 + SSA-MASK-01 + Lean 4.35 Meta-Theorems + Zero-Libc Static ELF & 1M-Frame Systems Bench ──
    {
      const mOut = path.join(tmp, 'milestone_26_29.json');
      const mRes = runCmd(
        'bun',
        [
          path.join(repoRoot, 'verification/gpu-lower/milestone-26-29.mjs'),
          '--skip-live-ab',
          '--out',
          mOut,
        ],
        {
          env: {
            ...baseEnv,
            NOBLE_COMPILER_LAB_BIN: compilerLabBin,
            NOBLE_ALIVE2_BIN: aliveTvBin,
          },
        }
      );
      assert.equal(
        mRes.status,
        0,
        `milestone-26-29.mjs failed:\n${mRes.stdout}\n${mRes.stderr}`
      );
      const m = JSON.parse(fs.readFileSync(mOut, 'utf8'));
      assert.equal(m.status, 'pass');
      results['GPU-HW-26'] = m.gpu_hw_26;
      results['GPU-HW-27'] = m.gpu_hw_27;
      results['GPU-HW-28'] = m.gpu_hw_28;
      results['GPU-HW-29'] = m.gpu_hw_29;
    }

    // ── GPU-HW-30..41: Closed-Loop Constrained 1.5B RWKV-7 + Zero-Copy FFI + GB10/M4 + Multi-Fn .nssa + Merkle/SCC + Refinements + Hash-Backed LSP + AB30 Refs ──
    for (const [key, script, extraArgs] of [
      ['GPU-HW-30', 'verification/gpu-lower/milestone-30.mjs', []],
      ['GPU-HW-31', 'verification/gpu-lower/milestone-31.mjs', []],
      ['GPU-HW-32', 'verification/gpu-lower/milestone-32.mjs', []],
      ['GPU-HW-33', 'verification/gpu-lower/milestone-33.mjs', []],
      ['GPU-HW-34', 'verification/gpu-lower/milestone-34.mjs', []],
      ['GPU-HW-35', 'verification/gpu-lower/milestone-35.mjs', []],
      ['GPU-HW-36', 'verification/gpu-lower/milestone-36.mjs', []],
      ['GPU-HW-37', 'verification/gpu-lower/milestone-37.mjs', []],
      ['GPU-HW-38', 'verification/gpu-lower/milestone-38.mjs', []],
      ['GPU-HW-39', 'verification/gpu-lower/milestone-39.mjs', []],
      ['GPU-HW-40', 'verification/gpu-lower/milestone-40.mjs', []],
      ['GPU-HW-41', 'verification/gpu-lower/milestone-41-ab30.mjs', ['--verify-refs-only']],
      ['GPU-HW-42A', 'verification/gpu-lower/milestone-42a-cert-nan.mjs', []],
      ['GPU-HW-42B', 'verification/gpu-lower/milestone-42b-ffi-elf.mjs', []],
      ['GPU-HW-42C', 'verification/gpu-lower/milestone-42c-neutral-ablation.mjs', []],
      ['GPU-HW-43-CORPUS', 'verification/gpu-lower/validate-crossover-corpus.mjs', []],
      ['GPU-HW-43-SMOKE', 'verification/gpu-lower/milestone-43-crossover.mjs', ['--quick-smoke']],
    ]) {
      const mRes = runCmd('bun', [path.join(repoRoot, script), ...extraArgs], {
        env: {
          ...baseEnv,
          NOBLE_COMPILER_LAB_BIN: compilerLabBin,
          NOBLE_ALIVE2_BIN: aliveTvBin,
        },
      });
      assert.equal(mRes.status, 0, `${script} failed:\n${mRes.stdout}\n${mRes.stderr}`);
      const jsonIdx = mRes.stdout.lastIndexOf('\n{');
      const rawJson = jsonIdx >= 0 ? mRes.stdout.slice(jsonIdx + 1) : mRes.stdout;
      const parsed = JSON.parse(rawJson.trim());
      assert.equal(parsed.status, 'pass');
      results[key] = parsed;
    }

    console.log(JSON.stringify({ schema: 'noble-gpu-hw-verification/v1', status: 'passed', cases: results }, null, 2));
  } finally {
    fs.rmSync(tmp, { recursive: true, force: true });
  }
}

main();
