#!/usr/bin/env bun
// Unified Frontier Hardware & Formal Verification Suite (`GPU-HW-18`..`GPU-HW-21`):
// - GPU-HW-18: End-to-end 4-pillar loop (`egglog-worker` -> `noble-gpu-lower` + Alive2 v21.0
//              -> `noble-codebase` redb cache -> `noble-stepper` + native x86_64 4-way parity)
// - GPU-HW-19: Real `.noble` + `noble-codebase` multi-function native compiler (`build-native`)
//              with `i64` + `f64` + helper calls -> standalone x86_64 ELF & live Apple M4 ARM64 Mach-O
// - GPU-HW-20: Full Certified RWKV-7 Transformer Layer (RMSNorm + TimeMix GEMMs + Bounded-Scan WKV7
//              + ChannelMix Squared-ReLU FFN + compositional NGRAPH-ERR-01) on CPU, Live GB10, & Live Apple M4
// - GPU-HW-21: Closing both speed gaps:
//              (A) Hardware Matrix-Unit GEMM: Apple M4 `simdgroup_float8x8` + NVIDIA GB10 `64x64` regtile
//                  & Tensor Core `mma.sync.aligned.m16n8k8.row.col.f32.tf32.tf32.f32`
//              (B) x86_64 4M-element buffer ADT transform auto-vectorization (`noalias` + `iter.idx` + AVX2/512)
import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { spawnSync } from 'node:child_process';

const repoRoot = path.resolve(import.meta.dir, '../..');
const targetRoot = process.env.CARGO_TARGET_DIR || '/home/brittonr/.cargo-target';
const gpuLowerBin = process.env.NOBLE_GPU_LOWER_BIN || path.join(targetRoot, 'release', 'noble-gpu-lower');
const codebaseBin = process.env.NOBLE_CODEBASE_BIN || path.join(targetRoot, 'release', 'noble-codebase');
const stepperBin = process.env.NOBLE_STEPPER_BIN || path.join(targetRoot, 'release', 'noble-stepper');
const llvm21BinDir = process.env.NOBLE_LLVM21_BIN_DIR || '/nix/store/344zmxispaqv91c7wlsfqyf7gvpv3wj2-llvm-21.1.8/bin';
const clangBin = process.env.NOBLE_CLANG_BIN || '/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang';
const rustBinDir = process.env.NOBLE_RUST_BIN_DIR || '/nix/store/1yvh3d6y3fj3xk2dgwczrp1dj5svd92c-rust-default-1.96.0-nightly-2026-03-21/bin';
const rustcBin = path.join(rustBinDir, 'rustc');
const compilerLabBin = process.env.COMPILER_LAB_BIN || '/nix/store/ncb6i0xq1hnipdn4fyw9frzdav4qfjzk-compiler-lab-0.1.0/bin/compiler-lab';
const aliveTvBin = process.env.ALIVE_TV_BIN || '/nix/store/cmd2szycwm1v9y3fd5qb9xbyzzjcq18a-compiler-lab-alive2-llvm21-913e1556032ee70a9ebf147b5a0c7e10086b7490/bin/alive-tv';

const sparkHost = process.env.NOBLE_SPARK_HOST || 'spark-e442';
const sparkGcc = process.env.NOBLE_SPARK_GCC || '/nix/store/z2qkl46kv87zcs2sfwfjgc75nq0hbzhf-gcc-wrapper-15.3.0/bin/gcc';
const macHost = process.env.NOBLE_MAC_HOST || 'cproof-brittonr';
const macMlxPython = process.env.NOBLE_MAC_MLX_PYTHON || '/Users/brittonr/.local/share/laya-mlx/venv/bin/python';

const optBin = path.join(llvm21BinDir, 'opt');
const llcBin = path.join(llvm21BinDir, 'llc');
const objdumpBin = path.join(llvm21BinDir, 'llvm-objdump');

const baseEnv = {
  ...process.env,
  CARGO_TARGET_DIR: targetRoot,
  NOBLE_BIN: process.env.NOBLE_BIN || path.join(targetRoot, 'debug', 'noble'),
  NOBLE_EGGLOG_WORKER: process.env.NOBLE_EGGLOG_WORKER || path.join(targetRoot, 'release', 'noble-egglog-worker'),
  NOBLE_LEAN: process.env.NOBLE_LEAN || '/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin/lean',
  NOBLE_BWRAP: process.env.NOBLE_BWRAP || '/nix/store/3hqwbwxij9lxhyrf2amsm2xg24xszmmx-bubblewrap-0.12.0/bin/bwrap',
  NOBLE_PRLIMIT: process.env.NOBLE_PRLIMIT || '/run/current-system/sw/bin/prlimit',
  NOBLE_SYSTEMD_RUN: process.env.NOBLE_SYSTEMD_RUN || '/run/current-system/sw/bin/systemd-run',
  NOBLE_CONTRACT_LIBRARY: process.env.NOBLE_CONTRACT_LIBRARY || path.join(repoRoot, 'proofs/mc1'),
  COMPILER_LAB_BIN: compilerLabBin,
  ALIVE_TV_BIN: aliveTvBin,
  NOBLE_LLVM21_BIN_DIR: llvm21BinDir,
  NOBLE_CLANG_BIN: clangBin,
  PATH: `${rustBinDir}:${llvm21BinDir}:${path.dirname(clangBin)}:${process.env.PATH}`,
};

function runCmd(bin, args, opts = {}) {
  return spawnSync(bin, args, {
    encoding: 'utf8',
    env: opts.env || baseEnv,
    input: opts.input,
    cwd: opts.cwd || repoRoot,
    maxBuffer: 64 * 1024 * 1024,
  });
}

function callJson(bin, payload) {
  const res = runCmd(bin, [], { input: JSON.stringify(payload) });
  assert.equal(res.status, 0, `${path.basename(bin)} failed (${res.status}):\n${res.stdout}\n${res.stderr}`);
  return JSON.parse(res.stdout.trim());
}

function sshRun(host, script, stdinText = undefined) {
  const res = runCmd('ssh', ['-o', 'BatchMode=yes', '-o', 'ConnectTimeout=15', host, 'bash', '-s'], {
    input: stdinText !== undefined ? script + '\n' : script,
  });
  return res;
}

function scpTo(host, localPath, remotePath) {
  const res = runCmd('scp', ['-q', '-o', 'BatchMode=yes', localPath, `${host}:${remotePath}`]);
  assert.equal(res.status, 0, `scp to ${host}:${remotePath} failed:\n${res.stderr}`);
}

const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble-unified-frontier-'));
const onlyArg = process.argv.find((a) => a.startsWith('--only='));
const onlySet = onlyArg ? new Set(onlyArg.slice(7).split(',')) : null;
const want = (k) => !onlySet || onlySet.has(k);
const summary = {};

try {
  // =========================================================================
  // GPU-HW-18: Unified 4-Pillar End-to-End Loop
  //   egglog-worker -> noble-gpu-lower + Alive2 v21 -> noble-codebase -> noble-stepper + x86_64
  // =========================================================================
  if (want('hw18')) {
    const dir = path.join(tmpDir, 'hw18');
    fs.mkdirSync(dir, { recursive: true });
    // Intentionally unoptimized kernel with redundant +0, *1, and constant fold (13+13=26)
    const kernelPath = path.join(dir, 'rwkv7_offset_unopt.ngraph');
    fs.writeFileSync(
      kernelPath,
      `ngraph-ir/0 ngraph-i64/0
subject authored-name rwkv7_unified
slot input i64
slot input i64
%0 = input 0
%1 = input 1
%2 = const i64 0
%3 = i64.add %0 %2
%4 = const i64 1
%5 = i64.mul %1 %4
%6 = const i64 13
%7 = i64.add %6 %6
%8 = i64.mul %5 %7
%9 = i64.add %3 %8
%10 = const i64 65536
%11 = i64.mul %9 %10
out %11
`,
    );
    const dbPath = path.join(dir, 'unified.redb');
    const expDir = path.join(dir, 'exported');
    const res = runCmd(gpuLowerBin, [
      'unified-certify',
      kernelPath,
      '--db',
      dbPath,
      '--backend',
      'redb',
      '--workspace',
      repoRoot,
      '--export-dir',
      expDir,
    ]);
    assert.equal(res.status, 0, `unified-certify failed:\n${res.stdout}\n${res.stderr}`);
    const out = JSON.parse(res.stdout.trim());
    assert.equal(out.status, 'ok');
    assert.ok(
      out.egglog_opt.opt_nodes < out.egglog_opt.orig_nodes,
      `expected egglog to shrink nodes: ${JSON.stringify(out.egglog_opt)}`,
    );
    assert.equal(out.alive2_rewrite_proof.outcome, 'pass');
    assert.equal(out.codebase_cache.warm_cache_hit, true);
    assert.equal(out.execution_parity.bit_exact_4way, true);
    assert.equal(out.execution_parity.stepper_tensor_proof.status, 'ok');
    summary.GPU_HW_18 = out;
  }

  // =========================================================================
  // GPU-HW-19: Real `.noble` + `noble-codebase` Multi-Function Native Compiler (`build-native`)
  // =========================================================================
  if (want('hw19')) {
    const dir = path.join(tmpDir, 'hw19');
    const srcDir = path.join(dir, 'src');
    const outDir = path.join(dir, 'out');
    fs.mkdirSync(srcDir, { recursive: true });
    fs.mkdirSync(outDir, { recursive: true });

    const nobleFile = path.join(srcDir, 'physics.noble');
    fs.writeFileSync(
      nobleFile,
      `;; Real Noble module indexed by noble-codebase and compiled natively by build-native
module physics@1 [
  def square_i64 : ( I64 -- I64 ) [ dup i64.mul ]
  def poly_f64 : ( F64 F64 -- F64 ) [ f64.mul 1.5 f64.add f64.abs ]
  def noble_main : ( I64 -- I64 ) [ dup square_i64 swap i64.to_f64 2.5 poly_f64 f64.to_i64 i64.add ]
]
`,
    );

    // Index into `noble-codebase` (redb) first, then compile straight from the content-addressed DB!
    const dbPath = path.join(dir, 'codebase.redb');
    const idxRes = runCmd(codebaseBin, ['--backend', 'redb', '--db', dbPath, 'index', srcDir]);
    assert.equal(idxRes.status, 0, `noble-codebase index failed:\n${idxRes.stdout}\n${idxRes.stderr}`);
    const idxJson = JSON.parse(idxRes.stdout.trim());
    assert.ok(idxJson.indexed_count >= 3, `expected >=3 indexed decls: ${idxRes.stdout}`);

    const buildRes = runCmd(gpuLowerBin, [
      'build-native',
      '--from-codebase',
      dbPath,
      '--backend',
      'redb',
      '--entry',
      'noble_main',
      '--out-dir',
      outDir,
      '--link-exe',
      '--workspace',
      repoRoot,
    ]);
    assert.equal(buildRes.status, 0, `build-native failed:\n${buildRes.stdout}\n${buildRes.stderr}`);
    const buildJson = JSON.parse(buildRes.stdout.trim());
    assert.equal(buildJson.status, 'ok');
    assert.equal(buildJson.functions.length, 3);

    // Run standalone x86_64 ELF executable for n = 12: 12^2 + floor(|12*2.5 + 1.5|) = 144 + 31 = 175
    const x86Run = runCmd(buildJson.standalone_exe, ['12']);
    assert.equal(x86Run.status, 0, `standalone x86_64 exe failed:\n${x86Run.stderr}`);
    assert.equal(x86Run.stdout.trim(), '175', `unexpected x86_64 output: ${x86Run.stdout}`);

    // Alive2 v21.0 proof on a multi-function integer `.noble` module (helper inlining!)
    const multiIntArt = callJson(gpuLowerBin, {
      mode: 'lower-noble-module',
      entry_name: 'rwkv_multi',
      noble_source: `
(def mul26 (inputs (y i64)) (output i64) (body 26 i64.mul))
(def shl16 (inputs (z i64)) (output i64) (body 65536 i64.mul))
(def rwkv_multi (inputs (a i64) (b i64)) (output i64) (body mul26 i64.add shl16))
`,
    });
    const mLl = path.join(dir, 'multi.ll');
    const mO3 = path.join(dir, 'multi.o3.ll');
    const cRef = path.join(dir, 'multi_ref.c');
    const cLl = path.join(dir, 'multi_ref.ll');
    fs.writeFileSync(mLl, multiIntArt.llvm_x86_64_ir);
    fs.writeFileSync(
      cRef,
      `#include <stdint.h>\nint64_t rwkv_multi(int64_t a, int64_t b) { return (int64_t)(((uint64_t)a + (uint64_t)b * 26ULL) * 65536ULL); }\n`,
    );
    assert.equal(runCmd(optBin, ['-passes=default<O3>', '-S', mLl, '-o', mO3]).status, 0);
    assert.equal(runCmd(clangBin, ['-O3', '-S', '-emit-llvm', cRef, '-o', cLl]).status, 0);
    const aliveMulti = runCmd(aliveTvBin, ['--disable-poison-input', '--disable-undef-input', cLl, mO3]);
    assert.ok(
      aliveMulti.stdout.includes('Transformation seems to be correct!'),
      `Alive2 multi-fn check failed:\n${aliveMulti.stdout}`,
    );

    // Ship emitted Apple M4 ARM64 Mach-O `.o` to live `cproof-brittonr`, inspect with `otool -hv`, link & run!
    const remoteDir = `/tmp/noble_hw19_${process.pid}`;
    assert.equal(sshRun(macHost, `mkdir -p ${remoteDir}`).status, 0);
    scpTo(macHost, buildJson.arm64_macho_obj, `${remoteDir}/noble_main.arm64.o`);
    const macCheck = sshRun(
      macHost,
      `set -e
otool -hv ${remoteDir}/noble_main.arm64.o | grep -q ARM64
cat > ${remoteDir}/main.c << 'EOF'
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
extern int64_t noble_main(int64_t);
int main(int argc, char** argv) {
  int64_t n = (argc > 1) ? strtoll(argv[1], NULL, 10) : 0;
  printf("%lld\\n", (long long)noble_main(n));
  return 0;
}
EOF
clang -O3 ${remoteDir}/main.c ${remoteDir}/noble_main.arm64.o -o ${remoteDir}/noble_main_m4
OUT=$(${remoteDir}/noble_main_m4 12)
rm -rf ${remoteDir}
echo "$OUT"
`,
    );
    assert.equal(macCheck.status, 0, `Apple M4 Mach-O link/run failed:\n${macCheck.stdout}\n${macCheck.stderr}`);
    assert.equal(macCheck.stdout.trim(), '175', `Apple M4 output mismatch: ${macCheck.stdout}`);

    summary.GPU_HW_19 = {
      source_origin: buildJson.source_origin,
      functions: buildJson.functions.map((f) => f.name),
      x86_64_elf_result: 175,
      apple_m4_macho_result: Number(macCheck.stdout.trim()),
      apple_m4_otool_arm64: true,
      alive2_multi_fn_inlining: 'sound',
      build_elapsed_ms: buildJson.elapsed_ms,
    };
  }

  // =========================================================================
  // GPU-HW-20: Full Certified RWKV-7 Transformer Layer (CPU + Live GB10 + Live Apple M4)
  // =========================================================================
  if (want('hw20')) {
    const dir = path.join(tmpDir, 'hw20');
    fs.mkdirSync(dir, { recursive: true });
    const cfg = {
      seq_len: 32,
      d_model: 256,
      n_heads: 4,
      d_ffn: 512,
      eps: 0.25,
      max_abs_x: 0.5,
      max_abs_w: 0.00390625,
      max_abs_gamma: 1.0,
    };

    // Fail-closed check: omitting input_relation MUST fail!
    const badRes = runCmd(gpuLowerBin, [], {
      input: JSON.stringify({ mode: 'lower-rwkv7-layer', config: cfg, seed: 42, input_relation: null }),
    });
    assert.notEqual(badRes.status, 0, 'expected fail-closed refusal on omitted input_relation');

    const bundle = callJson(gpuLowerBin, {
      mode: 'lower-rwkv7-layer',
      config: cfg,
      seed: 42,
      input_relation: { kind: 'exact-dyadic' },
    });
    const bound = bundle.error_cert.final_max_abs_error;

    // Verify all 5 layer TensorDescs via `noble-stepper verify-tensor`
    for (const desc of bundle.stepper_tensor_descs) {
      const tres = callJson(stepperBin, { mode: 'verify-tensor', index_width: 'i64', desc });
      assert.equal(tres.status, 'ok', `stepper rejected tensor ${desc.name}: ${JSON.stringify(tres)}`);
    }

    // 1. CPU reference execution on aspen3
    const cpuC = path.join(dir, 'rwkv7_cpu.c');
    const cpuExe = path.join(dir, 'rwkv7_cpu');
    fs.writeFileSync(cpuC, bundle.cpu_ref_driver_c);
    assert.equal(runCmd(clangBin, ['-O3', cpuC, '-lm', '-o', cpuExe]).status, 0);
    const cpuRun = runCmd(cpuExe, [], {
      input: `42 ${cfg.seq_len} ${cfg.d_model} ${cfg.n_heads} ${cfg.d_ffn} ${cfg.eps} 10\n`,
    });
    assert.equal(cpuRun.status, 0, `CPU RWKV7 layer failed:\n${cpuRun.stderr}`);
    const cpuJson = JSON.parse(cpuRun.stdout.trim());
    assert.ok(cpuJson.max_err <= bound, `CPU error ${cpuJson.max_err} > cert bound ${bound}`);

    // 2. Live NVIDIA GB10 (`spark-e442`) 5-kernel PTX execution + hostile WKV7 bug catch
    const ptxPath = path.join(dir, 'rwkv7_layer.ptx');
    const hostilePtxPath = path.join(dir, 'rwkv7_layer_hostile.ptx');
    const runnerC = path.join(dir, 'rwkv7_cuda_runner.c');
    fs.writeFileSync(ptxPath, bundle.nvptx_layer_ptx);
    fs.writeFileSync(
      hostilePtxPath,
      bundle.nvptx_layer_ptx.replace('add.rn.f32 %c, %a, %b;', 'mov.f32 %c, %b;'),
    );
    fs.writeFileSync(runnerC, bundle.cuda_layer_runner_c);

    const rDir = `/tmp/noble_hw20_${process.pid}`;
    assert.equal(sshRun(sparkHost, `mkdir -p ${rDir}`).status, 0);
    scpTo(sparkHost, ptxPath, `${rDir}/rwkv7_layer.ptx`);
    scpTo(sparkHost, hostilePtxPath, `${rDir}/rwkv7_layer_hostile.ptx`);
    scpTo(sparkHost, runnerC, `${rDir}/runner.c`);
    const gb10Res = sshRun(
      sparkHost,
      `set -e
${sparkGcc} -O3 ${rDir}/runner.c -ldl -lm -o ${rDir}/runner
GOOD=$(echo "42 ${cfg.seq_len} ${cfg.d_model} ${cfg.n_heads} ${cfg.d_ffn} ${cfg.eps} 200" | ${rDir}/runner ${rDir}/rwkv7_layer.ptx)
BAD=$(echo "42 ${cfg.seq_len} ${cfg.d_model} ${cfg.n_heads} ${cfg.d_ffn} ${cfg.eps} 1" | ${rDir}/runner ${rDir}/rwkv7_layer_hostile.ptx)
rm -rf ${rDir}
echo "$GOOD"
echo "$BAD"
`,
    );
    assert.equal(gb10Res.status, 0, `GB10 RWKV7 layer failed:\n${gb10Res.stdout}\n${gb10Res.stderr}`);
    const gb10Lines = gb10Res.stdout.trim().split('\n');
    const gb10Good = JSON.parse(gb10Lines[0]);
    const gb10Bad = JSON.parse(gb10Lines[1]);
    assert.ok(gb10Good.max_err <= bound, `GB10 error ${gb10Good.max_err} > cert bound ${bound}`);
    assert.ok(gb10Bad.max_err > bound, `GB10 hostile WKV7 bug was NOT caught: err=${gb10Bad.max_err} <= ${bound}`);

    // 3. Live Apple M4 (`cproof-brittonr`) custom fused Metal MSL WKV7 + MLX execution
    const m4Py = path.join(dir, 'rwkv7_m4.py');
    fs.writeFileSync(m4Py, bundle.mlx_metal_layer_py);
    const mDir = `/tmp/noble_hw20_m4_${process.pid}`;
    assert.equal(sshRun(macHost, `mkdir -p ${mDir}`).status, 0);
    scpTo(macHost, m4Py, `${mDir}/rwkv7_m4.py`);
    const m4Res = sshRun(
      macHost,
      `set -e
OUT=$(${macMlxPython} ${mDir}/rwkv7_m4.py 42 ${cfg.seq_len} ${cfg.d_model} ${cfg.n_heads} ${cfg.d_ffn} ${cfg.eps} 100)
rm -rf ${mDir}
echo "$OUT"
`,
    );
    assert.equal(m4Res.status, 0, `Apple M4 RWKV7 layer failed:\n${m4Res.stdout}\n${m4Res.stderr}`);
    const m4Json = JSON.parse(m4Res.stdout.trim());
    assert.ok(m4Json.max_err <= bound, `Apple M4 error ${m4Json.max_err} > cert bound ${bound}`);

    summary.GPU_HW_20 = {
      config: cfg,
      compositional_err01_bound: bound,
      stepper_tensors_verified: bundle.stepper_tensor_descs.length,
      cpu_f32: { avg_us: cpuJson.avg_us, tokens_per_sec: cpuJson.tokens_per_sec, max_err: cpuJson.max_err },
      gb10_ptx: {
        gpu: gb10Good.gpu,
        avg_us: gb10Good.avg_us,
        tokens_per_sec: gb10Good.tokens_per_sec,
        max_err: gb10Good.max_err,
        hostile_wkv7_bug_err: gb10Bad.max_err,
      },
      apple_m4_metal: {
        device: m4Json.device,
        avg_us: m4Json.avg_us,
        tokens_per_sec: m4Json.tokens_per_sec,
        max_err: m4Json.max_err,
      },
    };
  }

  // =========================================================================
  // GPU-HW-21: Closing Both Speed Gaps
  //   (A) Matrix-Unit GEMM: Apple M4 simdgroup_float8x8 + GB10 regtile64 & Tensor Core mma.sync
  //   (B) x86_64 4M-element buffer ADT transform AVX2/AVX-512 auto-vectorization
  // =========================================================================
  if (want('hw21')) {
    const dir = path.join(tmpDir, 'hw21');
    fs.mkdirSync(dir, { recursive: true });

    // --- Gap A: Hardware Matrix-Unit GEMM at 512x512 and 1024x1024 ---
    const b512 = callJson(gpuLowerBin, {
      mode: 'lower-tiled-gemm',
      m: 512,
      k: 512,
      n: 512,
      seed: 11,
      input_relation: { kind: 'exact-dyadic' },
      max_abs_a: 1.0,
      max_abs_b: 1.0,
    });
    const b1024 = callJson(gpuLowerBin, {
      mode: 'lower-tiled-gemm',
      m: 1024,
      k: 1024,
      n: 1024,
      seed: 11,
      input_relation: { kind: 'exact-dyadic' },
      max_abs_a: 1.0,
      max_abs_b: 1.0,
    });

    // Compile baseline 16x16 NVPTX IR -> PTX, plus write regtile64 & Tensor Core mma.sync PTX
    const baseLl = path.join(dir, 'gemm16.ll');
    const basePtx = path.join(dir, 'gemm16.ptx');
    const regPtx = path.join(dir, 'gemm_reg64.ptx');
    const tcPtx = path.join(dir, 'gemm_tc_tf32.ptx');
    const cudaRunner = path.join(dir, 'gemm_runner.c');
    fs.writeFileSync(baseLl, b512.nvptx_kernel_ir);
    assert.equal(runCmd(llcBin, ['-march=nvptx64', '-mcpu=sm_80', '-O3', baseLl, '-o', basePtx]).status, 0);
    fs.writeFileSync(regPtx, b512.nvptx_regtile64_ptx);
    fs.writeFileSync(tcPtx, b512.nvptx_tensorcore_tf32_ptx);
    fs.writeFileSync(cudaRunner, b512.cuda_driver_runner_c);

    // Run all 3 GEMM kernels on Live NVIDIA GB10 (`spark-e442`)
    const gDir = `/tmp/noble_hw21_gb10_${process.pid}`;
    assert.equal(sshRun(sparkHost, `mkdir -p ${gDir}`).status, 0);
    scpTo(sparkHost, basePtx, `${gDir}/gemm16.ptx`);
    scpTo(sparkHost, regPtx, `${gDir}/gemm_reg64.ptx`);
    scpTo(sparkHost, tcPtx, `${gDir}/gemm_tc_tf32.ptx`);
    scpTo(sparkHost, cudaRunner, `${gDir}/runner.c`);
    const gb10GemmRes = sshRun(
      sparkHost,
      `set -e
${sparkGcc} -O3 ${gDir}/runner.c -ldl -lm -o ${gDir}/runner
echo "11 512 512 512 100" | ${gDir}/runner ${gDir}/gemm16.ptx noble_ptx_gemm_tiled16 16 16 16 16
echo "11 512 512 512 100" | ${gDir}/runner ${gDir}/gemm_reg64.ptx noble_ptx_gemm_regtile64 16 16 64 64
echo "11 512 512 512 100" | ${gDir}/runner ${gDir}/gemm_tc_tf32.ptx noble_ptx_gemm_tc_tf32 32 4 32 32
echo "11 1024 1024 1024 50" | ${gDir}/runner ${gDir}/gemm_reg64.ptx noble_ptx_gemm_regtile64 16 16 64 64
echo "11 1024 1024 1024 50" | ${gDir}/runner ${gDir}/gemm_tc_tf32.ptx noble_ptx_gemm_tc_tf32 32 4 32 32
rm -rf ${gDir}
`,
    );
    assert.equal(gb10GemmRes.status, 0, `GB10 matrix-unit GEMM failed:\n${gb10GemmRes.stdout}\n${gb10GemmRes.stderr}`);
    const gLines = gb10GemmRes.stdout.trim().split('\n').map((l) => JSON.parse(l));
    const [g512Base, g512Reg64, g512Tc, g1024Reg64, g1024Tc] = gLines;
    for (const r of [g512Base, g512Reg64, g512Tc]) {
      assert.ok(r.max_err <= b512.error_cert.max_abs_rounding_error, `GB10 512 err ${r.max_err} > cert`);
    }
    for (const r of [g1024Reg64, g1024Tc]) {
      assert.ok(r.max_err <= b1024.error_cert.max_abs_rounding_error, `GB10 1024 err ${r.max_err} > cert`);
    }

    // Run Apple M4 `simdgroup_float8x8` vs `16x16` vs `mx.matmul` at 512x512 & 1024x1024 on `cproof-brittonr`
    const m4GemmPy = path.join(dir, 'm4_simdgroup_gemm.py');
    fs.writeFileSync(
      m4GemmPy,
      `import json, sys, time
import numpy as np
import mlx.core as mx

def splitmix64(st):
    st = (st + 0x9e3779b97f4a7c15) & 0xFFFFFFFFFFFFFFFF
    z = st
    z = ((z ^ (z >> 30)) * 0xbf58476d1ce4e5b9) & 0xFFFFFFFFFFFFFFFF
    z = ((z ^ (z >> 27)) * 0x94d049bb133111eb) & 0xFFFFFFFFFFFFFFFF
    return st, (z ^ (z >> 31)) & 0xFFFFFFFFFFFFFFFF

def gen(M, K, N, seed):
    st = seed ^ 0x6a09e667f3bcc908
    A = np.empty((M, K), dtype=np.float32)
    B = np.empty((K, N), dtype=np.float32)
    a_flat = A.reshape(-1)
    for i in range(M * K):
        st, u = splitmix64(st)
        a_flat[i] = np.float32(((u >> 53) - 1024) / 1024.0)
    b_flat = B.reshape(-1)
    for i in range(K * N):
        st, u = splitmix64(st)
        b_flat[i] = np.float32(((u >> 53) - 1024) / 1024.0)
    return A, B

kern16 = mx.fast.metal_kernel(
    name="noble_m4_gemm16",
    input_names=["A", "B"],
    output_names=["C"],
    source=${JSON.stringify(b512.mlx_metal_kernel_source)},
)
kern_sg = mx.fast.metal_kernel(
    name="noble_m4_gemm_simdgroup32",
    input_names=["A", "B"],
    output_names=["C"],
    header=${JSON.stringify(b512.mlx_simdgroup_metal_header)},
    source=${JSON.stringify(b512.mlx_simdgroup_metal_source)},
)

out = {}
for sz, iters in [(512, 60), (1024, 30)]:
    A_np, B_np = gen(sz, sz, sz, 11)
    C_ref = A_np.astype(np.float64) @ B_np.astype(np.float64)
    A = mx.array(A_np); B = mx.array(B_np)

    def bench(fn):
        y = fn(); mx.eval(y)
        t0 = time.perf_counter_ns()
        for _ in range(iters):
            y = fn(); mx.eval(y)
        us = max(1, int((time.perf_counter_ns() - t0) / (iters * 1000)))
        arr = np.array(y, dtype=np.float32)
        err = float(np.max(np.abs(arr.astype(np.float64) - C_ref)))
        gf = round((2.0 * sz * sz * sz) / (us * 1000.0), 2)
        return {"avg_us": us, "gflops": gf, "max_err": err}

    gx16 = ((sz + 15) // 16) * 16
    r16 = bench(lambda: kern16(inputs=[A, B], grid=(gx16, gx16, 1), threadgroup=(16, 16, 1), output_shapes=[(sz, sz)], output_dtypes=[mx.float32])[0])
    nt = (sz + 31) // 32
    rsg = bench(lambda: kern_sg(inputs=[A, B], grid=(nt * 32, nt * 4, 1), threadgroup=(32, 4, 1), output_shapes=[(sz, sz)], output_dtypes=[mx.float32])[0])
    rmx = bench(lambda: mx.matmul(A, B))
    out[str(sz)] = {"tiled16": r16, "simdgroup_8x8": rsg, "mx_matmul": rmx}

print(json.dumps(out))
`,
    );
    const mDir = `/tmp/noble_hw21_m4_${process.pid}`;
    assert.equal(sshRun(macHost, `mkdir -p ${mDir}`).status, 0);
    scpTo(macHost, m4GemmPy, `${mDir}/m4_simdgroup_gemm.py`);
    const m4GemmRes = sshRun(
      macHost,
      `set -e
OUT=$(${macMlxPython} ${mDir}/m4_simdgroup_gemm.py)
rm -rf ${mDir}
echo "$OUT"
`,
    );
    assert.equal(m4GemmRes.status, 0, `Apple M4 simdgroup GEMM failed:\n${m4GemmRes.stdout}\n${m4GemmRes.stderr}`);
    const m4Gemm = JSON.parse(m4GemmRes.stdout.trim());
    assert.ok(m4Gemm['512'].simdgroup_8x8.max_err <= b512.error_cert.max_abs_rounding_error);
    assert.ok(m4Gemm['1024'].simdgroup_8x8.max_err <= b1024.error_cert.max_abs_rounding_error);
    assert.ok(
      m4Gemm['512'].simdgroup_8x8.gflops > m4Gemm['512'].tiled16.gflops * 1.5,
      `expected simdgroup speedup over tiled16: ${JSON.stringify(m4Gemm['512'])}`,
    );

    // --- Gap B: x86_64 4M-element buffer ADT transform AVX2/AVX-512 auto-vectorization ---
    const vecNoble = `
      [
        iter.idx buf0.load
        dup 0 i64.lt [ inl ] [ inr ] if
        [ 4 i64.mul 7 i64.add ] [ 8 i64.mul 11 i64.add ] case
        iter.idx swap buf0.store
      ] iterate 0
    `;
    const bufArt = callJson(gpuLowerBin, {
      mode: 'lower-noble-native',
      fn_name: 'noble_buf_adt_vec',
      num_buffers: 1,
      num_inputs: 1,
      noble_source: vecNoble,
    });
    const bLl = path.join(dir, 'buf_vec.ll');
    const bO3Ll = path.join(dir, 'buf_vec.o3.ll');
    const bObj = path.join(dir, 'buf_vec.o');
    fs.writeFileSync(bLl, bufArt.llvm_x86_64_ir);
    assert.equal(runCmd(optBin, ['-passes=default<O3>', '-mcpu=native', '-S', bLl, '-o', bO3Ll]).status, 0);
    assert.equal(runCmd(llcBin, ['-O3', '-mcpu=native', '-filetype=obj', bO3Ll, '-o', bObj]).status, 0);
    const disRes = runCmd(objdumpBin, ['-d', bObj]);
    assert.equal(disRes.status, 0);
    const hasSimd = /\b(ymm|zmm|xmm)\d+/i.test(disRes.stdout);
    assert.ok(hasSimd, `expected SIMD vector registers (xmm/ymm/zmm) in Noble 4M buffer loop:\n${disRes.stdout}`);

    const benchC = path.join(dir, 'buf_bench.c');
    const benchRs = path.join(dir, 'buf_ref.rs');
    const benchRsO = path.join(dir, 'buf_ref.o');
    const benchExe = path.join(dir, 'buf_bench');
    fs.writeFileSync(
      benchRs,
      `#![no_std]
#[unsafe(no_mangle)]
pub extern "C" fn rust_buf_adt_vec(buf: *mut i64, n: i64) -> i64 {
    let mut i = 0isize;
    let end = n as isize;
    while i < end {
        unsafe {
            let p = buf.offset(i);
            let x = *p;
            *p = if x < 0 { x.wrapping_mul(4).wrapping_add(7) } else { x.wrapping_mul(8).wrapping_add(11) };
        }
        i += 1;
    }
    0
}
`,
    );
    const rsRes = runCmd(rustcBin, ['--crate-type=lib', '-C', 'opt-level=3', '-C', 'target-cpu=native', '-C', 'panic=abort', '--emit=obj', benchRs, '-o', benchRsO]);
    assert.equal(rsRes.status, 0, `rustc buf_ref failed:\n${rsRes.stderr}`);
    fs.writeFileSync(
      benchC,
      `#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

extern int64_t noble_buf_adt_vec(int64_t* restrict buf, int64_t n);
extern int64_t rust_buf_adt_vec(int64_t* restrict buf, int64_t n);

__attribute__((noinline))
static int64_t c_buf_adt_vec(int64_t* restrict buf, int64_t n) {
  for (int64_t i = 0; i < n; i++) {
    int64_t x = buf[i];
    buf[i] = (x < 0) ? (int64_t)((uint64_t)x * 4ULL + 7ULL) : (int64_t)((uint64_t)x * 8ULL + 11ULL);
  }
  return 0;
}

static uint64_t now_ns(void) { struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts); return (uint64_t)ts.tv_sec*1000000000ULL + (uint64_t)ts.tv_nsec; }
static void init_buf(int64_t* b, int64_t n) {
  uint64_t st = 0x123456789abcdef0ULL;
  for (int64_t i = 0; i < n; i++) {
    st += 0x9e3779b97f4a7c15ULL;
    b[i] = (int64_t)((st ^ (st >> 30)) * 0xbf58476d1ce4e5b9ULL);
  }
}
static uint64_t checksum(const int64_t* b, int64_t n) {
  uint64_t h = 0xcbf29ce484222325ULL;
  for (int64_t i = 0; i < n; i++) { h ^= (uint64_t)b[i]; h *= 0x100000001b3ULL; }
  return h;
}

int main(void) {
  const int64_t N = 4194304;
  const int ITERS = 15;
  int64_t* b = NULL;
  if (posix_memalign((void**)&b, 64, (size_t)N * sizeof(int64_t)) != 0 || !b) return 2;
  init_buf(b, N); noble_buf_adt_vec(b, N); uint64_t cn = checksum(b, N);
  init_buf(b, N); c_buf_adt_vec(b, N);     uint64_t cc = checksum(b, N);
  init_buf(b, N); rust_buf_adt_vec(b, N);  uint64_t cr = checksum(b, N);

  uint64_t best_n = ~0ULL, best_c = ~0ULL, best_r = ~0ULL;
  for (int it = 0; it < ITERS; it++) {
    init_buf(b, N); uint64_t t0 = now_ns(); noble_buf_adt_vec(b, N); uint64_t dt = (now_ns() - t0)/1000; if (dt < best_n) best_n = dt;
    init_buf(b, N); t0 = now_ns(); c_buf_adt_vec(b, N);              dt = (now_ns() - t0)/1000; if (dt < best_c) best_c = dt;
    init_buf(b, N); t0 = now_ns(); rust_buf_adt_vec(b, N);           dt = (now_ns() - t0)/1000; if (dt < best_r) best_r = dt;
  }
  printf("{\\"noble_us\\":%llu,\\"c_us\\":%llu,\\"rust_us\\":%llu,\\"noble_csum\\":\\"%llu\\",\\"c_csum\\":\\"%llu\\",\\"rust_csum\\":\\"%llu\\"}\\n",
         (unsigned long long)best_n, (unsigned long long)best_c, (unsigned long long)best_r,
         (unsigned long long)cn, (unsigned long long)cc, (unsigned long long)cr);
  return 0;
}
`,
    );
    const linkRes = runCmd(clangBin, ['-O3', '-march=native', benchC, bObj, benchRsO, '-o', benchExe]);
    assert.equal(linkRes.status, 0, `clang link buf_bench failed:\n${linkRes.stderr}`);
    const vecRun = runCmd(benchExe, []);
    assert.equal(vecRun.status, 0, `4M buffer vec bench failed:\n${vecRun.stderr}`);
    const vecJson = JSON.parse(vecRun.stdout.trim());
    assert.equal(vecJson.noble_csum, vecJson.c_csum);
    assert.equal(vecJson.noble_csum, vecJson.rust_csum);
    const ratioVsC = Number((vecJson.noble_us / Math.max(1, vecJson.c_us)).toFixed(3));
    const ratioVsRust = Number((vecJson.noble_us / Math.max(1, vecJson.rust_us)).toFixed(3));

    summary.GPU_HW_21 = {
      gap_a_gb10_gemm: {
        size_512: {
          tiled16_gflops: g512Base.gflops,
          regtile64_gflops: g512Reg64.gflops,
          tensorcore_tf32_gflops: g512Tc.gflops,
          tensorcore_max_err: g512Tc.max_err,
        },
        size_1024: {
          regtile64_gflops: g1024Reg64.gflops,
          tensorcore_tf32_gflops: g1024Tc.gflops,
          tensorcore_max_err: g1024Tc.max_err,
        },
      },
      gap_a_apple_m4_gemm: m4Gemm,
      gap_b_x86_64_4M_simd: {
        simd_emitted: hasSimd,
        simd_regs: Array.from(new Set(disRes.stdout.match(/\b(?:zmm|ymm|xmm)\d+/gi) || [])).slice(0, 8),
        ...vecJson,
        ratio_vs_c: ratioVsC,
        ratio_vs_rust: ratioVsRust,
      },
    };
  }

  console.log(JSON.stringify({ status: 'ok', suite: 'GPU-HW-18..21', ...summary }, null, 2));
} finally {
  fs.rmSync(tmpDir, { recursive: true, force: true });
}
