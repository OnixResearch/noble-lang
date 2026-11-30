#!/usr/bin/env bun
// Real Hardware Compilation & `compiler-lab` Equivalence Suite (`GPU-HW-01`..`GPU-HW-05`):
// - GPU-HW-01: Real `mlir-opt` -> `mlir-translate --mlir-to-llvmir` -> `llc` -> `clang` x86_64 execution (128/128 parity)
// - GPU-HW-02: Real `llc -march=nvptx64 -mcpu=sm_80` -> LIVE NVIDIA GB10 GPU execution on `spark-e442` via `libcuda.so` (128/128 parity + injected-bug detection)
// - GPU-HW-03: Real `llc -march=amdgcn -mcpu=gfx90a` AMDGPU CDNA2 ISA compilation
// - GPU-HW-04: Real `compiler-lab validate llvm-pair` + Alive2 (`alive-tv`) equivalence proof (unopt vs `ngraph-cert/3` opt) + hostile refutation + replay
// - GPU-HW-05: 4-kernel x 128-vector (512 total) cross-stack parity: Noble Ref == MLIR->LLVM x86_64 == Live NVIDIA GB10 GPU == Lean 4.35 `[propext]`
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

const compilerLabBin = process.env.COMPILER_LAB_BIN || '';
const aliveTvBin = process.env.ALIVE_TV_BIN || '';
const sparkHost = process.env.NOBLE_SPARK_HOST || 'spark-e442';
const sparkGcc = process.env.NOBLE_SPARK_GCC || '/nix/store/z2qkl46kv87zcs2sfwfjgc75nq0hbzhf-gcc-wrapper-15.3.0/bin/gcc';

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

function main() {
  for (const [label, p] of [
    ['noble', nobleBin],
    ['egglog-worker', workerBin],
    ['noble-gpu-lower', gpuLowerBin],
    ['mlir-opt', mlirOptBin],
    ['mlir-translate', mlirTranslateBin],
    ['llc-21', llc21Bin],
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

    console.log(JSON.stringify({ schema: 'noble-gpu-hw-verification/v1', status: 'passed', cases: results }, null, 2));
  } finally {
    fs.rmSync(tmp, { recursive: true, force: true });
  }
}

main();
