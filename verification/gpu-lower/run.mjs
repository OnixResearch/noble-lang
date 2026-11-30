#!/usr/bin/env bun
import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { spawnSync } from 'node:child_process';

const repoRoot = path.resolve(import.meta.dir, '../..');
const targetRoot = process.env.CARGO_TARGET_DIR || '/home/brittonr/.cargo-target';
const nobleBin = process.env.NOBLE_BIN || path.join(targetRoot, 'debug', 'noble');
const workerBin = process.env.NOBLE_EGGLOG_WORKER || path.join(targetRoot, 'release', 'noble-egglog-worker');
const codebaseBin = process.env.NOBLE_CODEBASE_BIN || path.join(targetRoot, 'release', 'noble-codebase');
const gpuLowerBin = process.env.NOBLE_GPU_LOWER_BIN || path.join(targetRoot, 'release', 'noble-gpu-lower');
const leanBin = process.env.NOBLE_LEAN || '/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin/lean';
const bwrapBin = process.env.NOBLE_BWRAP || '/nix/store/3hqwbwxij9lxhyrf2amsm2xg24xszmmx-bubblewrap-0.12.0/bin/bwrap';
const prlimitBin = process.env.NOBLE_PRLIMIT || '/run/current-system/sw/bin/prlimit';
const systemdRunBin = process.env.NOBLE_SYSTEMD_RUN || '/run/current-system/sw/bin/systemd-run';
const contractLib = process.env.NOBLE_CONTRACT_LIBRARY || path.join(repoRoot, 'proofs/mc1');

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
  assert.equal(res.status, 0, `${path.basename(bin)} exited ${res.status}:\n${res.stdout}\n${res.stderr}`);
  return JSON.parse(res.stdout.trim());
}

function checkLeanStrict(tmpDir, tag, leanTheorem) {
  const leanFile = path.join(tmpDir, `${tag}.lean`);
  const src = `${leanTheorem}\n#print axioms egg_p1_bridge\n`;
  fs.writeFileSync(leanFile, src);
  const res = runCmd(leanBin, [leanFile]);
  assert.equal(res.status, 0, `Lean 4.35 check failed for ${tag}:\n${res.stdout}\n${res.stderr}`);
  const out = res.stdout + '\n' + res.stderr;
  assert.ok(!out.includes('sorryAx'), `sorryAx leaked in ${tag}`);
  return { file: leanFile, axioms: out.trim() };
}

function main() {
  for (const [label, p] of [
    ['noble', nobleBin],
    ['egglog-worker', workerBin],
    ['noble-codebase', codebaseBin],
    ['noble-gpu-lower', gpuLowerBin],
    ['lean', leanBin],
  ]) {
    assert.ok(fs.existsSync(p), `missing ${label} binary at ${p}`);
  }

  const tmp = fs.mkdtempSync(path.join(os.tmpdir(), 'noble-gpu-lower-'));
  const results = {};

  try {
    // ── GPU-LOWER-01: Multi-target MLIR / CUDA / HIP / MLX lowering of Wave S2 ngraph-i64/0 ──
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

    const lowered = callJson(gpuLowerBin, {
      mode: 'lower-all',
      ngraph_source: rwkvOffsetGraph,
      seed: 42,
    });
    assert.equal(lowered.status, 'ok');
    assert.ok(lowered.mlir.mlir_source.includes('arith.muli'));
    assert.ok(lowered.mlir.mlir_source.includes('scf.for'));
    assert.ok(lowered.cuda_hip.cuda_source.includes('__global__ void noble_cuda_rwkv7_state_offset'));
    assert.ok(lowered.cuda_hip.cuda_source.includes('int64_t idx ='));
    assert.ok(lowered.cuda_hip.hip_source.includes('#include <hip/hip_runtime.h>'));
    assert.ok(lowered.mlx.mlx_cpp_source.includes('mx::int64'));
    assert.ok(lowered.mlx.mlx_py_source.includes('dtype=mx.int64'));

    results['GPU-LOWER-01'] = {
      status: 'passed',
      mlir_blake3: lowered.mlir.artifact_blake3.slice(0, 16),
      cuda_blake3: lowered.cuda_hip.cuda_blake3.slice(0, 16),
      hip_blake3: lowered.cuda_hip.hip_blake3.slice(0, 16),
      mlx_cpp_blake3: lowered.mlx.mlx_cpp_blake3.slice(0, 16),
      mlx_py_blake3: lowered.mlx.mlx_py_blake3.slice(0, 16),
    };

    // ── GPU-LOWER-02: Tier 0 Formal Translation Validation (egglog + pinned Lean 4.35) for ALL 4 targets ──
    let savedLeanProofFile = null;
    {
      const verifiedTargets = {};
      for (const target of ['mlir', 'cuda', 'hip', 'mlx']) {
        const req = lowered.tier0_egg_p1_requests[target];
        const eggResp = callJson(workerBin, req);
        assert.equal(eggResp.status, 'ok', `egg-p1 failed for ${target}: ${JSON.stringify(eggResp)}`);
        assert.ok(eggResp.lean_theorem);
        const checked = checkLeanStrict(tmp, `t0_${target}`, eggResp.lean_theorem);
        if (target === 'mlir') savedLeanProofFile = checked.file;
        verifiedTargets[target] = {
          lean_proved: true,
          axioms: checked.axioms,
        };
      }
      results['GPU-LOWER-02'] = {
        status: 'passed',
        targets: verifiedTargets,
      };
    }

    // ── GPU-LOWER-03: Non-trivial algebraic equivalence: unoptimized ngraph ≡ `noble ngraph optimize` -> MLIR/CUDA ──
    {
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
      const unoptPath = path.join(tmp, 'unopt.ngraph');
      const optPath = path.join(tmp, 'opt.ngraph');
      const certPath = path.join(tmp, 'opt.cert3');
      fs.writeFileSync(unoptPath, unoptGraph);

      const optRes = runCmd(nobleBin, ['ngraph', 'optimize', unoptPath, '--out', optPath, '--cert-out', certPath]);
      assert.equal(optRes.status, 0, `ngraph optimize failed:\n${optRes.stdout}\n${optRes.stderr}`);
      const optMeta = JSON.parse(optRes.stdout.trim());
      assert.ok(optMeta.optimized_nodes < optMeta.original_nodes, 'expected node reduction');

      const optGraphText = fs.readFileSync(optPath, 'utf8');
      const unoptLower = callJson(gpuLowerBin, { mode: 'lower-all', ngraph_source: unoptGraph, seed: 7 });
      const optLower = callJson(gpuLowerBin, { mode: 'lower-all', ngraph_source: optGraphText, seed: 7 });

      // Prove unoptimized source AST == optimized lowered MLIR AST in egglog + Lean 4.35!
      const crossReq = {
        mode: 'egg-p1',
        target: 'mc1',
        vars: ['in_0', 'in_1'],
        goal: {
          kind: 'eq',
          lhs: unoptLower.tier0_egg_p1_requests.mlir.goal.lhs,
          rhs: optLower.tier0_egg_p1_requests.mlir.goal.rhs,
        },
        hypotheses: [],
      };
      const crossEgg = callJson(workerBin, crossReq);
      assert.equal(crossEgg.status, 'ok');
      const crossLean = checkLeanStrict(tmp, 't0_unopt_vs_opt_mlir', crossEgg.lean_theorem);

      // Differential 128-vector checksums MUST also match identically!
      assert.equal(
        unoptLower.compiler_lab_case.reference_checksum_u64,
        optLower.compiler_lab_case.reference_checksum_u64,
      );

      results['GPU-LOWER-03'] = {
        status: 'passed',
        orig_nodes: optMeta.original_nodes,
        opt_nodes: optMeta.optimized_nodes,
        cross_lean_proved: true,
        axioms: crossLean.axioms,
        checksum_parity_128: true,
      };
    }

    // ── GPU-LOWER-04: Tier 1 compiler-lab 128-vector differential parity (cc -O0 vs cc -O2 vs Noble ref) + bug detection ──
    {
      const clCase = lowered.compiler_lab_case;
      assert.equal(clCase.schema, 'noble-compiler-lab-case/v1');
      assert.equal(clCase.vector_count, 128);

      const cFile = path.join(tmp, 'rwkv_diff.c');
      const binO0 = path.join(tmp, 'rwkv_diff_o0');
      const binO2 = path.join(tmp, 'rwkv_diff_o2');
      fs.writeFileSync(cFile, lowered.cuda_hip.c11_diff_source);

      const ccO0 = runCmd('cc', ['-std=c11', '-O0', '-Wall', '-Wextra', cFile, '-o', binO0]);
      assert.equal(ccO0.status, 0, `cc -O0 failed:\n${ccO0.stderr}`);
      const ccO2 = runCmd('cc', ['-std=c11', '-O2', '-Wall', '-Wextra', cFile, '-o', binO2]);
      assert.equal(ccO2.status, 0, `cc -O2 failed:\n${ccO2.stderr}`);

      const stdinLines = [String(clCase.vectors_str.length)];
      for (const row of clCase.vectors_str) stdinLines.push(row.join(' '));
      const vecStdin = stdinLines.join('\n') + '\n';

      const runO0 = runCmd(binO0, [], { input: vecStdin });
      const runO2 = runCmd(binO2, [], { input: vecStdin });
      assert.equal(runO0.status, 0);
      assert.equal(runO2.status, 0);
      const sumO0 = BigInt(runO0.stdout.trim());
      const sumO2 = BigInt(runO2.stdout.trim());
      const sumRef = BigInt(clCase.reference_checksum_str);
      assert.equal(sumO0, sumRef, `C11 -O0 checksum ${sumO0} != Noble ref ${sumRef}`);
      assert.equal(sumO2, sumRef, `C11 -O2 checksum ${sumO2} != Noble ref ${sumRef}`);

      // Hostile control: inject subtle 1-op bug (replace 65536LL with 65535LL) -> differential check MUST catch it!
      const badCFile = path.join(tmp, 'rwkv_diff_buggy.c');
      const badBin = path.join(tmp, 'rwkv_diff_buggy');
      fs.writeFileSync(badCFile, lowered.cuda_hip.c11_diff_source.replace('65536LL', '65535LL'));
      const ccBad = runCmd('cc', ['-std=c11', '-O2', badCFile, '-o', badBin]);
      assert.equal(ccBad.status, 0);
      const runBad = runCmd(badBin, [], { input: vecStdin });
      assert.notEqual(BigInt(runBad.stdout.trim()), sumRef, 'injected bug must diverge from reference checksum');

      results['GPU-LOWER-04'] = {
        status: 'passed',
        vectors_checked: clCase.vector_count,
        reference_checksum: sumRef.toString(),
        c11_o0_match: true,
        c11_o2_match: true,
        injected_bug_caught: true,
        bundle_blake3: clCase.bundle_blake3.slice(0, 16),
      };
    }

    // ── GPU-LOWER-05: Tier 0 NGRAPH-ERR-01 FP32 error-bound certification + negative controls ──
    {
      const f32Good = [
        'ngraph-ir/0 ngraph-f32/0',
        'subject authored-name rwkv_affine_mix',
        'slot input f32',
        'slot input f32',
        '%0 = input 0',
        '%1 = input 1',
        '%2 = const f32 0.75',
        '%3 = f32.mul %0 %2',
        '%4 = const f32 0.25',
        '%5 = f32.mul %1 %4',
        '%6 = f32.add %3 %5',
        'out %6',
      ].join('\n') + '\n';
      const bounds = [
        { slot: 0, min_val: -16.0, max_val: 16.0 },
        { slot: 1, min_val: -16.0, max_val: 16.0 },
      ];

      // Omitting input_relation MUST fail closed
      const omitted = callJson(gpuLowerBin, {
        mode: 'verify-f32-cert',
        ngraph_source: f32Good,
        input_relation: null,
        input_bounds: bounds,
      });
      assert.equal(omitted.certified, false);
      assert.ok(omitted.error.includes('input_relation omitted'));

      // ExactDyadic succeeds with tight error bound
      const dyadic = callJson(gpuLowerBin, {
        mode: 'verify-f32-cert',
        ngraph_source: f32Good,
        input_relation: { kind: 'exact-dyadic' },
        input_bounds: bounds,
      });
      assert.equal(dyadic.certified, true);
      assert.ok(dyadic.certificate.max_abs_rounding_error < 1e-5);

      // BoundedInputError succeeds and strictly widens bound
      const bounded = callJson(gpuLowerBin, {
        mode: 'verify-f32-cert',
        ngraph_source: f32Good,
        input_relation: { kind: 'bounded-input-error', max_input_abs_error: 1e-4 },
        input_bounds: bounds,
      });
      assert.equal(bounded.certified, true);
      assert.ok(bounded.certificate.max_abs_rounding_error > dyadic.certificate.max_abs_rounding_error);

      // Unsupported ops (f32.relu, f32.div, f32.fold) MUST fail closed
      for (const [label, opLine] of [
        ['relu', '%1 = f32.relu %0'],
        ['div', '%1 = f32.div %0 %0'],
        ['fold', '%1 = f32.fold %0 %0'],
      ]) {
        const badG = [
          'ngraph-ir/0 ngraph-f32/0',
          `subject authored-name bad_${label}`,
          'slot input f32',
          '%0 = input 0',
          opLine,
          'out %1',
        ].join('\n') + '\n';
        const rej = callJson(gpuLowerBin, {
          mode: 'verify-f32-cert',
          ngraph_source: badG,
          input_relation: { kind: 'exact-dyadic' },
          input_bounds: [{ slot: 0, min_val: -1.0, max_val: 1.0 }],
        });
        assert.equal(rej.certified, false, `unsupported ${label} must be rejected`);
      }

      results['GPU-LOWER-05'] = {
        status: 'passed',
        exact_dyadic_err_bound: dyadic.certificate.max_abs_rounding_error,
        bounded_input_err_bound: bounded.certificate.max_abs_rounding_error,
        omitted_input_relation_refused: true,
        unsupported_relu_div_fold_refused: true,
      };
    }

    // ── GPU-LOWER-06: Admit Tier 1 compiler-lab result via SGM ledger in noble-codebase (redb -> sqlite) ──
    {
      const redbPath = path.join(tmp, 'gpu-corpus.redb');
      const tcb = JSON.parse(runCmd(codebaseBin, ['tcb-manifest', '--workspace', repoRoot]).stdout.trim()).manifest;
      const evalRoot = lowered.compiler_lab_case.bundle_blake3;
      const sgmInit = runCmd(codebaseBin, [
        '--backend', 'redb', '--db', redbPath,
        'sgm-init', '--alpha', '0.05', '--frozen-eval-root', evalRoot,
      ]);
      assert.equal(sgmInit.status, 0, sgmInit.stdout + sgmInit.stderr);

      const promoT1 = runCmd(codebaseBin, [
        '--backend', 'redb', '--db', redbPath,
        'corpus-promote-tier1', 'rwkv7_state_offset_cuda_hip_mlir_mlx',
        '--closure-hash', lowered.source_blake3,
        '--eval-root', evalRoot,
        '--alpha-cost', '0.01', '--e-value', '128.0',
        '--safety-verified', '--tcb-blake3', tcb.manifest_blake3,
      ]);
      assert.equal(promoT1.status, 0, promoT1.stdout + promoT1.stderr);
      const out = JSON.parse(promoT1.stdout.trim()).outcome;
      assert.equal(out.admitted, true);
      assert.equal(out.corpus_entry.full_name, 'empirical.certified.rwkv7_state_offset_cuda_hip_mlir_mlx');

      results['GPU-LOWER-06'] = {
        status: 'passed',
        admitted_name: out.corpus_entry.full_name,
        remaining_alpha: out.remaining_alpha,
        saved_lean_proof_exists: fs.existsSync(savedLeanProofFile),
      };
    }

    console.log(JSON.stringify({ schema: 'noble-gpu-lower-verification/v1', status: 'passed', cases: results }, null, 2));
  } finally {
    fs.rmSync(tmp, { recursive: true, force: true });
  }
}

main();
